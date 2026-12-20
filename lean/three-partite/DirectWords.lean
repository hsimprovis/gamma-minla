import DirectRuntime

/-!
# Magnitudes in the direct word program

`peak` is a separate observation of the loops in `DirectRuntime`. It costs
nothing in the program. For each loop it takes the maximum over the
iteration domain, including operands of truncated subtractions and shifts.
It includes list lengths and the tick counter. Heap addresses are separate.
-/
namespace Gamma.Reduction.Small.Direct
open Runtime

def watch (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => max (f x) (watch f xs)

theorem watch_le (f : α → Nat) (xs : List α) (b : Nat) :
    watch f xs ≤ b ↔ ∀ x ∈ xs, f x ≤ b := by
  induction xs <;> simp [watch, *,Nat.max_le]

def regs := watch (fun x : Nat => x)

theorem regs_cons (x : Nat) (xs : List Nat) (b : Nat) :
    regs (x::xs) ≤ b ↔ x ≤ b ∧ regs xs ≤ b := Nat.max_le

theorem regs_nil (b : Nat) : regs [] ≤ b := Nat.zero_le b

/-- Record every partial value returned by the recursive sum. -/
def sums (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => max (f x + (xs.map f).sum) (sums f xs)

theorem sums_eq (f : α → Nat) (xs : List α) :
    sums f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sums,List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_le (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def scanCap (n : Nat) := L n + L n * (n*n*n)
def sumCap (n : Nat) := n * scanCap n
def chooseCap (n : Nat) := n*n*(n*n)
def targetCap (n : Nat) :=
  3*(L n)^5*(sumCap n + L n * chooseCap n) + (L n)^5*L n

private theorem edge_le (g : Graph n) (e : Nat × Nat) (he : e ∈ pairs g) :
    e.1 ≤ n ∧ e.2 ≤ n := by
  unfold pairs at he
  obtain ⟨u,_,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
  exact ⟨Nat.le_of_lt u.isLt, Nat.le_of_lt v.isLt⟩

def weight (i : Nat) (e : Nat × Nat) := if e.1 = i then e.2-i else 0
def choose (e : Nat × Nat) := choose2 (e.2-e.1)

theorem weights_le (g : Graph n) (i : Nat) :
    ((pairs g).map (weight i)).sum ≤ n*n*n := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Size.edge_bound g))
  apply sum_le
  intro e he
  have := (edge_le g e he).2
  unfold weight
  split <;> omega

theorem scan_le (g : Graph n) (i : Nat) :
    h n (pairs g) i ≤ scanCap n :=
  Nat.add_le_add (Nat.div_le_self (L n) 2) (Nat.mul_le_mul_left _ (weights_le g i))

theorem H_le (g : Graph n) : H n (pairs g) ≤ sumCap n := by
  have ht := sum_le (List.range n) _ _ (fun i _ => scan_le g i)
  rw [List.length_range] at ht
  exact ht

theorem choose_le (g : Graph n) : ((pairs g).map choose).sum ≤ chooseCap n := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Size.edge_bound g))
  apply sum_le
  intro e he
  have := (edge_le g e he).2
  exact Nat.le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul (by omega : e.2-e.1 ≤ n)
    (by omega : e.2-e.1-1 ≤ n))

theorem target_value (g : Graph n) (k : Nat) : target n k (pairs g) ≤ targetCap n := by
  apply Nat.le_trans (Nat.sub_le _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (H_le g)
    (Nat.mul_le_mul_left _ (choose_le g)))) (Nat.div_le_self _ 4)

def cellPeak (n : Nat) :=
  watch (fun i : Fin n => watch (fun j : Fin n =>
    regs [i.val,j.val,i.val*n,i.val*n+j.val]) (List.finRange n)) (List.finRange n)

theorem cellPeak_le (n : Nat) : cellPeak n ≤ n*n+n := by
  apply (watch_le _ _ _).mpr
  intro i _
  apply (watch_le _ _ _).mpr
  intro j _
  have := Nat.mul_le_mul_right n (Nat.le_of_lt i.isLt)
  simp only [regs_cons,regs_nil,and_true]
  omega

def offsetPeak (i p l u x y : Nat) :=
  regs [i*l+x,i*l+x+1,p+y,u+1-(p+y)]

def sitePeak (n : Nat) (E : Edges) (i : Nat) :=
  let w := (E.map (weight i)).sum
  let l := L n
  let u := U n
  let p := u-2*l-i*l
  let atOffset := offsetPeak i p l u
  regs [i, watch (weight i) E, sums (weight i) E, l/2, l*w, h n E i, i*l,
    2*l, u-2*l, p, u+1, 2*M n E, atOffset 2 6, atOffset 4 10,
    atOffset 6 2, atOffset 8 8, atOffset 5 0]

def siteCap (n : Nat) :=
  n + n*n*n + scanCap n + n*L n + 10 + 2*L n + U n + 2*(L n)^5

theorem sitePeak_le (g : Graph n) (i : Nat) (hi : i ∈ List.range n) :
    sitePeak n (pairs g) i ≤ siteCap n := by
  have hi' := Nat.le_of_lt (List.mem_range.mp hi)
  have hx := Nat.mul_le_mul_right (L n) hi'
  have hw := weights_le g i
  have hs := scan_le g i
  have hp := Nat.mul_le_mul_left (L n) hw
  have he : watch (weight i) (pairs g) ≤ n := by
    apply (watch_le _ _ _).mpr
    intro e hm
    have := (edge_le g e hm).2
    unfold weight
    split <;> omega
  have hoff (x y : Nat) (hx' : x ≤ 8) (hy : y ≤ 10) :
      offsetPeak i (U n-2*L n-i*L n) (L n) (U n) x y ≤ siteCap n := by
    unfold offsetPeak siteCap
    simp only [regs_cons,regs_nil,and_true]
    omega
  unfold sitePeak
  simp only [regs_cons,regs_nil,and_true,sums_eq,M,hoff 2 6 (by decide) (by decide),
    hoff 4 10 (by decide) (by decide),hoff 6 2 (by decide) (by decide),
    hoff 8 8 (by decide) (by decide),hoff 5 0 (by decide) (by decide)]
  unfold siteCap
  unfold scanCap at hs ⊢
  omega

def edgePeak (n : Nat) (e : Nat × Nat) :=
  let d := e.2-e.1
  regs [e.1,e.2,d,d-1,d*(d-1),choose e,e.2*L n,e.2*L n+6,n-e.1,
    (n-e.1)*L n,(n-e.1)*L n+4,U n+1,U n+1-((n-e.1)*L n+4)]

def edgeCap (n : Nat) := n + n*n + n*L n + U n + 6

theorem edgePeak_le (g : Graph n) (e : Nat × Nat) (he : e ∈ pairs g) :
    edgePeak n e ≤ edgeCap n := by
  obtain ⟨hi,hj⟩ := edge_le g e he
  have hx := Nat.mul_le_mul_right (L n) hj
  have hy := Nat.mul_le_mul_right (L n) (Nat.sub_le n e.1)
  have hz := Nat.mul_le_mul (by omega : e.2-e.1 ≤ n) (by omega : e.2-e.1-1 ≤ n)
  unfold edgePeak edgeCap
  simp only [regs_cons,regs_nil,and_true,choose,choose2]
  omega

def targetPeak (n k : Nat) (E : Edges) :=
  let z := (E.map choose).sum
  let l := L n
  let m := M n E
  let c := 3*m*(H n E+l*z)
  regs [sums choose E, sums (h n E) (List.range n), 3*m, l*z, H n E+l*z, c,
    m*l,m*l/4,m*l/2,c+m*l/4,k*(m*l/2),target n k E]

def arithmeticCap (n : Nat) :=
  chooseCap n + sumCap n + 3*(L n)^5 + L n*chooseCap n +
  targetCap n + n*((L n)^5*L n)

theorem targetPeak_le (g : Graph n) (k : Nat) (hk : k ≤ n) :
    targetPeak n k (pairs g) ≤ arithmeticCap n := by
  have hc := choose_le g
  have hh := H_le g
  have hz := Nat.mul_le_mul_left (L n) hc
  have ht := Nat.mul_le_mul_left (3*(L n)^5) (Nat.add_le_add hh hz)
  have hb := target_value g k
  have hk' := Nat.mul_le_mul hk (Nat.div_le_self ((L n)^5*L n) 2)
  unfold targetPeak arithmeticCap
  simp only [regs_cons,regs_nil,and_true,sums_eq,M]
  unfold H at hh ht ⊢
  unfold targetCap at hb ⊢
  omega

def Fits (V : Nat) (b : Block) := b.q ≤ V ∧ b.j ≤ V ∧ b.count ≤ V

private theorem count_le (b : Block) (bs : List Block) (hb : b ∈ bs) :
    b.count ≤ total bs := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    change _ ≤ c.count + total cs
    rcases List.mem_cons.mp hb with rfl | hm
    · omega
    · have := ih hm
      omega

theorem middle_bounds (g : Graph n) (k : Nat) :
    let I := Small.reduction g k
    I.A ≤ verticesCap n ∧ I.middles.length ≤ blocksCap n ∧
    total I.middles ≤ verticesCap n ∧ ∀ b ∈ I.middles, Fits (verticesCap n) b := by
  intro I
  have hs : I.size ≤ verticesCap n := polynomial_bound g k
  unfold Instance.size at hs
  have ha : I.A ≤ verticesCap n := by omega
  have ht : total I.middles ≤ verticesCap n := by omega
  refine ⟨ha,?_,ht,?_⟩
  · rw [compiled_blocks]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Size.edge_bound g) _) _
  intro b hb
  have hc := Nat.le_trans (count_le _ _ hb) ht
  refine ⟨?_,?_,hc⟩
  all_goals
    change b ∈ Block.mk (U n+2) (U n+2) _ ::
      ((points n (pairs g)).map (fun p => {p with count := T n*p.count})) at hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact ha
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hm
    have ho := ordinary_points g c hc'
    first | exact Nat.le_trans (Nat.le_of_lt ho.2.1) ha
          | exact Nat.le_trans (Nat.le_of_lt ho.2.2.2) ha

def pairTerm (V : Nat) := V*V*(V+V)
def rowCap (V B : Nat) := pairTerm V + B*pairTerm V

private theorem common_le (b c : Block) (hb : Fits V b) : common b c ≤ V+V :=
  Nat.add_le_add (Nat.le_trans (Nat.min_le_left _ _) hb.1)
    (Nat.le_trans (Nat.min_le_left _ _) hb.2.1)

private theorem cross_le (b : Block) (bs : List Block) (hb : Fits V b)
    (hf : ∀ c ∈ bs, Fits V c) (hl : bs.length ≤ B) :
    (bs.map (fun c => b.count*c.count*common b c)).sum ≤ B*pairTerm V := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hl)
  apply sum_le
  intro c hc
  exact Nat.mul_le_mul (Nat.mul_le_mul hb.2.2 (hf c hc).2.2) (common_le b c hb)

theorem pair_le (bs : List Block) (hf : ∀ c ∈ bs, Fits V c) (hl : bs.length ≤ B) :
    pairConstant bs ≤ bs.length*rowCap V B := by
  induction bs with
  | nil => simp [pairConstant]
  | cons b bs ih =>
    have hb := hf b (by simp)
    have ht := fun c hc => hf c (List.mem_cons_of_mem b hc)
    have hl' : bs.length ≤ B := Nat.le_trans (Nat.le_succ _) hl
    have hcross := cross_le b bs hb ht hl'
    have hchoose : choose2 b.count ≤ V*V := Nat.le_trans (Nat.div_le_self _ 2)
      (Nat.mul_le_mul hb.2.2 (Nat.le_trans (Nat.sub_le _ _) hb.2.2))
    have hd := Nat.mul_le_mul hchoose (common_le b b hb)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,pairConstant]
    exact Nat.add_le_add (Nat.add_le_add hd hcross) (ih ht hl')

def arc (x : Block) := (x.q+x.j)*x.count

theorem arc_le (bs : List Block) (hf : ∀ c ∈ bs, Fits V c) (hl : bs.length ≤ B) :
    (bs.map arc).sum ≤ B*((V+V)*V) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hl)
  apply sum_le
  intro c hc
  obtain ⟨hq,hj,hm⟩ := hf c hc
  exact Nat.mul_le_mul (Nat.add_le_add hq hj) hm

def baseCap (V B : Nat) :=
  V^2+B*((V+V)*V)+V^3+V*(2*V^2)+B*rowCap V B

def thresholdCap (n : Nat) :=
  baseCap (verticesCap n) (blocksCap n) + (T n)^2*targetCap n

theorem threshold_value (g : Graph n) (k : Nat) :
    (Small.reduction g k).threshold ≤ thresholdCap n := by
  let I := Small.reduction g k
  let K := T n*total (points n (pairs g))*(U n+2)
  obtain ⟨ha,hl,ht,hf⟩ := middle_bounds g k
  have hk : K ≤ verticesCap n := Nat.le_trans (Nat.le_add_right _ _) ht
  change I.A^2 + (I.middles.map arc).sum + (I.A^3-I.A^2) + K*(2*I.A^2-I.A) +
    pairConstant I.middles + (T n)^2*target n k (pairs g) ≤ _
  have ha2 := Nat.pow_le_pow_left ha 2
  have ha3 := Nat.pow_le_pow_left ha 3
  have hp := Nat.le_trans (pair_le _ hf hl) (Nat.mul_le_mul_right _ hl)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add ha2 (arc_le _ hf hl)) (Nat.le_trans (Nat.sub_le _ _) ha3))
    (Nat.mul_le_mul hk (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left 2 ha2)))) hp)
    (Nat.mul_le_mul_left _ (target_value g k))

/-- Observe products even when the following multiplier is zero. -/
def crossPeak (b c : Block) :=
  regs [min b.q c.q, min b.j c.j, common b c, b.count*c.count,
    b.count*c.count*common b c]

def blockPeak (b : Block) :=
  regs [b.q,b.j,b.count,b.q+b.j,arc b,b.count-1,b.count*(b.count-1),
    choose2 b.count,common b b,choose2 b.count*common b b]

def blockCap (V : Nat) := V+V+(V+V)*V+V*V+pairTerm V

private theorem crossPeak_le (b c : Block) (hb : Fits V b) (hc : Fits V c) :
    crossPeak b c ≤ blockCap V := by
  have h₁ := Nat.le_trans (Nat.min_le_left b.q c.q) hb.1
  have h₂ := Nat.le_trans (Nat.min_le_left b.j c.j) hb.2.1
  have h₃ := common_le b c hb
  have h₄ := Nat.mul_le_mul hb.2.2 hc.2.2
  have h₅ := Nat.mul_le_mul h₄ h₃
  unfold crossPeak blockCap pairTerm
  simp only [regs_cons,regs_nil,and_true]
  omega

private theorem blockPeak_le (b : Block) (hb : Fits V b) : blockPeak b ≤ blockCap V := by
  have h₁ := common_le b b hb
  obtain ⟨hq,hj,hc⟩ := hb
  have h₂ := Nat.mul_le_mul (Nat.add_le_add hq hj) hc
  have h₃ := Nat.mul_le_mul hc (Nat.le_trans (Nat.sub_le b.count 1) hc)
  have h₄ := Nat.mul_le_mul (Nat.le_trans (Nat.div_le_self _ 2) h₃) h₁
  unfold blockPeak blockCap pairTerm
  simp only [regs_cons,regs_nil,and_true,arc,choose2]
  omega

def pairPeak : List Block → Nat
  | [] => 0
  | b::bs =>
    let s := sums (fun c => b.count*c.count*common b c) bs
    regs [blockPeak b,watch (crossPeak b) bs,s,choose2 b.count*common b b+s,
      pairConstant (b::bs),pairPeak bs]

def pairsCap (V B : Nat) := blockCap V + B*pairTerm V + B*rowCap V B

theorem pairPeak_le (bs : List Block) (hf : ∀ c ∈ bs, Fits V c) (hl : bs.length ≤ B) :
    pairPeak bs ≤ pairsCap V B := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    have hb := hf b (by simp)
    have ht := fun c hc => hf c (List.mem_cons_of_mem b hc)
    have hl' : bs.length ≤ B := Nat.le_trans (Nat.le_succ _) hl
    have tail := ih ht hl'
    have h₁ := blockPeak_le b hb
    have h₂ := (watch_le (crossPeak b) bs (blockCap V)).mpr fun c hc => crossPeak_le _ _ hb (ht c hc)
    have h₃ := cross_le b bs hb ht hl'
    have h₄ := Nat.le_trans (pair_le _ hf hl) (Nat.mul_le_mul_right _ hl)
    rw [pairConstant] at h₄
    rw [pairPeak]
    simp only [regs_cons,regs_nil,and_true,sums_eq,pairConstant]
    unfold pairsCap at tail ⊢
    omega

def lookupPeak : List Block → Nat → Nat
  | [], i => i
  | b::bs, i =>
    if i < b.count then regs [i,b.count,b.q,b.j]
    else regs [i,b.count,i-b.count,lookupPeak bs (i-b.count)]

theorem lookupPeak_le (bs : List Block) (hf : ∀ c ∈ bs, Fits V c) (i : Nat) (hi : i ≤ V) :
    lookupPeak bs i ≤ V := by
  induction bs generalizing i with
  | nil => exact hi
  | cons b bs ih =>
    obtain ⟨hq,hj,hc⟩ := hf b (by simp)
    have ht := ih (fun c hm => hf c (by simp [hm])) (i-b.count)
      (Nat.le_trans (Nat.sub_le _ _) hi)
    rw [lookupPeak]
    split <;> simp only [regs_cons,regs_nil,and_true] <;> omega

def vertexPeak (I : Instance) (i : Nat) :=
  if i < I.A then regs [i,i+1]
  else if i < 2*I.A then regs [i,i-I.A,i-I.A+1]
  else regs [i,i-2*I.A,lookupPeak I.middles (i-2*I.A)]

def emitPeak (I : Instance) :=
  regs [I.A,2*I.A,sums Block.count I.middles,I.size,I.middles.length,I.threshold,
    watch (vertexPeak I) (List.range I.size)]

def outputCap (n : Nat) := verticesCap n + blocksCap n + thresholdCap n

theorem emitPeak_le (g : Graph n) (k : Nat) :
    emitPeak (Small.reduction g k) ≤ outputCap n := by
  let I := Small.reduction g k
  obtain ⟨ha,hl,ht,hf⟩ := middle_bounds g k
  have hs : I.size ≤ verticesCap n := polynomial_bound g k
  have he : I.size = 2*I.A + total I.middles := rfl
  have hv : watch (vertexPeak I) (List.range I.size) ≤ verticesCap n := by
    apply (watch_le _ _ _).mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    have h₁ := lookupPeak_le _ hf (i-2*I.A) (by omega)
    change lookupPeak I.middles (i-2*I.A) ≤ verticesCap n at h₁
    unfold vertexPeak
    split
    · simp only [regs_cons,regs_nil,and_true]; omega
    split <;> simp only [regs_cons,regs_nil,and_true] <;> omega
  have hb := threshold_value g k
  change emitPeak I ≤ _
  unfold emitPeak outputCap
  simp only [regs_cons,regs_nil,and_true,sums_eq]
  rw [← total.eq_def]
  dsimp only [I] at *
  omega

/-- The scale walk reads original counts and stores the scaled counts.
The observation records both, even for a zero multiplicity. -/
def multPeak (t : Nat) (p : Block) := max p.count (t*p.count)

theorem multPeak_le (t : Nat) (bs : List Block) (ht : 0 < t) :
    watch (multPeak t) bs ≤ t*total bs := by
  apply (watch_le _ _ _).mpr
  intro p hp
  have hv := count_le p bs hp
  exact Nat.max_le.mpr ⟨Nat.le_trans hv (Nat.le_mul_of_pos_left _ ht),Nat.mul_le_mul_left _ hv⟩

def scalePeak (A b t : Nat) (bs : List Block) :=
  let m := t*total bs
  let K := m*A
  let I := Small.transfer A b t bs
  let ac := (I.middles.map arc).sum
  let u := A^2+ac+(A^3-A^2)
  let v := u+K*(2*A^2-A)
  regs [bs.length,sums Block.count bs,t,m,K,watch (multPeak t) bs,sums arc I.middles,
    pairPeak I.middles,
    A,A^2,A^3,A^3-A^2,2*A^2,2*A^2-A,K*(2*A^2-A),A^2+ac,u,v,
    pairConstant I.middles,v+pairConstant I.middles,t^2,t^2*b,I.threshold]

def scaleCap (n : Nat) :=
  let V := verticesCap n
  let B := blocksCap n
  B+V+T n+(T n)^2+V^3+2*V^2+pairsCap V B+thresholdCap n

theorem scalePeak_le (g : Graph n) (k : Nat) :
    scalePeak (U n+2) (target n k (pairs g)) (T n) (points n (pairs g)) ≤ scaleCap n := by
  let I := Small.reduction g k
  let A := U n+2
  let bs := points n (pairs g)
  let b := target n k (pairs g)
  let m := T n * total bs
  let K := m*A
  let ac := (I.middles.map arc).sum
  let pc := pairConstant I.middles
  let V := verticesCap n
  let B := blocksCap n
  obtain ⟨ha,hl,ht,hf⟩ := middle_bounds g k
  have hpp := pairPeak_le _ hf hl
  change pairPeak I.middles ≤ pairsCap V B at hpp
  change A ≤ V at ha
  unfold Small.reduction at ht
  rw [total_actual] at ht
  change K + m ≤ V at ht
  change (bs.map (fun p => {p with count := T n*p.count})).length+1 ≤ B at hl
  rw [List.length_map] at hl
  have hpos : 0 < T n := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 11) (Geo.spacing n))
  have hmass : total bs ≤ m := Nat.le_mul_of_pos_left _ hpos
  have hmul := multPeak_le (T n) bs hpos
  have hb : I.threshold ≤ thresholdCap n := threshold_value g k
  have eq : I.threshold = A^2+ac+(A^3-A^2)+K*(2*A^2-A)+pc+(T n)^2*b := rfl
  have ha₂ := Nat.pow_le_pow_left ha 2
  have ha₃ := Nat.pow_le_pow_left ha 3
  unfold scalePeak scaleCap
  simp only [regs_cons,regs_nil,and_true,sums_eq]
  rw [← total.eq_def]
  generalize hu : Small.transfer (U n+2) (target n k (pairs g)) (T n) (points n (pairs g)) = J
  change I = J at hu
  subst J
  dsimp only [ac,pc,K,m,A,b,bs,V,B] at *
  omega

def setupPeak (n k : Nat) (a : Array Bool) (E : Edges) :=
  regs [1000,n,k,a.size,n+2,3+n,(3+n)^2,(3+n)^3,L n,U n,U n+2,
    (L n)^2,(L n)^3,(L n)^4,(L n)^5,E.length,5*n,5*n+E.length]

def setupCap (n : Nat) :=
  1000+n+3+(3+n)^2+(3+n)^3+L n+U n+2+
    (L n)^2+(L n)^3+(L n)^4+(L n)^5+blocksCap n

theorem setupPeak_le (n k : Nat) (a : Array Bool) (g : Graph n) (hk : k ≤ n) (ha : a.size = n*n) :
    setupPeak n k a (pairs g) ≤ setupCap n := by
  have := Size.edge_bound g
  unfold setupPeak setupCap blocksCap
  simp only [regs_cons,regs_nil,and_true]
  omega

/-- Maxima over the successive stages. The build routines share the
normal forms from `compileEdges_val`. The conditional branches of
`readMiddle` are followed by `lookupPeak`. The final double loop only
compares fields read by `vertexPeak` and writes bits. -/
def peak (n k : Nat) (a : Array Bool) :=
  let E := (getEdges n a).1
  regs [setupPeak n k a E,cellPeak n,watch (sitePeak n E) (List.range n),
    watch (edgePeak n) E,targetPeak n k E,
    scalePeak (U n+2) (target n k E) (T n) (points n E),
    emitPeak (compile n k a).1,(reduceAndEmit n k a).2]

def wordBound (n : Nat) :=
  setupCap n + (n*n+n) + siteCap n + edgeCap n + arithmeticCap n +
    scaleCap n + outputCap n + opBound n

theorem reduction_words (n k : Nat) (a : Array Bool) (hk : k ≤ n) (ha : a.size = n*n) :
    peak n k a ≤ wordBound n := by
  have h₁ := setupPeak_le n k a (cells n a) hk ha
  have h₂ := cellPeak_le n
  have h₃ := (watch_le _ _ _).mpr (sitePeak_le (cells n a))
  have h₄ := (watch_le _ _ _).mpr (edgePeak_le (cells n a))
  have h₅ := targetPeak_le (cells n a) k hk
  have h₆ := scalePeak_le (cells n a) k
  have h₇ := emitPeak_le (cells n a) k
  have h₈ := reduction_operations n k a
  unfold peak wordBound
  simp only [regs_cons,regs_nil,and_true,getEdges_val,compile_val]
  omega

end Gamma.Reduction.Small.Direct
