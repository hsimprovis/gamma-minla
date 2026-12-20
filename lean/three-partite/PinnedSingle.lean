import CountingCore

namespace Gamma.Transfer.Counting

def pinnedBase (A t : Nat) := A*t + 2*t*(A-t) + t*t

def SrcPin (f : Frame) (t : Nat) :=
  ∃ x k, t ≤ k ∧ k ≤ t+65 ∧ before f x f.A = k ∧ ∀ i, i < k → f.src i < x

def SnkPin (f : Frame) (t : Nat) :=
  ∃ x k, t ≤ k ∧ k ≤ t+65 ∧ after f x f.A = k ∧ ∀ i, i < k → x < f.snk i

private theorem outside_pin {p : Nat → Prop} [DecidablePred p] {i k A : Nat}
    (pref : ∀ j, j < k → p j) (e : count p A = k) (lo : k ≤ i) (hi : i < A) :
    ¬p i := by
  have h₁ := count_locked pref e (k:=i) (by omega)
  have h₂ := count_locked pref e (k:=i+1) hi
  intro h
  rw [count, if_pos h] at h₂
  omega

private theorem tail_lo (g : Nat → Nat) {A k t : Nat} (hk : k ≤ A)
    (h : ∀ i, k ≤ i → i < A → t ≤ g i) :
    sumN k g + t*(A-k) ≤ sumN A g := by
  induction A with
  | zero => simp [show k=0 by omega]
  | succ n ih =>
    by_cases he : k=n+1
    · simp [he]
    have h₁ := ih (by omega) (fun i lo hi => h i lo (by omega))
    have h₂ := h n (by omega) (by omega)
    rw [sumN_succ,show n+1-k=n-k+1 by omega, Nat.mul_add,Nat.mul_one]
    omega

private theorem tail_hi (g : Nat → Nat) {A k t : Nat} (hk : k ≤ A)
    (h : ∀ i, i < A → g i ≤ t) :
    sumN A g ≤ sumN k g + t*(A-k) := by
  induction A with
  | zero => simp [show k=0 by omega]
  | succ n ih =>
    by_cases he : k=n+1
    · simp [he]
    have h₁ := ih (by omega) (fun i hi => h i (by omega))
    have h₂ := h n (by omega)
    rw [sumN_succ,show n+1-k=n-k+1 by omega, Nat.mul_add,Nat.mul_one]
    omega

private theorem collision_bound (u : Nat → Nat) (z t A : Nat) (hu : InjOn A u) :
    sumN A (fun i => if u i=z then t else 0) ≤ t := by
  induction A with
  | zero => simp [sumN,total]
  | succ A ih =>
    rw [sumN_succ]
    split
    next e =>
      have eq : sumN A (fun i => if u i=z then t else 0) = sumN A (fun _ => 0) :=
        sumN_congr fun i hi => if_neg fun h => by
          have := hu i A (by omega) (by omega) (h.trans e.symm)
          omega
      simp [eq,sumN_const]
    next => simpa using ih (fun i j hi hj => hu i j (by omega) (by omega))

private theorem layer_lo (u g d : Nat → Nat) (z : Nat) {A k t : Nat}
    (inj : InjOn A u) (tk : t ≤ k) (kt : k ≤ t+65) (ka : k ≤ A)
    (first : ∀ i, i < t → d i ≤ g i)
    (rest : ∀ i, k ≤ i → i < A → u i ≠ z → t ≤ g i) :
    sumN t d + t*(A-t) ≤ sumN A g + 66*A := by
  let c := fun i => if u i=z then t else 0
  let h := fun i => g i + c i
  have fst : sumN t d ≤ sumN t h :=
    total_mono fun i hi => Nat.le_trans (first i (List.mem_range.mp hi)) (Nat.le_add_right _ _)
  have mid := tail_lo h (t:=0) tk (fun _ _ _ => Nat.zero_le _)
  simp only [Nat.zero_mul,Nat.add_zero] at mid
  have lst := tail_lo h (t:=t) ka (fun i lo hi => by
    unfold h c
    split
    · omega
    · next ne => exact Nat.le_trans (rest i lo hi ne) (Nat.le_add_right _ _))
  have ch : sumN A h = sumN A g + sumN A c := total_add _ _ _
  have cb : sumN A c ≤ t := collision_bound u z t A inj
  have gap := Nat.mul_le_mul_left t (show A-t ≤ A-k+65 by omega)
  rw [Nat.mul_add,Nat.mul_comm t 65] at gap
  omega

private theorem layer_hi (g d : Nat → Nat) {A t : Nat}
    (ta : t ≤ A) (first : ∀ i, i < t → g i ≤ d i + 65)
    (all : ∀ i, i < A → g i ≤ t+65) :
    sumN A g ≤ sumN t d + t*(A-t) + 65*A := by
  have fst : sumN t g ≤ sumN t (fun i => d i + 65) :=
    total_mono fun i hi => first i (List.mem_range.mp hi)
  have ch : sumN t (fun i => d i + 65) = sumN t d + sumN t (fun _ => 65) := total_add _ _ _
  rw [ch,sumN_const,Nat.mul_comm t 65] at fst
  have lst := tail_hi g ta all
  rw [Nat.add_mul] at lst
  omega

private theorem count_shift {p : Nat → Prop} [DecidablePred p] {t q : Nat}
    (qt : q ≤ t+65) : count p q ≤ count p t + 65 := by
  have aux (n : Nat) : count p n ≤ count p t + (n-t) := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      by_cases h : n < t
      · have := count_mono (p:=p) (d:=n+1) (k:=t) h
        omega
      rw [count]
      split <;> omega
  have := aux q
  omega

private theorem first_sum (f : Frame) (t : Nat)
    (hs : InjOn f.A f.src) (ht : InjOn f.A f.snk) (ta : t ≤ f.A) :
    sumN t (fun i => before f (f.src i) t) + sumN t (fun i => after f (f.snk i) t) + t =
      t*t := by
  have h₁ := twice_before_aux f.src t (fun i j hi hj => hs i j (by omega) (by omega))
  have h₂ := twice_before_aux f.snk t (fun i j hi hj => ht i j (by omega) (by omega))
  rw [before_after f.snk t] at h₂
  unfold before after
  rw [Nat.mul_sub,Nat.mul_one] at h₁ h₂
  have h : t ≤ t*t := by
    by_cases he : t = 0
    · simp [he]
    simpa using Nat.mul_le_mul_left t (show 1 ≤ t by omega)
  omega

private theorem stem_lo (f : Frame) (v : Entry) (t : Nat) (hl : legalAt f v.pt v.pos)
    (hq : v.pt.q ≤ f.A) (hj : v.pt.j ≤ f.A) (tq : t ≤ v.pt.q) (tj : t ≤ v.pt.j) :
    f.A*t ≤ stem f v.pos := by
  have bs : t ≤ before f v.pos f.A :=
    Nat.le_trans (show t ≤ min v.pt.q f.A by omega) (count_prefix hl.1)
  have at' : t ≤ after f v.pos f.A :=
    Nat.le_trans (show t ≤ min v.pt.j f.A by omega) (count_prefix hl.2)
  rw [stem_eq]
  by_cases h : before f v.pos f.A < f.A
  · have e : after f v.pos f.A = f.A := count_all (left_all_sinks h)
    rw [e,Nat.mul_comm f.A]
    exact Nat.mul_le_mul_right _ bs
  · exact Nat.mul_le_mul (by omega) at'

private theorem stem_hi (f : Frame) (v : Entry) (t : Nat)
    (qt : v.pt.q ≤ t+65) (jt : v.pt.j ≤ t+65)
    (lock : locked f v.pt v.pos v.side) :
    stem f v.pos ≤ f.A*t + 65*f.A := by
  have bs : before f v.pos f.A ≤ f.A := count_le _
  have at' : after f v.pos f.A ≤ f.A := count_le _
  rw [stem_eq,Nat.mul_comm 65,← Nat.mul_add]
  cases e : v.side <;> simp only [e,locked] at lock
  · rw [Nat.mul_comm (before _ _ _)]
    exact Nat.mul_le_mul at' (by omega)
  · exact Nat.mul_le_mul bs (by omega)

theorem pinned_lower (f : Frame) (v : Entry) (t : Nat)
    (hs : InjOn f.A f.src) (ht : InjOn f.A f.snk) (hl : legalAt f v.pt v.pos)
    (hq : v.pt.q ≤ f.A) (hj : v.pt.j ≤ f.A) (tq : t ≤ v.pt.q) (qt : v.pt.q ≤ t+65)
    (tj : t ≤ v.pt.j) (jt : v.pt.j ≤ t+65)
    (sp : SrcPin f t) (tp : SnkPin f t) :
    pinnedBase f.A t ≤ one f v + 1024*f.A := by
  obtain ⟨x,k,tk,kt,ex,px⟩ := sp
  obtain ⟨y,l,tl,lt',ey,py⟩ := tp
  have ka : k ≤ f.A := ex ▸ (show before f x f.A ≤ f.A from count_le _)
  have la : l ≤ f.A := ey ▸ (show after f y f.A ≤ f.A from count_le _)
  have srcLo : sumN t (fun i => before f (f.src i) t) + t*(f.A-t) ≤
      sumN f.A (fun i => arm f v (f.src i)) + 66*f.A := by
    apply layer_lo f.src _ _ v.pos hs tk kt ka
    · intro i hi
      have hv := hl.1 i (by omega)
      rw [arm_eq,if_pos hv]
      exact Nat.le_trans (count_mono tq) (Nat.le_add_right _ _)
    · intro i lo hi ne
      rw [arm_eq]
      by_cases h : f.src i < v.pos
      · have hx : ¬f.src i < x := outside_pin (p:=fun j => f.src j < x) px ex lo hi
        have b : t ≤ before f (f.src i) v.pt.q :=
          Nat.le_trans (show t ≤ min k v.pt.q by omega)
            (count_prefix (q:=k) (fun j hj' => Nat.lt_of_lt_of_le (px j hj') (by omega)))
        rw [if_pos h]
        omega
      · have b : after f (f.src i) v.pt.j = v.pt.j :=
          count_all (fun j hj' => f.separated i j hi (by omega))
        rw [if_pos (show v.pos < f.src i by omega),b]
        omega
  have snkLo : sumN t (fun i => after f (f.snk i) t) + t*(f.A-t) ≤
      sumN f.A (fun i => arm f v (f.snk i)) + 66*f.A := by
    apply layer_lo f.snk _ _ v.pos ht tl lt' la
    · intro i hi
      have hv := hl.2 i (by omega)
      rw [arm_eq,if_pos hv]
      exact Nat.le_trans (count_mono tj) (Nat.le_add_left _ _)
    · intro i lo hi ne
      rw [arm_eq]
      by_cases h : v.pos < f.snk i
      · have hy : ¬y < f.snk i := outside_pin (p:=fun j => y < f.snk j) py ey lo hi
        have b : t ≤ after f (f.snk i) v.pt.j :=
          Nat.le_trans (show t ≤ min l v.pt.j by omega)
            (count_prefix (q:=l) (fun j hj' => Nat.lt_of_le_of_lt (by omega) (py j hj')))
        rw [if_pos h]
        omega
      · have b : before f (f.snk i) v.pt.q = v.pt.q :=
          count_all (fun j hj' => f.separated j i (by omega) hi)
        rw [if_pos (show f.snk i < v.pos by omega),b]
        omega
  have bs := stem_lo f v t hl hq hj tq tj
  have di := first_sum f t hs ht (by omega)
  unfold one outer pinnedBase
  rw [total_append,total_map,total_map,Nat.mul_assoc 2]
  change _ ≤ stem f v.pos + (sumN f.A (fun i => arm f v (f.src i)) +
    sumN f.A (fun i => arm f v (f.snk i))) + 1024*f.A
  omega

theorem pinned_upper (f : Frame) (v : Entry) (t : Nat)
    (hs : InjOn f.A f.src) (ht : InjOn f.A f.snk) (hl : legalAt f v.pt v.pos)
    (hq : v.pt.q ≤ f.A) (hj : v.pt.j ≤ f.A) (tq : t ≤ v.pt.q) (qt : v.pt.q ≤ t+65)
    (tj : t ≤ v.pt.j) (jt : v.pt.j ≤ t+65)
    (lock : locked f v.pt v.pos v.side) :
    one f v ≤ pinnedBase f.A t + 1024*f.A := by
  have bound (w : Nat) : arm f v w ≤ t+65 := by
    have h₁ : before f w v.pt.q ≤ v.pt.q := count_le _
    have h₂ : after f w v.pt.j ≤ v.pt.j := count_le _
    rw [arm_eq]
    split <;> split <;> omega
  have srcHi : sumN f.A (fun i => arm f v (f.src i)) ≤
      sumN t (fun i => before f (f.src i) t) + t*(f.A-t) + 65*f.A := by
    apply layer_hi _ _ (Nat.le_trans tq hq) _ (fun i _ => bound (f.src i))
    intro i hi
    have hv := hl.1 i (by omega)
    rw [arm_eq,if_pos hv,if_neg (show ¬ v.pos < f.src i by omega),Nat.add_zero]
    exact count_shift qt
  have snkHi : sumN f.A (fun i => arm f v (f.snk i)) ≤
      sumN t (fun i => after f (f.snk i) t) + t*(f.A-t) + 65*f.A := by
    apply layer_hi _ _ (Nat.le_trans tj hj) _ (fun i _ => bound (f.snk i))
    intro i hi
    have hv := hl.2 i (by omega)
    rw [arm_eq,if_pos hv,if_neg (show ¬ f.snk i < v.pos by omega),Nat.zero_add]
    exact count_shift jt
  have bs := stem_hi f v t qt jt lock
  have di := first_sum f t hs ht (by omega)
  unfold one outer pinnedBase
  rw [total_append,total_map,total_map,Nat.mul_assoc 2]
  change stem f v.pos + (sumN f.A (fun i => arm f v (f.src i)) +
    sumN f.A (fun i => arm f v (f.snk i))) ≤ _
  omega

end Gamma.Transfer.Counting
