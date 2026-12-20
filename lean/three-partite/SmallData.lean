import LayoutSetup
import Parameters

/-!
# Normalized coordinates for the direct height-three reduction

A unit of mass in the auxiliary point model represents T actual vertices.
The two local blocks cancel the linear terms of the edge costs.
-/
namespace Gamma.Reduction.Small

variable {n : Nat}

private theorem map_val (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Fin.cast]

def unit (n : Nat) := n/16+1
def half (n : Nat) := 16*unit n
def L (_n : Nat) := 32
def U (n : Nat) := (n+2) * L n
def h (n : Nat) (E : Edges) (i : Nat) :=
  half n + L n * (E.map (fun (a,j) => if a = i then j-i else 0)).sum
def H (n : Nat) (E : Edges) := ((List.range n).map (h n E)).sum
def rebate (i : Nat) : Nat × Nat → Nat :=
  fun (a,j) => if a=i then 4*(j-a-1)+13 else if j=i then 5 else if a<i ∧ i<j then 9 else 0
def bonus (_n : Nat) (E : Edges) (i : Nat) := (E.map (rebate i)).sum
def G (n : Nat) (E : Edges) := ((List.range n).map (bonus n E)).sum
def P (n : Nat) (E : Edges) := H n E + G n E + E.length
def T (n : Nat) := 67108864*(1+n)
def M (n : Nat) (_E : Edges) := 16777216*(1+n)^3

theorem h_eq_copies (g : Graph n) (v : Fin n) :
    h n (pairs g) v.val = copies (weighted g) 16 v + (half n - 16) := by
  rw [copies_pairs]
  have he : (fun p : Nat × Nat => if p.1=v.val then p.2-v.val else 0) =
      (fun p : Nat × Nat => if p.1=v.val then p.2-p.1 else 0) := by
    funext a
    split <;> simp_all
  simp only [h,L,half,unit,he]
  omega

theorem H_eq (g : Graph n) :
    H n (pairs g) = half n * n + L n * ((weighted g).map IS.Edge.w).sum := by
  have hc (xs : List (Fin n)) :
      (xs.map (h n (pairs g) ∘ Fin.val)).sum =
      (xs.map (copies (weighted g) 16)).sum + (half n - 16)*xs.length := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Function.comp_apply,
        h_eq_copies,ih,Nat.mul_succ]
      omega
  unfold H
  rw [← map_val n,List.map_map,hc,copies_sum _ _ _ (nodup_vertices n),List.length_finRange]
  rw [Nat.sub_mul]
  have he := Nat.mul_le_mul_right n (show 16 ≤ half n by unfold half unit; omega)
  simp [frontWeight,L]
  change 16*n + 32*((weighted g).map IS.Edge.w).sum + (half n*n-16*n) = _
  omega

def quarter (n : Nat) := 8*unit n

theorem dividers (n : Nat) : half n = 2 * quarter n := by
  unfold half quarter
  omega

def epsilon (n : Nat) (E : Edges) := U n * P n E * E.length

def price : Nat × Nat → Nat :=
  fun (i,j) => 96*choose2 (j-i)+10*(j-i-1)+24

def base (n : Nat) (E : Edges) :=
  M n E * (5*H n E + 2*G n E + (E.map price).sum)

theorem threshold_nonnegative (g : Graph n) (k : Nat) (hk : k ≤ n) :
    k * (M n (pairs g) * half n) ≤ base n (pairs g) := by
  let E := pairs g
  let m := M n E
  have hh : half n * n ≤ H n E := by
    change half n * n ≤ H n (pairs g)
    rw [H_eq]
    omega
  change k * (m * half n) ≤ base n E
  calc
    _ = m * (half n * k) := by ac_rfl
    _ ≤ m * H n E := Nat.mul_le_mul_left m (Nat.le_trans (Nat.mul_le_mul_left _ hk) hh)
    _ ≤ base n E := Nat.mul_le_mul_left m (by omega)

private theorem scale_total (D : Nat) (bs : List Block) :
    total (bs.map (fun p => {p with count := D*p.count})) = D * total bs := by
  induction bs with
  | nil => simp [total]
  | cons b bs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [ih]

private theorem total_append (p q : List Block) : total (p ++ q) = total p + total q := by
  simp [total]

def node (n x y count : Nat) : Block := ⟨x+1, U n+1-y, count⟩
def site (n : Nat) (E : Edges) (m : Nat) (i : Nat) : List Block :=
  let add := fun x y => node n (i*L n+x) ((n-i)*L n+y)
  [add 2 7 m, add 4 11 (2*m), add 27 3 (2*m), add 30 9 m,
   add 25 0 (h n E i), add 25 2 (bonus n E i)]
def core (n : Nat) (E : Edges) := site n E (M n E)
def probe (n : Nat) : Nat × Nat → Block :=
  fun (i,j) => node n (j*L n+16) ((n-i)*L n+5) 1

private theorem core_size (n : Nat) (E : Edges) (m : Nat) (xs : List Nat) :
    total (xs.flatMap (site n E m)) = xs.length * (6*m) + (xs.map (h n E)).sum + (xs.map (bonus n E)).sum := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have ht : total (site n E m x) = 6*m + h n E x + bonus n E x := by
      simp [total, site, node]
      omega
    simp only [List.flatMap_cons, total_append, ih, ht, List.length_cons, Nat.succ_mul,
      List.map_cons, List.sum_cons]
    omega

private theorem probe_size (n : Nat) (E : Edges) :
    total (E.map (probe n)) = E.length := by
  induction E with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    cases x
    simp [probe, node, Nat.add_comm]

def points (n : Nat) (E : Edges) :=
  (List.range n).flatMap (core n E) ++ E.map (probe n)

def target (n k : Nat) (E : Edges) : Nat :=
  base n E + M n E*quarter n - k*(M n E*half n)


theorem total_points (g : Graph n) :
    total (points n (pairs g)) = n * (6 * M n (pairs g)) + P n (pairs g) := by
  unfold points
  unfold core
  rw [total_append, core_size, probe_size, List.length_range]
  simp [P,H,G,Nat.add_assoc]

def indexOf (p : Transfer.Point) : Option Nat :=
  let t := 32*(p.q/32)
  if p.q - t = 17 ∨ p.q - t = 26 then none else some t

def reserve (A : Nat) (bs : List Block) : Nat :=
  (bs.map (fun b => b.count * (match indexOf (point b) with
    | none => 0
    | some t => (A*t + 2*t*(A-t) + t*t) - 1024*A))).sum

def transfer (A b t : Nat) (bs : List Block) : Instance :=
  let D := t
  let m := D * total bs
  let K := m * 512
  let allBlocks := ⟨A, A, K⟩ :: bs.map (fun p => {p with count := D * p.count})
  let arcs := A^2 + (allBlocks.map (fun c => (c.q + c.j) * c.count)).sum
  let C := arcs + (A^3 - A^2) + K * (2 * A^2 - A) + pairConstant allBlocks
  ⟨A, allBlocks, C + D^2 * b + D * reserve A bs⟩


def reduction (g : Graph n) (k : Nat) : Instance :=
  transfer (2*(U n + 2)) (target n k (pairs g)) (T n) (points n (pairs g))

theorem total_actual (A b t : Nat) (bs : List Block) :
    total (transfer A b t bs).middles = t * total bs * 512 + t * total bs := by
  change t * total bs * 512 + total (bs.map (fun p => {p with count := t*p.count})) = _
  rw [scale_total]

open Layout Transfer
private theorem ordinary_lookup {A : Nat} (bs : List Block) (i : Nat) (hi : i < Reduction.total bs)
    (ho : ∀ v ∈ bs, ordinary A (point v)) : ordinary A (pointAt bs i) := by
  induction bs generalizing i with
  | nil => simp [Reduction.total] at hi
  | cons b bs ih =>
    simp only [pointAt]
    split
    · exact ho b (by simp)
    · have e : Reduction.total (b :: bs) = b.count + Reduction.total bs := rfl
      exact ih _ (by omega) (fun c hc => ho c (by simp [hc]))

theorem classified_transfer {A b t : Nat} {bs : List Block} (h : ∀ v ∈ bs, ordinary A (point v)) :
    classified (transfer A b t bs) (t*Reduction.total bs*512) := by
  let d := t
  let K := d*Reduction.total bs*512
  let tail := bs.map (fun p => {p with count := d*p.count})
  have he : Reduction.total (transfer A b t bs).middles = K+Reduction.total tail := rfl
  constructor
  · intro i hi
    change pointAt (⟨A,A,K⟩ :: tail) i.val = center A
    change i.val < K at hi
    simp [pointAt,hi,center]
  · intro i hi
    change ordinary A (pointAt (⟨A,A,K⟩ :: tail) i.val)
    change K ≤ i.val at hi
    simp only [pointAt,if_neg (Nat.not_lt_of_ge hi)]
    apply ordinary_lookup
    · have hlt := i.isLt
      omega
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact h u hu


end Gamma.Reduction.Small
