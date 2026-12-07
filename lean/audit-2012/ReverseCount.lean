import Shared
namespace Audit2012.Charge

def S (xs : List α) (f : α → Nat) := (xs.map f).sum
def bit (p : Prop) [Decidable p] := if p then 1 else 0
def interior (a b x : Nat) := bit (a<x ∧ x<b)

theorem Scons (x : α) (xs : List α) (f : α → Nat) : S (x::xs) f = f x + S xs f := rfl
theorem Smap (xs : List α) (g : α → β) (f : β → Nat) :
    S (xs.map g) f = S xs (fun x => f (g x)) := by simp [S,List.map_map,Function.comp_def]
theorem Sappend (xs ys : List α) (f : α → Nat) : S (xs++ys) f = S xs f + S ys f := by
  simp [S]
theorem Sflat (xs : List α) (g : α → List β) (f : β → Nat) :
    S (xs.flatMap g) f = S xs (fun x => S (g x) f) := by
  induction xs <;> simp_all [List.flatMap_cons,S]
theorem Sconst (xs : List α) (c : Nat) : S xs (fun _ => c) = xs.length*c := by
  induction xs <;> simp_all [Nat.succ_mul,S] <;> omega
theorem Sadd (xs : List α) (f g : α → Nat) :
    S xs (fun i => f i + g i) = S xs f + S xs g := by
  induction xs <;> simp_all [S] <;> omega
theorem Smono {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) : S xs f ≤ S xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
theorem Sswap (xs : List α) (ys : List β) (f : α → β → Nat) :
    S xs (fun x => S ys (f x)) = S ys (fun y => S xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0 = S ys (fun _ => 0); simp [Sconst]
  | cons x xs ih => simp only [Scons,Sadd,ih]
theorem Fswap (f : Fin n → Fin m → Nat) :
    (sumF fun x => sumF fun y => f x y) = sumF fun y => sumF fun x => f x y := Sswap _ _ _
theorem Fadd (f g : Fin n → Nat) : (sumF fun i => f i+g i) = sumF f + sumF g := Sadd _ _ _
theorem Fconst (n c : Nat) : (sumF fun _ : Fin n => c) = n*c := by
  simpa using Sconst (List.finRange n) c
theorem Fmono {f g : Fin n → Nat} (h : ∀ x, f x ≤ g x) : sumF f ≤ sumF g :=
  Smono (fun x _ => h x)
theorem Fcongr {f g : Fin n → Nat} (h : ∀ x, f x = g x) : sumF f = sumF g :=
  congrArg sumF (funext h)
theorem Fmul (c : Nat) (f : Fin n → Nat) : (sumF fun i => c*f i) = c * sumF f := by
  change S _ _ = c * S _ _
  generalize List.finRange n = xs
  induction xs <;> simp_all [S,Nat.mul_add]

theorem finNodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hl he
  have hh := congrArg Fin.val he
  simp only [List.getElem_finRange,Fin.cast] at hh
  omega

theorem posNodup {xs : List α} (hd : xs.Nodup) (f : α → β)
    (h : ∀ {x y}, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (hd.imp fun he hh => he (h hh))

theorem count_sub (a b : List Nat) (hd : a.Nodup) (h : ∀ x ∈ a, x ∈ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hx := h x (by simp)
    have ht := ih (b.erase x) hd (fun y hy => by
      have he : y ≠ x := fun e => hn (e ▸ hy)
      exact (List.mem_erase_of_ne he).mpr (h y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at ht
    have hb := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem window_bound {xs : List Nat} (hd : xs.Nodup) (a b : Nat) :
    S xs (interior a b) ≤ b-a-1 := by
  let q := fun x => decide (a<x ∧ x<b)
  have eq : S xs (interior a b) = (xs.filter q).length := by
    clear hd
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [Scons,ih,List.filter_cons,interior,bit,q]
      by_cases h : a<x ∧ x<b <;> simp [h,Nat.add_comm]
  rw [eq]
  have hd' : (xs.filter q).Nodup := hd.filter _
  have hh := count_sub (xs.filter q) (List.range' (a+1) (b-a-1)) hd' (by
    intro x hx
    have hp : a<x ∧ x<b := of_decide_eq_true (List.mem_filter.mp hx).2
    apply List.mem_range'.mpr
    exact ⟨x-a-1, by omega, by omega⟩)
  simpa using hh

theorem finVals (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp [Fin.cast]

theorem upto (n b : Nat) : S (List.range n) (fun x => bit (x<b)) = min b n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [List.range_succ,Sappend,ih]
    simp only [S,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,bit]
    split <;> omega

theorem interval_count {n : Nat} (a b : Nat) (ha : a ≤ b) (hb : b ≤ n) :
    (sumF fun i : Fin n => bit (a ≤ i.val ∧ i.val < b)) = b-a := by
  have cp : S (List.range n) (fun x => bit (x<a) + bit (a≤x ∧ x<b)) =
      S (List.range n) (fun x => bit (x<b)) := by
    congr 1
    funext x
    unfold bit
    split <;> split <;> split <;> omega
  rw [Sadd,upto,upto,← finVals, Smap] at cp
  change S (List.finRange n) _ = _
  omega

theorem triangle_pairs {xs : List Nat} (hd : xs.Nodup) :
    2*S xs (fun x => S xs (fun y => bit (x<y))) = xs.length * (xs.length-1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have ht := ih hd
    have hk : S xs (fun y => bit (y<x)) + S xs (fun y => bit (x<y)) = xs.length := by
      rw [← Sadd]
      calc
        _ = S xs (fun _ => 1) := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro y hy
          have he : x ≠ y := fun he => hn (he ▸ hy)
          unfold bit
          split <;> split <;> omega
        _ = _ := by simp [Sconst]
    have z : bit (x < x) = 0 := by simp [bit]
    simp only [Scons,Sadd,z,Nat.zero_add,List.length_cons,Nat.add_sub_cancel]
    cases he : xs.length with
    | zero => rw [he] at ht hk; omega
    | succ l =>
      rw [he] at ht hk
      simp only [Nat.succ_sub_one,Nat.succ_mul, Nat.mul_succ] at *
      omega

end Audit2012.Charge
