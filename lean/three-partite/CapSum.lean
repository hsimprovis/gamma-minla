import CapBase

namespace Cap
def tot {α : Type} (l : List α) (f : α → Int) := (l.map f).sum
def sum (n : Nat) := tot (List.finRange n)
variable {α : Type} {n : Nat} {l : List α} {f g : α → Int}

theorem tcongr (h : ∀ x ∈ l, f x = g x) : tot l f = tot l g :=
  congrArg List.sum (List.map_congr_left h)
theorem tadd (l : List α) (f g : α → Int) :
    tot l (fun x => f x + g x) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]
  | cons x l ih => simp only [tot, List.map_cons, List.sum_cons] at *; omega
theorem tsub (l : List α) (f g : α → Int) :
    tot l (fun x => f x - g x) = tot l f - tot l g := by
  induction l with
  | nil => simp [tot]
  | cons x l ih => simp only [tot, List.map_cons, List.sum_cons] at *; omega
theorem tmul (c : Int) (l : List α) (f : α → Int) :
    tot l (fun x => c * f x) = c * tot l f := by
  induction l with
  | nil => simp [tot]
  | cons x l ih => simp only [tot, List.map_cons, List.sum_cons, Int.mul_add] at *; omega
theorem tconst (l : List α) (c : Int) : tot l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [tot]
  | cons x l ih => simp only [tot, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at *; omega
theorem tmono (h : ∀ x ∈ l, f x ≤ g x) : tot l f ≤ tot l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    simp only [tot, List.map_cons, List.sum_cons] at *
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
theorem tswap {β : Type} (l : List α) (s : List β) (F : α → β → Int) :
    tot l (fun x => tot s (F x)) = tot s (fun y => tot l (fun x => F x y)) := by
  induction l with
  | nil => change (0 : Int) = tot s (fun _ => 0); simp [tconst]
  | cons x l ih =>
    change tot s (F x) + tot l _ = tot s (fun y => F x y + tot l (fun z => F z y))
    rw [tadd, ih]

theorem scongr {f g : Fin n → Int} (h : ∀ i, f i = g i) : sum n f = sum n g :=
  congrArg (sum n) (funext h)
theorem sadd (f g : Fin n → Int) :
    sum n (fun x => f x + g x) = sum n f + sum n g := tadd _ _ _
theorem ssub (f g : Fin n → Int) :
    sum n (fun x => f x - g x) = sum n f - sum n g := tsub _ _ _
theorem smul (c : Int) (f : Fin n → Int) :
    sum n (fun x => c * f x) = c * sum n f := tmul _ _ _
theorem sconst (n : Nat) (c : Int) : sum n (fun _ => c) = n * c := by
  simp [sum,tconst]
theorem smono {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) : sum n f ≤ sum n g :=
  tmono fun x _ => h x
theorem sswap {m : Nat} (F : Fin n → Fin m → Int) :
    sum n (fun x => sum m (F x)) = sum m (fun y => sum n (fun x => F x y)) :=
  tswap _ _ _
end Cap
