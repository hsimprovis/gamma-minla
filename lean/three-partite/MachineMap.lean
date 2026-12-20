import MachineLists

namespace Gamma.Reduction.Machine.Fast
open Binary
variable {A B C : Type} [Data A] [Data B] [Data C]

private theorem mass_append (xs ys : List A) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,mass_cons,ih]; omega

/-- The context is shared across iterations. The body can use the current
element as well as all variables in scope at the start of the loop. -/
def collect {f : A → B → List C} (body : Fast (fun z : A × B => f z.1 z.2)) :
    Fast (fun z : List B × A => z.1.flatMap (f z.2)) := by
  let pass : Fast (fun z : B × List B × List C × A => f z.2.2.2 z.1 ++ z.2.2.1) :=
    append.comp (pair (body.comp (pair (snd.comp (snd.comp snd)) fst)) (fst.comp (snd.comp snd)))
  have growth : ∃ p, Poly p ∧ ∀ n (xs : List B) (x : A),
      mass xs + mass x ≤ n → mass (xs.flatMap (f x)) ≤ p n := by
    obtain ⟨p,hp,h⟩ := body.bounded
    refine ⟨_,Poly.id.mul hp, fun n xs x hx => ?_⟩
    have bound (ys : List B) (hy : mass ys + mass x ≤ n) :
        mass (ys.flatMap (f x)) ≤ ys.length * p n := by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        rw [mass_cons] at hy
        rw [List.flatMap_cons,mass_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add (ih (by omega)) (h n (x,y) (by rw [mass_pair]; omega)).2
    exact Nat.le_trans (bound xs hx) (Nat.mul_le_mul_right _ (Nat.le_trans (len_le xs) (by omega)))
  refine ⟨.fold (const (A:=A) ([] : List C)).code pass.code, ?_, ?_⟩
  all_goals
    obtain ⟨p,hp,h⟩ := growth
    let fast := fold (const []) pass (fun xs x => xs.flatMap (f x))
      (fun _ => rfl) (fun _ _ _ => rfl) hp h
    first | exact fast.ok | exact fast.bounded

def flatMap {xs : A → List B} {f : A → B → List C} (p : Fast xs)
    (q : Fast (fun z : A × B => f z.1 z.2)) :
    Fast (fun x => (xs x).flatMap (f x)) := (collect q).comp (pair p ident)

def map {xs : A → List B} {f : A → B → C} (p : Fast xs)
    (q : Fast (fun z : A × B => f z.1 z.2)) :
    Fast (fun x => (xs x).map (f x)) :=
  (flatMap (f := fun x y => [f x y]) p (cons.comp (pair q (const [])))).congr (by
    intro x
    induction xs x <;> simp_all)

def filter {xs : A → List B} {f : A → B → Bool} (p : Fast xs)
    (q : Fast (fun z : A × B => f z.1 z.2)) :
    Fast (fun x => (xs x).filter (f x)) :=
  (flatMap (f := fun x y => if f x y then [y] else []) p
    (cond q (cons.comp (pair snd (const []))) (const []))).congr (by
      intro x
      induction xs x with
      | nil => rfl
      | cons y ys ih => cases h : f x y <;> simp [h,ih])

end Gamma.Reduction.Machine.Fast
