import Gamma

namespace Gamma

/-- An untrusted sparse table. Missing entries have lower bound zero.
    No assumption of balancing, uniqueness, or correct pivots is needed. -/
inductive Table where
  | entry (key value : Nat)
  | branch (pivot : Nat) (left right : Table)

def Table.get : Table → Nat → Nat
  | .entry key value, m => if key = m then value else 0
  | .branch pivot left right, m =>
      if m < pivot then left.get m else right.get m

def Table.all (f : Nat → Nat → Bool) : Table → Bool
  | .entry m z => f m z
  | .branch _ l r => l.all f && r.all f

theorem Table.lookup_ok {f : Nat → Nat → Bool} (t : Table) (m : Nat)
    (h : t.all f = true) : t.get m = 0 ∨ f m (t.get m) = true := by
  induction t with
  | entry k z =>
    by_cases e : k = m
    · subst k
      right
      simpa [get, all] using h
    · left
      simp [get, e]
  | branch k l r il ir =>
    have hh : l.all f = true ∧ r.all f = true := by
      simpa [all] using h
    by_cases e : m < k
    · simpa [get, e] using il hh.1
    · simpa [get, e] using ir hh.2

variable {n : Nat}

def checkAt (g : Graph n) (ok : Nat → Fin n → Bool) (t : Table)
    (m z : Nat) : Bool :=
  (List.finRange n).all fun v =>
    !ok m v || decide (z ≤ cut g m + t.get (step m v))

/-- Bellman inequalities certify a lower bound on every accepted path. -/
theorem certified {g : Graph n} {ok : Nat → Fin n → Bool} {t : Table}
    (hz : t.get (full n) = 0) (hc : t.all (checkAt g ok t) = true)
    {p : Order n} {m : Nat} (hp : validFrom ok m p) :
    t.get m ≤ costFrom g m p := by
  induction p generalizing m with
  | nil =>
    change m = full n at hp
    simp [hp, hz]
  | cons v p ih =>
    rcases t.lookup_ok m hc with h | h
    · simp [h]
    · have hs := (List.all_eq_true.mp h) v (mem_vertices v)
      have hv : ok m v = true := hp.1
      have hb : t.get m ≤ cut g m + t.get (step m v) := by
        simpa [hv] using hs
      exact Nat.le_trans hb (Nat.add_le_add_left (ih hp.2) _)
end Gamma
