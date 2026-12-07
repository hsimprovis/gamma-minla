import Orders

namespace Audit2012.Literal

/-- The sign in the printed condition (2), with integer subtraction. -/
def signedCost {n m t : Nat} (lo hi : Fin m → Fin n) (p : Node n t m → Nat) : Int :=
  ((List.finRange n).map (fun i => ((List.finRange t).map (fun k =>
    (p (.leaf i k) : Int) - p (.sink i))).sum)).sum +
  ((List.finRange m).map (fun e =>
    ((p (.edge e) : Int) - p (.sink (lo e))) +
    ((p (.edge e) : Int) - p (.sink (hi e))))).sum

def low (e : Fin 2) : Fin 3 := ⟨e.val, by omega⟩
def high (e : Fin 2) : Fin 3 := ⟨e.val + 1, by omega⟩

def pathCost (o : Order 3) : Nat :=
  sumF fun e => ((o.rank (low e)).val - (o.rank (high e)).val) +
                ((o.rank (high e)).val - (o.rank (low e)).val)

theorem path_minimum : (∀ o, 2 ≤ pathCost o) ∧ (∃ o, pathCost o = 2) := by
  constructor
  · intro o
    have a : (o.rank 0).val ≠ (o.rank 1).val := fun h =>
      (by decide : (0 : Fin 3) ≠ 1) (o.rank_inj (Fin.ext h))
    have b : (o.rank 1).val ≠ (o.rank 2).val := fun h =>
      (by decide : (1 : Fin 3) ≠ 2) (o.rank_inj (Fin.ext h))
    change 2 ≤ ((o.rank 0).val - (o.rank 1).val + ((o.rank 1).val - (o.rank 0).val)) +
      (((o.rank 1).val - (o.rank 2).val + ((o.rank 2).val - (o.rank 1).val)) + 0)
    omega
  · exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩, by decide⟩

/-- All 243 private leaves, then the two shared sources, then the three sinks. -/
def numbering : Node 3 81 2 → Nat
  | .leaf i k => 81*i.val+k.val
  | .edge e => 243+e.val
  | .sink i => 245+i.val

theorem numbering_valid : Valid low high numbering where
  inj := by
    intro u v h
    cases u <;> cases v <;> simp_all [numbering,Fin.ext_iff] <;> omega
  leaf_lt i k := by simp [numbering]; omega
  edge_lo e := by simp [numbering,low]
  edge_hi e := by simp [numbering,high]; omega

theorem numbering_bounded (v) : numbering v < 248 := by
  cases v <;> simp [numbering] <;> omega

theorem numbering_onto (j : Fin 248) : ∃ v, numbering v = j.val := by
  by_cases h : j.val < 243
  · let i : Fin 3 := ⟨j.val/81, (Nat.div_lt_iff_lt_mul (by decide)).mpr h⟩
    let k : Fin 81 := ⟨j.val%81, Nat.mod_lt _ (by decide)⟩
    exact ⟨.leaf i k, by
      simpa [numbering,i,k,Nat.add_comm] using Nat.mod_add_div j.val 81⟩
  · by_cases h' : j.val < 245
    · exact ⟨.edge ⟨j.val-243,by omega⟩, by simp [numbering]; omega⟩
    · exact ⟨.sink ⟨j.val-245,by omega⟩, by simp [numbering]; omega⟩

theorem path_parameters :
    3*(3^4+1)+2 = 248 ∧ (3^4+1)*1+3*tri (3^4)+3^4*2+2*2^2 = 10215 := by decide

set_option maxRecDepth 4096 in
theorem literal_value : signedCost low high numbering = -30385 := by decide

theorem literal_counterexample :
    (¬ ∃ o : Order 3, pathCost o ≤ 1) ∧
    (∃ p : Node 3 81 2 → Nat, Valid low high p ∧ (∀ v, p v < 248) ∧
      (∀ j : Fin 248, ∃ v, p v = j.val) ∧ signedCost low high p ≤ 10215) := by
  constructor
  · rintro ⟨o,h⟩
    have := path_minimum.1 o
    omega
  · exact ⟨numbering, numbering_valid, numbering_bounded, numbering_onto, by
      rw [literal_value]; decide⟩

end Audit2012.Literal
