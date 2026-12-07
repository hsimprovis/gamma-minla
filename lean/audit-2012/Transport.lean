import Orders

namespace Audit2012

/- The endpoint names a,b are fixed by the input. For a particular source
   order place the earlier endpoint first. Edge IDs themselves never move. -/
def early (o : Order n) (a b : Fin m → Fin n) (e : Fin m) : Fin n :=
  if (o.rank (a e)).val ≤ (o.rank (b e)).val then o.rank (a e) else o.rank (b e)
def late (o : Order n) (a b : Fin m → Fin n) (e : Fin m) : Fin n :=
  if (o.rank (a e)).val ≤ (o.rank (b e)).val then o.rank (b e) else o.rank (a e)

theorem endpoints_ordered (o : Order n) (a b : Fin m → Fin n)
    (h : ∀ e, a e ≠ b e) (e : Fin m) :
    (early o a b e).val < (late o a b e).val := by
  have ne : (o.rank (a e)).val ≠ (o.rank (b e)).val :=
    fun he => h e (o.rank_inj (Fin.ext he))
  unfold early late; split <;> omega

/-- Undirected cost, with each absolute difference written as max minus min. -/
def inputCost (a b : Fin m → Fin n) (o : Order n) : Nat :=
  sumF fun e => max (o.rank (a e)).val (o.rank (b e)).val -
                min (o.rank (a e)).val (o.rank (b e)).val

theorem span_eq_inputCost (a b : Fin m → Fin n) (o : Order n) :
    span (early o a b) (late o a b) = inputCost a b o := by
  apply congrArg (fun f : Fin m → Nat => sumF f); funext e
  unfold early late; split <;> omega

def rename (r : Fin n → Fin n) : Node n t m → Node n t m
  | .sink i => .sink (r i)
  | .leaf i k => .leaf (r i) k
  | .edge e => .edge e

theorem rename_inj (r : Fin n → Fin n) (hr : ∀ i j, r i = r j → i=j)
    {u v : Node n t m} (he : rename r u = rename r v) : u = v := by
  cases u <;> cases v <;> simp_all [rename]
  · exact hr _ _ he
  · exact hr _ _ he.1

theorem cost_transport (o : Order n) (a b : Fin m → Fin n)
    (p : Node n t m → Nat) :
    rawCost a b (fun v => p (rename o.rank v)) =
      rawCost (early o a b) (late o a b) p := by
  unfold rawCost
  congr 1
  · exact o.sum_rank (fun i => sumF fun k => p (.sink i) - p (.leaf i k))
  · apply congrArg (fun f : Fin m → Nat => sumF f); funext e
    simp only [rename,early,late]; split <;> omega

theorem valid_transport (o : Order n) (a b : Fin m → Fin n)
    (p : Node n t m → Nat) :
    Valid a b (fun v => p (rename o.rank v)) ↔
      Valid (early o a b) (late o a b) p := by
  have undo (v : Node n t m) : rename o.rank (rename o.vertex v) = v := by
    cases v <;> simp [rename,o.rv]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v eq
      have hh : rename o.vertex u = rename o.vertex v := h.inj (by simpa [undo] using eq)
      simpa [undo] using congrArg (rename o.rank) hh
    · intro i k; simpa [rename,o.rv] using h.leaf_lt (o.vertex i) k
    · intro e; unfold early; split
      · exact h.edge_lo e
      · exact h.edge_hi e
    · intro e; unfold late; split
      · exact h.edge_hi e
      · exact h.edge_lo e
  · intro h
    refine ⟨fun eq => rename_inj o.rank (fun _ _ => o.rank_inj) (h.inj eq),
      fun i k => h.leaf_lt (o.rank i) k, ?_, ?_⟩
    all_goals
      intro e
      have lo := h.edge_lo e
      have hi := h.edge_hi e
      by_cases test : (o.rank (a e)).val ≤ (o.rank (b e)).val <;>
        simp_all [early,late,rename]

end Audit2012
