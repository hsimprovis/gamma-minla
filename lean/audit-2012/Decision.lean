import Transport
import Density
import Forward

namespace Audit2012

/-- The threshold in the published article, for an arbitrary signed source bound. -/
def threshold (n m : Nat) (c : Int) : Int :=
  ((n^4+1 : Nat) : Int)*c + ((n^5*(n^4+1)/2 : Nat) : Int) +
    ((n^4*m : Nat) : Int) + ((2*m^2 : Nat) : Int)

def SourceYes (a b : Fin m → Fin n) (c : Int) : Prop :=
  ∃ o : Order n, (inputCost a b o : Int) ≤ c

/-- Numberings use zero-based positions. Bounded injections to this interval are
    permutations, as the gadget has exactly n*(t+1)+m vertices. -/
def TargetYes (a b : Fin m → Fin n) (t : Nat) (c : Int) : Prop :=
  ∃ p : Node n t m → Nat, Valid a b p ∧ (∀ v, p v < n*(t+1)+m) ∧
    (∀ r, r < n*(t+1)+m → ∃ v, p v = r) ∧
    (rawCost a b p : Int) ≤ c

theorem lift_source (a b : Fin m → Fin n) (h : ∀ e, a e ≠ b e) (c : Int) :
    SourceYes a b c → TargetYes a b (n^4) (threshold n m c) := by
  rintro ⟨o,ho⟩
  let lo := early o a b
  let hi := late o a b
  let t := n^4
  let p := Forward.number lo t
  have ord := endpoints_ordered o a b h
  have valid := Forward.canonical_valid lo hi t ord
  refine ⟨fun v => p (rename o.rank v), (valid_transport o a b p).mpr valid,
    fun v => Forward.canonical_bounded _ _ _, ?_, ?_⟩
  · intro r hr
    obtain ⟨v,hv⟩ := Forward.canonical_onto lo t r hr
    exact ⟨rename o.vertex v, by cases v <;> simpa [rename,o.rv,p] using hv⟩
  rw [cost_transport]
  have upper := Int.ofNat_le.mpr (Forward.canonical_bound lo hi t ord)
  have base := printed_base n
  change n * tri t = n^5*(t+1)/2 at base
  have same : span lo hi = inputCost a b o := span_eq_inputCost a b o
  rw [same,base] at upper
  have mulbound := Int.mul_le_mul_of_nonneg_left ho (Int.natCast_nonneg (t+1))
  change (rawCost lo hi p : Int) ≤ ((t+1:Nat):Int)*c + ((n^5*(t+1)/2:Nat):Int) +
    ((t*m:Nat):Int) + ((2*m^2:Nat):Int)
  simp only [Int.natCast_add,Int.natCast_mul] at *
  dsimp only [p] at *
  omega

/-- Decode a physical numbering with no hypothesis that its terminal IDs
    are in their sorted order. The counting lemma is supplied in Main. -/
theorem decode_using
    (lower : ∀ {N t M : Nat} (lo hi : Fin M → Fin N) (p : Node N t M → Nat),
      Valid lo hi p → (∀ i j : Fin N, i.val<j.val → p (.sink i)<p (.sink j)) →
      (∀ e, (lo e).val < (hi e).val) →
      N*tri t+t*M+(t+1)*span lo hi+2*M ≤ rawCost lo hi p)
    (a b : Fin m → Fin n) (ordered : ∀ e, (a e).val<(b e).val)
    (unique : ∀ e d, a e=a d → b e=b d → e=d) (c : Int) :
    TargetYes a b (n^4) (threshold n m c) → SourceYes a b c := by
  rintro ⟨f,hvalid,_,_,hcost⟩
  obtain ⟨o,hsort⟩ := order_from_positions (fun i => f (.sink i)) (fun i j eq =>
    Node.sink.inj (hvalid.inj eq))
  let t := n^4
  let p : Node n t m → Nat := fun v => f (rename o.vertex v)
  have undo (v : Node n t m) : p (rename o.rank v) = f v := by
    cases v <;> simp [p,rename,o.vr]
  have back : (fun v => p (rename o.rank v)) = f := funext undo
  have hv := (valid_transport o a b p).mp (back ▸ hvalid)
  have same := cost_transport o a b p
  rw [back] at same
  have hn (e : Fin m) : a e ≠ b e := fun eq => (Nat.ne_of_lt (ordered e)) (congrArg Fin.val eq)
  have hl := lower (early o a b) (late o a b) p hv hsort (endpoints_ordered o a b hn)
  rw [span_eq_inputCost,← same] at hl
  have gap := Int.ofNat_lt.mpr (density_gap a b ordered unique)
  change ((2*m^2:Nat):Int) < ((t+1:Nat):Int) at gap
  have base := printed_base n
  change n * tri t = n^5*(t+1)/2 at base
  change (rawCost a b f : Int) ≤ ((t+1:Nat):Int)*c + ((n^5*(t+1)/2:Nat):Int) +
    ((t*m:Nat):Int) + ((2*m^2:Nat):Int) at hcost
  rw [← base] at hcost
  have lowerInt := Int.ofNat_le.mpr hl
  refine ⟨o, ?_⟩
  apply Classical.byContradiction; intro no
  have step : c+1 ≤ (inputCost a b o : Int) := by omega
  have mulbound := Int.mul_le_mul_of_nonneg_left step (Int.natCast_nonneg (t+1))
  rw [Int.mul_add, Int.mul_one] at mulbound
  simp only [Int.natCast_add,Int.natCast_mul] at lowerInt hcost gap mulbound
  omega

end Audit2012
