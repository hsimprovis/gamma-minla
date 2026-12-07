import RuntimeReduction

namespace Gamma.Reduction.Runtime

private theorem flat_five {α β : Type} (xs : List α) (f : α → List β)
    (h : ∀ x, (f x).length = 5) : (xs.flatMap f).length = 5*xs.length := by
  induction xs <;> simp_all [List.flatMap_cons,Nat.mul_add] <;> omega

theorem compiled_blocks (g : Graph n) (k : Nat) :
    (reduction g k).middles.length = 5*n + (pairs g).length + 1 := by
  change (Block.mk _ _ _ :: (((List.range n).flatMap (Size.core n (pairs g)) ++
    (pairs g).map (Size.probe n)).map _)).length = _
  simp [flat_five (List.range n) (Size.core n (pairs g)) (fun _ => rfl)]

private theorem compileMono (n a b : Nat) (h : a ≤ b) : compileCharge n a ≤ compileCharge n b := by
  have tmono (x y : Nat) (hl : x ≤ y) : transferCharge x ≤ transferCharge y := by
    have hs : x+1 ≤ y+1 := by omega
    have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hs) hs
    unfold transferCharge pairCharge
    omega
  have ht := tmono (5*n+a) (5*n+b) (by omega)
  have hh : hCharge a ≤ hCharge b := by unfold hCharge; omega
  have h₁ := Nat.mul_le_mul_left n (Nat.add_le_add_right hh 6)
  have h₂ := Nat.mul_le_mul_left n (Nat.add_le_add_right hh 107)
  unfold compileCharge
  omega

private theorem outputMono (n b m c : Nat) (hn : n ≤ m) (hb : b ≤ c) :
    outputCharge n b ≤ outputCharge m c := by
  unfold outputCharge
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

/-- An explicit fixed polynomial in the order n of the input. Its highest
power is 114, from the number of bits that must be emitted. -/
def opBound (n : Nat) : Nat :=
  let e := n*n
  let vertices := Size.cSize*(n+1)^57
  let blocks := 5*n+e+1
  32*n*n+20*n+4+compileCharge n e+4 + outputCharge vertices blocks+4

theorem reduction_operations (n k : Nat) (a : Array Bool) :
    (reduceAndEmit n k a).2 ≤ opBound n := by
  let g := cells n a
  let I := reduction g k
  let E := pairs g
  have he : E.length ≤ n*n := Size.edge_bound g
  have hb : I.middles.length ≤ 5*n+n*n+1 := by
    rw [compiled_blocks]
    exact Nat.add_le_add_right (Nat.add_le_add_left he _) _
  have hh := Nat.le_trans (emit_cost I) (outputMono _ _ _ _ (Size.polynomial_bound g k) hb)
  have hi := Nat.le_trans (compileEdges_cost n k E) (compileMono _ _ _ he)
  have hv : (getEdges n a).2 = 32*n*n+20*n+4 := rfl
  change (compile n k a).2 + (emit (compile n k a).1).2+4 ≤ opBound n
  rw [compile_val]
  have hco : (compile n k a).2 = 32*n*n+20*n+4 + (compileEdges n k E).2 + 4 := by
    simp only [compile,getEdges_val,hv,E,g]
  rw [hco]
  change 32*n*n+20*n+4+(compileEdges n k E).2+4+(emit I).2+4 ≤ opBound n
  dsimp only [opBound]
  omega

end Gamma.Reduction.Runtime
