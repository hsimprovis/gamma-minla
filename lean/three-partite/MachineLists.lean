import MachineFast

/-! Structural recursion with a shared environment. The size premise applies
to every suffix. The machine, not the premise, determines the running time. -/
namespace Gamma.Reduction.Machine.Fast
open Binary
variable {A B C : Type} [Data A] [Data B] [Data C]

def cons : Fast (fun z : A × List A => z.1 :: z.2) where
  code := .id
  ok _ := rfl
  bounded := by
    refine ⟨_, Poly.id.add (Poly.const 1), fun n x h => ?_⟩
    change mass x.1 + mass x.2 ≤ n at h
    exact ⟨Nat.succ_pos n, Nat.succ_le_succ h⟩

def fold {base : B → C} {step : A × List A × C × B → C}
    (start : Fast base) (body : Fast step) (f : List A → B → C)
    (nil : ∀ z, f [] z = base z)
    (cons_eq : ∀ x xs z, f (x::xs) z = step (x,xs,f xs z,z))
    {p : Nat → Nat} (hp : Poly p)
    (size : ∀ n xs z, mass xs + mass z ≤ n → mass (f xs z) ≤ p n) :
    Fast (fun z : List A × B => f z.1 z.2) where
  code := .fold start.code body.code
  ok := by
    rintro ⟨xs,z⟩
    change (foldRun start.code.eval body.code.eval (enc xs) (enc z)).1 = enc (f xs z)
    induction xs with
    | nil => simp only [enc_nil,foldRun,start.ok,nil]
    | cons x xs ih =>
      rw [enc_cons,foldRun,cons_eq]
      simp only [ih]
      exact body.ok (x,xs,f xs z,z)
  bounded := by
    obtain ⟨u,hu,bu⟩ := start.bounded
    obtain ⟨v,hv,bv⟩ := body.bounded
    obtain ⟨c,d,hv'⟩ := hv.input
    let b := fun n => u n + c*(n+p n+1)^d + 1
    have hb : Poly b :=
      (hu.add ((Poly.const c).mul (((Poly.id.add hp).add (Poly.const 1)).pow d))).add (Poly.const 1)
    refine ⟨_, ((Poly.id.add (Poly.const 1)).mul hb).add hp, ?_⟩
    rintro n ⟨xs,z⟩ h
    change mass xs + mass z ≤ n at h
    have loop (ys : List A) (hy : mass ys + mass z ≤ n) :
        let r := foldRun start.code.eval body.code.eval (enc ys) (enc z)
        r.1 = enc (f ys z) ∧ r.2 ≤ (ys.length + 1)*b n := by
      induction ys with
      | nil =>
        have ht := (bu n z (by omega)).1
        simp only [enc_nil,foldRun,start.ok,nil,List.length_nil,Nat.zero_add,Nat.one_mul]
        unfold b
        exact ⟨True.intro,by omega⟩
      | cons y ys ih =>
        rw [mass_cons] at hy
        have hy' : mass ys + mass z ≤ n := by omega
        obtain ⟨e,t⟩ := ih hy'
        have hm := size n ys z hy'
        have hi : mass (y,ys,f ys z,z) ≤ n+p n := by simp only [mass_pair]; omega
        have hcost := Nat.le_trans (bv _ _ hi).1 (hv' _ _ (Nat.le_refl _))
        simp only [enc_cons,foldRun,e,List.length_cons,cons_eq]
        refine ⟨body.ok (y,ys,f ys z,z),?_⟩
        rw [Nat.succ_mul (ys.length+1)]
        simp only [enc_pair] at hcost
        unfold b at *
        omega
    have ht := (loop xs h).2
    have hl := len_le xs
    have hh := Nat.mul_le_mul_right (b n) (show xs.length+1 ≤ n+1 by omega)
    exact ⟨Nat.le_trans (Nat.le_trans ht hh) (Nat.le_add_right _ _),
      Nat.le_trans (size n xs z h) (Nat.le_add_left _ _)⟩

def append : Fast (fun z : List A × List A => z.1 ++ z.2) :=
  fold ident (cons.comp (pair fst (fst.comp (snd.comp snd)))) (fun xs z => xs ++ z)
    (fun _ => rfl) (fun _ _ _ => rfl) Poly.id (by
      intro n xs z h
      have e : mass (xs ++ z) = mass xs + mass z := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.cons_append,mass_cons,ih (by rw [mass_cons] at h; omega)]
          omega
      exact e ▸ h)

end Gamma.Reduction.Machine.Fast
