import CapLayoutEnum

/-! Explicit row-major numbering of the mobile jobs. -/
namespace Cap.Layout
variable {n b h e : Nat}

abbrev Label (n b h e : Nat) := Sum (Fin n × Fin b × Fin h) (Fin e)

private theorem packBound (v : Fin n) (i : Fin b) : v.val * b + i.val < n*b := by
  have := Nat.mul_le_mul_right b v.isLt
  rw [Nat.succ_mul] at this
  omega

def pack (v : Fin n) (t : Fin b) (i : Fin h) : Fin (n*(b*h)+e) :=
  ⟨v.val*(b*h) + (t.val*h + i.val), Nat.lt_of_lt_of_le
    (packBound v (⟨_, packBound t i⟩ : Fin (b*h))) (Nat.le_add_right _ _)⟩

def tail (f : Fin e) : Fin (n*(b*h)+e) :=
  ⟨n*(b*h) + f.val, by omega⟩

def read (i : Fin (n*(b*h)+e)) : Label n b h e :=
  if hx : i.val < n*(b*h) then
    have hb := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hx)
    have hh := Nat.pos_of_mul_pos_left hb
    .inl (⟨i.val / (b*h), (Nat.div_lt_iff_lt_mul hb).mpr hx⟩,
          ⟨i.val % (b*h) / h, (Nat.div_lt_iff_lt_mul hh).mpr (Nat.mod_lt _ hb)⟩,
          ⟨i.val % (b*h) % h, Nat.mod_lt _ hh⟩)
  else .inr ⟨i.val - n*(b*h), by omega⟩

@[simp] theorem read_pack (v : Fin n) (t : Fin b) (i : Fin h) :
    read (e := e) (pack v t i) = .inl (v,t,i) := by
  have hh := Nat.zero_lt_of_lt i.isLt
  have hb := Nat.zero_lt_of_lt (packBound t i)
  have bound := packBound v (⟨_, packBound t i⟩ : Fin (b*h))
  simp only [read, pack, dif_pos bound, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt
    (packBound t i), Nat.mod_eq_of_lt i.isLt, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
  rw [Nat.mul_comm v.val, Nat.mul_add_div hb, Nat.div_eq_of_lt (packBound t i),
    Nat.mul_comm t.val, Nat.mul_add_div hh, Nat.div_eq_of_lt i.isLt]
  simp

@[simp] theorem read_tail (f : Fin e) :
    read (n := n) (b := b) (h := h) (tail f) = .inr f := by
  simp [read, tail]

theorem covered (i : Fin (n*(b*h)+e)) :
    (∃ v t r, pack v t r = i) ∨ (∃ f, tail f = i) := by
  by_cases hx : i.val < n*(b*h)
  · have hb := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hx)
    have hh := Nat.pos_of_mul_pos_left hb
    refine .inl ⟨⟨i.val / (b*h), (Nat.div_lt_iff_lt_mul hb).mpr hx⟩,
       ⟨i.val % (b*h) / h, (Nat.div_lt_iff_lt_mul hh).mpr (Nat.mod_lt _ hb)⟩,
       ⟨i.val % (b*h) % h, Nat.mod_lt _ hh⟩, ?_⟩
    apply Fin.ext
    simp only [pack]
    rw [Nat.mul_comm (i.val % (b*h) / h) h, Nat.div_add_mod, Nat.mul_comm (i.val / (b*h)), Nat.div_add_mod]
  · exact .inr ⟨⟨i.val - n*(b*h), by omega⟩, Fin.ext (by simp only [tail]; omega)⟩

private theorem splitSum (a b : Nat) (F : Nat → Int) :
    sum (a+b) (fun i => F i.val) =
      sum a (fun i => F i.val) + sum b (fun j => F (a+j.val)) := by
  have split : (List.finRange (a+b)).map (fun i => F i.val) =
      (List.finRange a).map (fun i => F i.val) ++
      (List.finRange b).map (fun j => F (a+j.val)) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simp [hi])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp [Nat.add_sub_of_le (Nat.le_of_not_lt hi)]
  have append (l r : List Int) : (l ++ r).sum = l.sum + r.sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Int.add_assoc]
  simp [sum, tot, split, append]

private theorem rectSum (a b : Nat) (F : Nat → Int) :
    sum (a*b) (fun i => F i.val) =
      sum a (fun v => sum b (fun t => F (v.val*b+t.val))) := by
  induction a generalizing F with
  | zero => rw [Nat.zero_mul]; simp [sum,tot]
  | succ a ih =>
    rw [Nat.succ_mul, Nat.add_comm, splitSum, ih (fun i => F (b+i))]
    simp only [sum,tot,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,
      Function.comp_def, Fin.val_zero, Nat.zero_mul, Nat.add_zero, Fin.val_succ, Nat.succ_mul,
      Nat.add_left_comm, Nat.add_comm]

theorem numberSum (F : Fin (n*(b*h)+e) → Int) :
    sum _ F = sum n (fun v => sum b (fun t => sum h (fun i => F (pack v t i)))) +
      sum e (fun f => F (tail f)) := by
  let f := fun i : Nat => if hi : i < n*(b*h)+e then F ⟨i,hi⟩ else 0
  have lift : sum _ F = sum _ (fun i : Fin (n*(b*h)+e) => f i.val) := by
    apply scongr; intro i; simp [f]
  rw [lift, splitSum, rectSum]
  congr 1
  · apply scongr; intro v
    rw [rectSum b h (fun x => f (v.val*(b*h)+x))]
    apply scongr; intro t; apply scongr; intro i
    exact dif_pos (pack (e := e) v t i).isLt
  · apply scongr; intro g
    exact dif_pos (tail (n := n) (b := b) (h := h) g).isLt

end Cap.Layout
