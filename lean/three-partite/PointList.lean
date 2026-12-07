import Bridge

namespace Gamma.Reduction.Geo

def ss (xs : List α) (f : α → Int) : Int := (xs.map f).sum
@[simp] theorem ss_nil (f : α → Int) : ss [] f = 0 := rfl
@[simp] theorem ss_cons (x : α) (xs : List α) (f : α → Int) :
    ss (x::xs) f = f x + ss xs f := rfl

theorem ss_ext (xs : List α) {f g : α → Int} (h : ∀ a ∈ xs, f a = g a) :
    ss xs f = ss xs g := congrArg List.sum (List.map_congr_left h)

theorem ss_mono (xs : List α) {f g : α → Int} (h : ∀ a ∈ xs, f a ≤ g a) :
    ss xs f ≤ ss xs g := by
  induction xs with
  | nil => first | rfl | exact Int.le_refl _
  | cons x xs ih =>
    have := h x (by simp)
    have := ih (fun a ha => h a (by simp [ha]))
    simp only [ss_cons]; omega

@[simp] theorem ss_const (xs : List α) (x : Int) :
    ss xs (fun _ => x) = xs.length*x := by
  induction xs <;> simp_all [Int.add_mul] <;> omega

theorem ss_nonneg (xs : List α) {f : α → Int} (h : ∀ a ∈ xs, 0 ≤ f a) : 0 ≤ ss xs f := by
  simpa using ss_mono xs h

theorem ss_ge (xs : List α) (f : α → Int) (h : ∀ a ∈ xs, 0 ≤ f a) {a : α} (ha : a ∈ xs) :
    f a ≤ ss xs f := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    have := ss_nonneg xs (fun z hz => h z (by simp [hz]))
    have := h b (by simp)
    rcases List.mem_cons.mp ha with he | he
    · subst b; simp; omega
    · have := ih (fun z hz => h z (by simp [hz])) he; simp; omega

theorem ss_add (xs : List α) (f g : α → Int) :
    ss xs (fun a => f a + g a) = ss xs f + ss xs g := by
  induction xs <;> simp_all <;> omega

theorem ss_mul (xs : List α) (c : Int) (f : α → Int) :
    ss xs (fun a => c * f a) = c * ss xs f := by
  induction xs <;> simp_all [Int.mul_add]

@[simp] theorem ss_app (xs ys : List α) (f : α → Int) :
    ss (xs++ys) f = ss xs f + ss ys f := by induction xs <;> simp_all [Int.add_assoc]

@[simp] theorem ss_map (xs : List α) (g : α → β) (f : β → Int) :
    ss (xs.map g) f = ss xs (fun a => f (g a)) := by simp [ss,Function.comp_def]

theorem ss_flat (xs : List α) (g : α → List β) (f : β → Int) :
    ss (xs.flatMap g) f = ss xs (fun a => ss (g a) f) := by
  induction xs <;> simp_all

theorem ss_comm (xs : List α) (ys : List β) (f : α → β → Int) :
    ss xs (fun x => ss ys (f x)) = ss ys (fun y => ss xs (fun x => f x y)) := by
  induction xs <;> simp_all [ss_add]

def pairSum (w : α → α → Int) : List α → Int
  | [] => 0
  | a::s => ss s (w a) + pairSum w s

theorem ps_app (w : α → α → Int) (a b : List α) :
    pairSum w (a++b) = pairSum w a + pairSum w b + ss a (fun x => ss b (w x)) := by
  induction a <;> simp_all [pairSum] <;> omega

theorem ss_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Int) : ss xs f = ss ys f := by
  induction h <;> simp_all <;> omega

theorem ps_perm {xs ys : List α} (h : xs.Perm ys) (w : α → α → Int)
    (sym : ∀ a b, w a b = w b a) : pairSum w xs = pairSum w ys := by
  induction h with
  | nil => first | rfl | exact Int.le_refl _
  | cons x hh ih => simp [pairSum, ss_perm hh, ih]
  | swap x y s => simp [pairSum, sym x y]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem ps_nonneg (xs : List α) {w : α → α → Int} (nn : ∀ x y, 0 ≤ w x y) :
    0 ≤ pairSum w xs := by
  induction xs with
  | nil => first | rfl | exact Int.le_refl _
  | cons x xs ih =>
    have := ss_nonneg xs (fun a _ => nn x a)
    simp [pairSum]; omega

theorem ps_flat (is : List α) (f : α → List β) (w : β → β → Int)
    (none : ∀ i ∈ is, ∀ j ∈ is, i ≠ j → ∀ a ∈ f i, ∀ b ∈ f j, w a b = 0)
    (nd : is.Nodup) : pairSum w (is.flatMap f) = ss is (fun i => pairSum w (f i)) := by
  induction is with
  | nil => first | rfl | exact Int.le_refl _
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    have hz (a : β) (ha : a ∈ f i) :
        ss (is.flatMap f) (w a) = 0 := by
      calc
        _ = ss (is.flatMap f) (fun _ => 0) := by
          apply ss_ext; intro b hb
          obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
          exact none i (by simp) j (by simp [hj]) (by rintro rfl; contradiction) _ ha _ hb
        _ = 0 := by simp
    have hz' := ss_ext (f i) hz
    have ht := ih (fun j hj k hk => none j (by simp [hj]) k (by simp [hk])) hs
    simp only [List.flatMap_cons, ps_app, hz', ss_const, Int.mul_zero, ht, ss_cons]
    omega

end Gamma.Reduction.Geo
