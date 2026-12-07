import Std

/-! Binary labels on copies of points. A group has no internal interaction.
The two counts encode *all* possible splittings of each group. -/

namespace Gamma.Copies
variable {α : Type}

structure Group (α : Type) where
  site : α
  left : Nat
  right : Nat

def Group.size (a : Group α) := a.left + a.right
def counts (s : List (Group α)) := s.map (fun a => (a.site, a.size))
abbrev Uniform (s : List (Group α)) := ∀ a ∈ s, a.left = 0 ∨ a.right = 0

abbrev Rate (α : Type) := α → Nat
abbrev Weight (α : Type) := α → α → Nat

def pay (f g : Rate α) (a : Group α) := a.left * f a.site + a.right * g a.site
def sumPay (f g : Rate α) (s : List (Group α)) := (s.map (pay f g)).sum

def row (W V : Weight α) (a : Group α) (s : List (Group α)) : Nat :=
  a.left * sumPay (W a.site) (fun _ => 0) s +
  a.right * sumPay (fun _ => 0) (V a.site) s

def energy (W V : Weight α) : List (Group α) → Nat
  | [] => 0
  | a :: s => row W V a s + energy W V s

private theorem merge (W V : Weight α) (f g : Rate α) (a : Group α) (s : List (Group α)) :
    sumPay (fun u => f u + a.left * W a.site u)
      (fun u => g u + a.right * V a.site u) s = sumPay f g s + row W V a s := by
  induction s with
  | nil => simp [sumPay, row]
  | cons b s ih =>
    simp only [sumPay, row, List.map_cons, List.sum_cons, pay] at *
    grind

private theorem cheaper (W V : Weight α) (f g : Rate α) (a : Group α) (s : List (Group α)) :
    ∃ b : Group α, b.site = a.site ∧ b.size = a.size ∧ (b.left = 0 ∨ b.right = 0) ∧
      pay f g b + row W V b s ≤ pay f g a + row W V a s := by
  let x := f a.site + sumPay (W a.site) (fun _ => 0) s
  let y := g a.site + sumPay (fun _ => 0) (V a.site) s
  rcases Nat.le_total x y with h | h
  · refine ⟨⟨a.site, a.size, 0⟩, rfl, rfl, .inr rfl, ?_⟩
    have hm := Nat.mul_le_mul_left a.right h
    simp only [x, y, pay, row, Group.size, Nat.add_mul, Nat.mul_add, Nat.zero_mul,
      Nat.add_zero] at *
    omega
  · refine ⟨⟨a.site, 0, a.size⟩, rfl, Nat.zero_add _, .inl rfl, ?_⟩
    have hm := Nat.mul_le_mul_left a.left h
    simp only [x, y, pay, row, Group.size, Nat.add_mul, Nat.mul_add, Nat.zero_mul,
      Nat.zero_add] at *
    omega

theorem roundWithRates (W V : Weight α) (f g : Rate α) (s : List (Group α)) :
    ∃ t, counts t = counts s ∧ Uniform t ∧
      sumPay f g t + energy W V t ≤ sumPay f g s + energy W V s := by
  induction s generalizing f g with
  | nil => exact ⟨[], rfl, by simp [Uniform], Nat.le_refl _⟩
  | cons a s ih =>
    obtain ⟨t, ht, hu, hl⟩ := ih (fun u => f u + a.left * W a.site u)
      (fun u => g u + a.right * V a.site u)
    rw [merge, merge] at hl
    obtain ⟨b, hb, hb', hu', hm⟩ := cheaper W V f g a t
    refine ⟨b :: t, ?_, ?_, ?_⟩
    · simp only [counts, List.map_cons] at *
      rw [ht, hb, hb']
    · intro v hv
      rcases List.mem_cons.mp hv with h | h
      · subst v
        exact hu'
      · exact hu v h
    · simp only [sumPay, List.map_cons, List.sum_cons, energy] at *
      omega

private theorem noPay (s : List (Group α)) :
    sumPay (fun _ => 0) (fun _ => 0) s = 0 := by
  induction s <;> simp_all [sumPay, pay]

theorem roundLabels (W V : Weight α) (s : List (Group α)) :
    ∃ t, counts t = counts s ∧ Uniform t ∧ energy W V t ≤ energy W V s := by
  simpa only [noPay, Nat.zero_add] using roundWithRates W V (fun _ => 0) (fun _ => 0) s

def scale (d : Nat) (a : Group α) : Group α := ⟨a.site, d * a.left, d * a.right⟩

private theorem payScale (d : Nat) (s : List (Group α)) (f g : Rate α) :
    sumPay f g (s.map (scale d)) = d * sumPay f g s := by
  induction s with
  | nil => simp [sumPay]
  | cons a s ih =>
    simp only [sumPay, List.map_cons, List.sum_cons, pay, scale] at *
    grind

theorem energyScale (W V : Weight α) (d : Nat) (s : List (Group α)) :
    energy W V (s.map (scale d)) = d^2 * energy W V s := by
  induction s with
  | nil => simp [energy]
  | cons a s ih =>
    simp only [List.map_cons, energy, ih, row, scale, payScale]
    grind

private theorem descaling (d : Nat) (s t : List (Group α)) (hu : Uniform t)
    (hc : counts t = counts (s.map (scale d))) :
    ∃ u, counts u = counts s ∧ u.map (scale d) = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons => simp [counts] at hc
  | cons a s ih =>
    cases t with
    | nil => simp [counts] at hc
    | cons b t =>
      obtain ⟨he, ht⟩ := List.cons.inj hc
      obtain ⟨u, h₁, h₂⟩ := ih t (fun c hv => hu c (by simp [hv])) ht
      have head : ∃ c : Group α, (c.site, c.size) = (a.site, a.size) ∧ scale d c = b := by
        have h := hu b (by simp)
        cases b with
        | mk v l r =>
          simp only [scale, Group.size, Prod.mk.injEq] at he
          change l = 0 ∨ r = 0 at h
          rcases h with h | h
          · refine ⟨⟨a.site, 0, a.size⟩, by simp [Group.size], ?_⟩
            simp [scale, Group.size, Nat.mul_add, h, he.1] at *
            omega
          · refine ⟨⟨a.site, a.size, 0⟩, by simp [Group.size], ?_⟩
            simp [scale, Group.size, Nat.mul_add, h, he.1] at *
            omega
      obtain ⟨c, h₃, h₄⟩ := head
      refine ⟨c :: u, ?_, ?_⟩
      · change (c.site, c.size) :: counts u = (a.site, a.size) :: counts s
        rw [h₃, h₁]
      · rw [List.map_cons, h₄, h₂]

private theorem scaleCounts (d : Nat) (s : List (Group α)) :
    counts (s.map (scale d)) = (counts s).map (fun x => (x.1,d*x.2)) := by
  induction s <;> simp_all [counts, scale, Group.size, Nat.mul_add]

def attainable (W V : Weight α) (s : List (Group α)) (b : Nat) : Prop :=
  ∃ t, counts t = counts s ∧ energy W V t ≤ b

/-- Replication preserves threshold decisions even with additive slack. -/
theorem amplification (W V : Weight α) (s : List (Group α)) (b d slack : Nat)
    (h : slack < d^2) :
    attainable W V (s.map (scale d)) (d^2 * b + slack) ↔ attainable W V s b := by
  constructor
  · rintro ⟨t, ht, hb⟩
    obtain ⟨u, hu, uniform, hc⟩ := roundLabels W V t
    obtain ⟨v, hv, hv'⟩ := descaling d s u uniform (hu.trans ht)
    rw [← hv', energyScale] at hc
    refine ⟨v, hv, ?_⟩
    apply Classical.byContradiction
    intro hn
    have hm := Nat.mul_le_mul_left (d^2) (show b + 1 ≤ energy W V v by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · rintro ⟨t, ht, hb⟩
    refine ⟨t.map (scale d), by rw [scaleCounts, scaleCounts, ht], ?_⟩
    rw [energyScale]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) (Nat.le_add_right _ _)

theorem gap (m a : Nat) :
    let d := 5*m*a^2 + 1
    5*(d*m)*a^2 < d^2 := by
  intro d
  have e : d^2 = 5*(d*m)*a^2 + d := by unfold d; grind
  have : 0 < d := by unfold d; omega
  omega

end Gamma.Copies
