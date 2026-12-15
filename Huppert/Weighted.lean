import Huppert.FiniteProbability

namespace Huppert.Distribution

open Finset
variable {X P : Type*} [Fintype X] [Fintype P]

noncomputable def event (μ : Huppert.Distribution X) (E : X → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then μ.mass x else 0

theorem event_nonneg (μ : Huppert.Distribution X) (E : X → Prop) :
    0 ≤ μ.event E := by
  classical
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact μ.nonneg x
  · rfl

theorem event_le_one (μ : Huppert.Distribution X) (E : X → Prop) :
    μ.event E ≤ 1 := by
  classical
  calc
    μ.event E ≤ ∑ x, μ.mass x := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs
      · exact le_rfl
      · exact μ.nonneg x
    _ = 1 := μ.total

theorem expectation_lt (μ : Huppert.Distribution X) (f : X → ℝ) (b : ℝ)
    (h : ∀ x, f x ≤ b) (hstrict : ∃ x, 0 < μ.mass x ∧ f x < b) :
    μ.expectation f < b := by
  obtain ⟨x, hx, hfx⟩ := hstrict
  calc
    μ.expectation f < ∑ y, μ.mass y * b := by
      apply Finset.sum_lt_sum
      · intro y _
        exact mul_le_mul_of_nonneg_left (h y) (μ.nonneg y)
      · exact ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left hfx hx⟩
    _ = b := by rw [← Finset.sum_mul, μ.total, one_mul]

noncomputable def score (E : P → X → Prop) (w : P → ℝ) (x : X) : ℝ := by
  classical
  exact ∑ p, if E p x then w p else 0

theorem weighted_sum_identity (μ : Huppert.Distribution X)
    (E : P → X → Prop) (w : P → ℝ) :
    (∑ p, w p * μ.event (E p)) = μ.expectation (score E w) := by
  classical
  simp only [event, expectation, score, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : E p x <;> simp [h, mul_comm]

/-- The same event distribution works for every nonnegative nonzero weight
vector. This is the finite expectation step in Theorem 1.2. -/
theorem exists_weighted_witness (μ : Huppert.Distribution X)
    (E : P → X → Prop) (w : P → ℝ) (c : ℝ)
    (hevent : ∀ p, c < μ.event (E p))
    (hw : ∀ p, 0 ≤ w p) (hwpos : ∃ p, 0 < w p) :
    ∃ x, c * (∑ p, w p) < score E w x := by
  apply μ.exists_gt_of_expectation_gt
  calc
    c * (∑ p, w p) = ∑ p, w p * c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      exact mul_comm _ _
    _ < ∑ p, w p * μ.event (E p) := by
      apply Finset.sum_lt_sum
      · intro p _
        exact mul_le_mul_of_nonneg_left (hevent p).le (hw p)
      · obtain ⟨p, hp⟩ := hwpos
        exact ⟨p, Finset.mem_univ p, mul_lt_mul_of_pos_left (hevent p) hp⟩
    _ = μ.expectation (score E w) := weighted_sum_identity μ E w

/-- The usual weighted inequality, with an element witnessing the upper
bound and hence also valid with a maximum over all elements. -/
theorem exists_weighted_witness_div (μ : Huppert.Distribution X)
    (E : P → X → Prop) (w : P → ℝ) (c : ℝ) (hc : 0 < c)
    (hevent : ∀ p, c < μ.event (E p))
    (hw : ∀ p, 0 ≤ w p) (hwpos : ∃ p, 0 < w p) :
    ∃ x, (∑ p, w p) < score E w x / c := by
  obtain ⟨x, hx⟩ := exists_weighted_witness μ E w c hevent hw hwpos
  exact ⟨x, (lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using hx)⟩

end Huppert.Distribution
