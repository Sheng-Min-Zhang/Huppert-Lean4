import Huppert.MassTransfer
import Huppert.Mixing

namespace Huppert.Distribution
open Finset
variable {X : Type*} [Fintype X] [Nonempty X]

noncomputable def uniform : Huppert.Distribution X where
  mass _ := 1 / (Fintype.card X : ℝ)
  nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card X : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hn]

theorem uniform_mass_pos (x : X) : 0 < (uniform : Huppert.Distribution X).mass x := by
  exact div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)

theorem uniform_event (E : X → Prop) [DecidablePred E] :
    (uniform : Huppert.Distribution X).event E =
      ((Finset.univ.filter E).card : ℝ) / Fintype.card X := by
  classical
  simp only [event, uniform, ← Finset.sum_filter]
  simp [div_eq_mul_inv]

/-- Use monotone pairs to obtain strict bounds from the uniform distribution. -/
theorem strictify_uniform {P : Type*} (E : P → X → Prop)
    (s : Finset P) (c : P → ℝ)
    (hbound : ∀ p ∈ s, c p ≤ (uniform : Huppert.Distribution X).event (E p))
    (hpairs : ∀ p ∈ s, (uniform : Huppert.Distribution X).event (E p) = c p →
      ∃ u v, E p u ∧ ¬ E p v ∧ ∀ q, E q v → E q u) :
    ∃ ν : Huppert.Distribution X, ∀ p ∈ s, c p < ν.event (E p) := by
  obtain ⟨ν, _, _, hν⟩ := exists_strict_event_distribution uniform E s c
    uniform_mass_pos hbound hpairs
  exact ⟨ν, hν⟩

/-- A uniformly averaged bounded function is strictly below its bound if it
is strictly below at even one point. The manuscript uses the identity. -/
theorem uniform_expectation_lt (f : X → ℝ) (b : ℝ)
    (h : ∀ x, f x ≤ b) (hstrict : ∃ x, f x < b) :
    (uniform : Huppert.Distribution X).expectation f < b := by
  obtain ⟨x, hx⟩ := hstrict
  exact expectation_lt uniform f b h ⟨x, uniform_mass_pos x, hx⟩

end Huppert.Distribution
