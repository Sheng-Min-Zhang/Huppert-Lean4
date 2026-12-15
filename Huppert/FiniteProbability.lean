import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite probability arguments from the manuscript. No group-theoretic
assertion is assumed or hidden in this module. All sums are symbolic. -/
namespace Huppert

open Finset

structure Distribution (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Distribution

variable {X : Type*} [Fintype X]

def expectation (μ : Distribution X) (f : X → ℝ) : ℝ :=
  ∑ x, μ.mass x * f x

theorem expectation_le (μ : Distribution X) (f : X → ℝ) (b : ℝ)
    (h : ∀ x, f x ≤ b) : μ.expectation f ≤ b := by
  calc
    μ.expectation f ≤ ∑ x, μ.mass x * b :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)
    _ = b := by rw [← Finset.sum_mul, μ.total, one_mul]

theorem exists_gt_of_expectation_gt (μ : Distribution X) (f : X → ℝ) (b : ℝ)
    (h : b < μ.expectation f) : ∃ x, b < f x := by
  by_contra hn
  have hle : ∀ x, f x ≤ b := fun x => le_of_not_gt (fun hx => hn ⟨x, hx⟩)
  exact (not_lt_of_ge (μ.expectation_le f b hle)) h

end Distribution
end Huppert
