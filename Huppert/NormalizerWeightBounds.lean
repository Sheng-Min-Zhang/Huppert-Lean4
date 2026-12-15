import Huppert.NormalizerUniform

/-!
# Two large normalizer indices rule out the extremal derived count

Indices at least six and three contribute 5/6 and 2/3. All remaining
derived primes contribute at least 1/2. The resulting sum reaches sigma
at the proposed boundary, contradicting the strict uniform upper bound.
-/

namespace Huppert

open Finset

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
/-- A positive integer lower bound for the index gives the corresponding
lower bound for its normalizer weight. -/
theorem normalizer_weight_ge_of_index_ge (p r : ℕ) (hr : 0 < r)
    (hindex : r ≤ sylowNormalizerIndex p G) :
    1 - 1 / (r : ℝ) ≤ 1 - 1 / (sylowNormalizerIndex p G : ℝ) := by
  have hinv := one_div_le_one_div_of_le
    (Nat.cast_pos.mpr hr : (0 : ℝ) < r) (Nat.cast_le.mpr hindex)
  linarith

omit [Fintype G] in
/-- The six/three configuration increases the half-per-prime baseline
by one half. -/
theorem sum_normalizer_weights_ge_of_six_three
    (eta : Finset ℕ) (p₁ p₂ : ℕ) (hp₁ : p₁ ∈ eta) (hp₂ : p₂ ∈ eta)
    (hne : p₁ ≠ p₂) (hsix : 6 ≤ sylowNormalizerIndex p₁ G)
    (hthree : 3 ≤ sylowNormalizerIndex p₂ G)
    (htwo : ∀ p ∈ eta, 2 ≤ sylowNormalizerIndex p G) :
    ((eta.card : ℝ) + 1) / 2 ≤
      ∑ p ∈ eta, (1 - 1 / (sylowNormalizerIndex p G : ℝ)) := by
  classical
  let b : ℕ → ℝ := fun p => (1 / 2 : ℝ) +
    (if p = p₁ then 1 / 3 else 0) + (if p = p₂ then 1 / 6 else 0)
  have hb : ∀ p ∈ eta, b p ≤ 1 - 1 / (sylowNormalizerIndex p G : ℝ) := by
    intro p hp
    by_cases h₁ : p = p₁
    · subst p
      have h := normalizer_weight_ge_of_index_ge (G := G) p₁ 6 (by omega) hsix
      simp only [b, if_neg hne]
      norm_num at h ⊢
      exact h
    · by_cases h₂ : p = p₂
      · subst p
        have h := normalizer_weight_ge_of_index_ge (G := G) p₂ 3 (by omega) hthree
        simp only [b, if_neg h₁]
        norm_num at h ⊢
        exact h
      · have h := normalizer_weight_ge_of_index_ge (G := G) p 2 (by omega) (htwo p hp)
        simp only [b, if_neg h₁, if_neg h₂, add_zero]
        norm_num at h
        simpa only [one_div] using h
  have hsum : (∑ p ∈ eta, b p) ≤
      ∑ p ∈ eta, (1 - 1 / (sylowNormalizerIndex p G : ℝ)) :=
    Finset.sum_le_sum hb
  have hbSum : (∑ p ∈ eta, b p) = (eta.card : ℝ) / 2 + 1 / 3 + 1 / 6 := by
    simp [b, Finset.sum_add_distrib, hp₁, hp₂, div_eq_mul_inv]
  rw [hbSum] at hsum
  linarith

/-- Two distinct derived primes with indices at least six and three
exclude the equality |pi(G')| + 1 = 2 sigma(G). -/
theorem derivedPrimes_extremal_eq_impossible_of_six_three
    (p₁ p₂ : ℕ) (hp₁ : p₁ ∈ derivedPrimes G) (hp₂ : p₂ ∈ derivedPrimes G)
    (hne : p₁ ≠ p₂) (hsix : 6 ≤ sylowNormalizerIndex p₁ G)
    (hthree : 3 ≤ sylowNormalizerIndex p₂ G) (hsigma : 0 < sigma G) :
    (derivedPrimes G).card + 1 ≠ 2 * sigma G := by
  intro heq
  have hlower := sum_normalizer_weights_ge_of_six_three
    (derivedPrimes G) p₁ p₂ hp₁ hp₂ hne hsix hthree (by
      intro p hp
      exact two_le_normalizerCentralizerIndex_of_dvd_commutator
        (Nat.prime_of_mem_primeFactors hp) (chosenSylow p G)
        (Nat.dvd_of_mem_primeFactors hp))
  have hupper := sum_normalizer_weights_lt_sigma (derivedPrimes G)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsigma
  have heqR : ((derivedPrimes G).card : ℝ) + 1 = 2 * (sigma G : ℝ) := by
    exact_mod_cast heq
  linarith

end Huppert
