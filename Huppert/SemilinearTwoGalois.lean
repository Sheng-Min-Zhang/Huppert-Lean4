import Huppert.FiniteFieldMultiplier

/-!
# The unique involution in the actual finite-field Galois group

Frobenius has order equal to the extension degree. The unique possible
element of order two is its half-degree power, and every subgroup of even
order contains that actual automorphism.
-/

namespace Huppert.SemilinearTwoGalois

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]

theorem half_frobenius_order (heven : 2 ∣ Module.finrank K E) :
    orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
      (Module.finrank K E / 2)) = 2 := by
  have hpos : orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K E) ≠ 0 := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact Module.finrank_pos.ne'
  have hdiv : 2 ∣ orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K E) := by
    rwa [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  simpa only [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using
    orderOf_pow_orderOf_div hpos hdiv

/-- Uniqueness proved using the bounded exponent of an actual Frobenius
power; it does not assume a classification or enumerate automorphisms. -/
theorem eq_half_frobenius_of_order_two (s : Gal(E/K)) (hs : orderOf s = 2) :
    s = FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
      (Module.finrank K E / 2) := by
  obtain ⟨k, hk⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  change FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ (k : ℕ) = s at hk
  have hkpos : 0 < (k : ℕ) := by
    by_contra h
    have hkzero : (k : ℕ) = 0 := by omega
    rw [hkzero, pow_zero] at hk
    have hone : orderOf s = 1 := orderOf_eq_one_iff.mpr hk.symm
    omega
  have hsquare : s ^ 2 = 1 := by
    rw [← hs]
    exact pow_orderOf_eq_one s
  have hdiv : Module.finrank K E ∣ 2 * (k : ℕ) := by
    have hpow : FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
        (2 * (k : ℕ)) = 1 := by
      rw [Nat.mul_comm 2 (k : ℕ), pow_mul, hk]
      exact hsquare
    simpa only [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using
      orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨d, hd⟩ := hdiv
  have hdlt : d < 2 := by
    have hmul : Module.finrank K E * d < Module.finrank K E * 2 := by
      calc
        Module.finrank K E * d = 2 * (k : ℕ) := hd.symm
        _ < Module.finrank K E * 2 := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdne : d ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hd
    omega
  have hdone : d = 1 := by omega
  have hkhalf : (k : ℕ) = Module.finrank K E / 2 := by
    rw [hdone, mul_one] at hd
    omega
  rw [← hk, hkhalf]

theorem two_dvd_degree_of_even_subgroup (P : Subgroup Gal(E/K))
    (hP : 2 ∣ Nat.card P) : 2 ∣ Module.finrank K E := by
  rw [← FiniteFieldMultiplier.galois_card K E]
  exact dvd_trans hP P.card_subgroup_dvd_card

/-- Every even-order Galois subgroup contains the same concrete
half-degree Frobenius automorphism. -/
theorem half_frobenius_mem_of_even_subgroup (P : Subgroup Gal(E/K))
    (hP : 2 ∣ Nat.card P) :
    FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
      (Module.finrank K E / 2) ∈ P := by
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 hP
  have hs' : orderOf (s : Gal(E/K)) = 2 := (Subgroup.orderOf_coe s).trans hs
  rw [← eq_half_frobenius_of_order_two K E (s : Gal(E/K)) hs']
  exact s.property

end Huppert.SemilinearTwoGalois
