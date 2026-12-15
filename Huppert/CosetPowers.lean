import Huppert.Divisibility
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.ModEq
import Lean.Elab.Tactic.Omega

namespace Huppert

/-- A positive simultaneous exponent: it fixes a coset of order m and kills
an automorphism whose order divides r. -/
theorem exists_coset_power_exponent (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hcop : m.Coprime r) :
    ∃ e : ℕ, 0 < e ∧ Nat.ModEq m e 1 ∧ r ∣ e := by
  obtain ⟨e, he, her⟩ := Nat.chineseRemainder hcop 1 0
  refine ⟨e + m * r, ?_, ?_, ?_⟩
  · have hmul := Nat.mul_pos hm hr
    omega
  · have hz : Nat.ModEq m (m * r) 0 := (dvd_mul_right m r).modEq_zero_nat
    simpa only [add_zero] using he.add hz
  · exact dvd_add (Nat.modEq_zero_iff_dvd.mp her) (dvd_mul_left r m)

variable {G : Type*} [Group G]

/-- The membership expression for xK agrees with equality in the quotient. -/
theorem mem_coset_iff_quotient_eq (K : Subgroup G) [K.Normal] (x g : G) :
    x⁻¹ * g ∈ K ↔ QuotientGroup.mk' K g = QuotientGroup.mk' K x := by
  change x⁻¹ * g ∈ K ↔ (g : G ⧸ K) = (x : G ⧸ K)
  exact QuotientGroup.eq.symm.trans eq_comm

/-- Exponent congruence modulo the order of xK keeps every element of xK
in the same coset after exponentiation. -/
theorem pow_mem_coset (K : Subgroup G) [K.Normal] (x u : G) (e : ℕ)
    (hu : x⁻¹ * u ∈ K)
    (he : Nat.ModEq (orderOf (QuotientGroup.mk' K x)) e 1) :
    x⁻¹ * u ^ e ∈ K := by
  apply (mem_coset_iff_quotient_eq K x (u ^ e)).mpr
  rw [map_pow, (mem_coset_iff_quotient_eq K x u).mp hu]
  simpa only [pow_one] using (pow_eq_pow_iff_modEq.mpr he :
    (QuotientGroup.mk' K x) ^ e = (QuotientGroup.mk' K x) ^ 1)

/-- Any class-size prime detected at a power was already detected before
the power. This is the event monotonicity required by all mass transfers. -/
theorem class_prime_of_power {q : ℕ} (u : G) (e : ℕ)
    (hq : q ∣ classSize (u ^ e)) : q ∣ classSize u :=
  hq.trans (classSize_pow_dvd u e)

end Huppert
