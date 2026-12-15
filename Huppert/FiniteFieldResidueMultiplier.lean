import Huppert.FiniteFieldMultiplier
import Huppert.PrimeModuli

/-!
# The prime-modulus Galois multiplier

This specializes the actual cyclic Galois homomorphism to the prime modulus
selected earlier. Frobenius maps to the residue of the characteristic; its
range and kernel have the exact orders used in the semilinear proof.
-/

namespace Huppert.FiniteFieldResidueMultiplier

variable {r q ell v n0 : ℕ} [Fact r.Prime] [Fact ell.Prime]
variable (E : Type*) [Field E] [Finite E] [Algebra (ZMod r) E]

theorem exists_multiplier (hq : q.Prime)
    (hdegree : Module.finrank (ZMod r) E = q ^ v * n0)
    (horder : orderOf (r : ZMod ell) = q ^ v) (hcop : q.Coprime n0) :
    ∃ f : Gal(E/ZMod r) →* (ZMod ell)ˣ,
      (f (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod r) E) : ZMod ell) = r ∧
      Nat.card f.range = q ^ v ∧ Nat.card f.ker = n0 ∧
      (∀ P : Subgroup Gal(E/ZMod r), IsPGroup q P →
        Function.Injective (f.comp P.subtype) ∧ Nat.card (P.map f) = Nat.card P) ∧
      (∀ J : Subgroup Gal(E/ZMod r), (Nat.card J).Coprime q → J ≤ f.ker) := by
  let u : (ZMod ell)ˣ := ZMod.unitOfCoprime r
    (PrimeModuli.base_coprime_modulus hq (Fact.out : ell.Prime) horder)
  have huval : (u : ZMod ell) = r := ZMod.coe_unitOfCoprime _ _
  have huorder : orderOf u = q ^ v := by
    rw [← orderOf_units, huval]
    exact horder
  have hud : orderOf u ∣ Module.finrank (ZMod r) E := by
    rw [huorder, hdegree]
    exact dvd_mul_right _ _
  let f := FiniteFieldMultiplier.multiplier (ZMod r) E u hud
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FiniteFieldMultiplier.multiplier_frobenius]
    exact huval
  · exact (FiniteFieldMultiplier.multiplier_range_card (ZMod r) E u hud).trans huorder
  · exact FiniteFieldMultiplier.multiplier_kernel_card (ZMod r) E u hud hq hdegree huorder
  · intro P hP
    exact ⟨FiniteFieldMultiplier.multiplier_injective_on_pgroup
      (ZMod r) E u hud hq hdegree huorder hcop P hP,
      FiniteFieldMultiplier.multiplier_image_card_on_pgroup
      (ZMod r) E u hud hq hdegree huorder hcop P hP⟩
  · intro J hJ
    exact FiniteFieldMultiplier.coprime_subgroup_le_multiplier_kernel
      (ZMod r) E u hud huorder J hJ

end Huppert.FiniteFieldResidueMultiplier
