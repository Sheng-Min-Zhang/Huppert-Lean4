import Huppert.SemilinearActionResidue
import Mathlib.Data.ZMod.Units

/-!
# Central prime-order scalars force trivial reduced multipliers

Reduction of a Galois multiplier is compatible with reduction of its
modulus. In a semilinear model of the current representation, a central
fixed-point-free element of prime order therefore forces every multiplier
to be one modulo that prime.
-/

namespace Huppert.SemilinearColorMultipliers

open SemilinearAction SemilinearActionResidue

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]

theorem galoisMultiplier_frobenius {m : ℕ} (hm : m ∣ Nat.card E - 1) :
    galoisMultiplier K E hm (FiniteField.frobeniusAlgEquivOfAlgebraic K E) =
      baseUnit K E hm :=
  FiniteFieldMultiplier.multiplier_frobenius K E _ _

theorem galoisMultiplier_reduction {d m : ℕ} (hd : d ∣ m)
    (hm : m ∣ Nat.card E - 1) :
    (ZMod.unitsMap hd).comp (galoisMultiplier K E hm) =
      galoisMultiplier K E (dvd_trans hd hm) := by
  apply (MonoidHom.eq_iff_eq_on_generator
    (FiniteFieldMultiplier.mem_zpowers_frobenius K E) _ _).mpr
  change ZMod.unitsMap hd (galoisMultiplier K E hm
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E)) = _
  rw [galoisMultiplier_frobenius, galoisMultiplier_frobenius]
  apply Units.ext
  change (ZMod.castHom hd (ZMod d)) (baseUnit K E hm : ZMod m) = _
  rw [baseUnit_val, map_natCast, baseUnit_val]

variable {H W : Type*} [Group H] [Finite H] [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} (model : Model K E rho)
variable (z : H) (hz : (orderOf z).Prime)
variable (hfixed : ∀ w : W, rho z w = w → w = 0)
variable (hcentral : ∀ g : H, Commute g z)

include model hz hfixed hcentral

omit [Fintype K] [Finite E] in
theorem central_order_dvd_field_card_sub_one : orderOf z ∣ Nat.card E - 1 := by
  have hscalar := (model.central_prime_scalar K E z hz hfixed hcentral).2.1
  have horder : orderOf (coefficient K E model.hom z) = orderOf z := by
    rw [← orderOf_units]
    exact hscalar
  rw [← Nat.card_units E, ← horder]
  exact orderOf_dvd_natCard _

/-- The full Galois multiplier reduces to one modulo the central scalar's
prime order. The result is on the actual acting group of the model. -/
theorem multiplier_mod_central_order (hdiv : orderOf z ∣ Nat.card E - 1) (g : H) :
    multiplier K E hdiv model.hom g = 1 := by
  obtain ⟨_, hscalar, hinvariant⟩ := model.central_prime_scalar K E z hz hfixed hcentral
  let a := coefficient K E model.hom z
  have horder : orderOf a = orderOf z := by
    rw [← orderOf_units]
    exact hscalar
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective
    ((galoisPart K E model.hom) g)
  change FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ (k : ℕ) =
    (galoisPart K E model.hom) g at hk
  have hpow : a ^ (Fintype.card K ^ (k : ℕ)) = a ^ (1 : ℕ) := by
    apply Units.ext
    change (a : E) ^ (Fintype.card K ^ (k : ℕ)) = (a : E) ^ (1 : ℕ)
    rw [pow_one, ← FiniteFieldGaloisCoordinates.frobenius_pow_apply K E,
      hk]
    exact hinvariant g
  have hcongr : Fintype.card K ^ (k : ℕ) ≡ 1 [MOD orderOf z] := by
    rw [← horder]
    exact (pow_eq_pow_iff_modEq).mp hpow
  have hcast := (ZMod.natCast_eq_natCast_iff
    (Fintype.card K ^ (k : ℕ)) 1 (orderOf z)).mpr hcongr
  apply Units.ext
  change (galoisMultiplier K E hdiv ((galoisPart K E model.hom) g) : ZMod (orderOf z)) = 1
  rw [← hk, galoisMultiplier_frobenius_pow]
  simpa only [Nat.cast_pow, Nat.cast_one] using hcast

/-- The same constraint for a larger modulus divisible by the prime. -/
theorem reduced_multiplier_eq_one {m : ℕ} (hm : m ∣ Nat.card E - 1)
    (hb : orderOf z ∣ m) (g : H) :
    ZMod.unitsMap hb (multiplier K E hm model.hom g) = 1 := by
  have h := congrArg (fun f : Gal(E/K) →* (ZMod (orderOf z))ˣ =>
    f ((galoisPart K E model.hom) g)) (galoisMultiplier_reduction K E hb hm)
  change ZMod.unitsMap hb (multiplier K E hm model.hom g) =
    multiplier K E (dvd_trans hb hm) model.hom g at h
  exact h.trans (multiplier_mod_central_order K E model z hz hfixed hcentral _ g)

end Huppert.SemilinearColorMultipliers
