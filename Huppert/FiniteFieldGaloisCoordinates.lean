import Huppert.FiniteFieldCoordinates

/-!
# Affine exponent coordinates for actual finite-field automorphisms

The generic power-map formula is here applied to actual Frobenius powers.
Every automorphism of the finite field over its base field is such a power,
so the affine law no longer needs a separate power-map hypothesis.
-/

namespace Huppert.FiniteFieldGaloisCoordinates

open FiniteFieldCoordinates

variable (K E : Type*) [Field K] [Fintype K] [Field E]
    [Algebra K E] [Finite E]
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

theorem frobenius_pow_apply (k : ℕ) (x : E) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ k) x =
      x ^ (Fintype.card K ^ k) := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

theorem fieldResidue_frobenius_pow (a : Eˣ) (k : ℕ)
    (x : NonzeroField (E := E)) :
    fieldResidue xi hxi hm
        (semilinearImage a (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ k).toRingEquiv x) =
      (Fintype.card K : ZMod m) ^ k * fieldResidue xi hxi hm x +
        residue xi hxi hm a := by
  simpa only [Nat.cast_pow] using
    fieldResidue_semilinear xi hxi hm a
      (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ k).toRingEquiv
      (Fintype.card K ^ k) (frobenius_pow_apply K E k) x

/-- One actual field automorphism has a single exponent, valid for every
scalar and every nonzero vector. -/
theorem fieldResidue_galois (s : Gal(E/K)) :
    ∃ k : Fin (Module.finrank K E), ∀ a : Eˣ, ∀ x : NonzeroField (E := E),
      fieldResidue xi hxi hm (semilinearImage a s.toRingEquiv x) =
        (Fintype.card K : ZMod m) ^ (k : ℕ) * fieldResidue xi hxi hm x +
          residue xi hxi hm a := by
  obtain ⟨k, hk⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  refine ⟨k, ?_⟩
  intro a x
  rw [← hk]
  exact fieldResidue_frobenius_pow K E xi hxi hm a k x

theorem field_order_eq_prime_power {r : ℕ} [Fact r.Prime]
    (L : Type*) [Field L] [Finite L] [Algebra (ZMod r) L] :
    Nat.card L = r ^ Module.finrank (ZMod r) L := by
  classical
  letI : Fintype L := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod r), ZMod.card]

end Huppert.FiniteFieldGaloisCoordinates
