import Huppert.CosetLemma
import Huppert.Divisibility
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Cardinality and derived-prime bridges to quotients

A quotient by a nontrivial subgroup has smaller cardinality.  Under a
surjective homomorphism the image of the derived subgroup is exactly the
derived subgroup, so its cardinality divides that of the source derived
subgroup.  This proves the actual prime-avoidance conditions needed when
passing to an epimorphic image.
-/

namespace Huppert

variable {G H : Type*} [Group G] [Group H]

/-- Quotienting a finite group by a nontrivial subgroup strictly lowers the
cardinality. Normality is unnecessary for this statement about cosets. -/
theorem quotient_card_lt_of_ne_bot [Finite G] (D : Subgroup G) (hD : D ≠ ⊥) :
    Nat.card (G ⧸ D) < Nat.card G := by
  have hcard : 1 < Nat.card D := D.one_lt_card_iff_ne_bot.mpr hD
  have hindex : 0 < D.index := Nat.pos_of_ne_zero D.index_ne_zero_of_finite
  calc
    Nat.card (G ⧸ D) = D.index := D.index_eq_card.symm
    _ = 1 * D.index := (one_mul D.index).symm
    _ < Nat.card D * D.index := Nat.mul_lt_mul_of_pos_right hcard hindex
    _ = Nat.card G := D.card_mul_index

/-- An epimorphism maps the source derived subgroup onto the target derived
subgroup. -/
theorem commutator_map_eq_of_surjective (φ : G →* H) (hφ : Function.Surjective φ) :
    (commutator G).map φ = commutator H := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hφ]
  rfl

/-- Derived-subgroup cardinality in an epimorphic image divides the source
derived-subgroup cardinality. -/
theorem derived_card_dvd_of_surjective (φ : G →* H) (hφ : Function.Surjective φ) :
    Nat.card (commutator H) ∣ Nat.card (commutator G) := by
  rw [← commutator_map_eq_of_surjective φ hφ]
  exact (commutator G).card_map_dvd φ

/-- A surjective image of a finite group acquires no new derived primes. -/
theorem derivedPrimes_surjective_subset [Finite G]
    (φ : G →* H) (hφ : Function.Surjective φ) :
    derivedPrimes H ⊆ derivedPrimes G := by
  exact Nat.primeFactors_mono (derived_card_dvd_of_surjective φ hφ)
    (Nat.card_pos (α := commutator G)).ne'

/-- Avoidance of a specified prime by the derived subgroup passes through
a surjective homomorphism. -/
theorem not_mem_derivedPrimes_of_surjective [Finite G]
    (φ : G →* H) (hφ : Function.Surjective φ) {p : ℕ}
    (hp : p ∉ derivedPrimes G) : p ∉ derivedPrimes H :=
  fun h => hp (derivedPrimes_surjective_subset φ hφ h)

/-- Finite sets of primes disjoint from the source derived primes remain
disjoint from the derived primes of an epimorphic image. -/
theorem disjoint_derivedPrimes_of_surjective [Finite G]
    (φ : G →* H) (hφ : Function.Surjective φ) (τ : Finset ℕ)
    (hτ : Disjoint τ (derivedPrimes G)) : Disjoint τ (derivedPrimes H) :=
  hτ.mono_right (derivedPrimes_surjective_subset φ hφ)

/-- Set version of the prime-disjointness bridge. -/
theorem disjoint_derivedPrimes_set_of_surjective [Finite G]
    (φ : G →* H) (hφ : Function.Surjective φ) (τ : Set ℕ)
    (hτ : Disjoint τ (↑(derivedPrimes G) : Set ℕ)) :
    Disjoint τ (↑(derivedPrimes H) : Set ℕ) := by
  apply hτ.mono_right
  intro p hp
  exact derivedPrimes_surjective_subset φ hφ hp

/-- The derived-prime inclusion for an actual normal quotient. -/
theorem derivedPrimes_quotient_subset [Finite G] (D : Subgroup G) [D.Normal] :
    derivedPrimes (G ⧸ D) ⊆ derivedPrimes G :=
  derivedPrimes_surjective_subset (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D)

/-- Prime-disjointness for an actual normal quotient. -/
theorem disjoint_derivedPrimes_quotient [Finite G] (D : Subgroup G) [D.Normal]
    (τ : Finset ℕ) (hτ : Disjoint τ (derivedPrimes G)) :
    Disjoint τ (derivedPrimes (G ⧸ D)) :=
  disjoint_derivedPrimes_of_surjective (QuotientGroup.mk' D)
    (QuotientGroup.mk'_surjective D) τ hτ

end Huppert
