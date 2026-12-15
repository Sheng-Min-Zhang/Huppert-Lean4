import Huppert.QuotientBridge
import Mathlib.GroupTheory.PGroup

/-!
# Prime divisors surviving a normal p-group kernel

The restriction of the quotient map to a subgroup has p-group kernel.
The cardinality formula therefore preserves every other prime divisor.
Applied to the derived subgroup, this proves the precise prime-set
inclusion needed for the final quotient argument.
-/

namespace Huppert

variable {G : Type*} [Group G] [Finite G] {p r : ℕ}

/-- Every prime other than p dividing a subgroup order survives its image
under quotienting by a normal p-subgroup. -/
theorem prime_dvd_card_map_of_normal_p_kernel
    (hp : p.Prime) (M K : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (hr : r.Prime) (hrp : r ≠ p) (hrK : r ∣ Nat.card K) :
    r ∣ Nat.card (K.map (QuotientGroup.mk' M)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hC : IsPGroup p (M.subgroupOf K) := hM.comap_subtype
  obtain ⟨k, hk⟩ := hC.exists_card_eq
  have hindex : (M.subgroupOf K).index =
      Nat.card (K.map (QuotientGroup.mk' M)) := by
    change M.relIndex K = _
    simpa only [QuotientGroup.ker_mk'] using
      (Subgroup.relIndex_ker K (QuotientGroup.mk' M))
  have hprod : Nat.card (M.subgroupOf K) *
      Nat.card (K.map (QuotientGroup.mk' M)) = Nat.card K := by
    rw [← hindex]
    exact (M.subgroupOf K).card_mul_index
  rw [← hprod] at hrK
  rcases hr.dvd_mul.mp hrK with hrC | hrimage
  · rw [hk] at hrC
    exact False.elim (hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp
      (hr.dvd_of_dvd_pow hrC)))
  · exact hrimage

/-- The derived-prime set loses at most the kernel prime on passage to
a quotient by a normal p-subgroup. -/
theorem derivedPrimes_erase_subset_quotient_of_normal_p_kernel
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M) :
    (derivedPrimes G).erase p ⊆ derivedPrimes (G ⧸ M) := by
  intro r hr
  obtain ⟨hrp, hrD⟩ := Finset.mem_erase.mp hr
  have hrprime := Nat.prime_of_mem_primeFactors hrD
  have hrimage := prime_dvd_card_map_of_normal_p_kernel hp M (commutator G) hM
    hrprime hrp (Nat.dvd_of_mem_primeFactors hrD)
  rw [commutator_map_eq_of_surjective (QuotientGroup.mk' M)
    (QuotientGroup.mk'_surjective M)] at hrimage
  exact (Nat.mem_primeFactors_of_ne_zero
    (Nat.card_pos (α := commutator (G ⧸ M))).ne').mpr ⟨hrprime, hrimage⟩

end Huppert
