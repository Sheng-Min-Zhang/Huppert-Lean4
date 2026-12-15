import Huppert.AffineSemidirect
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.PGroup

/-!
# Prime-power affine groups used in the semilinear colouring step

The units congruent to one modulo p inside ZMod (p^(k+1)) form a group of
order p^k. An actual affine subgroup with all multipliers in that group is
a p-group. In particular every affine subgroup over ZMod (2^(k+1)) is a
2-group. These are symbolic cardinality proofs, not enumerations.
-/

namespace Huppert.SemilinearPrimePowerAffine

open AffineDichotomy AffineSemidirect

variable (p k : ℕ) [Fact p.Prime]

/-- Reduction of units from the prime-power ring to its residue field. -/
def reduction : (ZMod (p ^ (k + 1)))ˣ →* (ZMod p)ˣ :=
  ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero k))

theorem reduction_surjective : Function.Surjective (reduction p k) := by
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.unitsMap_surjective _

/-- The principal-unit subgroup has precisely p^k elements. -/
theorem principalUnits_card : Nat.card (reduction p k).ker = p ^ k := by
  classical
  have hp : p.Prime := Fact.out
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hrange : (reduction p k).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (reduction_surjective p k)
  have hsource : Nat.card (ZMod (p ^ (k + 1)))ˣ = p ^ k * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  have htarget : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have h := (reduction p k).ker.index_mul_card
  rw [Subgroup.index_ker, hrange, Subgroup.card_top, htarget, hsource,
    mul_comm (p ^ k) (p - 1)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) h

theorem principalUnits_isPGroup : IsPGroup p (reduction p k).ker :=
  IsPGroup.of_card (principalUnits_card p k)

/-- The concrete affine permutations whose multipliers are one modulo p. -/
noncomputable def congruenceSubgroup : Subgroup (affineGroup (ZMod (p ^ (k + 1)))) :=
  (reduction p k).ker.comap (multiplier (R := ZMod (p ^ (k + 1))))

/-- The result applies to every actual affine subgroup, with its multiplier
condition expressed directly on its elements. -/
theorem isPGroup_of_multiplier_congruent_one
    (L : Subgroup (affineGroup (ZMod (p ^ (k + 1)))))
    (hL : ∀ a : L, reduction p k (multiplier (a : affineGroup (ZMod (p ^ (k + 1))))) = 1) :
    IsPGroup p L := by
  classical
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hle : (multiplierOn L).range ≤ (reduction p k).ker := by
    rintro d ⟨a, rfl⟩
    exact hL a
  have hmult : IsPGroup p (multiplierOn L).range :=
    (principalUnits_isPGroup p k).to_le hle
  obtain ⟨n, hn⟩ := hmult.exists_card_eq
  have hadd : Nat.card (Multiplicative (ZMod (p ^ (k + 1)))) = p ^ (k + 1) := by
    change Nat.card (ZMod (p ^ (k + 1))) = p ^ (k + 1)
    exact Nat.card_zmod _
  have hcard : Nat.card (AffineProduct L) = p ^ (k + 1 + n) := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hadd, hn]
    exact (pow_add p (k + 1) n).symm
  exact (IsPGroup.of_card hcard).of_injective (coordinates L) (coordinates_injective L)

theorem congruenceSubgroup_isPGroup : IsPGroup p (congruenceSubgroup p k) :=
  isPGroup_of_multiplier_congruent_one p k (congruenceSubgroup p k) fun a => a.property

/-- Every unit modulo 2 reduces to the identity, so no multiplier restriction
is needed for affine groups over a power of two. -/
theorem affine_two_power_isPGroup (k : ℕ)
    (L : Subgroup (affineGroup (ZMod (2 ^ (k + 1))))) : IsPGroup 2 L := by
  apply isPGroup_of_multiplier_congruent_one 2 k L
  intro a
  exact Subsingleton.elim _ _

end Huppert.SemilinearPrimePowerAffine
