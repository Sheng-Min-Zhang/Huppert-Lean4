import Huppert.SemilinearActionResidue
import Huppert.SemilinearScalarKernel
import Huppert.PrimeModuli
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Exact orders of the actual odd-prime residue multipliers

The multiplier here is the one constructed from Frobenius and the actual
semilinear model. On a q-subgroup disjoint from the scalar kernel, its image
has exactly the original subgroup order. It kills every subgroup of order
coprime to q. The final theorem chooses the required prime modulus from the
extension degree, without any finite-group enumeration.
-/

namespace Huppert.SemilinearOddMultiplier

open SemilinearAction SemilinearActionResidue

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {ell : ℕ} (hm : ell ∣ Nat.card E - 1)

theorem baseUnit_order {q v : ℕ}
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v) :
    orderOf (baseUnit K E hm) = q ^ v := by
  rw [← orderOf_units, baseUnit_val]
  exact horder

theorem galoisMultiplier_range_card {q v : ℕ}
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v) :
    Nat.card (galoisMultiplier K E hm).range = q ^ v := by
  exact (FiniteFieldMultiplier.multiplier_range_card K E
    (baseUnit K E hm) (baseUnit_order_dvd K E hm)).trans
      (baseUnit_order K E hm horder)

theorem galoisMultiplier_kernel_card {q v n0 : ℕ} (hq : q.Prime)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v) :
    Nat.card (galoisMultiplier K E hm).ker = n0 :=
  FiniteFieldMultiplier.multiplier_kernel_card K E
    (baseUnit K E hm) (baseUnit_order_dvd K E hm) hq hdegree
      (baseUnit_order K E hm horder)

variable {H : Type*} [Group H] (beta : H →* GroupModel K E)

/-- This is the image of the actual residue multiplier, not an unrelated
homomorphism with the same target. -/
theorem multiplier_image_card_eq_galois_image {q v n0 : ℕ} (hq : q.Prime)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (hcop : q.Coprime n0) (P : Subgroup H) (hP : IsPGroup q P) :
    Nat.card (P.map (multiplier K E hm beta)) =
      Nat.card (P.map (galoisPart K E beta)) := by
  have h := FiniteFieldMultiplier.multiplier_image_card_on_pgroup K E
    (baseUnit K E hm) (baseUnit_order_dvd K E hm) hq hdegree
      (baseUnit_order K E hm horder) hcop (P.map (galoisPart K E beta))
      (hP.map (galoisPart K E beta))
  change Nat.card ((P.map (galoisPart K E beta)).map
    (galoisMultiplier K E hm)) = _ at h
  simpa only [Subgroup.map_map, multiplier] using h

theorem multiplier_image_card_of_scalar_free {q v n0 : ℕ} (hq : q.Prime)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (hcop : q.Coprime n0) (P : Subgroup H) (hP : IsPGroup q P)
    (hker : P ⊓ (galoisPart K E beta).ker = ⊥) :
    Nat.card (P.map (multiplier K E hm beta)) = Nat.card P :=
  (multiplier_image_card_eq_galois_image K E hm beta hq hdegree horder hcop P hP).trans
    (SemilinearScalarKernel.galois_image_card_of_inf_kernel_bot K E beta P hker)

/-- Prime-to-q subgroups are killed by the actual local multiplier. -/
theorem coprime_subgroup_le_multiplier_kernel {q v : ℕ}
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (J : Subgroup H) (hcop : (Nat.card J).Coprime q) :
    J ≤ (multiplier K E hm beta).ker := by
  have hcopImage : (Nat.card (J.map (galoisPart K E beta))).Coprime q :=
    hcop.coprime_dvd_left (Subgroup.card_map_dvd J (galoisPart K E beta))
  have hkill := FiniteFieldMultiplier.coprime_subgroup_le_multiplier_kernel K E
    (baseUnit K E hm) (baseUnit_order_dvd K E hm)
      (baseUnit_order K E hm horder) (J.map (galoisPart K E beta)) hcopImage
  intro g hg
  exact hkill (Subgroup.mem_map.mpr ⟨g, hg, rfl⟩)

/-- Separate the full q-part of the true extension degree and select a
prime modulus that realizes exactly that multiplicative order. -/
theorem exists_modulus_of_odd_prime_dvd_degree {q : ℕ} (hq : q.Prime)
    (hodd : Odd q) (hqdegree : q ∣ Module.finrank K E) :
    ∃ v n0 ell : ℕ, 0 < v ∧ Module.finrank K E = q ^ v * n0 ∧
      q.Coprime n0 ∧ ell.Prime ∧ Odd ell ∧ q < ell ∧
      orderOf (Fintype.card K : ZMod ell) = q ^ v ∧ ell ∣ Nat.card E - 1 := by
  obtain ⟨v, n0, hnot, hdegree⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 0 < Module.finrank K E from Module.finrank_pos).ne' q hq.ne_one
  have hv : 0 < v := by
    by_contra h
    have hz : v = 0 := by omega
    have heq : Module.finrank K E = n0 := by simpa only [hz, pow_zero, one_mul] using hdegree
    exact hnot (heq ▸ hqdegree)
  have hdiv : q ^ v ∣ Module.finrank K E := ⟨n0, hdegree⟩
  have hbase : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨ell, hell, hello, hqlt, _, horder, hellDiv⟩ :=
    PrimeModuli.exists_prime_modulus hbase hq hodd hv hdiv
  have hcard : Nat.card E = Fintype.card K ^ Module.finrank K E := by
    classical
    letI : Fintype E := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]
  refine ⟨v, n0, ell, hv, hdegree, hq.coprime_iff_not_dvd.mpr hnot,
    hell, hello, hqlt, horder, ?_⟩
  rwa [hcard]

/-- A nontrivial scalar-free q-subgroup has a residue multiplier image of
exact positive q-power order, while every prime-to-q subgroup is killed. -/
theorem exists_multiplier_of_odd_scalar_free [Finite H] {q : ℕ}
    (hq : q.Prime) (hodd : Odd q) (P : Subgroup H) (hP : IsPGroup q P)
    (hne : P ≠ ⊥) (hker : P ⊓ (galoisPart K E beta).ker = ⊥) :
    ∃ ell : ℕ, ell.Prime ∧ Odd ell ∧ q < ell ∧
      ∃ hm : ell ∣ Nat.card E - 1, ∃ a : ℕ, 0 < a ∧ Nat.card P = q ^ a ∧
        Nat.card (P.map (multiplier K E hm beta)) = q ^ a ∧
        ∀ J : Subgroup H, (Nat.card J).Coprime q → J ≤ (multiplier K E hm beta).ker := by
  obtain ⟨a, ha, hcard, _, hqdegree⟩ :=
    SemilinearScalarKernel.galois_image_positive_prime_power K E beta hq P hP hne hker
  obtain ⟨v, n0, ell, _, hdegree, hcop, hell, hello, hqlt, horder, hm⟩ :=
    exists_modulus_of_odd_prime_dvd_degree K E hq hodd hqdegree
  refine ⟨ell, hell, hello, hqlt, hm, a, ha, hcard, ?_, ?_⟩
  · exact (multiplier_image_card_of_scalar_free K E hm beta hq hdegree horder
      hcop P hP hker).trans hcard
  · intro J hJ
    exact coprime_subgroup_le_multiplier_kernel K E hm beta horder J hJ

end Huppert.SemilinearOddMultiplier
