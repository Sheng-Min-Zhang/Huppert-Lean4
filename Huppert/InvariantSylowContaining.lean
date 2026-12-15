import Huppert.InvariantSylowActions
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Set.Finite.Lemmas
import Lean.Elab.Tactic.Omega

/-!
# Invariant Sylow subgroups containing an invariant prime subgroup

Choose an invariant p-subgroup of greatest order containing the prescribed
subgroup. If it is not Sylow, its normalizer has a strictly larger p-part.
An invariant Sylow subgroup of that normalizer then gives a larger candidate.
This avoids quotient actions and uses only symbolic finite existence.
-/

namespace Huppert.InvariantSylow

open scoped Pointwise

variable {A N : Type*} [Group A] [Group N] [Finite N]
variable [MulDistribMulAction A N] {p q : ℕ}

/-- Under an action of a q-group on a finite q'-group, every invariant
p-subgroup is contained in an invariant Sylow p-subgroup. -/
theorem exists_invariant_sylow_containing
    (hp : p.Prime) (hq : q.Prime) (hA : IsPGroup q A)
    (hnot : ¬ q ∣ Nat.card N) (P0 : Subgroup N) (hP0 : IsPGroup p P0)
    (hP0inv : ∀ a : A, a • P0 = P0) :
    ∃ R : Sylow p N, P0 ≤ R.toSubgroup ∧ ∀ a : A, a • R = R := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Finite (Subgroup N) :=
    Finite.of_injective (fun D : Subgroup N => (D : Set N)) SetLike.coe_injective
  let good : Set (Subgroup N) :=
    {P | P0 ≤ P ∧ IsPGroup p P ∧ ∀ a : A, a • P = P}
  have hgood : good.Nonempty := ⟨P0, le_rfl, hP0, hP0inv⟩
  obtain ⟨P, hP, hmax⟩ := Set.exists_max_image good (fun P : Subgroup N => Nat.card P)
    (Set.toFinite good) hgood
  obtain ⟨R, hPR⟩ := hP.2.1.exists_le_sylow
  by_cases heq : P = R.toSubgroup
  · refine ⟨R, ?_, ?_⟩
    · exact heq ▸ hP.1
    · intro a
      apply Sylow.ext
      change a • R.toSubgroup = R.toSubgroup
      simpa only [heq] using hP.2.2 a
  · exfalso
    obtain ⟨n, hn⟩ := hP.2.1.exists_card_eq
    obtain ⟨r, hr⟩ := R.isPGroup'.exists_card_eq
    have hcardlt : Nat.card P < Nat.card R := by
      by_contra h
      exact heq (Subgroup.eq_of_le_of_card_ge hPR (Nat.le_of_not_gt h))
    have hnlt : n < r := by
      rw [hn, hr] at hcardlt
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hcardlt
    have hdvd : p ^ (n + 1) ∣ Nat.card N := by
      have hpowdvd : p ^ (n + 1) ∣ p ^ r := pow_dvd_pow p (by omega)
      rw [← hr] at hpowdvd
      exact hpowdvd.trans R.toSubgroup.card_subgroup_dvd_card
    let D : Subgroup N := Subgroup.normalizer (P : Set N)
    have hDinv : ∀ a : A, a • D = D := normalizer_invariant P hP.2.2
    letI : MulDistribMulAction A D := restrictedAction D hDinv
    have hnotD : ¬ q ∣ Nat.card D := fun h => hnot (h.trans D.card_subgroup_dvd_card)
    obtain ⟨S, hS⟩ := exists_invariant_sylow_of_prime_not_dvd_card hp hq hA hnotD
    have hPsub : IsPGroup p (P.subgroupOf D) := hP.2.1.comap_subtype
    letI : (P.subgroupOf D).Normal := Subgroup.normal_in_normalizer
    have hPS : P.subgroupOf D ≤ S.toSubgroup := hPsub.le_sylow_of_normal S
    let T : Subgroup N := S.toSubgroup.map D.subtype
    have hPT : P ≤ T := by
      intro x hx
      exact Subgroup.mem_map.mpr
        ⟨⟨x, Subgroup.le_normalizer hx⟩, hPS hx, rfl⟩
    have hTp : IsPGroup p T := S.isPGroup'.map D.subtype
    have hTinv : ∀ a : A, a • T = T := by
      apply invariant_of_smul_mem T
      intro a x hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      have hSsub : ∀ b : A, b • S.toSubgroup = S.toSubgroup :=
        fun b => congrArg Sylow.toSubgroup (hS b)
      have hay : a • y ∈ S.toSubgroup := smul_mem_of_invariant S.toSubgroup hSsub a hy
      have hmem := Subgroup.mem_map_of_mem D.subtype hay
      change a • (y : N) ∈ T at hmem
      exact hmem
    have hTmax : Nat.card T ≤ Nat.card P := hmax T ⟨hP.1.trans hPT, hTp, hTinv⟩
    have hTcard : Nat.card T = Nat.card S := Subgroup.card_subtype D S.toSubgroup
    have hdivD : p ^ (n + 1) ∣ Nat.card D := Sylow.prime_pow_dvd_card_normalizer hdvd hn
    have hdivS : p ^ (n + 1) ∣ Nat.card S := S.pow_dvd_card_of_pow_dvd_card hdivD
    have hleS : p ^ (n + 1) ≤ Nat.card S := Nat.le_of_dvd Nat.card_pos hdivS
    have hle : p ^ (n + 1) ≤ p ^ n := by
      rw [hTcard, hn] at hTmax
      exact hleS.trans hTmax
    have hlt : p ^ n < p ^ (n + 1) := by
      rw [pow_succ]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos n)
    exact (not_le_of_gt hlt) hle

end Huppert.InvariantSylow
