import Huppert.LiuYangExceptionalTwo
import Huppert.CliffordInput
import Huppert.SylowCriterion

/-!
# The internal full-prime-support argument after Liu--Yang

The named literature input gives only the two exceptional isomorphisms.
The orbit-prime/Sylow conversion, central-prime reduction, exceptional
contradiction, and existence of a nonzero full-support vector are all
deduced here for the current representation.
-/

namespace Huppert.LinearClassification

variable {K M V : Type*} [Field K] [Group M] [AddCommGroup V] [Module K V]

/-- Stabilizer of a vector for the specified representation. -/
def vectorStabilizer (rho : Representation K M V) (v : V) : Subgroup M where
  carrier := {g | rho g v = v}
  one_mem' := by
    change rho 1 v = v
    rw [map_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    change rho (g * h) v = v
    rw [map_mul]
    change rho g (rho h v) = v
    rw [hh, hg]
  inv_mem' := by
    intro g hg
    change rho g⁻¹ v = v
    have h := congrArg (fun w => rho g⁻¹ w) hg
    have hi : rho g⁻¹ (rho g v) = v := by
      change (rho g⁻¹ * rho g) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    exact h.symm.trans hi

/-- Every prime divisor of the acting group divides the orbit length. -/
def FullPrimeSupport (rho : Representation K M V) (v : V) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ∣ (vectorStabilizer rho v).index

theorem prime_divisors_eq_of_full_support (rho : Representation K M V) (v : V)
    (hv : FullPrimeSupport rho v) {p : ℕ} (hp : p.Prime) :
    p ∣ (vectorStabilizer rho v).index ↔ p ∣ Nat.card M :=
  ⟨fun h => h.trans (vectorStabilizer rho v).index_dvd_card, hv p hp⟩

theorem sylow_ne_bot_of_prime_dvd_card [Finite M] {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card M) (P : Sylow p M) : P.toSubgroup ≠ ⊥ := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hbot
  have hindex := P.not_dvd_index
  change ¬ p ∣ P.toSubgroup.index at hindex
  rw [hbot, Subgroup.index_bot] at hindex
  exact hindex hd

theorem fixed_by_some_sylow_of_missing_prime [Finite M]
    (rho : Representation K M V) (v : V) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card M) (hnot : ¬ p ∣ (vectorStabilizer rho v).index) :
    FixedBySomeNontrivialSylow rho v := by
  classical
  letI : Fintype M := Fintype.ofFinite M
  obtain ⟨P, hP⟩ := (Huppert.not_dvd_index_iff_exists_sylow_le hp
    (vectorStabilizer rho v)).mp hnot
  exact ⟨p, hp, P, sylow_ne_bot_of_prime_dvd_card hp hd P, fun g hg => hP hg⟩

section Classification

variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) V]
variable (rho : Representation (ZMod r) M V)
variable [Finite M] [Finite V] [IsSolvable M] [Representation.IsIrreducible rho]

/-- The central element and abelian Sylow subgroups are manuscript data,
not part of the accepted classification result. -/
theorem exists_nonzero_full_support
    (hLiuYang : LiuYangQuotedInput r rho) (hfaithful : Function.Injective rho)
    (hquasi : IsQuasiPrimitive rho) (hnonsemi : ¬ IsSemilinear r rho)
    (z : M) (hz : z ∈ Subgroup.center M) (hzprime : (orderOf z).Prime)
    (hcomm : ∀ P : Sylow (orderOf z) M, ∀ a : M, a ∈ P →
      ∀ b : M, b ∈ P → a * b = b * a) :
    ∃ v : V, v ≠ 0 ∧ FullPrimeSupport rho v := by
  classical
  by_contra hnone
  have hcovered : ∀ v : V, FixedBySomeNontrivialSylow rho v := by
    intro v
    by_cases hv : v = 0
    · subst v
      letI : Fact (orderOf z).Prime := ⟨hzprime⟩
      let P : Sylow (orderOf z) M := Sylow.nonempty.some
      refine ⟨orderOf z, hzprime, P,
        sylow_ne_bot_of_prime_dvd_card hzprime (orderOf_dvd_natCard z) P, ?_⟩
      intro g _
      exact map_zero (rho g)
    · have hmissing : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card M ∧
          ¬ p ∣ (vectorStabilizer rho v).index := by
        by_contra h
        apply hnone
        refine ⟨v, hv, ?_⟩
        intro p hp hd
        by_contra hnot
        exact h ⟨p, hp, hd, hnot⟩
      obtain ⟨p, hp, hd, hnot⟩ := hmissing
      exact fixed_by_some_sylow_of_missing_prime rho v hp hd hnot
  have hexception := hLiuYang inferInstance inferInstance inferInstance hfaithful
    inferInstance hquasi hcovered hnonsemi
  have htwo := exceptional_central_prime_order_eq_two hexception z hz hzprime
  rw [htwo] at hcomm
  exact not_exceptional_of_sylow_two_commute hcomm hexception

/-- The primitive version still lists the separate standard Clifford
input, with the primitive-to-quasiprimitive deduction checked internally. -/
theorem exists_nonzero_full_support_of_primitive [Nontrivial V]
    (hLiuYang : LiuYangQuotedInput r rho)
    (hClifford : CliffordHomogeneousDecompositionInput rho)
    (hfaithful : Function.Injective rho)
    (hprimitive : RepresentationBlocks.IsPrimitive rho) (hnonsemi : ¬ IsSemilinear r rho)
    (z : M) (hz : z ∈ Subgroup.center M) (hzprime : (orderOf z).Prime)
    (hcomm : ∀ P : Sylow (orderOf z) M, ∀ a : M, a ∈ P →
      ∀ b : M, b ∈ P → a * b = b * a) :
    ∃ v : V, v ≠ 0 ∧ FullPrimeSupport rho v :=
  exists_nonzero_full_support r rho hLiuYang hfaithful
    (quasiPrimitive_of_primitive rho hClifford hprimitive) hnonsemi z hz hzprime hcomm

end Classification

end Huppert.LinearClassification
