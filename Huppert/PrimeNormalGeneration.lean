import Huppert.ProductSurjectivity
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! The normal-generation step for a prime-order normal factor. -/

namespace Huppert.ProductSurjectivity

variable {G : Type*} [Group G]

/-- A nontrivial subgroup of a prime-order subgroup is that subgroup. -/
theorem eq_of_le_prime_card (U C : Subgroup G) (hprime : (Nat.card U).Prime)
    (hle : C ≤ U) (hne : C ≠ ⊥) : C = U := by
  letI : Fact (Nat.card U).Prime := ⟨hprime⟩
  have hsub : C.subgroupOf U ≠ ⊥ := by
    intro hbot
    have hdis := Subgroup.subgroupOf_eq_bot.mp hbot
    apply hne
    simpa only [inf_eq_left.mpr hle] using hdis.eq_bot
  have htop := (C.subgroupOf U).eq_bot_or_eq_top_of_prime_card.resolve_left hsub
  exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp htop)

/-- If U has prime order and U together with B generates the group,
nontrivial conjugation by B makes the normal closure of B the whole group.
This is the internal commutator step in the manuscript's product lemma. -/
theorem normalClosure_eq_top_of_prime_normal_factor
    (U B : Subgroup G) [U.Normal] (hprime : (Nat.card U).Prime)
    (hcover : U ⊔ B = ⊤) (hcomm : ⁅U, B⁆ ≠ ⊥) :
    Subgroup.normalClosure (B : Set G) = ⊤ := by
  let N := Subgroup.normalClosure (B : Set G)
  have hB : B ≤ N := Subgroup.subset_normalClosure
  have hCU : ⁅U, B⁆ = U := eq_of_le_prime_card U ⁅U, B⁆ hprime
    (Subgroup.commutator_le_left U B) hcomm
  have hCN : ⁅U, B⁆ ≤ N :=
    (Subgroup.commutator_mono le_rfl hB).trans (Subgroup.commutator_le_right U N)
  have hU : U ≤ N := by rwa [hCU] at hCN
  apply top_unique
  rw [← hcover]
  exact sup_le hU hB

end Huppert.ProductSurjectivity
