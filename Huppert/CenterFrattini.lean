import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The central part of the derived subgroup lies in the Frattini subgroup

For each maximal subgroup M, either it contains the center or M together
with the center generates the group. In the latter case M is normal and
the quotient is abelian. Both cases put the central derived elements in M.
This proof applies to arbitrary groups and uses no enumeration.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- A subgroup which generates the group together with its center is normal. -/
theorem normal_of_sup_center_eq_top (M : Subgroup G)
    (hM : M ⊔ Subgroup.center G = ⊤) : M.Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hM]
  exact sup_le Subgroup.le_normalizer (Subgroup.center_le_normalizer _)

/-- Such a subgroup contains the whole derived subgroup. -/
theorem commutator_le_of_sup_center_eq_top (M : Subgroup G)
    (hM : M ⊔ Subgroup.center G = ⊤) : commutator G ≤ M := by
  letI : M.Normal := normal_of_sup_center_eq_top M hM
  exact Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hM inferInstance

/-- Central derived elements belong to every maximal subgroup. -/
theorem center_inf_commutator_le_frattini :
    Subgroup.center G ⊓ commutator G ≤ frattini G := by
  unfold frattini Order.radical
  apply le_iInf
  intro M
  apply le_iInf
  intro hM
  by_cases hz : Subgroup.center G ≤ M
  · exact inf_le_left.trans hz
  · have hsup : M ⊔ Subgroup.center G = ⊤ :=
      codisjoint_iff.mp (hM.not_le_iff_codisjoint.mp hz)
    exact inf_le_right.trans (commutator_le_of_sup_center_eq_top M hsup)

/-- In a Frattini-free group the center and the derived subgroup intersect trivially. -/
theorem center_inf_commutator_eq_bot_of_frattini_eq_bot (h : frattini G = ⊥) :
    Subgroup.center G ⊓ commutator G = ⊥ := by
  apply le_bot_iff.mp
  rw [← h]
  exact center_inf_commutator_le_frattini

end Huppert
