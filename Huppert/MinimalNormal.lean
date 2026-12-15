import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Order.Minimal

/-! Actual minimal normal subgroups and their elementary structural properties. -/

namespace Huppert

variable {G : Type*} [Group G]

/-- Minimality among the nontrivial normal subgroups of the ambient group. -/
structure IsMinimalNormal (N : Subgroup G) : Prop where
  normal : N.Normal
  ne_bot : N ≠ ⊥
  eq_bot_or_eq : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- Every nontrivial normal subgroup in a finite group contains a minimal
normal subgroup. The proof minimizes subgroup cardinality in the natural numbers. -/
theorem exists_minimal_normal_le [Finite G] (D : Subgroup G) [D.Normal]
    (hD : D ≠ ⊥) : ∃ N : Subgroup G, IsMinimalNormal N ∧ N ≤ D := by
  obtain ⟨N, hN⟩ := exists_minimalFor_of_wellFoundedLT
    (fun S : Subgroup G => S.Normal ∧ S ≠ ⊥ ∧ S ≤ D)
    (fun S : Subgroup G => Nat.card S) ⟨D, inferInstance, hD, le_rfl⟩
  refine ⟨N, ⟨hN.prop.1, hN.prop.2.1, ?_⟩, hN.prop.2.2⟩
  intro M hM hMN
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  · have hcard := hN.2 ⟨hM, hbot, hMN.trans hN.prop.2.2⟩
      (Subgroup.card_le_of_le hMN)
    exact Or.inr (Subgroup.eq_of_le_of_card_ge hMN hcard)

namespace IsMinimalNormal

variable {N M : Subgroup G}

/-- A minimal normal subgroup of a solvable group is abelian. -/
theorem isMulCommutative [IsSolvable G] (hN : IsMinimalNormal N) :
    IsMulCommutative N := by
  letI : N.Normal := hN.normal
  have hlt : ⁅N, N⁆ < N := IsSolvable.commutator_lt_of_ne_bot hN.ne_bot
  have hbot : ⁅N, N⁆ = ⊥ := by
    rcases hN.eq_bot_or_eq ⁅N, N⁆ (Subgroup.commutator_normal N N) hlt.le with h | h
    · exact h
    · exact False.elim (hlt.ne h)
  exact Subgroup.le_centralizer_iff_isMulCommutative.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot)

/-- Distinct minimal normal subgroups have trivial intersection. -/
theorem disjoint_of_ne (hN : IsMinimalNormal N) (hM : IsMinimalNormal M)
    (hne : N ≠ M) : Disjoint N M := by
  letI : N.Normal := hN.normal
  letI : M.Normal := hM.normal
  apply disjoint_iff.mpr
  rcases hN.eq_bot_or_eq (N ⊓ M) inferInstance inf_le_left with hbot | heq
  · exact hbot
  · have hNM : N ≤ M := by rw [← heq]; exact inf_le_right
    rcases hM.eq_bot_or_eq N inferInstance hNM with h | h
    · exact False.elim (hN.ne_bot h)
    · exact False.elim (hne h)

/-- Any two minimal normal subgroups in a solvable group centralize each other. -/
theorem le_centralizer [IsSolvable G]
    (hN : IsMinimalNormal N) (hM : IsMinimalNormal M) :
    N ≤ Subgroup.centralizer (M : Set G) := by
  by_cases h : N = M
  · subst M
    exact Subgroup.le_centralizer_iff_isMulCommutative.mpr hN.isMulCommutative
  · letI : N.Normal := hN.normal
    letI : M.Normal := hM.normal
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
      (Subgroup.commutator_eq_bot_of_disjoint (hN.disjoint_of_ne hM h))

end IsMinimalNormal

end Huppert
