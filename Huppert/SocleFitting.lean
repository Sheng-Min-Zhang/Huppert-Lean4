import Huppert.SocleComplement
import Mathlib.GroupTheory.Nilpotent

/-!
# The socle is the Fitting subgroup in the Frattini-free solvable case

A nilpotent normal subgroup centralizes every minimal normal subgroup.
Otherwise the latter survives every term of the former's lower central
series. A faithful socle complement then makes the socle self-centralizing.
Thus every nilpotent normal subgroup lies in the socle.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- A nilpotent normal subgroup centralizes each minimal normal subgroup. -/
theorem IsMinimalNormal.le_centralizer_nilpotent (N D : Subgroup G)
    (hN : IsMinimalNormal N) [D.Normal] [Group.IsNilpotent D] :
    N ≤ Subgroup.centralizer (D : Set G) := by
  letI : N.Normal := hN.normal
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  rcases hN.eq_bot_or_eq ⁅N, D⁆ inferInstance (Subgroup.commutator_le_left N D) with h | h
  · exact h
  · obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries D).mp inferInstance
    have hle : ∀ k, N ≤ D.lowerCentralSeries k := by
      intro k
      induction k with
      | zero =>
        rw [Subgroup.lowerCentralSeries_zero, ← h]
        exact Subgroup.commutator_le_right N D
      | succ k ih =>
        rw [Subgroup.lowerCentralSeries_succ, ← h]
        exact Subgroup.commutator_mono ih le_rfl
    have hbot : N = ⊥ := le_bot_iff.mp (hn ▸ hle n)
    exact False.elim (hN.ne_bot hbot)

/-- Every nilpotent normal subgroup centralizes the socle. -/
theorem nilpotent_normal_le_centralizer_socle (D : Subgroup G)
    [D.Normal] [Group.IsNilpotent D] :
    D ≤ Subgroup.centralizer (socle G : Set G) := by
  apply Subgroup.le_centralizer_iff.mpr
  apply sSup_le
  intro N hN
  exact hN.le_centralizer_nilpotent N D

/-- In a finite solvable Frattini-free group, the socle is self-centralizing. -/
theorem centralizer_socle_eq_socle [Finite G] [IsSolvable G]
    (hfrat : frattini G = ⊥) :
    Subgroup.centralizer (socle G : Set G) = socle G := by
  have hs : socle G ≤ Subgroup.centralizer (socle G : Set G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
  obtain ⟨H, hc, _⟩ := exists_faithful_socle_complement hfrat
  apply le_antisymm ?_ hs
  intro x hx
  have hxcover : x ∈ socle G ⊔ H := by rw [hc.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hxcover
  have hbcent : b ∈ Subgroup.centralizer (socle G : Set G) := by
    have h := (Subgroup.centralizer (socle G : Set G)).mul_mem
      ((Subgroup.centralizer (socle G : Set G)).inv_mem (hs ha)) hx
    rw [← hab, inv_mul_cancel_left] at h
    exact h
  have hb1 : b = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← complement_inf_centralizer_eq_bot (socle G) H le_rfl hc]
    exact ⟨hb, hbcent⟩
  rw [← hab, hb1, mul_one]
  exact ha

/-- Every nilpotent normal subgroup lies in the socle under these hypotheses. -/
theorem nilpotent_normal_le_socle [Finite G] [IsSolvable G]
    (hfrat : frattini G = ⊥) (D : Subgroup G)
    [D.Normal] [Group.IsNilpotent D] : D ≤ socle G := by
  rw [← centralizer_socle_eq_socle hfrat]
  exact nilpotent_normal_le_centralizer_socle D

/-- The Fitting subgroup, defined as the join of the nilpotent normal subgroups. -/
def fitting (G : Type*) [Group G] : Subgroup G :=
  sSup {D : Subgroup G | D.Normal ∧ Group.IsNilpotent D}

/-- Identification with the actual Fitting subgroup; no decomposition is assumed. -/
theorem fitting_eq_socle [Finite G] [IsSolvable G]
    (hfrat : frattini G = ⊥) : fitting G = socle G := by
  apply le_antisymm
  · apply sSup_le
    rintro D ⟨hDn, hDnil⟩
    letI := hDn
    letI := hDnil
    exact nilpotent_normal_le_socle hfrat D
  · exact le_sSup ⟨inferInstance, inferInstance⟩

end Huppert
