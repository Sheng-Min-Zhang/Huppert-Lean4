import Huppert.CentralThreeRepresentatives
import Mathlib.GroupTheory.Sylow

/-!
# Transport of actual Sylow movement

A good point detects every Sylow subgroup which fixes the block index
set and acts nontrivially on the original space. Conjugating the Sylow
subgroup proves that this property is preserved by every actual group
element, without identifying the faithful images of different blocks.
-/

namespace Huppert

open scoped Pointwise

variable {H W Ω : Type*} [Group H] [MulAction H W] [MulAction H Ω]

/-- Membership in the actual conjugate Sylow subgroup. -/
theorem conjugate_mem_sylow {p : ℕ} (t : H) (Q : Sylow p H) (g : H) (hg : g ∈ Q) :
    t * g * t⁻¹ ∈ t • Q := by
  change t * g * t⁻¹ ∈ (MulAut.conj t • Q.toSubgroup)
  have h := Subgroup.smul_mem_pointwise_smul g (MulAut.conj t) Q.toSubgroup hg
  simpa only [MulAut.smul_def, MulAut.conj_apply] using h

/-- Nontriviality of a Sylow action survives actual group conjugation. -/
theorem conjugate_sylow_acts_nontrivially {p : ℕ} (t : H) (Q : Sylow p H)
    (hQ : ∃ g ∈ Q, ∃ w : W, g • w ≠ w) :
    ∃ g ∈ t • Q, ∃ w : W, g • w ≠ w := by
  obtain ⟨g, hg, w, hw⟩ := hQ
  exact ⟨t * g * t⁻¹, conjugate_mem_sylow t Q g hg, t • w,
    (conjugate_moves_smul_iff t g w).mpr hw⟩

/-- In a finite group, one nontrivial Sylow action makes every Sylow
action for the same prime nontrivial. -/
theorem sylow_acts_nontrivially_of_one [Finite H] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p H) (hQ : ∃ g ∈ Q, ∃ w : W, g • w ≠ w) (R : Sylow p H) :
    ∃ g ∈ R, ∃ w : W, g • w ≠ w := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq H Q R
  rw [← ht]
  exact conjugate_sylow_acts_nontrivially t Q hQ

/-- A point detects all Sylow subgroups fixing the index set and acting
nontrivially on the whole original space. -/
def GoodSylowPoint (u : W) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ Q : Sylow p H,
    (∀ g ∈ Q, ∀ i : Ω, g • i = i) →
    (∃ g ∈ Q, ∃ w : W, g • w ≠ w) →
    ∃ g ∈ Q, g • u ≠ u

/-- Actual transport preserves the good-point property. No invariant
label, transport property, or faithful-image equivalence is assumed. -/
theorem goodSylowPoint_smul (u : W) (hu : GoodSylowPoint (H := H) (Ω := Ω) u)
    (t : H) : GoodSylowPoint (H := H) (Ω := Ω) (t • u) := by
  intro p hp Q hQblocks hQnontrivial
  have hblocks : ∀ g ∈ t⁻¹ • Q, ∀ i : Ω, g • i = i := by
    intro g hg i
    have hmem : t * g * t⁻¹ ∈ Q := by
      have h := conjugate_mem_sylow t (t⁻¹ • Q) g hg
      simpa only [smul_inv_smul] using h
    have hfix := hQblocks (t * g * t⁻¹) hmem (t • i)
    apply (MulAction.toPerm t).injective
    change t • (g • i) = t • i
    simpa only [mul_smul, inv_smul_smul] using hfix
  have hnontrivial : ∃ g ∈ t⁻¹ • Q, ∃ w : W, g • w ≠ w :=
    conjugate_sylow_acts_nontrivially t⁻¹ Q hQnontrivial
  obtain ⟨g, hg, hmove⟩ := hu p hp (t⁻¹ • Q) hblocks hnontrivial
  refine ⟨t * g * t⁻¹, ?_, (conjugate_moves_smul_iff t g u).mpr hmove⟩
  have h := conjugate_mem_sylow t (t⁻¹ • Q) g hg
  simpa only [smul_inv_smul] using h

end Huppert
