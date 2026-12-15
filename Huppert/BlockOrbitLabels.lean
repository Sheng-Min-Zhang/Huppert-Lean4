import Huppert.BlockCoordinates
import Huppert.OrbitInvariantLabels

/-!
# Orbitwise labels and colors on actual nonzero block coordinates

This instantiates the generic orbit construction on the punctured
subspaces of an actual block system. It constructs full-support vectors
whose stabilizers inside J preserve any encoded block coloring. The
coordinate transformation law comes from the internal direct-sum map.
-/

namespace Huppert.BlockCoordinates

variable {k W Ω H L : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Group H] [MulAction H Ω] [DistribMulAction H W]
variable (V : Ω → Submodule k W)
variable (hperm : ∀ (g : H) (j : Ω) (v : W), v ∈ V j → g • v ∈ V (g • j))

/-- Labels fixed by each J-part of the actual block stabilizer can be
replaced by surjective labels equivariant under the entire subgroup J. -/
theorem exists_orbit_invariant_nonzeroBlock_labels (J : Subgroup H)
    (f : ∀ j, NonzeroBlock V j → L) (hsurj : ∀ j, Function.Surjective (f j))
    (hstab : ∀ j (g : MulAction.stabilizer H j), (g : H) ∈ J →
      ∀ u : NonzeroBlock V j, f j (stabilizerAct V hperm j g u) = f j u) :
    ∃ F : ∀ j, NonzeroBlock V j → L, (∀ j, Function.Surjective (F j)) ∧
      ∀ (g : H), g ∈ J → ∀ (j : Ω) (u : NonzeroBlock V j),
        F (g • j) (transport V hperm g j u) = F j u := by
  let S : Ω → Set W := fun j => {w | w ∈ V j ∧ w ≠ 0}
  have hS : ∀ (g : J) (j : Ω) (w : W), w ∈ S j → g • w ∈ S (g • j) := by
    intro g j w hw
    exact ⟨hperm (g : H) j w hw.1, (smul_ne_zero_iff_ne (g : H)).mpr hw.2⟩
  have hlocal : OrbitLabels.StabilizerInvariant S hS f := by
    intro j g hg u
    let s : MulAction.stabilizer H j :=
      ⟨(g : H), MulAction.mem_stabilizer_iff.mpr hg⟩
    have heq : OrbitLabels.move S hS g j j hg u = stabilizerAct V hperm j s u :=
      Subtype.ext rfl
    exact (congrArg (f j) heq).trans (hstab j s g.property u)
  obtain ⟨F, hF, hFinv⟩ := OrbitLabels.exists_surjective_invariant_labels S hS f hsurj hlocal
  refine ⟨F, hF, ?_⟩
  intro g hg j u
  exact hFinv (⟨g, hg⟩ : J) j u

section FullSupport

variable [Fintype Ω] [DecidableEq Ω]
variable (hV : Function.Bijective (assemble V))

/-- An actual punctured-block coordinate of a full-support vector. -/
noncomputable def nonzeroCoordinate (w : fullSupport V hV hperm) (j : Ω) : NonzeroBlock V j :=
  ⟨(coordinates V hV w.val j : W), (coordinates V hV w.val j).property, w.property j⟩

omit [DecidableEq Ω] in
/-- If an action element fixes the ambient vector, it transports every
nonzero block coordinate to the coordinate over the moved block. -/
theorem transport_nonzeroCoordinate_of_fixed (g : H) (w : fullSupport V hV hperm)
    (hfix : g • w.val = w.val) (j : Ω) :
    transport V hperm g j (nonzeroCoordinate V hperm hV w j) =
      nonzeroCoordinate V hperm hV w (g • j) := by
  apply Subtype.ext
  change g • (coordinates V hV w.val j : W) = (coordinates V hV w.val (g • j) : W)
  have h := coordinates_smul V hV hperm g w.val j
  rw [hfix] at h
  exact h.symm

omit [DecidableEq Ω] in
/-- Independently prescribed fibre labels are realized by an actual
full-support vector through the direct-sum assembly equivalence. -/
theorem exists_fullSupport_with_encoded_labels {C : Type*}
    (F : ∀ j, NonzeroBlock V j → L) (hF : ∀ j, Function.Surjective (F j))
    (encode : C → L) (color : Ω → C) :
    ∃ w : fullSupport V hV hperm,
      ∀ j, F j (nonzeroCoordinate V hperm hV w j) = encode (color j) := by
  classical
  choose u hu using fun j => hF j (encode (color j))
  let a : ∀ j, V j := fun j => ⟨(u j).val, (u j).property.1⟩
  let w : fullSupport V hV hperm := ⟨assemble V a, by
    intro j
    rw [coordinates_assemble]
    exact (u j).property.2⟩
  have hc : ∀ j, nonzeroCoordinate V hperm hV w j = u j := by
    intro j
    apply Subtype.ext
    change (coordinates V hV (assemble V a) j : W) = (u j).val
    rw [coordinates_assemble]
  refine ⟨w, ?_⟩
  intro j
  rw [hc]
  exact hu j

omit [DecidableEq Ω] in
/-- Equivariant coordinate labels with an injective color encoding force
every vector stabilizer element inside J to preserve the block coloring. -/
theorem fixed_fullSupport_preserves_color {C : Type*}
    (J : Subgroup H) (F : ∀ j, NonzeroBlock V j → L)
    (hF : ∀ (g : H), g ∈ J → ∀ (j : Ω) (u : NonzeroBlock V j),
      F (g • j) (transport V hperm g j u) = F j u)
    (encode : C → L) (hencode : Function.Injective encode) (color : Ω → C)
    (w : fullSupport V hV hperm)
    (hlabels : ∀ j, F j (nonzeroCoordinate V hperm hV w j) = encode (color j))
    (g : H) (hg : g ∈ J) (hfix : g • w.val = w.val) :
    ∀ j, color (g • j) = color j := by
  intro j
  apply hencode
  rw [← hlabels (g • j), ← hlabels j,
    ← transport_nonzeroCoordinate_of_fixed V hperm hV g w hfix j]
  exact hF g hg j (nonzeroCoordinate V hperm hV w j)

omit [DecidableEq Ω] in
/-- The complete construction from local stabilizer-invariant surjections
to an actual vector whose J-stabilizer preserves a prescribed coloring. -/
theorem exists_fullSupport_with_stabilizer_preserving_color {C : Type*}
    (J : Subgroup H) (f : ∀ j, NonzeroBlock V j → L)
    (hsurj : ∀ j, Function.Surjective (f j))
    (hstab : ∀ j (g : MulAction.stabilizer H j), (g : H) ∈ J →
      ∀ u : NonzeroBlock V j, f j (stabilizerAct V hperm j g u) = f j u)
    (encode : C → L) (hencode : Function.Injective encode) (color : Ω → C) :
    ∃ w : fullSupport V hV hperm,
      ∀ (g : H), g ∈ J → g • w.val = w.val → ∀ j, color (g • j) = color j := by
  obtain ⟨F, hF, hFinv⟩ := exists_orbit_invariant_nonzeroBlock_labels V hperm J f hsurj hstab
  obtain ⟨w, hw⟩ := exists_fullSupport_with_encoded_labels V hperm hV F hF encode color
  exact ⟨w, fun g hg hfix =>
    fixed_fullSupport_preserves_color V hperm hV J F hFinv encode hencode color w hw g hg hfix⟩

end FullSupport

end Huppert.BlockCoordinates
