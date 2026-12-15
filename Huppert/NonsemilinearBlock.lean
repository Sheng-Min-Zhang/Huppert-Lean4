import Huppert.HallSylowAbelian
import Huppert.LiuYangFullSupport

/-!
# Full-support vectors in actual nonsemilinear minimal blocks

The Liu--Yang and Clifford parameters are applied to the faithful image
of the actual block representation. All central-element, prime-order,
primitivity and Sylow-commutativity hypotheses are derived from the
original representation and normal Hall data.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage
open scoped IsMulCommutative

variable {H W : Type*} [Group H] [Fintype H] [IsSolvable H]
  [AddCommGroup W] [Finite W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]

/-- The primitive nonsemilinear case supplies a vector in the actual
chosen block with full prime support in its faithful acting image. -/
theorem exists_actual_block_full_support (S : System rho) (hS : S.IsMinimal)
    (U : S.blocks) (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hzcentral : z ∈ Subgroup.center H) (hY : ¬ b ∣ Nat.card Y)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hLiuYang : LiuYangQuotedInput r (representation (blockRepresentation rho
      (U : Submodule (ZMod r) W))))
    (hClifford : CliffordHomogeneousDecompositionInput
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hnonsemi : ¬ IsSemilinear r (representation
      (blockRepresentation rho (U : Submodule (ZMod r) W)))) :
    ∃ u : (U : Submodule (ZMod r) W), u ≠ 0 ∧
      FullPrimeSupport (representation (blockRepresentation rho
        (U : Submodule (ZMod r) W))) u := by
  classical
  let B := blockRepresentation rho (U : Submodule (ZMod r) W)
  let R := representation B
  letI : Nontrivial (U : Submodule (ZMod r) W) :=
    Submodule.nontrivial_iff_ne_bot.mpr (S.nonzero U U.property)
  letI : Representation.IsIrreducible B := blockRepresentation_isIrreducible rho S U
  letI : Representation.IsIrreducible R := RepresentationImage.isIrreducible B
  letI : IsSolvable (Image B) := solvable_of_surjective (toImage_surjective B)
  let zB : stabilizer rho (U : Submodule (ZMod r) W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed U⟩
  have hzBcentral : zB ∈ Subgroup.center (stabilizer rho (U : Submodule (ZMod r) W)) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hzcentral g
  have hzB : orderOf zB = b := by
    rw [← orderOf_injective (stabilizer rho (U : Submodule (ZMod r) W)).subtype
      Subtype.val_injective zB]
    exact hz
  have hfixedB : ∀ u : (U : Submodule (ZMod r) W), B zB u = u → u = 0 :=
    block_fixedPointFree rho U z zB.property hfixed
  have hzImage : orderOf (toImage B zB) = b :=
    prime_order_toImage B zB b hb hzB hfixedB
  have hcomm : ∀ P : Sylow (orderOf (toImage B zB)) (Image B),
      ∀ a ∈ P, ∀ c ∈ P, a * c = c * a := by
    rw [hzImage]
    intro P a ha c hc
    letI : IsMulCommutative P :=
      block_image_sylows_commutative_of_normal_quotient rho hb Y hY U P
    exact setLike_mul_comm ha hc
  exact exists_nonzero_full_support_of_primitive r R hLiuYang hClifford
    (faithful B)
    (RepresentationImage.isPrimitive B (blockRepresentation_isPrimitive rho S hS U))
    hnonsemi (toImage B zB) (central_toImage B zB hzBcentral)
    (hzImage.symm ▸ hb) hcomm

omit [IsSolvable H] [Finite W] in
/-- A full-support vector for the faithful block image cannot be fixed by
an ambient Sylow subgroup acting nontrivially and preserving all blocks. -/
theorem block_full_support_moves_ambient_sylow (S : System rho) (U : S.blocks)
    (u : (U : Submodule (ZMod r) W))
    (hfull : FullPrimeSupport (representation (blockRepresentation rho
      (U : Submodule (ZMod r) W))) u)
    (p : ℕ) (hp : p.Prime) (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks,
      translate rho g (V : Submodule (ZMod r) W) = V)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) :
    ∃ g ∈ Q, rho g (u : W) ≠ u := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let B := blockRepresentation rho (U : Submodule (ZMod r) W)
  let P := S.blockImageSylow hp Q hQ U
  have hPne : P.toSubgroup ≠ ⊥ := S.blockImageSylow_ne_bot hp Q hQ hnontrivial U
  have hpP : p ∣ Nat.card P := P.isPGroup'.card_eq_or_dvd.resolve_left
    (fun h => hPne (Subgroup.card_eq_one.mp h))
  have hpImage : p ∣ Nat.card (Image B) := hpP.trans P.toSubgroup.card_subgroup_dvd_card
  by_contra h
  push Not at h
  have hle : P.toSubgroup ≤ vectorStabilizer (representation B) u := by
    change (Q.subtype (S.sylow_le_stabilizer hp Q hQ Q U)).toSubgroup.map
      B.asGroupHom.rangeRestrict ≤ _
    rintro y ⟨g, hg, rfl⟩
    change B g u = u
    apply Subtype.ext
    exact h (g : H) hg
  exact P.not_dvd_index ((hfull p hp hpImage).trans (Subgroup.index_dvd_of_le hle))

end Huppert.LinearClassification
