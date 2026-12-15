import Huppert.BlockRefinement

/-!
# Primitivity of minimal actual blocks

Any block system of a block stabilizer refines the ambient system. A
minimal-cardinality ambient block therefore has no proper local block.
Finiteness is used only to turn an injective map of equal-sized types into
a surjection; the proof does not enumerate subspaces or group elements.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- Every actual finite block system has only the whole space as a block. -/
def IsPrimitive : Prop :=
  ∀ (S : System rho) (U : S.blocks), (U : Submodule k W) = ⊤

theorem blockRepresentation_isPrimitive [Finite W] [Representation.IsIrreducible rho]
    (S : System rho) (hS : S.IsMinimal) (U : S.blocks) :
    IsPrimitive (blockRepresentation rho (U : Submodule k W)) := by
  classical
  letI := S.indexAction
  letI := S.isPretransitive
  choose t ht using fun V : S.blocks => MulAction.exists_smul_eq H U V
  have ht' : ∀ V : S.blocks, translate rho (t V) (U : Submodule k W) = V :=
    fun V => congrArg Subtype.val (ht V)
  intro T B
  let R := refinement S U T t ht'
  let C := (B : Submodule k (U : Submodule k W)).map (transportMap rho U (t U))
  have hC : C ∈ R.blocks := by
    apply Finset.mem_biUnion.mpr
    refine ⟨U, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨B, B.property, rfl⟩
  have hcard : Nat.card (U : Submodule k W) ≤
      Nat.card (B : Submodule k (U : Submodule k W)) := by
    have h := hS R U ⟨C, hC⟩
    have hc : Nat.card (B : Submodule k (U : Submodule k W)) = Nat.card C :=
      Nat.card_congr (Submodule.equivMapOfInjective (transportMap rho U (t U))
        (transportMap_injective rho U (t U)) B).toEquiv
    exact hc.symm ▸ h
  have hb := (B : Submodule k (U : Submodule k W)).subtype_injective
  have hsurj := (hb.bijective_of_nat_card_le hcard).2
  apply top_unique
  intro w _
  obtain ⟨v, hv⟩ := hsurj w
  exact hv ▸ v.property

/-- Minimal blocks are both irreducible and primitive for their actual
setwise stabilizers. -/
theorem minimal_block_irreducible_primitive [Finite W]
    [Representation.IsIrreducible rho] (S : System rho) (hS : S.IsMinimal)
    (U : S.blocks) :
    Representation.IsIrreducible (blockRepresentation rho (U : Submodule k W)) ∧
      IsPrimitive (blockRepresentation rho (U : Submodule k W)) :=
  ⟨blockRepresentation_isIrreducible rho S U, blockRepresentation_isPrimitive rho S hS U⟩

end Huppert.RepresentationBlocks
