import Huppert.BlockCoordinates
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Actual block systems of an irreducible representation

Blocks are nonzero subspaces forming an internal direct sum and permuted
by the given representation. Irreducibility implies transitivity on them.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- The invertible linear map supplied by an actual group representation. -/
def linearEquiv (g : H) : W ≃ₗ[k] W where
  toLinearMap := rho g
  invFun := rho g⁻¹
  left_inv w := by
    change (rho g⁻¹ * rho g) w = w
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv w := by
    change (rho g * rho g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl

/-- Image of a subspace under the given representation. -/
def translate (g : H) (U : Submodule k W) : Submodule k W := U.map (rho g)

@[simp] theorem translate_one (U : Submodule k W) : translate rho 1 U = U := by
  rw [translate, map_one]
  exact Submodule.map_id U

theorem translate_mul (g h : H) (U : Submodule k W) :
    translate rho (g * h) U = translate rho g (translate rho h U) := by
  simp only [translate, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

/-- The real action on subspaces; no permutation data is postulated. -/
abbrev subspaceAction : MulAction H (Submodule k W) where
  smul := translate rho
  one_smul := translate_one rho
  mul_smul := translate_mul rho

/-- A finite system of actual nonzero blocks. -/
structure System where
  blocks : Finset (Submodule k W)
  nonzero : ∀ U ∈ blocks, U ≠ ⊥
  independent : blocks.SupIndep id
  spans : blocks.sup id = ⊤
  stable : ∀ (g : H) (U : Submodule k W), U ∈ blocks → translate rho g U ∈ blocks

namespace System

variable {rho} (S : System rho)

/-- The action induced on the actual finite set of blocks. -/
abbrev indexAction : MulAction H S.blocks where
  smul g U := ⟨translate rho g U, S.stable g U U.property⟩
  one_smul U := Subtype.ext (translate_one rho U)
  mul_smul g h U := Subtype.ext (translate_mul rho g h U)

theorem internal : DirectSum.IsInternal (fun U : S.blocks => (U : Submodule k W)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact S.independent.independent
  · simpa only [Finset.sup_eq_iSup, id_eq, iSup_subtype] using S.spans

theorem permutes : letI := S.indexAction
    ∀ (g : H) (U : S.blocks) (w : W), w ∈ (U : Submodule k W) →
      rho g w ∈ ((g • U : S.blocks) : Submodule k W) := by
  intro g U w hw
  exact ⟨w, hw, rfl⟩

end System

section GeneralFamily

variable {Ω : Type*} [MulAction H Ω]
variable (V : Ω → Submodule k W)
variable (hperm : ∀ (g : H) (j : Ω) (w : W), w ∈ V j → rho g w ∈ V (g • j))

/-- Summing over an invariant set of blocks gives an actual subrepresentation. -/
def invariantSum (s : Set Ω) (hs : ∀ (g : H) (j : Ω), j ∈ s → g • j ∈ s) :
    Subrepresentation rho where
  toSubmodule := ⨆ j ∈ s, V j
  apply_mem_toSubmodule g := by
    intro w hw
    have hmap : (⨆ j ∈ s, V j).map (rho g) ≤ ⨆ j ∈ s, V j := by
      simp only [Submodule.map_iSup]
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      rintro x ⟨y, hy, rfl⟩
      have hv : V (g • j) ≤ ⨆ i ∈ s, V i :=
        le_iSup_of_le (g • j) (le_iSup_of_le (hs g j hj) le_rfl)
      exact hv (hperm g j y hy)
    exact hmap ⟨w, hw, rfl⟩

include hperm in
/-- Irreducibility makes a permuted independent spanning family transitive. -/
theorem exists_smul_eq [Representation.IsIrreducible rho]
    (hne : ∀ j, V j ≠ ⊥) (hind : iSupIndep V) (a b : Ω) :
    ∃ g : H, g • a = b := by
  let s : Set Ω := {j | ∃ g : H, g • a = j}
  have hs : ∀ (g : H) (j : Ω), j ∈ s → g • j ∈ s := by
    rintro g j ⟨h, rfl⟩
    exact ⟨g * h, mul_smul g h a⟩
  let T := invariantSum rho V hperm s hs
  have hTne : T ≠ ⊥ := by
    intro heq
    have hsub := congrArg (fun U : Subrepresentation rho => U.toSubmodule) heq
    have hle : V a ≤ T.toSubmodule := le_iSup_of_le a
      (le_iSup_of_le (show a ∈ s from ⟨1, one_smul H a⟩) le_rfl)
    change T.toSubmodule = ⊥ at hsub
    rw [hsub] at hle
    exact hne a (le_bot_iff.mp hle)
  have hTtop : T = ⊤ := (eq_bot_or_eq_top T).resolve_left hTne
  have hspan : ⨆ j ∈ s, V j = ⊤ :=
    congrArg (fun U : Subrepresentation rho => U.toSubmodule) hTtop
  exact hind.mem_of_biSup_eq_top hspan (hne b)

end GeneralFamily

namespace System

variable {rho} (S : System rho)

/-- The block action of an irreducible representation is transitive. -/
theorem isPretransitive [Representation.IsIrreducible rho] :
    letI := S.indexAction
    MulAction.IsPretransitive H S.blocks := by
  letI := S.indexAction
  constructor
  intro a b
  exact exists_smul_eq rho (fun U : S.blocks => (U : Submodule k W)) S.permutes
    (fun U => S.nonzero U U.property) S.independent.independent a b

end System
end Huppert.RepresentationBlocks
