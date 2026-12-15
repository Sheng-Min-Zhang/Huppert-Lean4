import Huppert.BlockStabilizer
import Huppert.MinimalBlockSystem

/-!
# Refining actual representation blocks

A block system for a block stabilizer transports to every ambient block.
The union is another actual independent, spanning, invariant block system.
This is a symbolic construction; no finite space or group is enumerated.
-/

namespace Huppert.RepresentationBlocks

section LinearMap

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem finset_sup_map (s : Finset (Submodule k V)) (f : V →ₗ[k] W) :
    s.sup (fun B => B.map f) = (s.sup id).map f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert B s _ ih => simp [ih, Submodule.map_sup]

theorem supIndep_map (s : Finset (Submodule k V)) (hs : s.SupIndep id)
    (f : V →ₗ[k] W) (hf : Function.Injective f) :
    s.SupIndep (fun B => B.map f) := by
  intro t ht B hB hBt
  rw [finset_sup_map]
  apply disjoint_iff.mpr
  have hd : B ⊓ t.sup id = ⊥ := (hs ht hB hBt).eq_bot
  rw [← Submodule.map_inf f hf, hd, Submodule.map_bot]

end LinearMap

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

theorem translate_block_submodule (U : Submodule k W)
    (B : Submodule k U) (g : stabilizer rho U) :
    translate rho g (B.map U.subtype) =
      (translate (blockRepresentation rho U) g B).map U.subtype := by
  simp only [translate, ← Submodule.map_comp]
  congr 1

/-- The linear embedding of a block followed by an ambient group element. -/
def transportMap (U : Submodule k W) (g : H) : U →ₗ[k] W :=
  (rho g).comp U.subtype

theorem transportMap_injective (U : Submodule k W) (g : H) :
    Function.Injective (transportMap rho U g) :=
  (linearEquiv rho g).injective.comp U.subtype_injective

theorem map_transportMap (U : Submodule k W) (g : H) (B : Submodule k U) :
    B.map (transportMap rho U g) = translate rho g (B.map U.subtype) :=
  Submodule.map_comp _ _ _

theorem top_map_transportMap (U : Submodule k W) (g : H) :
    (⊤ : Submodule k U).map (transportMap rho U g) = translate rho g U := by
  rw [map_transportMap]
  congr 1
  ext w
  exact ⟨fun ⟨u, _, hu⟩ => hu ▸ u.property, fun hw => ⟨⟨w, hw⟩, trivial, rfl⟩⟩

section Refinement

variable {rho} (S : System rho) (U : S.blocks)
variable (T : System (blockRepresentation rho (U : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ V : S.blocks, translate rho (t V) (U : Submodule k W) = V)

/-- Local blocks transported by one chosen transporter. -/
noncomputable def transportedBlocks (V : S.blocks) : Finset (Submodule k W) :=
  T.blocks.image (fun B => B.map (transportMap rho U (t V)))

include ht in
theorem transportedBlocks_sup (V : S.blocks) :
    (transportedBlocks S U T t V).sup id = (V : Submodule k W) := by
  classical
  rw [transportedBlocks, Finset.sup_image]
  change T.blocks.sup (fun B => B.map (transportMap rho U (t V))) = _
  rw [finset_sup_map, T.spans, top_map_transportMap, ht]

theorem transportedBlocks_independent (V : S.blocks) :
    (transportedBlocks S U T t V).SupIndep id :=
  (supIndep_map T.blocks T.independent (transportMap rho U (t V))
    (transportMap_injective rho U (t V))).image

theorem transportedBlocks_nonzero (V : S.blocks) (B : Submodule k W)
    (hB : B ∈ transportedBlocks S U T t V) : B ≠ ⊥ := by
  classical
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
  intro heq
  apply T.nonzero A hA
  apply Submodule.map_injective_of_injective (transportMap_injective rho U (t V))
  simpa only [Submodule.map_bot] using heq

include ht in
/-- Transporting a local block system gives a global refinement. -/
noncomputable def refinement : System rho := by
  classical
  let B := transportedBlocks S U T t
  have hsup : ∀ V : S.blocks, (B V).sup id = (V : Submodule k W) :=
    transportedBlocks_sup S U T t ht
  refine {
    blocks := Finset.univ.biUnion B
    nonzero := ?_
    independent := ?_
    spans := ?_
    stable := ?_
  }
  · intro A hA
    obtain ⟨V, _, hV⟩ := Finset.mem_biUnion.mp hA
    exact transportedBlocks_nonzero S U T t V A hV
  · apply Finset.SupIndep.biUnion
    · simp_rw [hsup]
      exact S.independent.independent.sup_indep_univ
    · intro V _
      exact transportedBlocks_independent S U T t V
  · rw [Finset.sup_biUnion]
    simp_rw [hsup]
    simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos, iSup_subtype,
      id_eq] using S.spans
  · intro g A hA
    obtain ⟨V, _, hV⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hV
    let V' : S.blocks := ⟨translate rho g V, S.stable g V V.property⟩
    have hz : translate rho ((t V')⁻¹ * g * t V) (U : Submodule k W) = U := by
      rw [translate_mul, ht, translate_mul]
      change translate rho (t V')⁻¹ (V' : Submodule k W) = U
      rw [← ht V', ← translate_mul, inv_mul_cancel, translate_one]
    let z : stabilizer rho (U : Submodule k W) := ⟨(t V')⁻¹ * g * t V, hz⟩
    let C' := translate (blockRepresentation rho (U : Submodule k W)) z C
    have hC' : C' ∈ T.blocks := T.stable z C hC
    refine Finset.mem_biUnion.mpr ⟨V', Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨C', hC', ?_⟩
    rw [map_transportMap, map_transportMap]
    change translate rho (t V')
      ((translate (blockRepresentation rho (U : Submodule k W)) z C).map
        (U : Submodule k W).subtype) = _
    rw [← translate_block_submodule, ← translate_mul, ← translate_mul]
    congr 1
    change t V' * ((t V')⁻¹ * g * t V) = g * t V
    simp only [← mul_assoc, mul_inv_cancel, one_mul]

end Refinement
end Huppert.RepresentationBlocks
