import Huppert.NonsemilinearLinear
import Huppert.LinearInput

/-!
# Actual minimal-block selection and the linear case split

The nonsemilinear branch already proves the manuscript's exact
LinearConclusion. The case-split theorem below chooses the minimal
system and its base block symbolically. Its explicitly named
`hSemilinearBranch` parameter is the internal semilinear-case interface.
`semilinearBranch` in `ClosedMainTheorems.lean` now supplies its proof. It is not a
literature input or an axiom.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage
open scoped IsMulCommutative

section Conclusion

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]

/-- Detecting all the relevant nontrivial Sylow actions directly implies
the exact linear conclusion, since its missing-prime premise is impossible. -/
theorem linearConclusion_of_sylow_detection
    (rho : Representation k H W) (tau : Set ℕ) (w : W) (hw : w ≠ 0)
    (hdetect : ∀ q ∈ tau, ∀ Q : Sylow q H,
      (∃ g ∈ Q, ∃ v : W, rho g v ≠ v) → q ∣ (vectorStabilizer rho w).index) :
    LinearConclusion rho tau w := by
  refine ⟨hw, ?_⟩
  intro q hq Q hQ hnot
  exact False.elim (hnot (hdetect q hq Q hQ))

end Conclusion

variable {H W : Type*} [Group H] [Fintype H] [IsSolvable H]
  [AddCommGroup W] [Finite W] [Nontrivial W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]

/-- Select an actual minimal system and an actual base block, then split
the two genuine representation alternatives. The semilinear branch is an
intermediate proof parameter, discharged in `ClosedMainTheorems`.
No block system or base block
has to be postulated for the original representation. -/
theorem exists_linearConclusion_by_minimal_block_cases
    (tau : Set ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ q ∈ tau, ¬ q ∣ Nat.card Y)
    (z : H) (b : ℕ) (hbtau : b ∈ tau) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hLiuYang : ∀ S : System rho, S.IsMinimal → ∀ U : S.blocks,
      LiuYangQuotedInput r
        (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hClifford : ∀ S : System rho, S.IsMinimal → ∀ U : S.blocks,
      CliffordHomogeneousDecompositionInput
        (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hGluck : ∀ S : System rho, S.IsMinimal →
      letI := S.indexAction
      ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
        Coloring.GluckRegularSubsetInput N S.blocks)
    (hSabatini : ∀ S : System rho, S.IsMinimal →
      letI := S.indexAction
      Coloring.SabatiniThreeColourInput (Coloring.PermutationImage H S.blocks) S.blocks)
    (hSemilinearBranch : ∀ S : System rho, S.IsMinimal → ∀ U₀ : S.blocks,
      IsSemilinear r
        (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W))) →
      ∃ w : W, LinearConclusion rho tau w) :
    ∃ w : W, LinearConclusion rho tau w := by
  classical
  obtain ⟨S, hS⟩ := exists_minimal_system rho
  obtain ⟨U, hU⟩ := S.blocks_nonempty
  let U₀ : S.blocks := ⟨U, hU⟩
  by_cases hsemi : IsSemilinear r
      (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W)))
  · exact hSemilinearBranch S hS U₀ hsemi
  · obtain ⟨w, hw, hdetect⟩ := exists_nonsemilinear_vector_detecting_sylows r rho S hS U₀
      tau hprime Y havoid z b hbtau hz hcentral hfixed (hLiuYang S hS)
      (hClifford S hS) (hGluck S hS) (hSabatini S hS) hsemi
    exact ⟨w, linearConclusion_of_sylow_detection rho tau w hw hdetect⟩

end Huppert.LinearClassification
