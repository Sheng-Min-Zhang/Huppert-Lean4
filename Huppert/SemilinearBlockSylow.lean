import Huppert.SemilinearScalarKernel
import Huppert.BlockSylowNontrivial
import Huppert.RepresentationImage

/-!
# The scalar/Galois alternative on the actual faithful block image

The subgroup is the actual image of an ambient Sylow subgroup on a block.
Its nontriviality is obtained from the checked global-to-block theorem.
The semilinear model is attached to the current faithful block image.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction

variable {K H W : Type*} [Field K] [Fintype K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} [Representation.IsIrreducible rho]
variable (E : Type*) [Field E] [Algebra K E] [Finite E]

/-- Either every local image Sylow moves every nonzero block vector, or
the selected nontrivial image Sylow embeds in the true Galois group with
its exact positive prime-power order. -/
theorem System.blockImageSylow_semilinear_dichotomy
    (S : System rho) {q : ℕ} (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule K W) = U)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) (U : S.blocks)
    (model : Model K E (RepresentationImage.representation
      (blockRepresentation rho (U : Submodule K W)))) :
    (∀ R : Sylow q (RepresentationImage.Image (blockRepresentation rho (U : Submodule K W))),
      ∀ u : (U : Submodule K W), u ≠ 0 → ∃ g : RepresentationImage.Image
        (blockRepresentation rho (U : Submodule K W)), g ∈ R ∧
          RepresentationImage.representation (blockRepresentation rho (U : Submodule K W)) g u ≠ u) ∨
    (∃ a : ℕ, 0 < a ∧
      Function.Injective ((galoisPart K E model.hom).comp
        (S.blockImageSylow hq Q hQ U).toSubgroup.subtype) ∧
      Nat.card (S.blockImageSylow hq Q hQ U).toSubgroup = q ^ a ∧
      Nat.card ((S.blockImageSylow hq Q hQ U).toSubgroup.map
        (galoisPart K E model.hom)) = q ^ a ∧ q ∣ Module.finrank K E) := by
  classical
  let R := S.blockImageSylow hq Q hQ U
  have hR : R.toSubgroup ≠ ⊥ := S.blockImageSylow_ne_bot hq Q hQ hnontrivial U
  by_cases hscalar : R.toSubgroup ⊓ (galoisPart K E model.hom).ker = ⊥
  · right
    obtain ⟨a, ha, hcard, himage, hdegree⟩ :=
      SemilinearScalarKernel.galois_image_positive_prime_power K E model.hom
        hq R.toSubgroup R.isPGroup' hR hscalar
    exact ⟨a, ha, SemilinearScalarKernel.galois_injective_on_of_inf_kernel_bot
      K E model.hom R.toSubgroup hscalar, hcard, himage, hdegree⟩
  · left
    intro R' u hu
    exact SemilinearScalarKernel.all_sylows_move_of_scalar_intersection K E model
      (RepresentationImage.faithful (blockRepresentation rho (U : Submodule K W)))
      hq R hscalar R' u hu

end Huppert.RepresentationBlocks
