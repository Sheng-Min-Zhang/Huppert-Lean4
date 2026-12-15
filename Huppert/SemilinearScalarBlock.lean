import Huppert.SemilinearTwoBlock

/-!
# Scalar intersection excludes every ambient Sylow

For any prime q, a nontrivial scalar intersection in one actual faithful
block-image Sylow makes every image Sylow move every nonzero block vector.
The actual block-image lifting theorem returns the mover to the original
ambient Sylow subgroup. This branch requires no residue constraint.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}
variable (E : Type*) [Field E] [Algebra K E]

/-- A scalar intersection in one image Sylow excludes every ambient
Sylow fixing the blocks from the stabilizer of every nonzero base vector. -/
theorem System.ambient_sylows_move_nonzero_of_image_scalar_intersection
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : q.Prime)
    (P : Sylow q (Image (blockRepresentation rho (U : Submodule K W))))
    (hscalar : P.toSubgroup ⊓ (galoisPart K E model.hom).ker ≠ ⊥)
    (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (u : (U : Submodule K W)) (hu : u ≠ 0) :
    ∃ g ∈ Q, rho g (u : W) ≠ (u : W) := by
  have hmove := SemilinearScalarKernel.all_sylows_move_of_scalar_intersection K E model
    (faithful (blockRepresentation rho (U : Submodule K W))) hq P hscalar
    (S.blockImageSylow hq Q hQ U) u hu
  exact S.exists_ambient_mover_of_blockImageSylow_mover hq Q hQ U u hmove

/-- The same unconditional movement conclusion on the actual field
coordinate chosen by the base-block semilinear model. -/
theorem System.ambient_sylows_move_coordinate_of_image_scalar_intersection
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : q.Prime)
    (P : Sylow q (Image (blockRepresentation rho (U : Submodule K W))))
    (hscalar : P.toSubgroup ⊓ (galoisPart K E model.hom).ker ≠ ⊥)
    (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (x : FiniteFieldCoordinates.NonzeroField (E := E)) :
    ∃ g ∈ Q, rho g (model.coordinate x.val : W) ≠ (model.coordinate x.val : W) :=
  S.ambient_sylows_move_nonzero_of_image_scalar_intersection E U model hq P hscalar Q hQ
    (model.coordinate x.val) (model.coordinate.map_ne_zero_iff.mpr x.property)

/-- An actual ambient source Sylow can be used for the scalar-intersection
test. The target may be any ambient Sylow fixing all the blocks. -/
theorem System.ambient_sylows_move_nonzero_of_ambient_scalar_intersection
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : q.Prime) (P : Sylow q H)
    (hP : ∀ g ∈ P, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (hscalar : (S.blockImageSylow hq P hP U).toSubgroup ⊓
      (galoisPart K E model.hom).ker ≠ ⊥)
    (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (u : (U : Submodule K W)) (hu : u ≠ 0) :
    ∃ g ∈ Q, rho g (u : W) ≠ (u : W) :=
  S.ambient_sylows_move_nonzero_of_image_scalar_intersection E U model hq
    (S.blockImageSylow hq P hP U) hscalar Q hQ u hu

end Huppert.RepresentationBlocks
