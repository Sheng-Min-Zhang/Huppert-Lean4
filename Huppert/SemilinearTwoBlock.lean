import Huppert.SemilinearTwoAction
import Huppert.SemilinearBlockSylow

/-!
# A common two-primary residue on the actual base block

The semilinear model belongs to the faithful image of the actual block
representation. A nontrivial scalar-free image Sylow has even Galois
image. The proved two-primary residue theorem then supplies one residue
which excludes every image Sylow. Image elements are lifted back into
the original ambient Sylow subgroup, acting on the original block.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}

/-- A mover in the actual block image Sylow lifts to a mover in the
original ambient Sylow subgroup, on the same original block vector. -/
theorem System.exists_ambient_mover_of_blockImageSylow_mover
    (S : System rho) {q : ℕ} (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule K W) = U)
    (U : S.blocks) (u : (U : Submodule K W))
    (hmove : ∃ a : Image (blockRepresentation rho (U : Submodule K W)),
      a ∈ S.blockImageSylow hq Q hQ U ∧
        representation (blockRepresentation rho (U : Submodule K W)) a u ≠ u) :
    ∃ g ∈ Q, rho g (u : W) ≠ (u : W) := by
  obtain ⟨a, ha, hmove⟩ := hmove
  let B := blockRepresentation rho (U : Submodule K W)
  have hmap : a ∈ (Q.subtype (S.sylow_le_stabilizer hq Q hQ Q U)).toSubgroup.map
      (toImage B) := ha
  obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.mp hmap
  refine ⟨(g : H), hg, ?_⟩
  intro hfixed
  apply hmove
  rw [← hga]
  change B g u = u
  exact Subtype.ext hfixed

variable [Fintype K] (E : Type*) [Field E] [Algebra K E] [Finite E]

/-- One scalar-free nontrivial Sylow in the actual faithful block image
produces one residue excluding every ambient Sylow two-subgroup which
fixes all blocks. The final clause expresses the same result directly
on nonzero model-field coordinates of that original block. -/
theorem System.exists_two_block_residue_of_scalar_free_image
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
    (hodd : Odd (Fintype.card K))
    (P : Sylow 2 (Image (blockRepresentation rho (U : Submodule K W))))
    (hPne : P.toSubgroup ≠ ⊥)
    (hscalar : P.toSubgroup ⊓ (galoisPart K E model.hom).ker = ⊥) :
    ∃ k : ℕ, ∃ hm : 2 ^ (k + 1) ∣ Nat.card E - 1,
      ∃ y : ZMod (2 ^ (k + 1)),
        (∀ u : NonzeroVector (U : Submodule K W),
          model.residue K E xi hxi hm u = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
            ∃ g ∈ Q, rho g (u.val : W) ≠ (u.val : W)) ∧
        (∀ x : FiniteFieldCoordinates.NonzeroField (E := E),
          FiniteFieldCoordinates.fieldResidue xi hxi hm x = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
            ∃ g ∈ Q, rho g (model.coordinate x.val : W) ≠ (model.coordinate x.val : W)) := by
  obtain ⟨a, ha, _hcard, hGalois, _hdegree⟩ :=
    SemilinearScalarKernel.galois_image_positive_prime_power K E model.hom
      Nat.prime_two P.toSubgroup P.isPGroup' hPne hscalar
  have heven : 2 ∣ Nat.card (P.toSubgroup.map (galoisPart K E model.hom)) := by
    rw [hGalois]
    exact dvd_pow_self 2 ha.ne'
  obtain ⟨k, hm, y, hy⟩ := SemilinearTwoAction.exists_model_residue_excluding_every_sylow
    K E xi hxi model hodd P.toSubgroup heven
  have hactual : ∀ u : NonzeroVector (U : Submodule K W),
      model.residue K E xi hxi hm u = y → ∀ Q : Sylow 2 H,
        (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
        ∃ g ∈ Q, rho g (u.val : W) ≠ (u.val : W) := by
    intro u hu Q hQ
    exact S.exists_ambient_mover_of_blockImageSylow_mover Nat.prime_two Q hQ U u.val
      (hy u hu (S.blockImageSylow Nat.prime_two Q hQ U))
  refine ⟨k, hm, y, hactual, ?_⟩
  intro x hx Q hQ
  let u := (model.nonzeroCoordinate K E).symm x
  have hu : model.residue K E xi hxi hm u = y := by
    change FiniteFieldCoordinates.fieldResidue xi hxi hm
      ((model.nonzeroCoordinate K E) ((model.nonzeroCoordinate K E).symm x)) = y
    rw [Equiv.apply_symm_apply]
    exact hx
  exact hactual u hu Q hQ

variable [Representation.IsIrreducible rho]

/-- The preceding common residue is obtained from a scalar-free image
of an actual ambient Sylow with nontrivial action. Nontriviality of the
image is derived from irreducibility and the actual fixed block system. -/
theorem System.exists_two_block_residue_of_ambient_scalar_free
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
    (hodd : Odd (Fintype.card K)) (Q₀ : Sylow 2 H)
    (hQ₀ : ∀ g ∈ Q₀, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (hnontrivial : ∃ g ∈ Q₀, ∃ w : W, rho g w ≠ w)
    (hscalar : (S.blockImageSylow Nat.prime_two Q₀ hQ₀ U).toSubgroup ⊓
      (galoisPart K E model.hom).ker = ⊥) :
    ∃ k : ℕ, ∃ hm : 2 ^ (k + 1) ∣ Nat.card E - 1,
      ∃ y : ZMod (2 ^ (k + 1)),
        (∀ u : NonzeroVector (U : Submodule K W),
          model.residue K E xi hxi hm u = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
            ∃ g ∈ Q, rho g (u.val : W) ≠ (u.val : W)) ∧
        (∀ x : FiniteFieldCoordinates.NonzeroField (E := E),
          FiniteFieldCoordinates.fieldResidue xi hxi hm x = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
            ∃ g ∈ Q, rho g (model.coordinate x.val : W) ≠ (model.coordinate x.val : W)) :=
  S.exists_two_block_residue_of_scalar_free_image E U model xi hxi hodd
    (S.blockImageSylow Nat.prime_two Q₀ hQ₀ U)
    (S.blockImageSylow_ne_bot Nat.prime_two Q₀ hQ₀ hnontrivial U) hscalar

end Huppert.RepresentationBlocks
