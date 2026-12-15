import Huppert.SemilinearOddAffine
import Huppert.AffineSelectedTarget

/-!
# Actual odd-prime statistic targets

The local scalar-free witness supplies the whole-group affine action.
The internal affine dichotomy then chooses one statistic target and proves
the exact Frobenius alternative for every actual vector realizing it.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates RepresentationImage
open LinearClassification

variable {K H W : Type*} [Field K] [Fintype K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} [Representation.IsIrreducible rho]
variable (S : System rho) (E : Type*) [Field E] [Algebra K E] [Finite E]
variable (U : S.blocks)
variable (model : Model K E (RepresentationImage.representation
  (blockRepresentation rho (U : Submodule K W))))
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- All the affine-image alternatives are internal; the only prescribed
data retained for the global vector construction are actual transporters
and one residue target. -/
theorem System.exists_odd_statistic_target {q v n0 ell : ℕ} (hq : q.Prime)
    (hodd : Odd q) (hell : ell.Prime) (hm : ell ∣ Nat.card E - 1)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (hcop : q.Coprime n0)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hY : ¬ q ∣ Nat.card Y)
    (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w)
    (hscalar : (S.blockImageSylow hq Q hQ U).toSubgroup ⊓
      (galoisPart K E model.hom).ker = ⊥) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule K W)
    let hV := assemble_bijective V S.internal
    let f := S.blockResidue E U (model.ofImage K E) xi hxi hm
    ∃ t : S.blocks → H, ∃ ht : ∀ B, t B • U = B,
      ∃ y : ZMod ell, ∀ w : fullSupport V hV S.permutes,
        blockStatistic V hV S.permutes U t ht f w = y →
        ¬ q ∣ (vectorStabilizer rho w.val).index →
        ∃ F : FrobeniusData H q, F.ell = ell ∧
          F.ell ∣ (vectorStabilizer rho w.val).index := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  let V := fun B : S.blocks => (B : Submodule K W)
  let hV := assemble_bijective V S.internal
  let f := S.blockResidue E U (model.ofImage K E) xi hxi hm
  obtain ⟨a, ha, t, ht, _htmem, _chi, phi, _hext, _hkill, _hmult,
    himage, _hequiv, _hsurj, hdiv⟩ :=
    S.exists_odd_affine_data E U model xi hxi hq hm hdegree horder hcop
      Y hY Q hQ hnontrivial hscalar
  obtain ⟨y, hy⟩ := AffineOrbitAlternative.exists_statistic_target hell hq hodd ha phi
    himage (blockStatistic V hV S.permutes U t ht f)
    (fun w => (vectorStabilizer rho w.val).index) hdiv
  exact ⟨t, ht, y, hy⟩

end Huppert.RepresentationBlocks
