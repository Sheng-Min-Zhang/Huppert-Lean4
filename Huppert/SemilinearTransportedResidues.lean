import Huppert.SemilinearBlockPullback

/-!
# Simultaneous residues for actual transporter families

All affine parameters in the CRT are calculated from actual transporter
changes of one fixed semilinear model. This realizes on one actual vector
the local residue conditions coming from different subgroup transports.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Fintype k] [Group H]
  [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)
variable (E : Type*) [Field E] [Algebra k E] [Finite E] (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)

include t ht

/-- Prescriptions in any finite family of actual transported field
coordinates hold simultaneously on one full-support ambient vector. -/
theorem System.exists_fullSupport_for_transporter_residues
    {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hdiv : ∀ i, m i ∣ Nat.card E - 1)
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (s : ι → S.blocks → H)
    (hs : ∀ i B, translate rho (s i B) (B0 : Submodule k W) = (B : Submodule k W))
    (target : (i : ι) → S.blocks → ZMod (m i)) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule k W)
    let hV := assemble_bijective V S.internal
    ∃ w : fullSupport V hV S.permutes, ∀ i B,
      blockFieldResidue V (S.fieldCoordinates E B0 base (s i) (hs i))
        xi hxi (hdiv i) B (nonzeroCoordinate V S.permutes hV w B) = target i B := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  let V := fun B : S.blocks => (B : Submodule k W)
  let hV := assemble_bijective V S.internal
  let a : (i : ι) → S.blocks → (ZMod (m i))ˣ := fun i B =>
    multiplier k E (hdiv i) base.hom (S.coordinateChange B0 t ht (s i) (hs i) B)
  let b : (i : ι) → S.blocks → ZMod (m i) := fun i B =>
    translation k E (hdiv i) xi hxi base.hom (S.coordinateChange B0 t ht (s i) (hs i) B)
  obtain ⟨w, hw⟩ := exists_fullSupport_with_affine_residues V hV S.permutes
    (S.fieldCoordinates E B0 base t ht) xi hxi m hm hdiv hcop a b target
  refine ⟨w, ?_⟩
  intro i B
  rw [S.blockFieldResidue_coordinateChange E B0 base t ht (s i) (hs i) xi hxi (hdiv i)
    B (nonzeroCoordinate V S.permutes hV w B)]
  exact hw i B

end Huppert.RepresentationBlocks
