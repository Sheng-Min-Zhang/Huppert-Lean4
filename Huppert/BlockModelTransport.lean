import Huppert.SemilinearModelTransport

/-!
# Linear conjugacy of actual block representations

The transporter is an element of the original acting group. Its linear
map identifies the actual subspaces, and conjugation identifies their
stabilizer actions. Semilinearity therefore propagates between blocks.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W) (U V : Submodule k W) (t : H)
variable (ht : translate rho t U = V)

include ht in
theorem inverse_translates_block : translate rho t⁻¹ V = U := by
  have h := congrArg (translate rho t⁻¹) ht
  rw [← translate_mul, inv_mul_cancel, translate_one] at h
  exact h.symm

/-- The ambient action identifies the actual source and target subspaces. -/
def blockLinearEquiv : U ≃ₗ[k] V where
  toFun u := ⟨rho t u, by
    rw [← ht]
    exact ⟨u, u.property, rfl⟩⟩
  invFun v := ⟨rho t⁻¹ v, by
    rw [← inverse_translates_block rho U V t ht]
    exact ⟨v, v.property, rfl⟩⟩
  left_inv u := Subtype.ext ((linearEquiv rho t).left_inv (u : W))
  right_inv v := Subtype.ext ((linearEquiv rho t).right_inv (v : W))
  map_add' u v := Subtype.ext ((rho t).map_add (u : W) (v : W))
  map_smul' a u := Subtype.ext ((rho t).map_smul a (u : W))

/-- Pull a target block stabilizer back by the actual transporter. -/
def conjugateBlockStabilizer : stabilizer rho V →* stabilizer rho U where
  toFun h := ⟨t⁻¹ * (h : H) * t, by
    change translate rho (t⁻¹ * (h : H) * t) U = U
    rw [translate_mul, translate_mul, ht, h.property]
    exact inverse_translates_block rho U V t ht⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' h g := by apply Subtype.ext; simp [mul_assoc]

/-- The transporter intertwines the two concrete block representations. -/
theorem blockLinearEquiv_intertwines (h : stabilizer rho V) (u : U) :
    blockRepresentation rho V h (blockLinearEquiv rho U V t ht u) =
      blockLinearEquiv rho U V t ht
        (blockRepresentation rho U (conjugateBlockStabilizer rho U V t ht h) u) := by
  apply Subtype.ext
  change (rho (h : H) * rho t) (u : W) =
    (rho t * rho (t⁻¹ * (h : H) * t)) (u : W)
  rw [← map_mul, ← map_mul]
  simp [mul_assoc]

/-- A semilinear model on one block transports with its exact field. -/
def blockSemilinearModel {E : Type*} [Field E] [Algebra k E]
    (m : SemilinearAction.Model k E (blockRepresentation rho U)) :
    SemilinearAction.Model k E (blockRepresentation rho V) :=
  m.transport k E (blockRepresentation rho V)
    (conjugateBlockStabilizer rho U V t ht) (blockLinearEquiv rho U V t ht)
    (blockLinearEquiv_intertwines rho U V t ht)

end Huppert.RepresentationBlocks

namespace Huppert.LinearClassification

open RepresentationBlocks

variable {H W : Type*} [Group H] [AddCommGroup W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W)

/-- Semilinearity with the canonical field is preserved by actual block transport. -/
theorem isSemilinear_block_transport (U V : Submodule (ZMod r) W) (t : H)
    (ht : translate rho t U = V)
    (hsemi : IsSemilinear r (blockRepresentation rho U)) :
    IsSemilinear r (blockRepresentation rho V) := by
  obtain ⟨m⟩ := hsemi
  have hdim := (blockLinearEquiv rho U V t ht).finrank_eq
  change Nonempty (SemilinearAction.Model (ZMod r)
    (GaloisField r (Module.finrank (ZMod r) V)) (blockRepresentation rho V))
  rw [← hdim]
  exact ⟨blockSemilinearModel rho U V t ht m⟩

/-- Passing to faithful block images and transporting the block do not
alter the semilinear alternative. -/
theorem isSemilinear_block_image_iff (U V : Submodule (ZMod r) W) (t : H)
    (ht : translate rho t U = V) :
    IsSemilinear r (RepresentationImage.representation (blockRepresentation rho U)) ↔
      IsSemilinear r (RepresentationImage.representation (blockRepresentation rho V)) := by
  rw [isSemilinear_image_iff, isSemilinear_image_iff]
  constructor
  · exact isSemilinear_block_transport r rho U V t ht
  · exact isSemilinear_block_transport r rho V U t⁻¹
      (inverse_translates_block rho U V t ht)

end Huppert.LinearClassification
