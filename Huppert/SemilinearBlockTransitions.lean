import Huppert.BlockModelTransport
import Huppert.SemilinearBlockCoordinates
import Huppert.SemilinearSimultaneousChoice

/-!
# Semilinear transitions between actual transported block coordinates

Every coordinate map is the fixed base model followed by the action of
an actual group transporter. A group element between two blocks therefore
acts in these coordinates through the actual base stabilizer element
`e⁻¹ * g * d`. The residue change is the corresponding unit affine map.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)
variable (U0 U V : Submodule k W) (d e g : H)
variable (hd : translate rho d U0 = U) (he : translate rho e U0 = V)
variable (hg : translate rho g U = V)

/-- The actual base-stabilizer element associated to two transporters
and a group element mapping their target blocks. -/
def modelTransition : stabilizer rho U0 :=
  ⟨e⁻¹ * g * d, by
    change translate rho (e⁻¹ * g * d) U0 = U0
    rw [translate_mul, translate_mul, hd, hg]
    exact inverse_translates_block rho U0 V e he⟩

@[simp] theorem modelTransition_val :
    (modelTransition rho U0 U V d e g hd he hg : H) = e⁻¹ * g * d := rfl

variable (E : Type*) [Field E] [Algebra k E]
variable (model : Model k E (blockRepresentation rho U0))

/-- Coordinates on the target block are obtained from the fixed base
model using the original representation's actual transporter. -/
def transportedFieldCoordinate : E ≃ₗ[k] U :=
  model.coordinate.trans (blockLinearEquiv rho U0 U d hd)

/-- The original group action intertwines the two transported field
coordinates with the model image of the actual transition element. -/
theorem transportedFieldCoordinate_intertwines (x : E) :
    blockLinearEquiv rho U V g hg
      (transportedFieldCoordinate rho U0 U d hd E model x) =
    transportedFieldCoordinate rho U0 V e he E model
      (linearAction k E (model.hom (modelTransition rho U0 U V d e g hd he hg)) x) := by
  have hbase := congrArg (fun u : U0 => (u : W))
    (model.intertwine (modelTransition rho U0 U V d e g hd he hg) x)
  change rho (e⁻¹ * g * d) (model.coordinate x : W) =
    (model.coordinate (linearAction k E
      (model.hom (modelTransition rho U0 U V d e g hd he hg)) x) : W) at hbase
  apply Subtype.ext
  change rho g (rho d (model.coordinate x : W)) =
    rho e (model.coordinate (linearAction k E
      (model.hom (modelTransition rho U0 U V d e g hd he hg)) x) : W)
  rw [← hbase]
  change (rho g * rho d) (model.coordinate x : W) =
    (rho e * rho (e⁻¹ * g * d)) (model.coordinate x : W)
  rw [← map_mul, ← map_mul]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The coordinate of an arbitrary actual block vector transforms by
the same semilinear element. -/
theorem transportedFieldCoordinate_action (u : U) :
    (transportedFieldCoordinate rho U0 V e he E model).symm
      (blockLinearEquiv rho U V g hg u) =
    linearAction k E (model.hom (modelTransition rho U0 U V d e g hd he hg))
      ((transportedFieldCoordinate rho U0 U d hd E model).symm u) := by
  have h := transportedFieldCoordinate_intertwines rho U0 U V d e g hd he hg E model
    ((transportedFieldCoordinate rho U0 U d hd E model).symm u)
  rw [LinearEquiv.apply_symm_apply] at h
  exact (congrArg (transportedFieldCoordinate rho U0 V e he E model).symm h).trans
    ((transportedFieldCoordinate rho U0 V e he E model).symm_apply_apply _)

variable {rho} (S : System rho) (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))

/-- A coherent family of actual field coordinates from one fixed model. -/
def System.fieldCoordinates (B : S.blocks) : E ≃ₗ[k] (B : Submodule k W) :=
  transportedFieldCoordinate rho (B0 : Submodule k W) (B : Submodule k W)
    (t B) (ht B) E base

/-- The transition is evaluated in the original base-block stabilizer. -/
def System.semilinearTransition (g : H) (B : S.blocks) : stabilizer rho (B0 : Submodule k W) := by
  letI := S.indexAction
  exact modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
    ((g • B : S.blocks) : Submodule k W) (t B) (t (g • B)) g (ht B) (ht (g • B)) rfl

theorem System.semilinearTransition_val :
    letI := S.indexAction
    ∀ (g : H) (B : S.blocks),
      (S.semilinearTransition B0 t ht g B : H) = (t (g • B))⁻¹ * g * t B := by
  intro g B
  rfl

/-- The nonzero field element corresponding to an actual nonzero block vector. -/
def System.fieldVector (B : S.blocks)
    (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B) :
    FiniteFieldCoordinates.NonzeroField (E := E) :=
  ⟨(S.fieldCoordinates E B0 base t ht B).symm ⟨u.val, u.property.1⟩, by
    apply (S.fieldCoordinates E B0 base t ht B).symm.map_ne_zero_iff.mpr
    intro h
    exact u.property.2 (congrArg Subtype.val h)⟩

/-- Cross-block transport becomes the actual semilinear transition on
the field coordinates; the equality includes the nonzero domains. -/
theorem System.fieldVector_transport :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : H) (B : S.blocks)
      (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B),
    S.fieldVector E B0 base t ht (g • B)
      (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u) =
    FiniteFieldCoordinates.semilinearImage
      (coefficient k E base.hom (S.semilinearTransition B0 t ht g B))
      ((galoisPart k E base.hom) (S.semilinearTransition B0 t ht g B)).toRingEquiv
      (S.fieldVector E B0 base t ht B u) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro g B u
  apply Subtype.ext
  change (S.fieldCoordinates E B0 base t ht (g • B)).symm
    (blockLinearEquiv rho (B : Submodule k W) ((g • B : S.blocks) : Submodule k W) g rfl
      ⟨u.val, u.property.1⟩) =
    linearAction k E (base.hom (S.semilinearTransition B0 t ht g B))
      ((S.fieldCoordinates E B0 base t ht B).symm ⟨u.val, u.property.1⟩)
  exact transportedFieldCoordinate_action rho (B0 : Submodule k W)
    (B : Submodule k W) ((g • B : S.blocks) : Submodule k W)
    (t B) (t (g • B)) g (ht B) (ht (g • B)) rfl E base ⟨u.val, u.property.1⟩

variable [Fintype k] [Finite E]
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- The cross-block affine law uses the actual unit multiplier and
coefficient translation, in the coordinates consumed by the checked CRT. -/
theorem System.blockFieldResidue_transport :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : H) (B : S.blocks)
      (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B),
    blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm (g • B)
      (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u) =
    (multiplier k E hm base.hom (S.semilinearTransition B0 t ht g B) : ZMod m) *
      blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B u +
      translation k E hm xi hxi base.hom (S.semilinearTransition B0 t ht g B) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro g B u
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (S.fieldVector E B0 base t ht (g • B)
      (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u)) = _
  rw [S.fieldVector_transport E B0 base t ht g B u]
  exact fieldResidue_galois k E hm xi hxi
    ((galoisPart k E base.hom) (S.semilinearTransition B0 t ht g B))
    (coefficient k E base.hom (S.semilinearTransition B0 t ht g B))
    (S.fieldVector E B0 base t ht B u)

end Huppert.RepresentationBlocks
