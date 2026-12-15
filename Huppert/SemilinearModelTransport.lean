import Huppert.RepresentationImage
import Huppert.LiuYangInput

/-!
# Transporting the semilinear model of the actual representation

Pullback, faithful-image descent, and linear conjugacy preserve the actual
intertwining identity. Thus a model for the image of a block acts on that
block itself; no unrelated semilinear embedding is substituted.
-/

namespace Huppert.SemilinearAction

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
variable {H G W V : Type*} [Group H] [Group G]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
variable {rho : Representation K H W} (model : Model K E rho)

/-- Pull back the actual model along a group homomorphism. -/
def Model.pullback (f : G →* H) : Model K E (rho.comp f) where
  coordinate := model.coordinate
  hom := model.hom.comp f
  intertwine g x := model.intertwine (f g) x

/-- Transport across a linear identification intertwining the two actions. -/
def Model.transport (rho' : Representation K G V) (f : G →* H)
    (e : W ≃ₗ[K] V)
    (he : ∀ g w, rho' g (e w) = e (rho (f g) w)) : Model K E rho' where
  coordinate := model.coordinate.trans e
  hom := model.hom.comp f
  intertwine g x := by
    change rho' g (e (model.coordinate x)) =
      e (model.coordinate (linearAction K E (model.hom (f g)) x))
    rw [he, model.intertwine]

/-- Equal original actions give equal semilinear elements. -/
theorem Model.hom_eq_of_representation_eq (g h : H) (heq : rho g = rho h) :
    model.hom g = model.hom h := by
  apply linearAction_injective K E
  ext x
  apply model.coordinate.injective
  rw [← model.intertwine, ← model.intertwine, heq]

/-- The original action kernel is also the kernel of the semilinear model. -/
theorem Model.image_kernel_le :
    (RepresentationImage.toImage rho).ker ≤ model.hom.ker := by
  intro g hg
  have hrep : rho g = rho 1 := by
    have heq := congrArg (RepresentationImage.representation rho)
      (MonoidHom.mem_ker.mp hg)
    simpa only [RepresentationImage.representation_toImage, map_one] using heq
  change model.hom g = 1
  rw [model.hom_eq_of_representation_eq K E g 1 hrep, map_one]

/-- Descend the semilinear model to the faithful image, on the same vectors. -/
noncomputable def Model.toImage :
    Model K E (RepresentationImage.representation rho) := by
  let f := RepresentationImage.toImage rho
  let hf := RepresentationImage.toImage_surjective rho
  let data : {beta : H →* GroupModel K E // f.ker ≤ beta.ker} :=
    ⟨model.hom, model.image_kernel_le K E⟩
  let beta := f.liftOfSurjective hf data
  refine ⟨model.coordinate, beta, ?_⟩
  intro g x
  obtain ⟨h, rfl⟩ := hf g
  have hb : beta (f h) = model.hom h :=
    f.liftOfRightInverse_comp_apply (Function.surjInv hf)
      (Function.rightInverse_surjInv hf) data h
  change rho h (model.coordinate x) = model.coordinate (linearAction K E (beta (f h)) x)
  rw [hb]
  exact model.intertwine h x

/-- The faithful image model pulls back to the original representation. -/
def Model.ofImage (m : Model K E (RepresentationImage.representation rho)) :
    Model K E rho where
  coordinate := m.coordinate
  hom := m.hom.comp (RepresentationImage.toImage rho)
  intertwine g x := m.intertwine (RepresentationImage.toImage rho g) x

end Huppert.SemilinearAction

namespace Huppert.LinearClassification

variable {H W : Type*} [Group H] [AddCommGroup W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W)

/-- Semilinearity is unchanged on passing to the actual faithful image. -/
theorem isSemilinear_image_iff :
    IsSemilinear r (RepresentationImage.representation rho) ↔ IsSemilinear r rho := by
  constructor
  · rintro ⟨m⟩
    exact ⟨m.ofImage _ _⟩
  · rintro ⟨m⟩
    exact ⟨m.toImage _ _⟩

end Huppert.LinearClassification
