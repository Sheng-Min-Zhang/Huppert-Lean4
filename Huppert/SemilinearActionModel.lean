import Huppert.SemilinearAction
import Huppert.SemilinearScalar
import Huppert.FiniteFieldGaloisCoordinates

/-!
# A semilinear model of the current representation

The model includes an actual base-field-linear identification and an
intertwining identity with the current representation. This ensures that
the scalar and coordinate theorems concern that representation, rather
than an unrelated abstract embedding of its acting group.
-/

namespace Huppert.SemilinearAction

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
variable {H W : Type*} [Group H] [AddCommGroup W] [Module K W]

/-- The concrete content of the semilinear alternative for a representation.
Its existence is the alternative's condition; none of its consequences is
postulated as a new theorem. -/
structure Model (rho : Representation K H W) where
  coordinate : E ≃ₗ[K] W
  hom : H →* GroupModel K E
  intertwine : ∀ (g : H) (x : E),
    rho g (coordinate x) = coordinate (linearAction K E (hom g) x)

variable {rho : Representation K H W}
variable (model : Model K E rho)

theorem Model.coordinate_action (g : H) (w : W) :
    model.coordinate.symm (rho g w) =
      linearAction K E (model.hom g) (model.coordinate.symm w) := by
  apply model.coordinate.injective
  simpa only [LinearEquiv.apply_symm_apply] using
    model.intertwine g (model.coordinate.symm w)

theorem Model.representation_eq :
    rho = transportedRepresentation K E model.hom model.coordinate := by
  ext g w
  rw [transportedRepresentation_apply]
  change rho g w = model.coordinate
    (((model.hom g).left : E) * (model.hom g).right (model.coordinate.symm w))
  have h := model.intertwine g (model.coordinate.symm w)
  simpa only [LinearEquiv.apply_symm_apply, linearAction_apply] using h

/-- A fixed-vector condition on the actual representation transfers to the
semilinear field action. -/
theorem Model.fixedPointFree_transfer (z : H)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    ∀ y : E, (coefficient K E model.hom z : E) *
      automorphismPart K E model.hom z y = y → y = 0 := by
  intro y hy
  apply model.coordinate.injective
  rw [map_zero]
  apply hfixed
  rw [model.intertwine]
  exact congrArg model.coordinate hy

/-- The previously proved scalar theorem now applies directly to the
current representation, with no separately assumed cocycle equation. -/
theorem Model.central_prime_scalar [Finite H] (z : H) (hz : (orderOf z).Prime)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hcentral : ∀ g : H, Commute g z) :
    automorphismPart K E model.hom z = 1 ∧
      orderOf (coefficient K E model.hom z : E) = orderOf z ∧
      ∀ g, automorphismPart K E model.hom g
        (coefficient K E model.hom z : E) = (coefficient K E model.hom z : E) :=
  SemilinearScalar.scalar_and_central_automorphism_invariance
    (automorphismPart K E model.hom) (coefficient K E model.hom)
    (coefficient_mul K E model.hom) z hz
    (model.fixedPointFree_transfer K E z hfixed) hcentral

abbrev NonzeroVector (W : Type*) [Zero W] := {w : W // w ≠ 0}

/-- The actual nonzero-vector action, obtained from the given representation. -/
def nonzeroAction (rho : Representation K H W) (g : H)
    (w : NonzeroVector W) : NonzeroVector W :=
  ⟨rho g w.val, fun h => w.property ((rho.apply_bijective g).injective
    (h.trans (map_zero (rho g)).symm))⟩

/-- Nonzero vectors of the current representation are genuinely in bijection
with nonzero elements of the model field. -/
def Model.nonzeroCoordinate : NonzeroVector W ≃ FiniteFieldCoordinates.NonzeroField (E := E) where
  toFun w := ⟨model.coordinate.symm w.val, model.coordinate.symm.map_ne_zero_iff.mpr w.property⟩
  invFun x := ⟨model.coordinate x.val, model.coordinate.map_ne_zero_iff.mpr x.property⟩
  left_inv w := Subtype.ext (model.coordinate.apply_symm_apply w.val)
  right_inv x := Subtype.ext (model.coordinate.symm_apply_apply x.val)

theorem Model.nonzeroCoordinate_action (g : H) (w : NonzeroVector W) :
    model.nonzeroCoordinate K E (nonzeroAction K rho g w) =
      FiniteFieldCoordinates.semilinearImage (coefficient K E model.hom g)
        ((galoisPart K E model.hom) g).toRingEquiv (model.nonzeroCoordinate K E w) := by
  apply Subtype.ext
  exact model.coordinate_action K E g w.val

variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- Exponent residues, on nonzero vectors of the current representation. -/
noncomputable def Model.residue (w : NonzeroVector W) : ZMod m :=
  FiniteFieldCoordinates.fieldResidue xi hxi hm (model.nonzeroCoordinate K E w)

theorem Model.residue_surjective : Function.Surjective (model.residue K E xi hxi hm) :=
  (FiniteFieldCoordinates.fieldResidue_surjective xi hxi hm).comp
    (model.nonzeroCoordinate K E).surjective

/-- A single Frobenius exponent gives the affine transformation law for all
nonzero vectors under an element of the original acting group. -/
theorem Model.residue_action [Fintype K] [Finite E] (g : H) :
    ∃ k : Fin (Module.finrank K E), ∀ w : NonzeroVector W,
      model.residue K E xi hxi hm (nonzeroAction K rho g w) =
        (Fintype.card K : ZMod m) ^ (k : ℕ) * model.residue K E xi hxi hm w +
          FiniteFieldCoordinates.residue xi hxi hm (coefficient K E model.hom g) := by
  obtain ⟨k, hk⟩ := FiniteFieldGaloisCoordinates.fieldResidue_galois
    K E xi hxi hm ((galoisPart K E model.hom) g)
  refine ⟨k, ?_⟩
  intro w
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (model.nonzeroCoordinate K E (nonzeroAction K rho g w)) = _
  rw [model.nonzeroCoordinate_action]
  exact hk (coefficient K E model.hom g) (model.nonzeroCoordinate K E w)

end Huppert.SemilinearAction
