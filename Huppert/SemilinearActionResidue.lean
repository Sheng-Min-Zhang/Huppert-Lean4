import Huppert.SemilinearActionModel
import Huppert.FiniteFieldMultiplier
import Huppert.AffineSum
import Huppert.AffineDichotomy

/-!
# Actual affine residue homomorphisms of semilinear actions

For every divisor of the multiplicative-group order of a finite field,
Frobenius gives a unit multiplier. The genuine semilinear coefficient
cocycle gives an additive residue cocycle. They construct an actual affine
homomorphism, equivariant with the residue map on nonzero vectors of the
current representation.
-/

namespace Huppert.SemilinearActionResidue

open SemilinearAction

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

include hm

theorem base_pow_degree_eq_one :
    (Fintype.card K : ZMod m) ^ Module.finrank K E = 1 := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  have hcard : Nat.card E = Fintype.card K ^ Module.finrank K E := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]
  have hle : 1 ≤ Nat.card E := Nat.card_pos
  have hzero := (ZMod.natCast_eq_zero_iff (Nat.card E - 1) m).mpr hm
  rw [Nat.cast_sub hle, Nat.cast_one, sub_eq_zero] at hzero
  rwa [hcard, Nat.cast_pow] at hzero

theorem base_isUnit : IsUnit (Fintype.card K : ZMod m) :=
  IsUnit.of_pow_eq_one (base_pow_degree_eq_one K E hm) Module.finrank_pos.ne'

noncomputable def baseUnit : (ZMod m)ˣ := (base_isUnit K E hm).unit

@[simp] theorem baseUnit_val : (baseUnit K E hm : ZMod m) = Fintype.card K :=
  IsUnit.unit_spec _

theorem baseUnit_order_dvd : orderOf (baseUnit K E hm) ∣ Module.finrank K E := by
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, baseUnit_val] using
    base_pow_degree_eq_one K E hm

noncomputable def galoisMultiplier : Gal(E/K) →* (ZMod m)ˣ :=
  FiniteFieldMultiplier.multiplier K E (baseUnit K E hm) (baseUnit_order_dvd K E hm)

@[simp] theorem galoisMultiplier_frobenius_pow (k : ℕ) :
    (galoisMultiplier K E hm (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ k) : ZMod m) =
      (Fintype.card K : ZMod m) ^ k := by
  rw [map_pow]
  change ((FiniteFieldMultiplier.multiplier K E (baseUnit K E hm)
    (baseUnit_order_dvd K E hm) (FiniteField.frobeniusAlgEquivOfAlgebraic K E)) ^ k : ZMod m) = _
  rw [FiniteFieldMultiplier.multiplier_frobenius]
  simp only [baseUnit_val]

variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

omit [Fintype K] [Algebra K E] [Finite E] in
theorem residue_one : FiniteFieldCoordinates.residue xi hxi hm (1 : Eˣ) = 0 := by
  change ((FiniteFieldCoordinates.residueHom xi hxi hm) 1).toAdd = 0
  rw [map_one]
  rfl

theorem residue_galois (s : Gal(E/K)) (u : Eˣ) :
    FiniteFieldCoordinates.residue xi hxi hm (Units.mapEquiv s.toRingEquiv.toMulEquiv u) =
      (galoisMultiplier K E hm s : ZMod m) * FiniteFieldCoordinates.residue xi hxi hm u := by
  obtain ⟨k, rfl⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  have heq : Units.mapEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ (k : ℕ)).toRingEquiv.toMulEquiv u =
      u ^ (Fintype.card K ^ (k : ℕ)) := by
    apply Units.ext
    exact FiniteFieldGaloisCoordinates.frobenius_pow_apply K E k u
  rw [heq, FiniteFieldCoordinates.residue_pow, galoisMultiplier_frobenius_pow, Nat.cast_pow]

theorem fieldResidue_galois (s : Gal(E/K)) (a : Eˣ)
    (x : FiniteFieldCoordinates.NonzeroField (E := E)) :
    FiniteFieldCoordinates.fieldResidue xi hxi hm (FiniteFieldCoordinates.semilinearImage a s.toRingEquiv x) =
      (galoisMultiplier K E hm s : ZMod m) * FiniteFieldCoordinates.fieldResidue xi hxi hm x +
        FiniteFieldCoordinates.residue xi hxi hm a := by
  obtain ⟨k, rfl⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  rw [galoisMultiplier_frobenius_pow]
  exact FiniteFieldGaloisCoordinates.fieldResidue_frobenius_pow K E xi hxi hm a k x

variable {H : Type*} [Group H] (beta : H →* GroupModel K E)

noncomputable def multiplier : H →* (ZMod m)ˣ :=
  (galoisMultiplier K E hm).comp (galoisPart K E beta)

noncomputable def translation (g : H) : ZMod m :=
  FiniteFieldCoordinates.residue xi hxi hm (coefficient K E beta g)

theorem translation_mul (g h : H) :
    translation K E hm xi hxi beta (g * h) =
      (multiplier K E hm beta g : ZMod m) * translation K E hm xi hxi beta h +
        translation K E hm xi hxi beta g := by
  have hcoef : coefficient K E beta (g * h) = coefficient K E beta g *
      Units.mapEquiv ((galoisPart K E beta) g).toRingEquiv.toMulEquiv (coefficient K E beta h) := by
    apply Units.ext
    exact coefficient_mul K E beta g h
  unfold translation
  rw [hcoef, FiniteFieldCoordinates.residue_mul, residue_galois]
  exact add_comm _ _

private abbrev singletonAction : MulAction H Unit where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

noncomputable def permHom : H →* Equiv.Perm (ZMod m) := by
  letI : MulAction H Unit := singletonAction
  exact AffineSum.permHom (multiplier K E hm beta)
    (fun g (_ : Unit) => translation K E hm xi hxi beta g)
    (fun g h _ => translation_mul K E hm xi hxi beta g h)

theorem permHom_apply (g : H) (y : ZMod m) :
    permHom K E hm xi hxi beta g y =
      (multiplier K E hm beta g : ZMod m) * y + translation K E hm xi hxi beta g := by
  change (multiplier K E hm beta g : ZMod m) * y +
    (∑ _ : Unit, translation K E hm xi hxi beta g) = _
  simp

noncomputable def affineHom : H →* affineGroup (ZMod m) :=
  affineCodRestrict (ZMod m) (permHom K E hm xi hxi beta)
    (fun g => ⟨multiplier K E hm beta g, translation K E hm xi hxi beta g,
      permHom_apply K E hm xi hxi beta g⟩)

theorem affineHom_apply (g : H) (y : ZMod m) :
    (affineHom K E hm xi hxi beta g : Equiv.Perm (ZMod m)) y =
      (multiplier K E hm beta g : ZMod m) * y + translation K E hm xi hxi beta g :=
  permHom_apply K E hm xi hxi beta g y

theorem affineHom_multiplier (g : H) :
    AffineDichotomy.multiplier (affineHom K E hm xi hxi beta g) = multiplier K E hm beta g := by
  apply Units.ext
  rw [show (AffineDichotomy.multiplier (affineHom K E hm xi hxi beta g) : ZMod m) =
      AffineDichotomy.multiplierUnit (affineHom K E hm xi hxi beta g) from rfl,
    AffineDichotomy.multiplierUnit_val, affineHom_apply, affineHom_apply]
  simp

variable {W : Type*} [AddCommGroup W] [Module K W] {rho : Representation K H W}

theorem model_equivariance (model : Model K E rho) (g : H) (w : NonzeroVector W) :
    model.residue K E xi hxi hm (nonzeroAction K rho g w) =
      (affineHom K E hm xi hxi model.hom g : Equiv.Perm (ZMod m))
        (model.residue K E xi hxi hm w) := by
  rw [affineHom_apply]
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (model.nonzeroCoordinate K E (nonzeroAction K rho g w)) = _
  rw [model.nonzeroCoordinate_action]
  exact fieldResidue_galois K E hm xi hxi ((galoisPart K E model.hom) g)
    (coefficient K E model.hom g) (model.nonzeroCoordinate K E w)

end Huppert.SemilinearActionResidue
