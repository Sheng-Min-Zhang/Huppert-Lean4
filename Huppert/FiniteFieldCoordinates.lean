import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Exponent residues on the nonzero elements of an actual finite field

A generator of the multiplicative group gives exponent coordinates. Reducing
them modulo any divisor of the multiplicative-group order is surjective.
The scalar-times-field-automorphism action has the stated affine coordinate
law whenever the automorphism is a power map, as for Frobenius powers.
-/

namespace Huppert.FiniteFieldCoordinates

variable {E : Type*} [Field E]

variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- Actual discrete exponent coordinates, as a group equivalence. No
discrete-log computation or finite-field enumeration is performed. -/
noncomputable def exponentEquiv :
    Eˣ ≃* Multiplicative (ZMod (Nat.card E - 1)) :=
  (zmodMulEquivOfGenerator hxi (Nat.card_units E)).symm

variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- Reduction of the actual exponent is a homomorphism to the additive
residue group, written multiplicatively here. -/
noncomputable def residueHom : Eˣ →* Multiplicative (ZMod m) :=
  ((ZMod.castHom hm (ZMod m)).toAddMonoidHom.toMultiplicative).comp
    (exponentEquiv xi hxi).toMonoidHom

noncomputable def residue (u : Eˣ) : ZMod m :=
  (residueHom xi hxi hm u).toAdd

theorem residue_mul (u v : Eˣ) :
    residue xi hxi hm (u * v) = residue xi hxi hm u + residue xi hxi hm v := by
  exact congrArg Multiplicative.toAdd ((residueHom xi hxi hm).map_mul u v)

theorem residue_pow (u : Eˣ) (k : ℕ) :
    residue xi hxi hm (u ^ k) = (k : ZMod m) * residue xi hxi hm u := by
  have h := congrArg Multiplicative.toAdd ((residueHom xi hxi hm).map_pow u k)
  simpa only [toAdd_pow, nsmul_eq_mul, residue] using h

theorem residue_surjective : Function.Surjective (residue xi hxi hm) := by
  intro x
  obtain ⟨t, ht⟩ := ZMod.castHom_surjective hm x
  refine ⟨(exponentEquiv xi hxi).symm (Multiplicative.ofAdd t), ?_⟩
  change (ZMod.castHom hm (ZMod m))
    (((exponentEquiv xi hxi) ((exponentEquiv xi hxi).symm
      (Multiplicative.ofAdd t))).toAdd) = x
  simpa only [MulEquiv.apply_symm_apply, toAdd_ofAdd] using ht

/-- The exact affine law on exponent residues for an actual scalar followed
by a field automorphism that is a power map. -/
theorem residue_semilinear (a u : Eˣ) (theta : E ≃+* E) (k : ℕ)
    (htheta : ∀ x : E, theta x = x ^ k) :
    residue xi hxi hm (a * Units.mapEquiv theta.toMulEquiv u) =
      (k : ZMod m) * residue xi hxi hm u + residue xi hxi hm a := by
  have heq : Units.mapEquiv theta.toMulEquiv u = u ^ k := by
    apply Units.ext
    exact htheta u
  rw [heq, residue_mul, residue_pow, add_comm]

/-- Nonzero vectors of the one-dimensional field model, rather than a
surrogate abstract coordinate set. -/
abbrev NonzeroField := {x : E // x ≠ 0}

noncomputable def fieldResidue (x : NonzeroField (E := E)) : ZMod m :=
  residue xi hxi hm (Units.mk0 x.val x.property)

theorem fieldResidue_surjective : Function.Surjective (fieldResidue xi hxi hm) := by
  intro x
  obtain ⟨u, hu⟩ := residue_surjective xi hxi hm x
  refine ⟨⟨u, Units.ne_zero u⟩, ?_⟩
  have heq : Units.mk0 (u : E) (Units.ne_zero u) = u := Units.ext rfl
  simpa only [fieldResidue, heq] using hu

def semilinearImage (a : Eˣ) (theta : E ≃+* E)
    (x : NonzeroField (E := E)) : NonzeroField (E := E) :=
  ⟨(a : E) * theta x.val,
    mul_ne_zero (Units.ne_zero a) ((map_ne_zero theta).mpr x.property)⟩

theorem fieldResidue_semilinear (a : Eˣ) (theta : E ≃+* E) (k : ℕ)
    (htheta : ∀ x : E, theta x = x ^ k) (x : NonzeroField (E := E)) :
    fieldResidue xi hxi hm (semilinearImage a theta x) =
      (k : ZMod m) * fieldResidue xi hxi hm x + residue xi hxi hm a := by
  have heq : Units.mk0 (semilinearImage a theta x).val
      (semilinearImage a theta x).property =
      a * Units.mapEquiv theta.toMulEquiv (Units.mk0 x.val x.property) := Units.ext rfl
  change residue xi hxi hm (Units.mk0 _ _) = _
  rw [heq]
  exact residue_semilinear xi hxi hm a _ theta k htheta

end Huppert.FiniteFieldCoordinates
