import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic.Ring

/-! The one-dimensional affine group as a concrete subgroup of permutations. -/

namespace Huppert

variable (R : Type*) [CommRing R]

/-- The affine group consists exactly of the permutations y ↦ d*y+c,
with d a unit. For R = ZMod ell and ell prime this is AGL(1,ell). -/
def affineGroup : Subgroup (Equiv.Perm R) where
  carrier := {a | ∃ (d : Rˣ) (c : R), ∀ y, a y = (d : R) * y + c}
  one_mem' := ⟨1, 0, fun y => by simp⟩
  mul_mem' := by
    rintro a b ⟨d, c, ha⟩ ⟨e, f, hb⟩
    refine ⟨d * e, (d : R) * f + c, ?_⟩
    intro y
    change a (b y) = _
    rw [ha, hb]
    simp only [Units.val_mul, mul_add, mul_assoc, add_assoc]
  inv_mem' := by
    rintro a ⟨d, c, ha⟩
    refine ⟨d⁻¹, -(d⁻¹ : Rˣ) * c, ?_⟩
    intro y
    have heq : y = (d : R) * a⁻¹ y + c := by
      simpa using ha (a⁻¹ y)
    have hsub : (d : R) * a⁻¹ y = y - c := eq_sub_of_add_eq heq.symm
    calc
      a⁻¹ y = (d⁻¹ : Rˣ) * ((d : R) * a⁻¹ y) := by simp
      _ = (d⁻¹ : Rˣ) * (y - c) :=
        congrArg (fun z : R => ((d⁻¹ : Rˣ) : R) * z) hsub
      _ = (d⁻¹ : Rˣ) * y + -(d⁻¹ : Rˣ) * c := by ring

/-- A permutation homomorphism with affine formulas has codomain AGL. -/
def affineCodRestrict {H : Type*} [Group H] (phi : H →* Equiv.Perm R)
    (hphi : ∀ g, ∃ (d : Rˣ) (c : R), ∀ y, phi g y = (d : R) * y + c) :
    H →* affineGroup R :=
  phi.codRestrict (affineGroup R) hphi

end Huppert
