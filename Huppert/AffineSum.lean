import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing local affine translations

This file checks the algebraic core of the manuscript's affine-sum lemma.
The multiplier on the whole acting group and the local translation identity
are explicit inputs.  Their construction from block stabilizers, and the
equivariance of the original vector statistic, are not asserted here.
-/

namespace Huppert.AffineSum

open Finset

variable {H Ω R : Type*} [Group H] [Fintype Ω] [MulAction H Ω] [CommRing R]

/-- The sum of local translations over all blocks. -/
def kappa (c : H → Ω → R) (g : H) : R := ∑ j, c g j

/-- A permutation of the block set preserves a symbolic finite sum. -/
theorem sum_smul (f : Ω → R) (h : H) :
    (∑ j, f (h • j)) = ∑ j, f j :=
  Equiv.sum_comp (MulAction.toPerm h) f

/-- The blockwise affine composition identity sums to a cocycle identity
on the whole acting group. -/
theorem kappa_mul (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (g h : H) :
    kappa c (g * h) = (χ g : R) * kappa c h + kappa c g := by
  calc
    kappa c (g * h) = ∑ j, ((χ g : R) * c h j + c g (h • j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hc g h j
    _ = (χ g : R) * (∑ j, c h j) + ∑ j, c g (h • j) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (χ g : R) * kappa c h + kappa c g := by
      rw [sum_smul]
      rfl

/-- The cocycle vanishes at the identity; no separate normalization
assumption on the local translations is needed. -/
theorem kappa_one (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j)) :
    kappa c 1 = 0 := by
  have h := kappa_mul χ c hc (1 : H) (1 : H)
  simp only [one_mul, map_one, Units.val_one] at h
  have hcancel : kappa c 1 + kappa c 1 = kappa c 1 + 0 := by
    simpa only [add_zero] using h.symm
  exact add_left_cancel hcancel

/-- The affine map determined by the multiplier and the summed translation. -/
def affineMap (χ : H →* Rˣ) (c : H → Ω → R) (g : H) (y : R) : R :=
  (χ g : R) * y + kappa c g

theorem affineMap_one (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (y : R) : affineMap χ c 1 y = y := by
  simp only [affineMap, map_one, Units.val_one, one_mul, kappa_one χ c hc, add_zero]

/-- Composition of the affine maps follows the multiplication in H. -/
theorem affineMap_mul (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (g h : H) (y : R) :
    affineMap χ c (g * h) y = affineMap χ c g (affineMap χ c h y) := by
  simp only [affineMap, map_mul, Units.val_mul, kappa_mul χ c hc,
    mul_add, mul_assoc, add_assoc]

/-- The summed affine formulas define a genuine group action on R. -/
@[reducible] def action (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j)) :
    MulAction H R where
  smul := affineMap χ c
  one_smul := affineMap_one χ c hc
  mul_smul := affineMap_mul χ c hc

/-- The action gives a homomorphism on H itself, not only on a block stabilizer. -/
def permHom (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j)) :
    H →* Equiv.Perm R := by
  letI : MulAction H R := action χ c hc
  exact MulAction.toPermHom H R

/-- The permutation homomorphism has precisely the desired affine formula. -/
theorem permHom_apply (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (g : H) (y : R) :
    permHom χ c hc g y = (χ g : R) * y + kappa c g :=
  rfl

end Huppert.AffineSum
