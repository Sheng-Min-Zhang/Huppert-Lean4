import Huppert.PrimeExponentModule
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.RepresentationTheory.Basic

/-!
# The linear conjugation representation of a normal abelian subgroup

The maps are the actual conjugation automorphisms restricted to a subgroup
of the ambient group. Every additive homomorphism of `ZMod p`-modules is
`ZMod p`-linear, so the genuine conjugation homomorphism supplies the
representation without assuming a transformation law.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G]

section AnyModule

variable (N : Subgroup G) [N.Normal] [IsMulCommutative N]
  (p : ℕ) [Module (ZMod p) (Additive N)]

/-- Conjugation by a subgroup of the ambient group, as an actual linear
representation on the normal abelian subgroup. -/
def conjugationRepresentation (H : Subgroup G) :
    Representation (ZMod p) H (Additive N) where
  toFun h :=
    (MulAut.conjNormal (H := N) (h : G)).toMonoidHom.toAdditive.toZModLinearMap p
  map_one' := by
    apply LinearMap.ext
    intro n
    change (MulAut.conjNormal (H := N) (1 : G)) n.toMul = n.toMul
    exact DFunLike.congr_fun (MulAut.conjNormal (H := N)).map_one n.toMul
  map_mul' g h := by
    apply LinearMap.ext
    intro n
    change (MulAut.conjNormal (H := N) ((g : G) * (h : G))) n.toMul =
      (MulAut.conjNormal (H := N) (g : G))
        ((MulAut.conjNormal (H := N) (h : G)) n.toMul)
    exact DFunLike.congr_fun
      ((MulAut.conjNormal (H := N)).map_mul (g : G) (h : G)) n.toMul

/-- On an element written in additive notation, the representation is
precisely the normal-subgroup conjugation automorphism. -/
@[simp] theorem conjugationRepresentation_apply_ofMul
    (H : Subgroup G) (h : H) (n : N) :
    (conjugationRepresentation N p H h) (Additive.ofMul n) =
      Additive.ofMul (MulAut.conjNormal (H := N) (h : G) n) := rfl

/-- Multiplicative-coordinate form of the actual representation. -/
@[simp] theorem conjugationRepresentation_apply_toMul
    (H : Subgroup G) (h : H) (n : Additive N) :
    (conjugationRepresentation N p H h n).toMul =
      MulAut.conjNormal (H := N) (h : G) n.toMul := rfl

/-- After coercion to the ambient group, the action is `h * n * h⁻¹`. -/
theorem conjugationRepresentation_apply_toMul_coe
    (H : Subgroup G) (h : H) (n : Additive N) :
    ((conjugationRepresentation N p H h n).toMul : G) =
      (h : G) * (n.toMul : G) * (h : G)⁻¹ :=
  MulAut.conjNormal_apply (h : G) n.toMul

end AnyModule

/-- The same representation with the module structure constructed explicitly
from the proved exponent identity. The generic `conjugationRepresentation`
is convenient after installing this module with a local `letI`. -/
abbrev primeExponentConjugationRepresentation
    (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (p : ℕ) (hpow : ∀ n : N, n ^ p = 1) (H : Subgroup G) :
    (letI : Module (ZMod p) (Additive N) := primeExponentModule p hpow
     Representation (ZMod p) H (Additive N)) := by
  letI : Module (ZMod p) (Additive N) := primeExponentModule p hpow
  exact conjugationRepresentation N p H

end Huppert
