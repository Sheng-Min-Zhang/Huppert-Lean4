import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.Algebra.Ring.Aut
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# The actual one-dimensional semilinear group and its linear action

The group is the semidirect product of the units of an extension field and
its group of base-field automorphisms. Its action on the field is faithful
and linear over the base field. The coefficient cocycle and automorphism
homomorphism are obtained from this concrete multiplication law.
-/

namespace Huppert.SemilinearAction

variable (K E : Type*) [Field K] [Field E] [Algebra K E]

/-- Field automorphisms act on field units. -/
def unitAction : Gal(E/K) →* MulAut Eˣ where
  toFun s := Units.mapEquiv s.toRingEquiv.toMulEquiv
  map_one' := by ext u; rfl
  map_mul' s t := by ext u; rfl

@[simp] theorem unitAction_apply (s : Gal(E/K)) (u : Eˣ) :
    (unitAction K E s u : E) = s (u : E) := rfl

/-- The one-dimensional semilinear group attached to the actual extension. -/
abbrev GroupModel := Eˣ ⋊[unitAction K E] Gal(E/K)

/-- Its genuine base-field-linear action, `x ↦ a * s(x)`. -/
def linearAction : GroupModel K E →* (E ≃ₗ[K] E) where
  toFun g := g.right.toLinearEquiv.trans (Units.mulLeftLinearEquiv K E g.left)
  map_one' := by ext x; simp
  map_mul' g h := by
    ext x
    change ((g.left : E) * g.right (h.left : E)) * g.right (h.right x) =
      (g.left : E) * g.right ((h.left : E) * h.right x)
    rw [map_mul, mul_assoc]

@[simp] theorem linearAction_apply (g : GroupModel K E) (x : E) :
    linearAction K E g x = (g.left : E) * g.right x := rfl

/-- Evaluation at one recovers the scalar; cancellation then recovers the
automorphism. Thus this is a faithful action, not an abstract group model. -/
theorem linearAction_injective : Function.Injective (linearAction K E) := by
  intro g h heq
  have hleft : g.left = h.left := by
    apply Units.ext
    have hone := DFunLike.congr_fun heq (1 : E)
    simpa only [linearAction_apply, map_one, mul_one] using hone
  have hright : g.right = h.right := by
    ext x
    have hx := DFunLike.congr_fun heq x
    simp only [linearAction_apply, hleft] at hx
    exact mul_left_cancel₀ (Units.ne_zero h.left) hx
  exact SemidirectProduct.ext hleft hright

/-- Forgetting the fixed base field preserves multiplication of automorphisms. -/
def forgetBase : Gal(E/K) →* (E ≃+* E) where
  toFun s := s.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

variable {H : Type*} [Group H]
variable (beta : H →* GroupModel K E)

def galoisPart : H →* Gal(E/K) := SemidirectProduct.rightHom.comp beta

def automorphismPart : H →* (E ≃+* E) := (forgetBase K E).comp (galoisPart K E beta)

def coefficient (g : H) : Eˣ := (beta g).left

theorem coefficient_mul (g h : H) :
    (coefficient K E beta (g * h) : E) =
      (coefficient K E beta g : E) *
        automorphismPart K E beta g (coefficient K E beta h : E) := by
  change ((beta (g * h)).left : E) = _
  rw [beta.map_mul]
  rfl

/-- The representation induced by a genuine homomorphism to the semilinear
group, rather than by a separately assumed transformation law. -/
def representation : Representation K H E :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ((linearAction K E).comp beta)

@[simp] theorem representation_apply (g : H) (x : E) :
    representation K E beta g x =
      (coefficient K E beta g : E) * automorphismPart K E beta g x := rfl

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Transport the actual field representation to a linearly identified
vector space. -/
def transportedRepresentation (e : E ≃ₗ[K] W) : Representation K H W :=
  e.conjRingEquiv.toMonoidHom.comp (representation K E beta)

@[simp] theorem transportedRepresentation_apply (e : E ≃ₗ[K] W) (g : H) (w : W) :
    transportedRepresentation K E beta e g w =
      e ((coefficient K E beta g : E) * automorphismPart K E beta g (e.symm w)) := rfl

end Huppert.SemilinearAction
