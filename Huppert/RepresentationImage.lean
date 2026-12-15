import Huppert.PrimeOrderBlocks

/-!
# The faithful image of the current representation

The image group acts on the original vector space using the same linear
maps. Subrepresentation lattices are isomorphic, and actual block systems
pull back along the surjection. Irreducibility and primitivity therefore
pass to this faithful image without an extra classification assumption.
-/

namespace Huppert.RepresentationImage

open RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

abbrev Image := rho.asGroupHom.range

def toImage : H →* Image rho := rho.asGroupHom.rangeRestrict

theorem toImage_surjective : Function.Surjective (toImage rho) :=
  rho.asGroupHom.rangeRestrict_surjective

instance finiteImage [Finite H] : Finite (Image rho) :=
  Finite.of_surjective (toImage rho) (toImage_surjective rho)

/-- The faithful action uses the original linear endomorphisms. -/
def representation : Representation k (Image rho) W where
  toFun g := ((g : Units (Module.End k W)) : Module.End k W)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem representation_toImage (g : H) :
    representation rho (toImage rho g) = rho g := rfl

theorem faithful : Function.Injective (representation rho) := by
  intro a b h
  apply Subtype.ext
  exact Units.ext h

/-- Passing to the image does not change the lattice of invariant subspaces. -/
def subrepresentationOrderIso : Subrepresentation (representation rho) ≃o
    Subrepresentation rho where
  toFun T := {
    toSubmodule := T.toSubmodule
    apply_mem_toSubmodule := fun g w hw => T.apply_mem_toSubmodule (toImage rho g) hw
  }
  invFun T := {
    toSubmodule := T.toSubmodule
    apply_mem_toSubmodule := by
      intro g w hw
      obtain ⟨h, rfl⟩ := toImage_surjective rho g
      exact T.apply_mem_toSubmodule h hw
  }
  left_inv T := by apply Subrepresentation.toSubmodule_injective; rfl
  right_inv T := by apply Subrepresentation.toSubmodule_injective; rfl
  map_rel_iff' := Iff.rfl

theorem isIrreducible [Representation.IsIrreducible rho] :
    Representation.IsIrreducible (representation rho) :=
  (OrderIso.isSimpleOrder_iff (subrepresentationOrderIso rho)).mpr inferInstance

/-- An actual block system of the image is a block system of the source. -/
def pullbackSystem (S : System (representation rho)) : System rho where
  blocks := S.blocks
  nonzero := S.nonzero
  independent := S.independent
  spans := S.spans
  stable g U hU := S.stable (toImage rho g) U hU

theorem isPrimitive (hprimitive : IsPrimitive rho) :
    IsPrimitive (representation rho) := by
  intro S U
  exact hprimitive (pullbackSystem rho S) U

theorem central_toImage (z : H) (hz : z ∈ Subgroup.center H) :
    toImage rho z ∈ Subgroup.center (Image rho) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨h, rfl⟩ := toImage_surjective rho g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz h]

theorem fixedPointFree_toImage (z : H)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    ∀ w : W, representation rho (toImage rho z) w = w → w = 0 := hfixed

/-- A prime-order fixed-point-free element keeps its exact order in the
faithful image, since the vector space is nonzero. -/
theorem prime_order_toImage [Nontrivial W] (z : H) (p : ℕ)
    (hp : p.Prime) (hz : orderOf z = p)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    orderOf (toImage rho z) = p := by
  rw [← orderOf_injective (representation rho) (faithful rho), representation_toImage]
  exact prime_order_representation_image rho z p hp hz hfixed

end Huppert.RepresentationImage
