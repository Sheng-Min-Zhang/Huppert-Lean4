import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Card

/-!
# Intersecting a left coset with a subgroup

Membership in the left coset xK is expressed by `x⁻¹ * g ∈ K`.
If y belongs to xK and to D, left multiplication by y gives an explicit
equivalence from K ∩ D to xK ∩ D.  No normality assumption is needed.

The equivalence is valid for arbitrary groups.  In a finite group the
`Nat.card` and `Set.ncard` conclusions are the ordinary finite cardinalities.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The intersection of the left coset xK with D, written by membership. -/
def cosetIntersection (K D : Subgroup G) (x : G) : Set G :=
  {g | x⁻¹ * g ∈ K ∧ g ∈ D}

theorem cosetIntersection_eq_inter (K D : Subgroup G) (x : G) :
    cosetIntersection K D x = {g : G | x⁻¹ * g ∈ K} ∩ (D : Set G) :=
  rfl

/-- Choosing one point of a nonempty coset intersection identifies the
intersection with K ∩ D.  The maps are h ↦ y*h and g ↦ y⁻¹*g. -/
def cosetIntersectionEquiv (K D : Subgroup G) (x y : G)
    (hy : y ∈ cosetIntersection K D x) :
    ↥(K ⊓ D) ≃ ↥(cosetIntersection K D x) where
  toFun h := ⟨y * (h : G), by
    constructor
    · simpa only [mul_assoc] using K.mul_mem hy.1 h.property.1
    · exact D.mul_mem hy.2 h.property.2⟩
  invFun g := ⟨y⁻¹ * (g : G), by
    constructor
    · change y⁻¹ * (g : G) ∈ K
      have hmem : (x⁻¹ * y)⁻¹ * (x⁻¹ * (g : G)) ∈ K :=
        K.mul_mem (K.inv_mem hy.1) g.property.1
      simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using hmem
    · exact D.mul_mem (D.inv_mem hy.2) g.property.2⟩
  left_inv h := by
    apply Subtype.ext
    simp
  right_inv g := by
    apply Subtype.ext
    simp

/-- Cardinality of the subtype underlying a nonempty coset intersection. -/
theorem cosetIntersection_card_eq (K D : Subgroup G) (x y : G)
    (hy : y ∈ cosetIntersection K D x) :
    Nat.card ↥(cosetIntersection K D x) = Nat.card ↥(K ⊓ D) :=
  (Nat.card_congr (cosetIntersectionEquiv K D x y hy)).symm

/-- Set-cardinality form used in counting elements of a coset. -/
theorem cosetIntersection_ncard_eq (K D : Subgroup G) (x y : G)
    (hy : y ∈ cosetIntersection K D x) :
    (cosetIntersection K D x).ncard = Nat.card ↥(K ⊓ D) :=
  cosetIntersection_card_eq K D x y hy

/-- The intersection is either empty or has exactly |K ∩ D| elements. -/
theorem cosetIntersection_empty_or_ncard_eq (K D : Subgroup G) (x : G) :
    cosetIntersection K D x = ∅ ∨
      (cosetIntersection K D x).ncard = Nat.card ↥(K ⊓ D) := by
  rcases (cosetIntersection K D x).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · exact Or.inl h
  · exact Or.inr (cosetIntersection_ncard_eq K D x y hy)

/-- In particular, any such intersection has at most |K ∩ D| elements. -/
theorem cosetIntersection_ncard_le (K D : Subgroup G) (x : G) :
    (cosetIntersection K D x).ncard ≤ Nat.card ↥(K ⊓ D) := by
  rcases cosetIntersection_empty_or_ncard_eq K D x with h | h
  · rw [h, Set.ncard_empty]
    exact Nat.zero_le _
  · exact h.le

end Huppert
