import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Ring.Aut
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Nonzero fixed vectors for semilinear actions

Dedekind's independence of field characters shows that the weighted trace of
a semilinear cocycle is nonzero when its automorphism part is faithful. Its
image is fixed by the entire semilinear action. In particular, an element of
prime order acting without nonzero fixed vectors must act as a scalar.

This gives the fixed-vector step in the semilinear case of the manuscript's
linear proposition, without assuming a norm or fixed-vector assertion.
-/

namespace Huppert.SemilinearFixedPoint

open Finset

variable {G E : Type*} [Group G] [Field E]

/-- Distinct field automorphisms are linearly independent as field-valued
functions. This is the precise form of Dedekind independence used below. -/
theorem linearIndependent_automorphisms (theta : G →* (E ≃+* E))
    (htheta : Function.Injective theta) :
    LinearIndependent E (fun g : G => (theta g : E → E)) := by
  apply (linearIndependent_monoidHom E E).comp
    (fun g : G => (theta g).toMonoidHom)
  intro g h hgh
  apply htheta
  ext x
  exact DFunLike.congr_fun hgh x

/-- A finite semilinear action with faithful field-automorphism part has a
common nonzero fixed vector. The coefficient equation is exactly the usual
multiplication law for actual semilinear maps. -/
theorem exists_nonzero_fixed_of_injective [Fintype G]
    (theta : G →* (E ≃+* E)) (a : G → Eˣ)
    (ha : ∀ g h, (a (g * h) : E) = (a g : E) * theta g (a h : E))
    (htheta : Function.Injective theta) :
    ∃ y : E, y ≠ 0 ∧ ∀ g, (a g : E) * theta g y = y := by
  classical
  have hex : ∃ x : E, (∑ g : G, (a g : E) * theta g x) ≠ 0 := by
    by_contra h
    have hz : ∀ x : E, (∑ g : G, (a g : E) * theta g x) = 0 := by
      simpa only [not_exists, not_not] using h
    have hlin : (∑ g : G, (a g : E) • (theta g : E → E)) = 0 := by
      ext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hz x
    have hzero := (Fintype.linearIndependent_iff.mp
      (linearIndependent_automorphisms theta htheta)) (fun g => (a g : E)) hlin
    exact Units.ne_zero (a 1) (hzero 1)
  obtain ⟨x, hx⟩ := hex
  refine ⟨∑ h : G, (a h : E) * theta h x, hx, ?_⟩
  intro g
  calc
    (a g : E) * theta g (∑ h : G, (a h : E) * theta h x) =
        ∑ h : G, (a (g * h) : E) * theta (g * h) x := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [map_mul, ha, theta.map_mul]
      exact (mul_assoc _ _ _).symm
    _ = ∑ h : G, (a h : E) * theta h x :=
      Fintype.sum_bijective (fun h : G => g * h) (Group.mulLeft_bijective g)
        _ _ (fun _ => rfl)

/-- For a finite simple group, any nontrivial field-automorphism part is
faithful, so the preceding fixed-vector result applies. -/
theorem exists_nonzero_fixed_of_simple [Finite G] [IsSimpleGroup G]
    (theta : G →* (E ≃+* E)) (a : G → Eˣ)
    (ha : ∀ g h, (a (g * h) : E) = (a g : E) * theta g (a h : E))
    (hnt : ∃ g, theta g ≠ 1) :
    ∃ y : E, y ≠ 0 ∧ ∀ g, (a g : E) * theta g y = y := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  apply exists_nonzero_fixed_of_injective theta a ha
  apply (MonoidHom.ker_eq_bot_iff theta).mp
  rcases (inferInstance : theta.ker.Normal).eq_bot_or_eq_top with h | h
  · exact h
  · obtain ⟨g, hg⟩ := hnt
    exact False.elim (hg (show g ∈ theta.ker from h ▸ Subgroup.mem_top g))

/-- A fixed-point-free element of prime order has trivial automorphism part,
and therefore acts by multiplication by its coefficient. -/
theorem automorphismPart_eq_one_of_prime_order [Finite G]
    (theta : G →* (E ≃+* E)) (a : G → Eˣ)
    (ha : ∀ g h, (a (g * h) : E) = (a g : E) * theta g (a h : E))
    (z : G) (hz : (orderOf z).Prime)
    (hfixed : ∀ y : E, (a z : E) * theta z y = y → y = 0) :
    theta z = 1 := by
  classical
  by_contra hne
  let C := Subgroup.zpowers z
  letI : Fact (orderOf z).Prime := ⟨hz⟩
  letI : IsSimpleGroup C := isSimpleGroup_of_prime_card (by
    exact Nat.card_zpowers z)
  let thetaC : C →* (E ≃+* E) := theta.comp C.subtype
  let aC : C → Eˣ := fun c => a c
  have hc : ∀ g h : C, (aC (g * h) : E) =
      (aC g : E) * thetaC g (aC h : E) := fun g h => ha g h
  have hnt : ∃ g : C, thetaC g ≠ 1 :=
    ⟨⟨z, Subgroup.mem_zpowers z⟩, hne⟩
  obtain ⟨y, hy, hall⟩ := exists_nonzero_fixed_of_simple thetaC aC hc hnt
  exact hy (hfixed y (hall ⟨z, Subgroup.mem_zpowers z⟩))

end Huppert.SemilinearFixedPoint
