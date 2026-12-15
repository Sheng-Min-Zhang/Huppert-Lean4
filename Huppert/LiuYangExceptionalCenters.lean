import Huppert.LiuYangInput

/-!
# Central prime orders in the two Liu--Yang exceptions

Only the needed conclusion is proved: every central element of either
exception has square one. For SL this follows from the scalar determinant;
for GL it follows from the order of the multiplicative group of F_3.
There is no enumeration of either matrix group.
-/

namespace Huppert.LinearClassification

theorem sl23_center_square (A : SL23) (hA : A ∈ Subgroup.center SL23) : A ^ 2 = 1 := by
  obtain ⟨a, ha, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have ha2 : a ^ 2 = 1 := by simpa only [Fintype.card_fin] using ha
  apply Subtype.ext
  change (A ^ 2 : SL23).val = (1 : SL23).val
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one,
    ← hscalar, ← map_pow, ha2, map_one]

theorem gl23_center_square (A : GL23) (hA : A ∈ Subgroup.center GL23) : A ^ 2 = 1 := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hA
  obtain ⟨a, rfl⟩ := hA
  have hcard : Nat.card (ZMod 3)ˣ = 2 := by
    rw [Nat.card_units, Nat.card_zmod]
  have ha : a ^ 2 = 1 := by
    simpa only [hcard] using (pow_card_eq_one' (x := a))
  rw [← map_pow, ha, map_one]

variable {M A : Type*} [Group M] [Group A]

theorem center_square_of_equiv (e : M ≃* A)
    (hA : ∀ a : A, a ∈ Subgroup.center A → a ^ 2 = 1)
    (z : M) (hz : z ∈ Subgroup.center M) : z ^ 2 = 1 := by
  have hcentral : e z ∈ Subgroup.center A := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    obtain ⟨g, rfl⟩ := e.surjective a
    simpa only [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hz g)
  apply e.injective
  rw [map_pow, map_one]
  exact hA (e z) hcentral

theorem exceptional_central_order_dvd_two
    (hexception : Nonempty (M ≃* SL23) ∨ Nonempty (M ≃* GL23))
    (z : M) (hz : z ∈ Subgroup.center M) : orderOf z ∣ 2 := by
  apply orderOf_dvd_of_pow_eq_one
  rcases hexception with hSL | hGL
  · obtain ⟨e⟩ := hSL
    exact center_square_of_equiv e sl23_center_square z hz
  · obtain ⟨e⟩ := hGL
    exact center_square_of_equiv e gl23_center_square z hz

/-- The manuscript's central-prime reduction, proved after the external
classification has supplied one of the two exceptional isomorphisms. -/
theorem exceptional_central_prime_order_eq_two
    (hexception : Nonempty (M ≃* SL23) ∨ Nonempty (M ≃* GL23))
    (z : M) (hz : z ∈ Subgroup.center M) (hprime : (orderOf z).Prime) :
    orderOf z = 2 := by
  have hd := exceptional_central_order_dvd_two hexception z hz
  exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hprime.ne_one

end Huppert.LinearClassification
