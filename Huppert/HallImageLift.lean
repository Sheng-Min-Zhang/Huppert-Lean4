import Huppert.NormalHallComplement
import Huppert.ProductFrobeniusHall
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Actual Hall subgroups and lifts of cyclic image generators

Derived-prime exclusion gives a normal Hall complement. Schur-Zassenhaus
then supplies an actual Hall subgroup. Elementary cardinality and index
divisibility transport it through inclusions and epimorphisms.
-/

namespace Huppert

open ProductFrobenius

section Transport

variable {G L : Type*} [Group G] [Group L]

theorem isHallFor_map_of_surjective (beta : Set ℕ)
    (psi : G →* L) (hpsi : Function.Surjective psi)
    (A : Subgroup G) (hA : IsHallFor beta A) : IsHallFor beta (A.map psi) := by
  constructor
  · intro p hp hd
    exact hA.1 p hp (hd.trans (A.card_map_dvd psi))
  · intro p hp hd
    exact hA.2 p hp (hd.trans (A.index_map_dvd hpsi))

/-- A Hall subgroup of C remains Hall in G when C has beta-prime-free index. -/
theorem isHallFor_map_subtype_of_not_dvd_index
    (beta : Set ℕ) (hprime : ∀ p ∈ beta, p.Prime)
    (C : Subgroup G) (A : Subgroup C) (hA : IsHallFor beta A)
    (hC : ∀ p ∈ beta, ¬ p ∣ C.index) : IsHallFor beta (A.map C.subtype) := by
  constructor
  · intro p hp hd
    rw [Subgroup.card_map_of_injective C.subtype_injective] at hd
    exact hA.1 p hp hd
  · intro p hp
    rw [Subgroup.index_map_subtype]
    exact (hprime p hp).not_dvd_mul (hA.2 p hp) (hC p hp)

/-- A generator of a cyclic homomorphic image has an actual preimage in
the specified subgroup. No ambient surjectivity is needed. -/
theorem exists_lift_of_cyclic_subgroup_image
    (psi : G →* L) (A : Subgroup G) (hcyc : IsCyclic (A.map psi)) :
    ∃ a : A, ∃ c : A.map psi,
      psi (a : G) = (c : L) ∧ Subgroup.zpowers c = ⊤ := by
  obtain ⟨c, hc⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  obtain ⟨a, ha, hac⟩ := Subgroup.mem_map.mp c.property
  exact ⟨⟨a, ha⟩, c, hac, hc⟩

/-- The order of an image of a Hall-subgroup element is coprime to any
integer avoiding every prime of that Hall set. -/
theorem coprime_orderOf_image_of_isHallFor (beta : Set ℕ)
    (A : Subgroup G) (hA : IsHallFor beta A)
    (j : G →* L) (a : A) (m : ℕ) (hm : ∀ p ∈ beta, ¬ p ∣ m) :
    m.Coprime (orderOf (j (a : G))) := by
  have hd : orderOf (j (a : G)) ∣ Nat.card A :=
    (orderOf_map_dvd (j.comp A.subtype) a).trans (orderOf_dvd_natCard a)
  apply Nat.coprime_of_dvd
  intro p hp hpm hpa
  exact hm p (hA.1 p hp (hpa.trans hd)) hpm

end Transport

section Existence

variable {G : Type*} [Group G] [Fintype G]

/-- Derived-prime exclusion constructs an actual Hall beta subgroup,
using only the already proved normal complement and Schur-Zassenhaus. -/
theorem exists_isHallFor_of_disjoint_derivedPrimes
    (beta : Finset ℕ) (hprime : ∀ p ∈ beta, p.Prime)
    (hdis : Disjoint beta (derivedPrimes G)) :
    ∃ A : Subgroup G, IsHallFor (beta : Set ℕ) A := by
  let Y := normalHallSubgroup (G := G) beta hprime
  have hcop : (Nat.card Y).Coprime Y.index := by
    apply Nat.coprime_of_dvd
    intro p hp hpY hpindex
    have hpbeta := prime_mem_of_dvd_normalHallSubgroup_index beta hprime hp hpindex
    exact not_dvd_card_normalHallSubgroup beta hprime hdis hpbeta hpY
  obtain ⟨A, hA⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hcardA : Nat.card A = Y.index := hA.card_right
  refine ⟨A, ?_, ?_⟩
  · intro p hp hd
    rw [hcardA] at hd
    exact prime_mem_of_dvd_normalHallSubgroup_index beta hprime hp hd
  · intro p hp
    rw [hA.index_eq_card]
    exact not_dvd_card_normalHallSubgroup beta hprime hdis hp

/-- Choose the actual Hall subgroup inside a prescribed subgroup C,
then prove it is Hall in the ambient group. In the manuscript C is the
stabilizer/centralizer of the selected vector. -/
theorem exists_isHallFor_le_of_disjoint_derivedPrimes
    (beta : Finset ℕ) (hprime : ∀ p ∈ beta, p.Prime)
    (C : Subgroup G) (hdis : Disjoint beta (derivedPrimes C))
    (hC : ∀ p ∈ beta, ¬ p ∣ C.index) :
    ∃ A : Subgroup G, A ≤ C ∧ IsHallFor (beta : Set ℕ) A := by
  classical
  obtain ⟨A, hA⟩ := exists_isHallFor_of_disjoint_derivedPrimes beta hprime hdis
  exact ⟨A.map C.subtype, Subgroup.map_subtype_le A,
    isHallFor_map_subtype_of_not_dvd_index (beta : Set ℕ) hprime C A hA hC⟩

end Existence

end Huppert
