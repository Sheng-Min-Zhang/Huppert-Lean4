import Huppert.CosetLemma

/-!
# Nonabelianness and nonempty prime sets

Nonabelianness is expressed by actual elements whose products do not
commute. The lemmas connect this predicate to the concrete class-prime
and derived-prime sets used in the manuscript.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- Class size one is exactly membership in the center. -/
theorem classSize_eq_one_iff_mem_center (x : G) :
    classSize x = 1 ↔ x ∈ Subgroup.center G := by
  rw [classSize, Subgroup.index_eq_one, Subgroup.centralizer_eq_top_iff_subset]
  exact Set.singleton_subset_iff

/-- A nontrivial derived subgroup is equivalent to a concrete pair of
noncommuting elements. -/
theorem commutator_ne_bot_iff_exists_noncommuting :
    commutator G ≠ ⊥ ↔ ∃ x y : G, x * y ≠ y * x := by
  classical
  simp only [ne_eq, commutator_eq_bot_iff, isMulCommutative_iff, not_forall]

section FiniteGroup

variable [Fintype G]

/-- A finite group has a class-size prime exactly when it has two
noncommuting elements. -/
theorem classPrimes_nonempty_iff_exists_noncommuting :
    (classPrimes G).Nonempty ↔ ∃ x y : G, x * y ≠ y * x := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨x, hpx⟩ := mem_classPrimes.mp hp
    have hsize : 1 < classSize x :=
      Nat.nonempty_primeFactors.mp (show (primeSupport x).Nonempty from ⟨p, hpx⟩)
    have hnotcenter : x ∉ Subgroup.center G := by
      intro hx
      exact (ne_of_gt hsize) ((classSize_eq_one_iff_mem_center x).mpr hx)
    have hnotall : ¬ ∀ y : G, y * x = x * y :=
      fun h => hnotcenter (Subgroup.mem_center_iff.mpr h)
    obtain ⟨y, hy⟩ := not_forall.mp hnotall
    exact ⟨y, x, hy⟩
  · rintro ⟨x, y, hxy⟩
    have hne : classSize y ≠ 1 := by
      intro hy
      exact hxy (Subgroup.mem_center_iff.mp
        ((classSize_eq_one_iff_mem_center y).mp hy) x)
    have hsize : 1 < classSize y := by
      have hz := classSize_ne_zero y
      omega
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hsize
    exact ⟨p, mem_classPrimes.mpr ⟨y, hp⟩⟩

/-- The derived-prime set is nonempty exactly when the derived subgroup
is nontrivial. -/
theorem derivedPrimes_nonempty_iff_commutator_ne_bot :
    (derivedPrimes G).Nonempty ↔ commutator G ≠ ⊥ := by
  rw [derivedPrimes, Nat.nonempty_primeFactors]
  constructor
  · intro h hbot
    have hcard : Nat.card ↥(commutator G) = 1 := Subgroup.card_eq_one.mpr hbot
    omega
  · intro hne
    have hcard : Nat.card ↥(commutator G) ≠ 1 :=
      fun h => hne (Subgroup.card_eq_one.mp h)
    have hpos : 0 < Nat.card ↥(commutator G) := Nat.card_pos
    omega

/-- A finite group has a derived-subgroup prime exactly when it has two
noncommuting elements. -/
theorem derivedPrimes_nonempty_iff_exists_noncommuting :
    (derivedPrimes G).Nonempty ↔ ∃ x y : G, x * y ≠ y * x :=
  derivedPrimes_nonempty_iff_commutator_ne_bot.trans
    commutator_ne_bot_iff_exists_noncommuting

/-- The two prime sets have the same nonemptiness condition. -/
theorem classPrimes_nonempty_iff_derivedPrimes_nonempty :
    (classPrimes G).Nonempty ↔ (derivedPrimes G).Nonempty :=
  classPrimes_nonempty_iff_exists_noncommuting.trans
    derivedPrimes_nonempty_iff_exists_noncommuting.symm

theorem rho_pos_iff_exists_noncommuting :
    0 < rho G ↔ ∃ x y : G, x * y ≠ y * x := by
  change 0 < (classPrimes G).card ↔ _
  rw [Finset.card_pos]
  exact classPrimes_nonempty_iff_exists_noncommuting

theorem sigma_pos_iff_exists_noncommuting :
    0 < sigma G ↔ ∃ x y : G, x * y ≠ y * x := by
  constructor
  · intro hs
    exact rho_pos_iff_exists_noncommuting.mp (hs.trans_le sigma_le_rho)
  · intro hnon
    obtain ⟨p, hp⟩ := classPrimes_nonempty_iff_exists_noncommuting.mpr hnon
    obtain ⟨x, hx⟩ := mem_classPrimes.mp hp
    have hpos : 0 < (primeSupport x).card := Finset.card_pos.mpr ⟨p, hx⟩
    exact hpos.trans_le (primeSupport_card_le_sigma x)

end FiniteGroup
end Huppert
