import Huppert.GroupDefinitions
import Mathlib.GroupTheory.Sylow

/-!
# Detecting class-size primes using Sylow centralizers

The proof first establishes the subgroup-index criterion for an arbitrary
subgroup, then specializes it to the centralizer of a group element.
All groups and prime variables are symbolic; no group is enumerated.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- Containment in the centralizer of one element is equivalent to that
element centralizing the entire subgroup. -/
theorem le_centralizer_singleton_iff_mem_centralizer (K : Subgroup G) (x : G) :
    K ≤ Subgroup.centralizer ({x} : Set G) ↔
      x ∈ Subgroup.centralizer (K : Set G) := by
  constructor
  · intro h
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    exact Subgroup.mem_centralizer_singleton_iff.mp (h hg)
  · intro h g hg
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact Subgroup.mem_centralizer_iff.mp h g hg

/-- The same containment expressed as pairwise commutation. -/
theorem le_centralizer_singleton_iff_forall_commute (K : Subgroup G) (x : G) :
    K ≤ Subgroup.centralizer ({x} : Set G) ↔
      ∀ g ∈ K, Commute g x := by
  constructor
  · intro h g hg
    exact (commute_iff_eq g x).mpr (Subgroup.mem_centralizer_singleton_iff.mp (h hg))
  · intro h g hg
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h g hg).eq

section FiniteGroup

variable [Fintype G] {p : ℕ}

/-- A finite-index subgroup has index indivisible by p exactly when it
contains a Sylow p-subgroup of the ambient finite group. -/
theorem not_dvd_index_iff_exists_sylow_le (hp : p.Prime) (K : Subgroup G) :
    ¬ p ∣ K.index ↔ ∃ P : Sylow p G, (P : Subgroup G) ≤ K := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hK
    let Q : Sylow p K := Sylow.nonempty.some
    let P : Subgroup G := Q.toSubgroup.map K.subtype
    have hP : IsPGroup p P := Q.isPGroup'.map K.subtype
    have hindex : ¬ p ∣ P.index := by
      change ¬ p ∣ (Q.toSubgroup.map K.subtype).index
      rw [Subgroup.index_map_subtype Q.toSubgroup]
      exact hp.not_dvd_mul Q.not_dvd_index hK
    exact ⟨hP.toSylow hindex, Subgroup.map_subtype_le Q.toSubgroup⟩
  · rintro ⟨P, hP⟩ hindex
    exact P.not_dvd_index (hindex.trans (Subgroup.index_dvd_of_le hP))

/-- A prime fails to divide a class size exactly when the element's
centralizer contains a Sylow subgroup for that prime. -/
theorem not_dvd_classSize_iff_exists_sylow_le_centralizer
    (hp : p.Prime) (x : G) :
    ¬ p ∣ classSize x ↔
      ∃ P : Sylow p G, (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) :=
  not_dvd_index_iff_exists_sylow_le hp (Subgroup.centralizer ({x} : Set G))

/-- The class-size criterion in the form used by the coset counting proof. -/
theorem not_dvd_classSize_iff_exists_sylow_centralized
    (hp : p.Prime) (x : G) :
    ¬ p ∣ classSize x ↔
      ∃ P : Sylow p G, x ∈ Subgroup.centralizer (P : Set G) := by
  rw [not_dvd_classSize_iff_exists_sylow_le_centralizer hp x]
  exact exists_congr fun P =>
    le_centralizer_singleton_iff_mem_centralizer (P : Subgroup G) x

/-- A class-size prime is precisely a prime for which the element centralizes
no Sylow subgroup. -/
theorem dvd_classSize_iff_forall_sylow_not_centralized
    (hp : p.Prime) (x : G) :
    p ∣ classSize x ↔
      ∀ P : Sylow p G, x ∉ Subgroup.centralizer (P : Set G) := by
  constructor
  · intro hdiv P hP
    exact ((not_dvd_classSize_iff_exists_sylow_centralized hp x).mpr ⟨P, hP⟩) hdiv
  · intro h
    by_contra hnot
    obtain ⟨P, hP⟩ := (not_dvd_classSize_iff_exists_sylow_centralized hp x).mp hnot
    exact h P hP

end FiniteGroup

end Huppert
