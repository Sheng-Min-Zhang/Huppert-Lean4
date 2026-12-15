import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Actual finite-group invariants

The definitions below use an arbitrary group and symbolic finite sets.  No
concrete group, list of group elements, or list of primes is evaluated.

`classSize x` is the index of the centralizer of `x`.  Its equality with the
cardinality of the conjugation orbit is proved below, so this definition has
the intended group-theoretic meaning.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The size of the conjugacy class, expressed as a centralizer index. -/
noncomputable def classSize (x : G) : ℕ :=
  (Subgroup.centralizer ({x} : Set G)).index

/-- The finite set of distinct prime divisors of a class size. -/
noncomputable def primeSupport (x : G) : Finset ℕ :=
  (classSize x).primeFactors

/-- The centralizer-index definition agrees with the conjugation orbit. -/
theorem classSize_eq_orbit_ncard (x : G) :
    classSize x = (MulAction.orbit (ConjAct G) x).ncard := by
  unfold classSize
  rw [Subgroup.centralizer_eq_comap_stabilizer]
  exact ((MulAction.stabilizer (ConjAct G) x).index_comap_of_surjective
    ConjAct.toConjAct.surjective).trans
      (MulAction.index_stabilizer (ConjAct G) x)

/-- Every class size divides the group order. -/
theorem classSize_dvd_card (x : G) : classSize x ∣ Nat.card G :=
  (Subgroup.centralizer ({x} : Set G)).index_dvd_card

@[simp] theorem classSize_one : classSize (1 : G) = 1 := by
  have hcentralizer : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
    apply top_unique
    intro g _
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
  rw [classSize, hcentralizer, Subgroup.index_top]

@[simp] theorem primeSupport_one : primeSupport (1 : G) = ∅ := by
  simp [primeSupport]

section FiniteGroup

variable [Fintype G]

/-- A class size in a finite group is nonzero. -/
theorem classSize_ne_zero (x : G) : classSize x ≠ 0 :=
  (Subgroup.centralizer ({x} : Set G)).index_ne_zero_of_finite

/-- Membership in the prime support has the usual prime-divisor meaning. -/
theorem mem_primeSupport {x : G} {p : ℕ} :
    p ∈ primeSupport x ↔ p.Prime ∧ p ∣ classSize x :=
  Nat.mem_primeFactors_of_ne_zero (classSize_ne_zero x)

/-- The primes dividing at least one conjugacy class size. -/
noncomputable def classPrimes (G : Type*) [Group G] [Fintype G] : Finset ℕ :=
  Finset.univ.biUnion (fun x : G => primeSupport x)

/-- The number of primes dividing at least one conjugacy class size. -/
noncomputable def rho (G : Type*) [Group G] [Fintype G] : ℕ :=
  (classPrimes G).card

/-- The maximum number of distinct prime divisors of one class size. -/
noncomputable def sigma (G : Type*) [Group G] [Fintype G] : ℕ :=
  Finset.univ.sup (fun x : G => (primeSupport x).card)

theorem mem_classPrimes {p : ℕ} :
    p ∈ classPrimes G ↔ ∃ x : G, p ∈ primeSupport x := by
  simp [classPrimes]

/-- Prime supports of individual classes are contained in the full prime set. -/
theorem primeSupport_subset_classPrimes (x : G) :
    primeSupport x ⊆ classPrimes G := by
  intro p hp
  exact mem_classPrimes.mpr ⟨x, hp⟩

theorem prime_of_mem_classPrimes {p : ℕ} (hp : p ∈ classPrimes G) :
    p.Prime := by
  obtain ⟨x, hx⟩ := mem_classPrimes.mp hp
  exact (mem_primeSupport.mp hx).1

/-- The full class-prime set is contained in the prime divisors of the order. -/
theorem classPrimes_subset_order_primes :
    classPrimes G ⊆ (Nat.card G).primeFactors := by
  intro p hp
  obtain ⟨x, hx⟩ := mem_classPrimes.mp hp
  exact Nat.primeFactors_mono (classSize_dvd_card x) Nat.card_pos.ne' hx

/-- Every class has at most sigma distinct prime divisors. -/
theorem primeSupport_card_le_sigma (x : G) :
    (primeSupport x).card ≤ sigma G := by
  exact Finset.le_sup (f := fun y : G => (primeSupport y).card)
    (Finset.mem_univ x)

/-- Every class has at most rho distinct prime divisors. -/
theorem primeSupport_card_le_rho (x : G) :
    (primeSupport x).card ≤ rho G :=
  Finset.card_le_card (primeSupport_subset_classPrimes x)

theorem sigma_le_rho : sigma G ≤ rho G := by
  exact Finset.sup_le fun x _ => primeSupport_card_le_rho x

/-- The finite supremum defining sigma is attained by an element of the group. -/
theorem exists_primeSupport_card_eq_sigma :
    ∃ x : G, (primeSupport x).card = sigma G := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset G)
    ⟨1, Finset.mem_univ 1⟩ (fun y : G => (primeSupport y).card)
  exact ⟨x, hx.symm⟩

end FiniteGroup

end Huppert
