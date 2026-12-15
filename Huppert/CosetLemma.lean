import Huppert.CosetStrict
import Mathlib.GroupTheory.Commutator.Basic

namespace Huppert

/-- Prime divisors of the derived subgroup order, using actual groups. -/
noncomputable def derivedPrimes (G : Type*) [Group G] : Finset ℕ :=
  (Nat.card (commutator G)).primeFactors

/-- The set gamma from the manuscript's coset lemma. Subgroup index is
the cardinality of the quotient when K is normal. -/
noncomputable def cosetGamma {G : Type*} [Group G] (K : Subgroup G) : Finset ℕ :=
  derivedPrimes K \ K.index.primeFactors

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
theorem prime_of_mem_cosetGamma (K : Subgroup G) {p : ℕ}
    (hp : p ∈ cosetGamma K) : p.Prime :=
  (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1

theorem not_dvd_index_of_mem_cosetGamma (K : Subgroup G) {p : ℕ}
    (hp : p ∈ cosetGamma K) : ¬ p ∣ K.index := by
  intro hdiv
  exact (Finset.mem_sdiff.mp hp).2
    ((Nat.mem_primeFactors_of_ne_zero K.index_ne_zero_of_finite).mpr
      ⟨prime_of_mem_cosetGamma K hp, hdiv⟩)

/-- The two uniform bounds in part (1) of the manuscript's coset lemma. -/
theorem coset_lemma_uniform (K : Subgroup G) [K.Normal] (x : G)
    (r : ℕ) (hr : r.Prime)
    (hindex : ∀ p ∈ cosetGamma K, r ≤ sylowNormalizerIndex p K) :
    ∀ p ∈ cosetGamma K,
      1 - 1 / (sylowNormalizerIndex p K : ℝ) ≤
        (Distribution.uniform : Distribution (CosetSample K x)).event
          (fun g => p ∣ classSize g.val) ∧
      1 - 1 / (r : ℝ) ≤
        (Distribution.uniform : Distribution (CosetSample K x)).event
          (fun g => p ∣ classSize g.val) := by
  intro p hp
  have hpprime := prime_of_mem_cosetGamma K hp
  have hK := not_dvd_index_of_mem_cosetGamma K hp
  exact ⟨uniform_coset_classSize_bound hpprime K hK x (chosenSylow p K),
    uniform_coset_bound_of_index_ge hpprime K hK x (chosenSylow p K) r
      hr.pos (hindex p hp)⟩

/-- Part (2) of the manuscript's coset lemma. This constructs one actual
probability distribution that works simultaneously for every prime in gamma.
No counting estimate or transfer pair is an unproved input. -/
theorem coset_lemma_strict (K : Subgroup G) [K.Normal] (x : G)
    (r : ℕ) (hr : r.Prime)
    (hindex : ∀ p ∈ cosetGamma K, r ≤ sylowNormalizerIndex p K)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime r) :
    ∃ ν : Distribution (CosetSample K x),
      ∀ p ∈ cosetGamma K, 1 - 1 / (r : ℝ) < ν.event (fun g => p ∣ classSize g.val) :=
  exists_strict_coset_distribution K x (cosetGamma K) r hr.two_le
    (fun p => chosenSylow p K)
    (fun _ hp => prime_of_mem_cosetGamma K hp)
    (fun _ hp => not_dvd_index_of_mem_cosetGamma K hp) hindex hcop

end Huppert
