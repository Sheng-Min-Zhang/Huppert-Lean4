import Huppert.PartitionPrimes
import Huppert.CosetLemma

/-!
# Completing the alpha coverage from the residual-prime theorem

This is the finite-set bookkeeping at the end of Proposition 4.2.
The hypotheses are explicit intermediate coverage and quotient data;
they are not asserted to exist for arbitrary solvable groups.
-/

namespace Huppert

variable {G L : Type*} [Group G] [Group L] [Fintype G]

/-- Initial coverage outside G', coverage of zeta, the quotient-index
prime support, and a normal generator together give all alpha primes. -/
theorem alpha_subset_primeSupport_of_index_cover
    (phi : G →* L) (hphi : Function.Surjective phi) (g : G)
    (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤)
    (beta zeta : Finset ℕ)
    (hindex : phi.ker.index.primeFactors ⊆ beta ∪ zeta)
    (hinitial : (classPrimes G \ (derivedPrimes G ∪ beta)) ∪ zeta ⊆ primeSupport g) :
    classPrimes G \ (beta ∪ cosetGamma phi.ker) ⊆ primeSupport g := by
  classical
  intro p hpalpha
  obtain ⟨hpclass, hpnot⟩ := Finset.mem_sdiff.mp hpalpha
  have hp : p.Prime := prime_of_mem_classPrimes hpclass
  have hpnotbeta : p ∉ beta := fun h => hpnot (Finset.mem_union_left _ h)
  have hpnotgamma : p ∉ cosetGamma phi.ker := fun h => hpnot (Finset.mem_union_right _ h)
  by_cases hpzeta : p ∈ zeta
  · exact hinitial (Finset.mem_union_right _ hpzeta)
  by_cases hpderived : p ∈ derivedPrimes G
  · have hpindex : ¬ p ∣ phi.ker.index := by
      intro hd
      have hmem := hindex ((Nat.mem_primeFactors_of_ne_zero
        phi.ker.index_ne_zero_of_finite).mpr ⟨hp, hd⟩)
      exact (Finset.mem_union.mp hmem).elim hpnotbeta hpzeta
    have hplocal : ¬ p ∣ Nat.card (commutator phi.ker) := by
      intro hd
      apply hpnotgamma
      change p ∈ derivedPrimes phi.ker \ phi.ker.index.primeFactors
      apply Finset.mem_sdiff.mpr
      refine ⟨?_, ?_⟩
      · exact (Nat.mem_primeFactors_of_ne_zero
          (Nat.card_pos (α := commutator phi.ker)).ne').mpr ⟨hp, hd⟩
      · intro hmem
        exact hpindex (Nat.dvd_of_mem_primeFactors hmem)
    apply mem_primeSupport.mpr
    exact ⟨hp, remaining_prime_dvd_classSize hp phi hphi g hgen
      (Nat.dvd_of_mem_primeFactors hpderived) hpindex hplocal⟩
  · apply hinitial
    apply Finset.mem_union_left
    apply Finset.mem_sdiff.mpr
    refine ⟨hpclass, ?_⟩
    intro hmem
    exact (Finset.mem_union.mp hmem).elim hpderived hpnotbeta

/-- A version with the two initial coverage premises kept separate. -/
theorem alpha_subset_primeSupport_of_index_cover_separate
    (phi : G →* L) (hphi : Function.Surjective phi) (g : G)
    (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤)
    (beta zeta : Finset ℕ)
    (hindex : phi.ker.index.primeFactors ⊆ beta ∪ zeta)
    (htau : classPrimes G \ (derivedPrimes G ∪ beta) ⊆ primeSupport g)
    (hzeta : zeta ⊆ primeSupport g) :
    classPrimes G \ (beta ∪ cosetGamma phi.ker) ⊆ primeSupport g := by
  apply alpha_subset_primeSupport_of_index_cover phi hphi g hgen beta zeta hindex
  intro p hp
  exact (Finset.mem_union.mp hp).elim (fun h => htau h) (fun h => hzeta h)

end Huppert
