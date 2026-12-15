import Huppert.MinimalLemma
import Huppert.DerivedStrict
import Huppert.Nonabelian

/-! Prime-set containments and cardinalities for the boundary analysis. -/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- Every derived-subgroup prime is detected by an actual class size. -/
theorem derivedPrimes_subset_classPrimes : derivedPrimes G ⊆ classPrimes G := by
  classical
  intro p hp
  obtain ⟨x, hx⟩ := exists_class_meeting_derived_subset_gt_half
    ({p} : Finset ℕ) (Finset.singleton_nonempty p) (Finset.singleton_subset_iff.mpr hp)
  apply mem_classPrimes.mpr
  refine ⟨x, ?_⟩
  by_contra hnot
  have hinter : primeSupport x ∩ {p} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hrsupport, hrp⟩ := Finset.mem_inter.mp hr
    have heq : r = p := Finset.mem_singleton.mp hrp
    exact hnot (heq ▸ hrsupport)
  rw [hinter] at hx
  norm_num at hx

/-- The coset gamma primes belong to the ambient derived-prime set. -/
theorem cosetGamma_subset_derivedPrimes (K : Subgroup G) :
    cosetGamma K ⊆ derivedPrimes G := by
  intro p hp
  exact derivedPrimes_subgroup_subset K (Finset.mem_sdiff.mp hp).1

/-- The gamma primes are genuine ambient class primes. -/
theorem cosetGamma_subset_classPrimes (K : Subgroup G) :
    cosetGamma K ⊆ classPrimes G :=
  (cosetGamma_subset_derivedPrimes K).trans derivedPrimes_subset_classPrimes

/-- Delta and its complement within the class primes have total size rho. -/
theorem derivedPrimes_card_add_complement_card :
    (derivedPrimes G).card + (classPrimes G \ derivedPrimes G).card = rho G := by
  simpa only [rho, Nat.add_comm] using
    (Finset.card_sdiff_add_card_eq_card (derivedPrimes_subset_classPrimes (G := G)))

end Huppert
