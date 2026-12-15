import Huppert.QuotientPrimeKernel
import Huppert.QuotientCentralTranslate
import Huppert.DerivedStrict

/-!
# Excluding the extremal derived-prime count by a normal p-kernel

A noncentral element with central image modulo a normal p-subgroup adds
the prime p to a strict majority witness in the quotient. For a nonempty
derived-prime set excluding p this improves the strict derived bound by
one. In particular, when sigma is at least two, the equality
|pi(G')| + 1 = 2 sigma(G) is impossible in this configuration.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- A nonempty derived-prime subset of the quotient avoiding p gains an
additional class prime in G, beyond the strict majority supplied there. -/
theorem derived_subset_card_add_three_le_twice_sigma_of_quotient_translate
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (a : G) (hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M))
    (hanontrivial : a ∉ Subgroup.centralizer (M : Set G))
    (eta : Finset ℕ) (hne : eta.Nonempty)
    (heta : eta ⊆ derivedPrimes (G ⧸ M)) (hpnot : p ∉ eta) :
    eta.card + 3 ≤ 2 * sigma G := by
  classical
  letI : Fintype (G ⧸ M) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := exists_class_meeting_derived_subset_gt_half eta hne heta
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M u
  obtain ⟨y, hy⟩ := exists_primeSupport_lift_with_extra_prime
    hp M hM a hacentral hanontrivial x
  let T := primeSupport (QuotientGroup.mk' M x) ∩ eta
  have hpT : p ∉ T := fun h => hpnot (Finset.mem_inter.mp h).2
  have hsubset : insert p T ⊆ primeSupport y := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrT
    · exact hy (Finset.mem_insert_self _ _)
    · exact hy (Finset.mem_insert_of_mem (Finset.mem_inter.mp hrT).1)
  have hcard : T.card + 1 ≤ sigma G := by
    calc
      T.card + 1 = (insert p T).card := (Finset.card_insert_of_notMem hpT).symm
      _ ≤ (primeSupport y).card := Finset.card_le_card hsubset
      _ ≤ sigma G := primeSupport_card_le_sigma y
  have hreal : (eta.card : ℝ) < 2 * (T.card : ℝ) := by
    change (eta.card : ℝ) / 2 < (T.card : ℝ) at hu
    linarith
  have hnat : eta.card < 2 * T.card := by exact_mod_cast hreal
  omega

/-- With a nonempty set of derived primes other than p, a normal p-kernel
and a noncentral central quotient translate improve the bound by one. -/
theorem derivedPrimes_card_add_two_le_twice_sigma_of_normal_p_kernel
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (a : G) (hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M))
    (hanontrivial : a ∉ Subgroup.centralizer (M : Set G))
    (hne : ((derivedPrimes G).erase p).Nonempty) :
    (derivedPrimes G).card + 2 ≤ 2 * sigma G := by
  classical
  have hbound := derived_subset_card_add_three_le_twice_sigma_of_quotient_translate
    hp M hM a hacentral hanontrivial ((derivedPrimes G).erase p) hne
    (derivedPrimes_erase_subset_quotient_of_normal_p_kernel hp M hM)
    (Finset.notMem_erase p (derivedPrimes G))
  have hcard : (derivedPrimes G).card ≤ ((derivedPrimes G).erase p).card + 1 := by
    by_cases hpD : p ∈ derivedPrimes G
    · exact (Finset.card_erase_add_one hpD).ge
    · rw [Finset.erase_eq_of_notMem hpD]
      omega
  omega

/-- In the configuration used at a degree-one vertex, the extremal
derived-prime equality is impossible once sigma is at least two. -/
theorem derivedPrimes_extremal_eq_impossible_of_normal_p_kernel
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (a : G) (hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M))
    (hanontrivial : a ∉ Subgroup.centralizer (M : Set G))
    (hsigma : 2 ≤ sigma G) :
    (derivedPrimes G).card + 1 ≠ 2 * sigma G := by
  classical
  intro heq
  have hcard : (derivedPrimes G).card ≤ ((derivedPrimes G).erase p).card + 1 := by
    by_cases hpD : p ∈ derivedPrimes G
    · exact (Finset.card_erase_add_one hpD).ge
    · rw [Finset.erase_eq_of_notMem hpD]
      omega
  have hne : ((derivedPrimes G).erase p).Nonempty := Finset.card_pos.mp (by omega)
  have hbound := derivedPrimes_card_add_two_le_twice_sigma_of_normal_p_kernel
    hp M hM a hacentral hanontrivial hne
  omega

end Huppert
