import Huppert.CosetLemma
import Huppert.DerivedPrimes

/-!
# Strict coverage of derived-subgroup primes

This proves the manuscript's strict derived-prime corollary from the actual
coset construction with K = G and r = 2.  No distribution, numerical bound,
or group-theoretic counting estimate is an additional hypothesis.
-/

namespace Huppert

open Finset

variable {G : Type*} [Group G]

/-- Passing to the top subgroup does not change the derived subgroup order.
The proof uses the injective inclusion and the image of the commutator. -/
theorem card_commutator_top :
    Nat.card (commutator (⊤ : Subgroup G)) = Nat.card (commutator G) := by
  have hmap : (commutator (⊤ : Subgroup G)).map (⊤ : Subgroup G).subtype =
      commutator G := (⊤ : Subgroup G).map_subtype_commutator
  rw [← hmap]
  exact (Subgroup.card_map_of_injective (⊤ : Subgroup G).subtype_injective).symm

section FiniteGroup

variable [Fintype G]

omit [Fintype G] in
/-- Counting unit-weight events indexed by eta gives the cardinality of the
intersection with eta, on any finite sample space mapped into G. -/
theorem score_one_eq_intersection_card {X : Type*} [Fintype X]
    (eta : Finset ℕ) (f : X → G) (x : X) :
    Distribution.score
      (fun p : ↥eta => fun y : X => p.val ∈ primeSupport (f y))
      (fun _ => (1 : ℝ)) x = ((primeSupport (f x) ∩ eta).card : ℝ) := by
  classical
  let indicator : ℕ → ℝ := fun p => if p ∈ primeSupport (f x) then 1 else 0
  have hsum : Distribution.score
      (fun p : ↥eta => fun y : X => p.val ∈ primeSupport (f y))
      (fun _ => (1 : ℝ)) x = ∑ p : ↥eta, indicator p := by
    unfold Distribution.score
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [indicator]
    split_ifs <;> rfl
  rw [hsum, Finset.sum_coe_sort]
  dsimp only [indicator]
  rw [← Finset.sum_filter]
  have hfilter : eta.filter (fun p => p ∈ primeSupport (f x)) =
      primeSupport (f x) ∩ eta := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
  rw [hfilter]
  simp

/-- Every nonempty subset of the derived-prime set is met by some class in
strictly more than half of its primes. This is Corollary 2.2 in the manuscript. -/
theorem exists_class_meeting_derived_subset_gt_half
    (eta : Finset ℕ) (hne : eta.Nonempty) (heta : eta ⊆ derivedPrimes G) :
    ∃ x : G, (eta.card : ℝ) / 2 < ((primeSupport x ∩ eta).card : ℝ) := by
  classical
  have hprime : ∀ p ∈ eta, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (heta hp)
  have hindex : ∀ p ∈ eta,
      2 ≤ normalizerCentralizerIndex (chosenSylow p (⊤ : Subgroup G)) := by
    intro p hp
    apply two_le_normalizerCentralizerIndex_of_dvd_commutator
      (hprime p hp) (chosenSylow p (⊤ : Subgroup G))
    rw [card_commutator_top]
    exact Nat.dvd_of_mem_primeFactors (heta hp)
  obtain ⟨ν, hν⟩ := exists_strict_coset_distribution
    (⊤ : Subgroup G) (1 : G) eta 2 le_rfl
    (fun p => chosenSylow p (⊤ : Subgroup G)) hprime
    (fun p hp => by
      rw [Subgroup.index_top]
      exact (hprime p hp).not_dvd_one)
    hindex (by simp)
  have hevent : ∀ p : ↥eta, (1 / 2 : ℝ) <
      ν.event (fun g => p.val ∈ primeSupport g.val) := by
    intro p
    have hsame : (fun g : CosetSample (⊤ : Subgroup G) (1 : G) =>
        p.val ∈ primeSupport g.val) = (fun g => p.val ∣ classSize g.val) := by
      funext g
      apply propext
      simp only [mem_primeSupport, hprime p.val p.property, true_and]
    rw [hsame]
    have h := hν p.val p.property
    norm_num at h ⊢
    exact h
  have hwpos : ∃ _p : ↥eta, 0 < (1 : ℝ) := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨⟨p, hp⟩, zero_lt_one⟩
  obtain ⟨u, hu⟩ := ν.exists_weighted_witness
    (fun p : ↥eta => fun g => p.val ∈ primeSupport g.val)
    (fun _ => (1 : ℝ)) (1 / 2) hevent (fun _ => zero_le_one) hwpos
  rw [score_one_eq_intersection_card eta
    (fun g : CosetSample (⊤ : Subgroup G) (1 : G) => g.val) u] at hu
  have hsum : (∑ _p : ↥eta, (1 : ℝ)) = (eta.card : ℝ) := by simp
  rw [hsum] at hu
  have hhalf : (1 / 2 : ℝ) * (eta.card : ℝ) = (eta.card : ℝ) / 2 := by ring
  rw [hhalf] at hu
  exact ⟨u.val, hu⟩

/-- The derived-prime cardinality is strictly less than twice sigma. -/
theorem derivedPrimes_card_bound (hne : (derivedPrimes G).Nonempty) :
    (derivedPrimes G).card + 1 ≤ 2 * sigma G := by
  obtain ⟨x, hx⟩ := exists_class_meeting_derived_subset_gt_half
    (derivedPrimes G) hne (fun _ hp => hp)
  have hcard : (primeSupport x ∩ derivedPrimes G).card ≤ sigma G :=
    (Finset.card_le_card Finset.inter_subset_left).trans (primeSupport_card_le_sigma x)
  have hcardR : ((primeSupport x ∩ derivedPrimes G).card : ℝ) ≤ (sigma G : ℝ) :=
    Nat.cast_le.mpr hcard
  have hreal : ((derivedPrimes G).card : ℝ) < 2 * (sigma G : ℝ) := by linarith
  have hcast : ((derivedPrimes G).card : ℝ) < ((2 * sigma G : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal
  have hnat : (derivedPrimes G).card < 2 * sigma G := Nat.cast_lt.mp hcast
  omega

/-- A finite nonabelian group has a nonempty derived-prime set. -/
theorem derivedPrimes_nonempty_of_nonabelian (hG : ¬ IsMulCommutative G) :
    (derivedPrimes G).Nonempty := by
  apply Nat.nonempty_primeFactors.mpr
  apply (Subgroup.one_lt_card_iff_ne_bot (H := commutator G)).mpr
  intro hbot
  exact hG ((commutator_eq_bot_iff G).mp hbot)

/-- The additive integer form of the corollary for every finite nonabelian group. -/
theorem derivedPrimes_card_bound_of_nonabelian (hG : ¬ IsMulCommutative G) :
    (derivedPrimes G).card + 1 ≤ 2 * sigma G :=
  derivedPrimes_card_bound (derivedPrimes_nonempty_of_nonabelian hG)

/-- The subtraction form displayed in the manuscript. -/
theorem derivedPrimes_card_bound_sub_of_nonabelian (hG : ¬ IsMulCommutative G) :
    (derivedPrimes G).card ≤ 2 * sigma G - 1 := by
  have h := derivedPrimes_card_bound_of_nonabelian hG
  omega

end FiniteGroup

end Huppert
