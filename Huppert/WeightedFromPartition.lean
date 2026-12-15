import Huppert.CosetLemma
import Huppert.DerivedPrimes
import Huppert.LeastPrime
import Huppert.DistributionMap
import Huppert.ProbabilityBridge

/-!
# The weighted bound from Proposition 4.2

The partition supplies a normal subgroup, a coset whose elements cover
beta, an element covering alpha, and a coprimality condition. From
these data we construct the distribution and derive the weighted bound.
-/

namespace Huppert

open Finset

private theorem event_eq_one_of_forall {X : Type*} [Fintype X]
    (μ : Distribution X) (E : X → Prop) (hE : ∀ x, E x) : μ.event E = 1 := by
  classical
  simpa only [Distribution.event, hE, if_true] using μ.total

variable {G : Type*} [Group G] [Fintype G]

/-- For every gamma prime, the least class prime of G is a lower bound on
the local normalizer-to-centralizer index. This uses the actual derived
subgroup and the proved Burnside consequence. -/
theorem leastClassPrime_le_index_of_mem_cosetGamma
    (hne : (classPrimes G).Nonempty) (K : Subgroup G) {p : ℕ}
    (hp : p ∈ cosetGamma K) :
    leastClassPrime G hne ≤ sylowNormalizerIndex p K := by
  apply leastClassPrime_le_sylowNormalizerIndex hne K
  have hpprime : p.Prime := prime_of_mem_cosetGamma K hp
  have hpderived : p ∣ Nat.card (commutator K) :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  exact one_lt_normalizerCentralizerIndex_of_dvd_commutator
    hpprime (chosenSylow p K) hpderived

/-- Concrete partition coverage gives a probability distribution on the
actual group which detects every class prime above the least-prime
threshold. The distribution is independent of any later choice of weights. -/
theorem exists_weighted_distribution_of_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (β : Finset ℕ)
    (hα : classPrimes G \ (β ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hβ : ∀ g : CosetSample K x, β ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne)) :
    ∃ μ : Distribution G, ∀ p : PrimeIndex G,
      ((leastClassPrime G hne : ℝ) - 1) /
          (2 * (leastClassPrime G hne : ℝ) - 1) < μ.event (primeEvent p) := by
  classical
  have hindex : ∀ p ∈ cosetGamma K,
      leastClassPrime G hne ≤ sylowNormalizerIndex p K :=
    fun _ hp => leastClassPrime_le_index_of_mem_cosetGamma hne K hp
  obtain ⟨ν₀, hν₀⟩ := coset_lemma_strict K x (leastClassPrime G hne)
    (leastClassPrime_prime hne) hindex hcop
  let ν : Distribution G := ν₀.map (fun g : CosetSample K x => g.val)
  have hβevent : ∀ p ∈ β, ν.event (fun g => p ∈ primeSupport g) = 1 := by
    intro p hp
    change (ν₀.map (fun g : CosetSample K x => g.val)).event
      (fun g => p ∈ primeSupport g) = 1
    rw [Distribution.event_map]
    exact event_eq_one_of_forall ν₀ _ (fun g => hβ g hp)
  have hγevent : ∀ p ∈ cosetGamma K,
      1 - 1 / (leastClassPrime G hne : ℝ) <
        ν.event (fun g => p ∈ primeSupport g) := by
    intro p hp
    have hpprime := prime_of_mem_cosetGamma K hp
    simpa only [ν, Distribution.event_map, mem_primeSupport, hpprime, true_and]
      using hν₀ p hp
  have hcover : ∀ p ∈ classPrimes G,
      p ∈ classPrimes G \ (β ∪ cosetGamma K) ∨ p ∈ β ∨ p ∈ cosetGamma K := by
    intro p hp
    by_cases hb : p ∈ β
    · exact Or.inr (Or.inl hb)
    · by_cases hg : p ∈ cosetGamma K
      · exact Or.inr (Or.inr hg)
      · apply Or.inl
        exact Finset.mem_sdiff.mpr ⟨hp, by
          simp only [Finset.mem_union]
          exact not_or_intro hb hg⟩
  have hr : (2 : ℝ) ≤ (leastClassPrime G hne : ℝ) := by
    exact_mod_cast two_le_leastClassPrime hne
  obtain ⟨μ, hμ⟩ := distribution_from_partition
    (classPrimes G) (classPrimes G \ (β ∪ cosetGamma K)) β (cosetGamma K)
    (fun p g => p ∈ primeSupport g) g₀ ν (leastClassPrime G hne : ℝ) hr
    hcover (fun _ hp => hα hp) hβevent hγevent
  refine ⟨μ, ?_⟩
  intro p
  exact hμ p.val p.property

/-- The weighted inequality with an actual group element as witness. It is
therefore also valid with the maximum weighted score over the finite group.
Only the concrete structural partition data remain hypotheses. -/
theorem exists_weighted_witness_of_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (β : Finset ℕ)
    (hα : classPrimes G \ (β ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hβ : ∀ g : CosetSample K x, β ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (w : PrimeIndex G → ℝ) (hw : ∀ p, 0 ≤ w p) (hwpos : ∃ p, 0 < w p) :
    ∃ g : G, (∑ p, w p) <
      ((2 * (leastClassPrime G hne : ℝ) - 1) /
        ((leastClassPrime G hne : ℝ) - 1)) *
          Distribution.score (primeEvent (G := G)) w g := by
  obtain ⟨μ, hμ⟩ := exists_weighted_distribution_of_partition hne K x g₀ β hα hβ hcop
  have hr : (2 : ℝ) ≤ (leastClassPrime G hne : ℝ) := by
    exact_mod_cast two_le_leastClassPrime hne
  have hc : 0 < ((leastClassPrime G hne : ℝ) - 1) /
      (2 * (leastClassPrime G hne : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  obtain ⟨g, hg⟩ := μ.exists_weighted_witness_div (primeEvent (G := G)) w
    (((leastClassPrime G hne : ℝ) - 1) /
      (2 * (leastClassPrime G hne : ℝ) - 1)) hc hμ hw hwpos
  refine ⟨g, ?_⟩
  calc
    (∑ p, w p) < Distribution.score (primeEvent (G := G)) w g /
        (((leastClassPrime G hne : ℝ) - 1) /
          (2 * (leastClassPrime G hne : ℝ) - 1)) := hg
    _ = ((2 * (leastClassPrime G hne : ℝ) - 1) /
        ((leastClassPrime G hne : ℝ) - 1)) *
          Distribution.score (primeEvent (G := G)) w g := by
      rw [div_div_eq_mul_div]
      ring

/-- The maximum weighted class-prime score over the actual finite group.
The identity element supplies the nonempty-domain witness. -/
noncomputable def maxWeightedScore (w : PrimeIndex G → ℝ) : ℝ :=
  (Finset.univ : Finset G).sup' ⟨1, Finset.mem_univ 1⟩
    (Distribution.score (primeEvent (G := G)) w)

theorem score_le_maxWeightedScore (w : PrimeIndex G → ℝ) (g : G) :
    Distribution.score (primeEvent (G := G)) w g ≤ maxWeightedScore w :=
  Finset.le_sup' (Distribution.score (primeEvent (G := G)) w) (Finset.mem_univ g)

/-- The value called a maximum is attained by a group element. -/
theorem exists_score_eq_maxWeightedScore (w : PrimeIndex G → ℝ) :
    ∃ g : G, Distribution.score (primeEvent (G := G)) w g = maxWeightedScore w := by
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset G)) ⟨1, Finset.mem_univ 1⟩
      (Distribution.score (primeEvent (G := G)) w)
  exact ⟨g, hg.symm⟩

/-- The weighted inequality in the manuscript's maximum form, conditional
only on the concrete output of the structural partition proposition. -/
theorem weighted_bound_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (β : Finset ℕ)
    (hα : classPrimes G \ (β ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hβ : ∀ g : CosetSample K x, β ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (w : PrimeIndex G → ℝ) (hw : ∀ p, 0 ≤ w p) (hwpos : ∃ p, 0 < w p) :
    (∑ p, w p) <
      ((2 * (leastClassPrime G hne : ℝ) - 1) /
        ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore w := by
  obtain ⟨g, hg⟩ := exists_weighted_witness_of_partition
    hne K x g₀ β hα hβ hcop w hw hwpos
  have hr : (2 : ℝ) ≤ (leastClassPrime G hne : ℝ) := by
    exact_mod_cast two_le_leastClassPrime hne
  have hfactor : 0 ≤ (2 * (leastClassPrime G hne : ℝ) - 1) /
      ((leastClassPrime G hne : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  exact hg.trans_le (mul_le_mul_of_nonneg_left (score_le_maxWeightedScore w g) hfactor)

/-- The first global numerical bound follows from the structural
partition data. All probability estimates and the integrality step are
proved, and no solvable-group partition-existence theorem is assumed. -/
theorem first_bound_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (β : Finset ℕ)
    (hα : classPrimes G \ (β ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hβ : ∀ g : CosetSample K x, β ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne)) :
    rho G + 1 ≤ 3 * sigma G := by
  obtain ⟨μ, hμ⟩ := exists_weighted_distribution_of_partition hne K x g₀ β hα hβ hcop
  have hr : (2 : ℝ) ≤ (leastClassPrime G hne : ℝ) := by
    exact_mod_cast two_le_leastClassPrime hne
  have hden : 0 < 2 * (leastClassPrime G hne : ℝ) - 1 := by linarith
  have hthreshold : (1 / 3 : ℝ) ≤ ((leastClassPrime G hne : ℝ) - 1) /
      (2 * (leastClassPrime G hne : ℝ) - 1) := by
    apply (le_div_iff₀ hden).mpr
    linarith
  apply first_bound_of_event_bound μ hne
  intro p
  exact hthreshold.trans_lt (hμ p)

end Huppert
