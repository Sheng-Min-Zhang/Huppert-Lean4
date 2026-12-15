import Huppert.WeightedFromPartition
import Huppert.DerivedStrict

/-!
# The strict beta-gamma cardinality bound from an actual coset

The strict coset distribution supplies a witness detecting more than
half of gamma. Its class detects every beta prime as well. Disjointness
then gives 2|beta| + |gamma| + 1 <= 2 sigma by integrality.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- The strict numerical coset estimate, derived from the concrete coset
data and the already checked strict probability lemma. -/
theorem strict_beta_gamma_card_bound_of_coset
    (hne : (classPrimes G).Nonempty) (K : Subgroup G) [K.Normal]
    (x : G) (beta : Finset ℕ)
    (hbeta : ∀ g : CosetSample K x, beta ⊆ primeSupport g.val)
    (hdis : Disjoint beta (cosetGamma K))
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (hgamma : (cosetGamma K).Nonempty) :
    2 * beta.card + (cosetGamma K).card + 1 ≤ 2 * sigma G := by
  classical
  obtain ⟨ν, hν⟩ := coset_lemma_strict K x (leastClassPrime G hne)
    (leastClassPrime_prime hne)
    (fun _ hp => leastClassPrime_le_index_of_mem_cosetGamma hne K hp) hcop
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    (Nat.cast_le.mpr (two_le_leastClassPrime hne))
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (leastClassPrime G hne : ℝ) := by linarith
  have hevent : ∀ p : ↥(cosetGamma K), (1 / 2 : ℝ) <
      ν.event (fun g => p.val ∈ primeSupport g.val) := by
    intro p
    apply hhalf.trans_lt
    simpa only [mem_primeSupport, prime_of_mem_cosetGamma K p.property, true_and]
      using hν p.val p.property
  have hwpos : ∃ _p : ↥(cosetGamma K), (0 : ℝ) < 1 := by
    obtain ⟨p, hp⟩ := hgamma
    exact ⟨⟨p, hp⟩, zero_lt_one⟩
  obtain ⟨u, hu⟩ := ν.exists_weighted_witness
    (fun p : ↥(cosetGamma K) => fun g : CosetSample K x => p.val ∈ primeSupport g.val)
    (fun _ => (1 : ℝ)) (1 / 2) hevent (fun _ => zero_le_one) hwpos
  rw [score_one_eq_intersection_card (cosetGamma K)
    (fun g : CosetSample K x => g.val) u] at hu
  have hsum : (∑ _p : ↥(cosetGamma K), (1 : ℝ)) = ((cosetGamma K).card : ℝ) := by simp
  rw [hsum] at hu
  have hdisT : Disjoint beta (primeSupport u.val ∩ cosetGamma K) := by
    apply Finset.disjoint_left.mpr
    intro p hpb hpt
    exact Finset.disjoint_left.mp hdis hpb (Finset.mem_inter.mp hpt).2
  have hcover : beta ∪ (primeSupport u.val ∩ cosetGamma K) ⊆ primeSupport u.val :=
    Finset.union_subset (hbeta u) Finset.inter_subset_left
  have hcard := (Finset.card_le_card hcover).trans (primeSupport_card_le_sigma u.val)
  rw [Finset.card_union_of_disjoint hdisT] at hcard
  have hcardR : (beta.card : ℝ) + ((primeSupport u.val ∩ cosetGamma K).card : ℝ) ≤
      (sigma G : ℝ) := by exact_mod_cast hcard
  have hreal : 2 * (beta.card : ℝ) + ((cosetGamma K).card : ℝ) < 2 * (sigma G : ℝ) := by
    linarith
  have hnat : 2 * beta.card + (cosetGamma K).card < 2 * sigma G := by exact_mod_cast hreal
  omega

end Huppert
