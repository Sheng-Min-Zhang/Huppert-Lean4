import Huppert.PartitionBoundaryPrimes
import Huppert.PartitionBoundaryCoset
import Huppert.Arithmetic

/-!
# Actual group cardinalities forced by the first-bound equality

The structural partition data yield |tau| = sigma and
|pi(G')| + 1 = 2 sigma at equality. We replace beta by beta minus gamma
for counting, so no extra disjointness assumption on supplied data is needed.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- The actual structural data force the two cardinalities needed by the
normalizer-index graph at the proposed first-bound equality. -/
theorem boundary_cardinalities_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (beta : Finset ℕ)
    (halpha : classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hbeta : ∀ g : CosetSample K x, beta ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (hsigma : 2 ≤ sigma G) (hboundary : rho G + 1 = 3 * sigma G) :
    (classPrimes G \ derivedPrimes G).card = sigma G ∧
      (derivedPrimes G).card + 1 = 2 * sigma G := by
  classical
  let A := classPrimes G \ (beta ∪ cosetGamma K)
  let B := beta \ cosetGamma K
  let T := classPrimes G \ derivedPrimes G
  let xC : CosetSample K x := ⟨x, by simp⟩
  have hbetaClass : beta ⊆ classPrimes G :=
    (hbeta xC).trans (primeSupport_subset_classPrimes x)
  have hBbeta : B ⊆ beta := Finset.sdiff_subset
  have hsub : beta ∪ cosetGamma K ⊆ classPrimes G :=
    Finset.union_subset hbetaClass (cosetGamma_subset_classPrimes K)
  have hpartition : A.card + B.card + (cosetGamma K).card = rho G := by
    have h₁ := Finset.card_sdiff_add_card_eq_card hsub
    have h₂ := Finset.card_sdiff_add_card beta (cosetGamma K)
    change A.card + (beta ∪ cosetGamma K).card = rho G at h₁
    change B.card + (cosetGamma K).card = (beta ∪ cosetGamma K).card at h₂
    omega
  have hAcard : A.card ≤ sigma G :=
    (Finset.card_le_card halpha).trans (primeSupport_card_le_sigma g₀)
  have hBcard : B.card ≤ sigma G :=
    (Finset.card_le_card (hBbeta.trans (hbeta xC))).trans (primeSupport_card_le_sigma x)
  have hdelta : (derivedPrimes G).card + 1 ≤ 2 * sigma G :=
    derivedPrimes_card_bound (classPrimes_nonempty_iff_derivedPrimes_nonempty.mp hne)
  have hcover : T ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hpclass, hpnotD⟩ := Finset.mem_sdiff.mp hp
    have hpnotGamma : p ∉ cosetGamma K :=
      fun h => hpnotD (cosetGamma_subset_derivedPrimes K h)
    by_cases hpbeta : p ∈ beta
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpbeta, hpnotGamma⟩)
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨hpclass, fun h =>
        (Finset.mem_union.mp h).elim hpbeta hpnotGamma⟩
  have hcoverage : T.card ≤ A.card + B.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le A B)
  have hstrict : 0 < (cosetGamma K).card →
      2 * B.card + (cosetGamma K).card + 1 ≤ 2 * sigma G := by
    intro hgamma
    exact strict_beta_gamma_card_bound_of_coset hne K x B
      (fun g => hBbeta.trans (hbeta g)) Finset.sdiff_disjoint hcop
      (Finset.card_pos.mp hgamma)
  have hresult := Arithmetic.partition_boundary_analysis hpartition
    (derivedPrimes_card_add_complement_card (G := G)) hAcard hBcard hdelta
    hcoverage hstrict hsigma hboundary
  exact ⟨hresult.2.2.1, hresult.2.2.2.1⟩

end Huppert
