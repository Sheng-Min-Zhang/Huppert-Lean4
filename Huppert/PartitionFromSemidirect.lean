import Huppert.SemidirectPartitionLift
import Huppert.ProductPartitionCoset
import Huppert.PartitionPrimesCover
import Huppert.WeightedFromPartition

/-!
# Full structural-partition data from an actual semidirect quotient

The inputs are actual vector and Frobenius-factor maps, plus the initial
orbit support supplied by the linear proposition. Every subsequent step
is proved: product surjectivity, the Hall choice and g0 lift, residual
prime coverage, the beta coset, and least-prime coprimality. No alpha,
beta-coset, residual-prime, or normal-generation conclusion is assumed.
-/

namespace Huppert.SemidirectPartition

open scoped BigOperators

section Quotient

variable {G N H ι : Type*} [Group G] [CommGroup N] [Group H]
  {L : ι → Type*} [∀ i, Group (L i)]

/-- The real quotient of G obtained by projecting its semidirect quotient
to H and then applying every supplied factor homomorphism. -/
def factorQuotient (act : H →* MulAut N) (theta : G →* (N ⋊[act] H))
    (psi : ∀ i, H →* L i) : G →* (∀ i, L i) :=
  ((MonoidHom.pi psi).comp SemidirectProduct.rightHom).comp theta

end Quotient

section Partition

variable {G N H ι : Type*} [Group G] [Fintype G] [CommGroup N] [Finite N]
  [Group H] [Fintype H] [Fintype ι]

variable (hne : (classPrimes G).Nonempty)
  (act : H →* MulAut N)
  (theta : G →* (N ⋊[act] H)) (htheta : Function.Surjective theta)
  (w : N)
  (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
  (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
  (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
    MulAut (Multiplicative (ZMod (ell i))))
  (hfaithful : ∀ i, Function.Injective (phi i))
  (psi : ∀ i, H →* ProductFrobenius.Factor (ell i) (q i) (a i) (phi i))
  (hpsi : ∀ i, Function.Surjective (psi i))
  (hdis : Disjoint (Finset.univ.image q) (derivedPrimes H))
  (hbeta : ∀ i, q i ∉ primeSupport (SemidirectProduct.inl w : N ⋊[act] H))
  (havoid : ∀ i, ¬ q i ∣ Nat.card N)
  (hinitial : (classPrimes G \ (derivedPrimes G ∪ Finset.univ.image q)) ∪
    Finset.univ.image ell ⊆ primeSupport (SemidirectProduct.inl w : N ⋊[act] H))

include htheta hell hq ha hqin hfaithful hpsi hdis hbeta havoid hinitial in
/-- Full concrete partition data with a specified, constructed kernel.
The only upstream support premise concerns the actual vector w. -/
theorem exists_partition_data_of_semidirect_factors :
    ∃ x g : G,
      classPrimes G \ (Finset.univ.image q ∪ cosetGamma (factorQuotient act theta psi).ker) ⊆
        primeSupport g ∧
      (∀ y : CosetSample (factorQuotient act theta psi).ker x,
        Finset.univ.image q ⊆ primeSupport y.val) ∧
      (orderOf (QuotientGroup.mk' (factorQuotient act theta psi).ker x)).Coprime
        (leastClassPrime G hne) := by
  classical
  have hcross : ∀ i j, ell i ≠ q j := by
    intro i j heq
    have hd := ProductFrobenius.translation_prime_dvd_source_commutator
      (hell i) (hq i) (ha i) (phi i) (hfaithful i) (psi i) (hpsi i)
    rw [heq] at hd
    have hmem : q j ∈ derivedPrimes H :=
      (Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := commutator H)).ne').mpr
        ⟨hq j, hd⟩
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) hmem
  let Psi := MonoidHom.pi psi
  have hPsi : Function.Surjective Psi := ProductFrobenius.product_epimorphism_surjective
    ell q a hell hq ha hqin hcross phi hfaithful psi hpsi
  let Phi := factorQuotient act theta psi
  have hPhi : Function.Surjective Phi := projected_quotient_surjective
    act theta htheta Psi hPsi
  obtain ⟨g, hsupport, hgen, _⟩ := exists_lifted_vector_normal_generator
    act theta htheta w ell q a hell hq ha hqin hcross phi hfaithful Psi hPsi
      hdis hbeta havoid
  have hindex : Phi.ker.index.primeFactors ⊆
      Finset.univ.image q ∪ Finset.univ.image ell := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hPhi, Subgroup.card_top]
    exact le_of_eq ((ProductFrobenius.product_card_primeFactors ell q a hell hq ha phi).trans
      (Finset.union_comm _ _))
  have halpha := alpha_subset_primeSupport_of_index_cover Phi hPhi g hgen
    (Finset.univ.image q) (Finset.univ.image ell) hindex (hinitial.trans hsupport)
  obtain ⟨x, hbetacoset, hcop⟩ := ProductFrobenius.exists_partition_coset_of_product_epimorphism
    hne ell q a hell hq ha phi hfaithful Phi hPhi
  exact ⟨x, g, halpha, hbetacoset, hcop⟩

include hne htheta hell hq ha hqin hfaithful hpsi hdis hbeta havoid hinitial in
/-- The weighted theorem after all post-linear structural deductions are
discharged from actual semidirect and factor maps. -/
theorem weighted_bound_of_semidirect_factors
    (weight : PrimeIndex G → ℝ) (hweight : ∀ p, 0 ≤ weight p)
    (hpositive : ∃ p, 0 < weight p) :
    (∑ p, weight p) <
      ((2 * (leastClassPrime G hne : ℝ) - 1) /
        ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore weight := by
  obtain ⟨x, g, halpha, hbetacoset, hcop⟩ :=
    exists_partition_data_of_semidirect_factors hne act theta htheta w ell q a hell hq ha hqin
      phi hfaithful psi hpsi hdis hbeta havoid hinitial
  exact weighted_bound_of_structural_partition hne (factorQuotient act theta psi).ker x g
    (Finset.univ.image q) halpha hbetacoset hcop weight hweight hpositive

include hne htheta hell hq ha hqin hfaithful hpsi hdis hbeta havoid hinitial in
/-- The first numerical bound under only the explicit actual linear-vector
and Frobenius-quotient inputs above, with all partition tails proved. -/
theorem first_bound_of_semidirect_factors : rho G + 1 ≤ 3 * sigma G := by
  obtain ⟨x, g, halpha, hbetacoset, hcop⟩ :=
    exists_partition_data_of_semidirect_factors hne act theta htheta w ell q a hell hq ha hqin
      phi hfaithful psi hpsi hdis hbeta havoid hinitial
  exact first_bound_of_structural_partition hne (factorQuotient act theta psi).ker x g
    (Finset.univ.image q) halpha hbetacoset hcop

end Partition

end Huppert.SemidirectPartition
