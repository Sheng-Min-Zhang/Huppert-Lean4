import Huppert.PartitionFromSemidirect
import Huppert.SecondBoundFromPartition

/-! The sharper global bound from the actual semidirect and factor data. -/

namespace Huppert.SemidirectPartition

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

include hne htheta hell hq ha hqin hfaithful hpsi hdis hbeta havoid hinitial in
/-- The sharper bound with all structural-partition and equality-exclusion
steps derived from actual semidirect and Frobenius quotient data. -/
theorem second_bound_of_semidirect_factors (hsigma : 2 ≤ sigma G) :
    rho G + 2 ≤ 3 * sigma G := by
  obtain ⟨x, g, halpha, hbetacoset, hcop⟩ :=
    exists_partition_data_of_semidirect_factors hne act theta htheta w ell q a hell hq ha hqin
      phi hfaithful psi hpsi hdis hbeta havoid hinitial
  exact second_bound_of_structural_partition hne (factorQuotient act theta psi).ker x g
    (Finset.univ.image q) halpha hbetacoset hcop hsigma

end Huppert.SemidirectPartition
