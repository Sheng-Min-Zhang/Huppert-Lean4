import Huppert.PartitionBoundary
import Huppert.NormalizerPrimeGraph

/-!
# The second global bound from concrete structural partition data

All equality analysis is proved here through imported actual group
constructions: strict coset counting, the normalizer-index prime graph,
the nontrivial normal p-commutator, and the quotient contradiction.
The only remaining inputs are the same concrete structural partition data
as for the first bound, together with sigma >= 2.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- The sharper additive bound, with all post-partition group theory and
the boundary-case exclusion discharged. -/
theorem second_bound_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (beta : Finset ℕ)
    (halpha : classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hbeta : ∀ g : CosetSample K x, beta ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (hsigma : 2 ≤ sigma G) :
    rho G + 2 ≤ 3 * sigma G := by
  have hfirst := first_bound_of_structural_partition hne K x g₀ beta halpha hbeta hcop
  apply Arithmetic.sharp_bound_of_no_boundary hfirst
  intro hboundary
  obtain ⟨htau, hdelta⟩ := boundary_cardinalities_of_structural_partition
    hne K x g₀ beta halpha hbeta hcop hsigma hboundary
  exact normalizer_graph_extremal_cardinalities_impossible
    (classPrimes G \ derivedPrimes G) Finset.sdiff_subset Finset.sdiff_disjoint
    htau hsigma hdelta

/-- The subtraction form displayed as the second assertion of the global theorem. -/
theorem second_bound_sub_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (beta : Finset ℕ)
    (halpha : classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hbeta : ∀ g : CosetSample K x, beta ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (hsigma : 2 ≤ sigma G) :
    rho G ≤ 3 * sigma G - 2 :=
  Arithmetic.sharp_bound_sub
    (second_bound_of_structural_partition hne K x g₀ beta halpha hbeta hcop hsigma)

end Huppert
