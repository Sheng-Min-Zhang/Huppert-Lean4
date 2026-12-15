import Huppert.PartitionFromLinear
import Huppert.SecondBoundFromPartition
import Huppert.Nonabelian

/-!
# Theorems 1.1 and 1.2 from Proposition 3.1

For a finite nonabelian solvable group, `PartitionFromLinear` gives
the partition of Proposition 4.2 from `LinearInput`. We deduce the
two main theorems from this partition. The proof of `LinearInput`
appears in `ClosedMainTheorems`.
-/

namespace Huppert

open scoped BigOperators
open LinearClassification

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Nonabelianness supplies the nonempty set used to define p_0. -/
theorem classPrimes_nonempty_of_nonabelian (hG : ¬ IsMulCommutative G) :
    (classPrimes G).Nonempty :=
  classPrimes_nonempty_iff_derivedPrimes_nonempty.mpr
    (derivedPrimes_nonempty_of_nonabelian hG)

variable [IsSolvable G]

/-- The two numerical assertions of Theorem 1.1,
conditional only on the exact full manuscript linear proposition. -/
theorem global_theorem_of_linear_input (hlinear : LinearInput.{u, u})
    (hG : ¬ IsMulCommutative G) :
    rho G ≤ 3 * sigma G - 1 ∧ (2 ≤ sigma G → rho G ≤ 3 * sigma G - 2) := by
  let hne := classPrimes_nonempty_of_nonabelian hG
  obtain ⟨K, hK, x, g, beta, _, halpha, hbeta, hcop⟩ :=
    exists_partition_of_linear_input hlinear hne
  letI : K.Normal := hK
  constructor
  · exact Arithmetic.first_bound_sub
      (first_bound_of_structural_partition hne K x g beta halpha hbeta hcop)
  · intro hsigma
    exact second_bound_sub_of_structural_partition
      hne K x g beta halpha hbeta hcop hsigma

/-- The same probability distribution works for every class prime and
every subsequent choice of weights, as required by Theorem 1.2. -/
theorem weighted_theorem_of_linear_input (hlinear : LinearInput.{u, u})
    (hG : ¬ IsMulCommutative G) :
    let hne := classPrimes_nonempty_of_nonabelian hG
    ∃ μ : Distribution G,
      (∀ p : PrimeIndex G,
        ((leastClassPrime G hne : ℝ) - 1) /
          (2 * (leastClassPrime G hne : ℝ) - 1) < μ.event (primeEvent p)) ∧
      (∀ weight : PrimeIndex G → ℝ,
        (∀ p, 0 ≤ weight p) → (∃ p, 0 < weight p) →
        (∑ p, weight p) <
          ((2 * (leastClassPrime G hne : ℝ) - 1) /
            ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore weight) := by
  let hne := classPrimes_nonempty_of_nonabelian hG
  obtain ⟨K, hK, x, g, beta, _, halpha, hbeta, hcop⟩ :=
    exists_partition_of_linear_input hlinear hne
  letI : K.Normal := hK
  obtain ⟨μ, hμ⟩ := exists_weighted_distribution_of_partition hne K x g beta halpha hbeta hcop
  refine ⟨μ, hμ, ?_⟩
  intro weight hweight hpositive
  exact weighted_bound_of_structural_partition
    hne K x g beta halpha hbeta hcop weight hweight hpositive

end Huppert
