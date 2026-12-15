import Huppert.SemilinearLinear
import Huppert.LinearLiteratureEndpoint

/-!
# The linear and partition propositions and the main theorems

In the semilinear case, the canonical Galois field has a cyclic unit
group. Choosing a generator gives the exponent coordinates used in the
construction of the vector. This proves `SemilinearBranch`.

The results below derive Propositions 3.1 and 4.2 and Theorems 1.1
and 1.2 from the four statements in `FourLiteratureInputs`.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage SemilinearAction

universe u v

/-- The semilinear case of Proposition 3.1, using a generator of the
unit group of the canonical finite field. -/
theorem semilinearBranch : SemilinearBranch.{u, v} := by
  intro H instH instFinH instSolvH W instW instFinW instNontrivW
    r instPrime instModule rho instIrred tau hprime hrnot
    Y instYnormal instYcomm hYcard hYindex z b hb hbtau hz hcentral hfixed
    S hS U₀ hGluck hSabatini hsemi
  classical
  let E := GaloisField r (Module.finrank (ZMod r) (U₀ : Submodule (ZMod r) W))
  letI : Finite E := inferInstanceAs
    (Finite (GaloisField r (Module.finrank (ZMod r) (U₀ : Submodule (ZMod r) W))))
  change Nonempty (Model (ZMod r) E
    (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W)))) at hsemi
  obtain ⟨model⟩ := hsemi
  obtain ⟨xi, hxiTop⟩ :=
    isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Eˣ)
  have hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi := by
    intro a
    rw [hxiTop]
    trivial
  exact exists_semilinear_linearConclusion r rho S E U₀ model xi hxi
    tau hprime hrnot Y hYcard z b hb hbtau hz hcentral hfixed hGluck hSabatini

/-- Proposition 3.1 under the four literature hypotheses. -/
theorem linearInput_of_four_literature (hLit : FourLiteratureInputs.{u, v}) :
    LinearInput.{u, v} :=
  linearInput_of_four_literature_and_semilinear hLit semilinearBranch

end Huppert.LinearClassification

namespace Huppert

open scoped BigOperators
open LinearClassification

universe u

variable {G : Type u} [Group G] [Fintype G] [IsSolvable G]

/-- The partition of Proposition 4.2 under the four literature hypotheses. -/
theorem exists_partition_of_four_literature (hLit : FourLiteratureInputs.{u, u})
    (hne : (classPrimes G).Nonempty) :
    ∃ (K : Subgroup G) (hK : K.Normal), letI : K.Normal := hK
      ∃ (x g : G) (beta : Finset ℕ),
        beta ⊆ classPrimes G \ derivedPrimes G ∧
        classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g ∧
        (∀ y : CosetSample K x, beta ⊆ primeSupport y.val) ∧
        (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne) :=
  exists_partition_of_linear_input (linearInput_of_four_literature hLit) hne

/-- Theorem 1.1 for arbitrary finite nonabelian
solvable groups, conditional only on the four named external inputs. -/
theorem global_theorem_of_four_literature (hLit : FourLiteratureInputs.{u, u})
    (hG : ¬ IsMulCommutative G) :
    rho G ≤ 3 * sigma G - 1 ∧ (2 ≤ sigma G → rho G ≤ 3 * sigma G - 2) :=
  global_theorem_of_four_literature_and_semilinear hLit semilinearBranch hG

/-- Theorem 1.2 gives one probability distribution for
every class prime, followed by the strict bound for all nonzero
nonnegative weights. Only the four named external inputs remain. -/
theorem weighted_theorem_of_four_literature (hLit : FourLiteratureInputs.{u, u})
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
            ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore weight) :=
  weighted_theorem_of_four_literature_and_semilinear hLit semilinearBranch hG

end Huppert
