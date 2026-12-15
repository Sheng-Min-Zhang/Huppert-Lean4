import Huppert.LinearBlockCases
import Huppert.MainTheoremsFromLinear

/-!
# The four literature inputs and the semilinear case

`FourLiteratureInputs` collects the results of Gluck, Sabatini, Liu and
Yang, and Clifford in the forms needed for the block actions and their
faithful images. Each hypothesis is stated in its defining module.

The proof of `LinearInput` in this file separates the semilinear case.
The theorem `semilinearBranch` in `ClosedMainTheorems` proves that case.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage

universe u v

section Literature

variable {H : Type u} {W : Type v} [Group H] [AddCommGroup W]
  (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
  (rho : Representation (ZMod r) H W)

/-- The four existing citation propositions on the actual objects used
by the block proof. This structure adds no new literature assertion. -/
structure FourLiteratureFor : Prop where
  liuYang : ∀ S : System rho, S.IsMinimal → ∀ U : S.blocks,
    LiuYangQuotedInput r
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W)))
  clifford : ∀ S : System rho, S.IsMinimal → ∀ U : S.blocks,
    CliffordHomogeneousDecompositionInput
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W)))
  gluck : ∀ S : System rho, S.IsMinimal →
    letI := S.indexAction
    ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
      Coloring.GluckRegularSubsetInput N S.blocks
  sabatini : ∀ S : System rho, S.IsMinimal →
    letI := S.indexAction
    Coloring.SabatiniThreeColourInput (Coloring.PermutationImage H S.blocks) S.blocks

end Literature

/-- The four accepted citation inputs at exactly the universes needed by
the full linear proposition. Actual block-image carrier universes are
handled inside `FourLiteratureFor`, rather than equated to H artificially. -/
def FourLiteratureInputs : Prop :=
  ∀ (H : Type u) [Group H] [Fintype H] [IsSolvable H]
    (W : Type v) [AddCommGroup W] [Finite W] [Nontrivial W]
    (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
    (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho],
    FourLiteratureFor r rho

/-- The exact semilinear case of Proposition 3.1. All group and
module assumptions are the original proposition's assumptions. The only
external inputs needed in this branch are the two explicit coloring
propositions on the actual block permutation image. This internal interface
is proved by `semilinearBranch` in `ClosedMainTheorems.lean` and is not an external citation. -/
def SemilinearBranch : Prop :=
  ∀ (H : Type u) [Group H] [Fintype H] [IsSolvable H]
    (W : Type v) [AddCommGroup W] [Finite W] [Nontrivial W]
    (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
    (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]
    (tau : Set ℕ),
    (∀ p ∈ tau, p.Prime) → r ∉ tau →
    ∀ (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)],
    (∀ p ∈ tau, ¬ p ∣ Nat.card Y) →
    (∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ tau) →
    ∀ (z : H) (b : ℕ), b.Prime → b ∈ tau → orderOf z = b →
    z ∈ Subgroup.center H →
    (∀ w : W, rho z w = w → w = 0) →
    ∀ S : System rho, S.IsMinimal → ∀ U₀ : S.blocks,
    (letI := S.indexAction;
      ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
        Coloring.GluckRegularSubsetInput N S.blocks
    ) →
    (letI := S.indexAction;
      Coloring.SabatiniThreeColourInput (Coloring.PermutationImage H S.blocks) S.blocks
    ) →
    IsSemilinear r
      (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W))) →
    ∃ w : W, LinearConclusion rho tau w

/-- Actual minimal-block selection and the already proved nonsemilinear
case reduce the entire linear proposition to the internal branch interface
whose proof is supplied in `ClosedMainTheorems`. -/
theorem linearInput_of_four_literature_and_semilinear
    (hLit : FourLiteratureInputs.{u, v}) (hSemi : SemilinearBranch.{u, v}) :
    LinearInput.{u, v} := by
  intro H instH instFinH instSolvH W instW instFinW instNontrivW
    r instPrime instModule rho instIrred tau hprime hrnot
    Y instYnormal instYcomm hYcard hYindex z b hb hbtau hz hcentral hfixed
  let L := hLit H W r rho
  apply exists_linearConclusion_by_minimal_block_cases r rho tau hprime Y hYcard
    z b hbtau hz hcentral hfixed L.liuYang L.clifford L.gluck L.sabatini
  intro S hS U₀ hsemi
  exact hSemi H W r rho tau hprime hrnot Y hYcard hYindex z b hb hbtau hz hcentral hfixed
    S hS U₀ (L.gluck S hS) (L.sabatini S hS) hsemi

end Huppert.LinearClassification

namespace Huppert

open scoped BigOperators
open LinearClassification

universe u

variable {G : Type u} [Group G] [Fintype G] [IsSolvable G]

/-- Direct main-theorem endpoint: only the four documented citation
parameters and the intermediate internal semilinear branch interface.
The latter is discharged in `ClosedMainTheorems`. -/
theorem global_theorem_of_four_literature_and_semilinear
    (hLit : FourLiteratureInputs.{u, u}) (hSemi : SemilinearBranch.{u, u})
    (hG : ¬ IsMulCommutative G) :
    rho G ≤ 3 * sigma G - 1 ∧ (2 ≤ sigma G → rho G ≤ 3 * sigma G - 2) :=
  global_theorem_of_linear_input (linearInput_of_four_literature_and_semilinear hLit hSemi) hG

/-- Direct weighted-theorem endpoint, including one probability
distribution valid before the weights are chosen. -/
theorem weighted_theorem_of_four_literature_and_semilinear
    (hLit : FourLiteratureInputs.{u, u}) (hSemi : SemilinearBranch.{u, u})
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
  weighted_theorem_of_linear_input (linearInput_of_four_literature_and_semilinear hLit hSemi) hG

end Huppert
