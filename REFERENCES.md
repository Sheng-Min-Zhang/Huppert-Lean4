# Literature hypotheses

Theorems 1.1 and 1.2 and Propositions 3.1 and 4.2 have an explicit argument `hLit` of type [`Huppert.LinearClassification.FourLiteratureInputs`](Huppert/LinearLiteratureEndpoint.lean). Its four fields are specified by `FourLiteratureFor` for the permutation groups and linear representations arising from minimal systems of imprimitivity. Lemma 2.4 takes the two permutation group results as separate arguments.

The project assumes the following four statements. Each linked Lean definition specifies all quantifiers and hypotheses of the form used here.

## Gluck’s regular subset result

For a faithful action of a finite solvable group of odd order on a finite set, some subset has trivial setwise stabilizer.

- D. Gluck, [Trivial set-stabilizers in finite permutation groups](https://doi.org/10.4153/CJM-1983-005-2), *Canad. J. Math.* **35** (1983), 59–67, Corollary 1.
- [`Huppert.Coloring.GluckRegularSubsetInput`](Huppert/Coloring.lean)

## Sabatini’s three-colour result

For a faithful action of a finite solvable group on a finite set, there is a colouring with at most three colours whose stabilizer is an elementary abelian 2-group, possibly trivial.

- L. Sabatini, [On stabilizers in finite permutation groups](https://doi.org/10.1112/blms.70201), *Bull. Lond. Math. Soc.* **58** (2026), e70201, Corollary 2.14.
- [`Huppert.Coloring.SabatiniThreeColourInput`](Huppert/Coloring.lean)

## Liu and Yang’s linear group theorem

Let a finite solvable group act faithfully, irreducibly and quasi-primitively on a finite vector space over a prime field. Suppose that each vector is fixed by some nontrivial Sylow subgroup, which may depend on the vector. If the action is not semilinear, the group is isomorphic to SL₂(3) or GL₂(3).

- Y. Liu and Y. Yang, [On Huppert’s ρ–σ conjecture](https://doi.org/10.1007/s00605-021-01577-x), *Monatsh. Math.* **197** (2022), 299–309, Theorem 2.4, specialized to the case above.
- [`Huppert.LinearClassification.LiuYangQuotedInput`](Huppert/LiuYangInput.lean)

## Clifford’s theorem

On restriction to a normal subgroup, a finite irreducible module decomposes as a direct sum of homogeneous semisimple components permuted by the group. The underlying subspaces form a system of imprimitivity.

- O. Manz and T. R. Wolf, [*Representations of Solvable Groups*](https://doi.org/10.1017/CBO9780511525971), London Mathematical Society Lecture Note Series **185**, Cambridge University Press, 1993, Theorem 0.1(a),(b).
- [`Huppert.LinearClassification.CliffordHomogeneousDecompositionInput`](Huppert/CliffordInput.lean)

The project proves the passage from primitivity to quasi-primitivity, the exclusion of the two exceptional groups under the hypotheses of the proof, and the semilinear construction used in Proposition 3.1. See [ClosedMainTheorems.lean](Huppert/ClosedMainTheorems.lean) for the deduction of the main results from these four hypotheses.
