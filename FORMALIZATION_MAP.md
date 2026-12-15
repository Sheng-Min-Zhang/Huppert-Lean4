# Guide to the proofs

The numbered declarations appear in [Huppert/Manuscript.lean](Huppert/Manuscript.lean) under the namespace `Huppert.Paper`. For instance, the full name of Proposition 3.1 is `Huppert.Paper.proposition_3_1`. The same names work in [HuppertSingle.lean](HuppertSingle.lean).

## Numbered results

| Result | Name in `Huppert.Paper` | Where to follow the proof |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` | [Boundary case](Huppert/PartitionBoundary.lean) and [normalizer graph](Huppert/NormalizerPrimeGraph.lean) |
| Theorem 1.2 | `theorem_1_2` | [Mixture of distributions](Huppert/Mixing.lean) and [weighted estimate](Huppert/Weighted.lean) |
| Lemma 2.1 | `lemma_2_1` | [Coset estimates](Huppert/CosetLemma.lean) and [strict inequalities](Huppert/CosetStrict.lean) |
| Corollary 2.2 | `corollary_2_2` | [Primes dividing the order of the derived group](Huppert/DerivedStrict.lean) |
| Lemma 2.3 | `lemma_2_3` | [Minimal quotient](Huppert/MinimalQuotient.lean) and [decomposition](Huppert/MinimalLemma.lean) |
| Lemma 2.4 | `lemma_2_4` | [Colourings and their stabilizers](Huppert/Coloring.lean) |
| Proposition 3.1 | `proposition_3_1` | [Semilinear case](Huppert/SemilinearLinear.lean), [nonsemilinear case](Huppert/NonsemilinearLinear.lean) and [combination of the cases](Huppert/ClosedMainTheorems.lean) |
| Lemma 3.2 | `lemma_3_2` | [Choice of a prime](Huppert/PrimeSelection.lean) |
| Lemma 3.3 | `lemma_3_3` | [Affine action on blocks](Huppert/AffineBlocks.lean) and [equivariance](Huppert/AffineEquivariance.lean) |
| Lemma 4.1 | `lemma_4_1` | [Products of Frobenius groups](Huppert/ProductFrobeniusTheorem.lean) |
| Proposition 4.2 | `proposition_4_2` | [Choice of vectors on socle factors](Huppert/SocleLinearAssembly.lean), [prime sets](Huppert/PartitionPrimes.lean) and [partition](Huppert/PartitionFromLinear.lean) |

Lemmas 2.4, 3.2, 3.3 and 4.1 are Lean aliases of results in the linked modules. See [Literature hypotheses](REFERENCES.md) for the precise scope of the four external results used in the proofs.

## From Proposition 3.1 to the main theorems

1. **Proposition 3.1.** A single nonzero vector works for all the primes under consideration. For each prime satisfying the exceptional condition, the kernel of the constructed epimorphism gives the required quotient. The action of its cyclic complement is faithful.
2. **Proposition 4.2.** The proof applies the linear result to the socle factors and constructs a normal subgroup K, an element x, an element g₀ and a set β of primes. The last assertion holds for every g in the coset xK. Lean writes the membership condition as `x⁻¹ * g ∈ K`.
3. **Theorem 1.2.** The proof constructs a distribution before choosing any weights. The lemma `cosetMinimum_empty` handles the empty set in the choice of mixing parameter. The weighted inequality follows by taking an expectation.
4. **Theorem 1.1.** The declarations `unit_weight_max` and `unit_weight_bound` specialize the estimate to unit weights. Integrality gives the first inequality. The normalizer graph and quotient argument exclude the boundary case when σ(G) ≥ 2.

## Examples

These computations are independent of the four literature hypotheses and are not used to derive the main results.

- [The example over the field of order eight](Huppert/ExampleF8.lean) gives a subgroup orbit of length 3 and a conjugacy class of size 7, so the former length need not divide the latter.
- For Example 4.3, [the group and its quotient](Huppert/Example43Field.lean) includes the order calculations, the kernel and the class sizes 124 and 21,700. The [normal subgroup analysis](Huppert/Example43Normal.lean) and [minimal quotient proof](Huppert/Example43Minimal.lean) treat the set of primes {2, 3}. The [coset argument](Huppert/Example43Coset.lean) verifies divisibility by 3 throughout the specified coset.

The formalized examples cover the assertions listed here. The equality examples in the introduction and some intermediate calculations of derived groups and prime sets in Example 4.3 lie outside this list.
