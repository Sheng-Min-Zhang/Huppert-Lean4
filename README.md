# On Huppert’s ρ–σ problem for conjugacy class sizes of solvable groups

[Read the paper (PDF)](Huppert-conjugacy-class-sizes.pdf) by Quanfu Yan and Shengmin Zhang

This repository contains the Lean 4 proofs of the two main theorems, two propositions, six lemmas and one corollary of the paper. The main results take four published results as explicit hypotheses. [Literature hypotheses](REFERENCES.md) gives their statements, sources and Lean definitions.

For a finite group G, let ρ(G) be the number of primes dividing the size of at least one conjugacy class of G. Let σ(G) be the greatest number of distinct prime divisors of a single class size. For nonabelian solvable G, Theorem 1.1 gives

- ρ(G) ≤ 3σ(G) − 1,
- ρ(G) ≤ 3σ(G) − 2 if σ(G) ≥ 2.

Theorem 1.2 gives a weighted bound. A single probability distribution on G works for every nonzero choice of nonnegative weights on the class primes.

## Reading the proofs

Start with [Huppert/Manuscript.lean](Huppert/Manuscript.lean). It collects the numbered results in the namespace `Huppert.Paper`. The [guide to the proofs](FORMALIZATION_MAP.md) links each result to its proof modules and describes the examples covered.

[HuppertSingle.lean](HuppertSingle.lean) contains the same proofs in one file. It imports only Lean and mathlib. Search for `namespace Huppert.Paper` to find the numbered results. Use either the combined file or the modules in a given Lean session, since both define the same declarations.

## Reproducing the checks

Use Python 3.9 or later, Lean 4.31.0 with Lake, and a working C toolchain. The file [lean-toolchain](lean-toolchain) selects the Lean release when using elan. The checks recorded here ran on macOS with an ARM64 processor.

Extract the archive and run these commands from the directory containing `lakefile.toml`.

```sh
python3 prepare.py
lake env python3 verify.py -j 4
lake env python3 verify_single.py
```

1. `prepare.py` checks the bundled dependency sources and retrieves the compiled mathlib files needed by the proofs. The first run may require internet access for the Lean toolchain and the mathlib cache.
2. `verify.py` compiles all 207 proof modules, the import file and the audit in a fresh build directory. A successful run ends with `All local proofs verified.` Reduce the number of parallel processes with `-j 1` if memory is limited.
3. `verify_single.py` regenerates the combined file in a temporary directory, compares it byte for byte with the supplied file, compiles it independently, and checks the axiom lists for Propositions 3.1 and 4.2 and Theorems 1.1 and 1.2. A successful run ends with `Single-file edition verified.`

## Verification record

[Audit.lean](Audit.lean) checks the axiom dependencies of the project’s 2,023 mathematical declarations, including 1,635 theorem constants. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The four literature hypotheses occur as parameters in the theorem statements. The axiom check does not prove them.

- [Module compilation log](logs/build.log) and [source hashes and exit codes](logs/verification.json)
- [Theorem signatures and axiom checks](logs/Audit.log)
- [Combined file compiler output](logs/single.log) and [verification record](logs/single.json)

## Dependencies and integrity

The [Lake configuration](lakefile.toml) uses relative paths into `dependencies/`. Keep that directory with the project. It contains the source of mathlib at commit `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` and eight supporting packages. [Dependency revisions and licence files](DEPENDENCY_VERSIONS.json) lists the sources and their licences. The archive omits the compiler and local build caches.

[SHA256SUMS](SHA256SUMS) records the digest of each distributed file except the checksum list itself. To check the extracted files before running the scripts, use `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

To edit a proof, work in `Huppert/` and run `python3 make_single.py` to regenerate the combined file. Repeat the checks above after making changes.
