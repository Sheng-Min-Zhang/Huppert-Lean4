import Lean.Elab.Tactic.Omega

/-!
# Arithmetic consequences of the Huppert class-size argument

These are abstract natural-number lemmas.  Their hypotheses record the
cardinality estimates in the manuscript; they do not assert the group-theoretic
construction of the partition or the probability estimates.

The additive forms `rho + 1 ≤ 3 * sigma` and `rho + 2 ≤ 3 * sigma`
avoid ambiguities from truncated subtraction on natural numbers.
-/

namespace Huppert.Arithmetic

/-- Integrality turns the strict coefficient-three bound into its additive form. -/
theorem first_bound_of_strict {rho sigma : Nat}
    (h : rho < 3 * sigma) :
    rho + 1 ≤ 3 * sigma := by
  omega

/-- The usual subtraction form follows from the additive first bound. -/
theorem first_bound_sub {rho sigma : Nat}
    (h : rho + 1 ≤ 3 * sigma) :
    rho ≤ 3 * sigma - 1 := by
  omega

/-- The usual subtraction form follows from the additive sharper bound. -/
theorem sharp_bound_sub {rho sigma : Nat}
    (h : rho + 2 ≤ 3 * sigma) :
    rho ≤ 3 * sigma - 2 := by
  omega

/-- Excluding the boundary case improves the first bound by one. -/
theorem sharp_bound_of_no_boundary {rho sigma : Nat}
    (hfirst : rho + 1 ≤ 3 * sigma)
    (hboundary : rho + 1 ≠ 3 * sigma) :
    rho + 2 ≤ 3 * sigma := by
  omega

/-- The weak coset estimate and the single-class estimate give
`rho + |beta| ≤ 3 * sigma`. -/
theorem partition_weak_bound {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hcoset : 2 * b + c ≤ 2 * sigma) :
    rho + b ≤ 3 * sigma := by
  omega

/-- The strict coset estimate contributes one more unit by integrality. -/
theorem partition_strict_bound {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hcoset : 2 * b + c + 1 ≤ 2 * sigma) :
    rho + b + 1 ≤ 3 * sigma := by
  omega

/-- If gamma is empty, the two remaining classes of primes already give
the sharper bound whenever sigma is at least two. -/
theorem gamma_empty_sharp_bound {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hbeta : b ≤ sigma)
    (hgamma : c = 0)
    (hsigma : 2 ≤ sigma) :
    rho + 2 ≤ 3 * sigma := by
  omega

/-- In the boundary case rho = 3 * sigma - 1, gamma cannot be empty. -/
theorem gamma_pos_of_boundary {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hbeta : b ≤ sigma)
    (hsigma : 2 ≤ sigma)
    (hboundary : rho + 1 = 3 * sigma) :
    0 < c := by
  omega

/-- In the boundary case the strict coset estimate forces beta to be empty. -/
theorem beta_empty_of_boundary {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hcoset : 2 * b + c + 1 ≤ 2 * sigma)
    (hboundary : rho + 1 = 3 * sigma) :
    b = 0 := by
  omega

/-- With beta empty, coverage of tau by alpha and beta bounds tau by sigma. -/
theorem tau_bound_of_beta_empty {a b t sigma : Nat}
    (halpha : a ≤ sigma)
    (hcoverage : t ≤ a + b)
    (hbeta : b = 0) :
    t ≤ sigma := by
  omega

/-- The full equality analysis in the main proof.  Here `a`, `b`, and `c`
are the sizes of alpha, beta, and gamma; `d` and `t` are the sizes of delta
and tau.  The hypothesis `hstrict` comes from the strict coset estimate
only when gamma is nonempty. -/
theorem partition_boundary_analysis {a b c d t rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (hdeltatau : d + t = rho)
    (halpha : a ≤ sigma)
    (hbeta : b ≤ sigma)
    (hdelta : d + 1 ≤ 2 * sigma)
    (hcoverage : t ≤ a + b)
    (hstrict : 0 < c → 2 * b + c + 1 ≤ 2 * sigma)
    (hsigma : 2 ≤ sigma)
    (hboundary : rho + 1 = 3 * sigma) :
    b = 0 ∧ a = sigma ∧ t = sigma ∧ d + 1 = 2 * sigma ∧ 0 < c := by
  have hc : 0 < c :=
    gamma_pos_of_boundary hpartition halpha hbeta hsigma hboundary
  have hcoset : 2 * b + c + 1 ≤ 2 * sigma := hstrict hc
  have hb : b = 0 :=
    beta_empty_of_boundary hpartition halpha hcoset hboundary
  omega

/-- The cardinalities used by the subsequent bipartite graph argument. -/
theorem boundary_cardinalities {d t rho sigma : Nat}
    (hdeltatau : d + t = rho)
    (hdelta : d + 1 ≤ 2 * sigma)
    (htau : t ≤ sigma)
    (hboundary : rho + 1 = 3 * sigma) :
    t = sigma ∧ d = 2 * sigma - 1 := by
  omega

/-- At equality, twice the number of left vertices exceeds the number
of right vertices in the graph of the main proof. -/
theorem boundary_edge_cardinality {d t sigma : Nat}
    (htau : t = sigma)
    (hdelta : d + 1 = 2 * sigma) :
    d < 2 * t := by
  omega

end Huppert.Arithmetic
