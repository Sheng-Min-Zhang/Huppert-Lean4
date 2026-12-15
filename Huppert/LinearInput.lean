import Huppert.LiuYangFullSupport
import Huppert.ProductFrobeniusDerived

/-!
# The conclusion of Proposition 3.1

`LinearInput` states the result used in the construction of the
partition. We express the Frobenius quotients by surjective maps
to the standard cyclic model. The theorem `linearInput_of_four_literature`
in `ClosedMainTheorems` proves this statement.
-/

namespace Huppert.LinearClassification

universe u v

/-- All concrete data in the exceptional Frobenius quotient conclusion
of the manuscript's linear proposition. -/
structure FrobeniusData (H : Type u) [Group H] (q : ℕ) where
  ell : ℕ
  a : ℕ
  ell_prime : ell.Prime
  a_pos : 0 < a
  q_odd : Odd q
  phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))
  phi_injective : Function.Injective phi
  psi : H →* ProductFrobenius.Factor ell q a phi
  psi_surjective : Function.Surjective psi

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]

/-- The precise conclusion for one selected vector; its orbit is that
of the actual representation supplied to the proposition. -/
def LinearConclusion (rho : Representation k H W) (tau : Set ℕ) (w : W) : Prop :=
  w ≠ 0 ∧ ∀ q ∈ tau, ∀ Q : Sylow q H,
    (∃ h ∈ Q, ∃ v : W, rho h v ≠ v) →
    ¬ q ∣ (vectorStabilizer rho w).index →
    ∃ F : FrobeniusData H q, F.ell ∣ (vectorStabilizer rho w).index

/-- The form of Proposition 3.1 used in the partition argument.
`linearInput_of_four_literature` in `ClosedMainTheorems.lean` supplies its proof.
The Hall hypotheses state
that the order of Y avoids tau and every prime of its index belongs to tau.
The set tau is arbitrary, and the individual module action need not be faithful. -/
def LinearInput : Prop :=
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
    ∃ w : W, LinearConclusion rho tau w

end Huppert.LinearClassification
