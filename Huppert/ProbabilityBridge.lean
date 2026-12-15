import Huppert.GroupDefinitions
import Huppert.Mixing
import Huppert.Arithmetic

/-!
# From event probabilities to actual group invariants

The theorems in this file are conditional on explicitly supplied probability
bounds or partition-cover data.  They do not assert that such data have been
constructed for every nonabelian solvable group.
-/

namespace Huppert

open Finset

variable (G : Type*) [Group G] [Fintype G]

/-- The finite type of primes appearing in a conjugacy class size. -/
abbrev PrimeIndex := ↥(classPrimes G)

variable {G}

/-- The event that the given class prime divides the class size of an element. -/
def primeEvent (p : PrimeIndex G) (x : G) : Prop :=
  p.val ∈ primeSupport x

/-- Unit weights on all class primes sum to rho. -/
theorem sum_one_primeIndex :
    (∑ _p : PrimeIndex G, (1 : ℝ)) = (rho G : ℝ) := by
  classical
  simp [rho, PrimeIndex]

/-- The all-one event score is exactly the number of distinct prime divisors
of the actual conjugacy class size. -/
theorem score_one_eq_primeSupport_card (x : G) :
    Distribution.score (primeEvent (G := G)) (fun _ => (1 : ℝ)) x =
      ((primeSupport x).card : ℝ) := by
  classical
  let f : ℕ → ℝ := fun p => if p ∈ primeSupport x then 1 else 0
  have hsum : Distribution.score (primeEvent (G := G)) (fun _ => (1 : ℝ)) x =
      ∑ p : ↥(classPrimes G), f p := by
    unfold Distribution.score primeEvent
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [f]
    split_ifs <;> rfl
  rw [hsum, Finset.sum_coe_sort]
  dsimp only [f]
  rw [← Finset.sum_filter]
  have hfilter : (classPrimes G).filter (fun p => p ∈ primeSupport x) =
      primeSupport x := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨primeSupport_subset_classPrimes x h, h⟩
  rw [hfilter]
  simp

/-- A common strict event lower bound gives the numerical class-prime bound.
Nonemptiness is explicit; no solvability or nonabelianness theorem is assumed. -/
theorem rho_mul_lt_sigma_of_event_bound (μ : Distribution G) (c : ℝ)
    (hne : (classPrimes G).Nonempty)
    (hevent : ∀ p : PrimeIndex G, c < μ.event (primeEvent p)) :
    c * (rho G : ℝ) < (sigma G : ℝ) := by
  have hwpos : ∃ _p : PrimeIndex G, 0 < (1 : ℝ) := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨⟨p, hp⟩, zero_lt_one⟩
  obtain ⟨x, hx⟩ := μ.exists_weighted_witness
    (primeEvent (G := G)) (fun _ => (1 : ℝ)) c hevent
    (fun _ => zero_le_one) hwpos
  rw [sum_one_primeIndex, score_one_eq_primeSupport_card] at hx
  exact hx.trans_le (Nat.cast_le.mpr (primeSupport_card_le_sigma x))

/-- A distribution detecting each class prime with probability greater than
one third implies the additive form of the first global bound. -/
theorem first_bound_of_event_bound (μ : Distribution G)
    (hne : (classPrimes G).Nonempty)
    (hevent : ∀ p : PrimeIndex G, (1 / 3 : ℝ) < μ.event (primeEvent p)) :
    rho G + 1 ≤ 3 * sigma G := by
  have hprob := rho_mul_lt_sigma_of_event_bound μ (1 / 3) hne hevent
  have hreal : (rho G : ℝ) < 3 * (sigma G : ℝ) := by linarith
  have hcast : (rho G : ℝ) < ((3 * sigma G : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal
  have hnat : rho G < 3 * sigma G := Nat.cast_lt.mp hcast
  exact Arithmetic.first_bound_of_strict hnat

/-- The corresponding subtraction form, still conditional on the distribution. -/
theorem first_bound_sub_of_event_bound (μ : Distribution G)
    (hne : (classPrimes G).Nonempty)
    (hevent : ∀ p : PrimeIndex G, (1 / 3 : ℝ) < μ.event (primeEvent p)) :
    rho G ≤ 3 * sigma G - 1 :=
  Arithmetic.first_bound_sub (first_bound_of_event_bound μ hne hevent)

/-- The probability and arithmetic end of the manuscript's partition argument.
The cover, the point covering alpha, and the distribution covering beta and
strictly more than half of each gamma event remain explicit hypotheses. -/
theorem first_bound_of_partition_cover
    (a b gamma : Finset ℕ) (x : G) (ν : Distribution G)
    (hne : (classPrimes G).Nonempty)
    (hcover : ∀ p ∈ classPrimes G, p ∈ a ∨ p ∈ b ∨ p ∈ gamma)
    (ha : ∀ p ∈ a, p ∈ primeSupport x)
    (hb : ∀ p ∈ b, ν.event (fun y => p ∈ primeSupport y) = 1)
    (hgamma : ∀ p ∈ gamma, (1 / 2 : ℝ) < ν.event (fun y => p ∈ primeSupport y)) :
    rho G + 1 ≤ 3 * sigma G := by
  obtain ⟨μ, hμ⟩ := Distribution.exists_mixture_cover
    (classPrimes G) a b gamma (fun p y => p ∈ primeSupport y) x ν (1 / 3 : ℝ)
    (by norm_num) (by norm_num) hcover ha hb (by
      intro p hp
      have h := hgamma p hp
      linarith)
  apply first_bound_of_event_bound μ hne
  intro p
  exact hμ p.val p.property

end Huppert
