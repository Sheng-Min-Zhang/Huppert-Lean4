import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Lean.Elab.Tactic.Omega

/-!
# Elementary prime extraction for the prime-selection argument

These lemmas concern arbitrary natural numbers.  They require no enumeration
and make no assumptions about the desired multiplicative order.
-/

namespace Huppert

/-- A number larger than a prime and not divisible by its square has a different
prime divisor. -/
theorem exists_prime_ne_of_lt_of_not_sq_dvd {q d : ℕ}
    (hq : q.Prime) (hqd : q < d) (hsq : ¬ q ^ 2 ∣ d) :
    ∃ ell, ell.Prime ∧ ell ≠ q ∧ ell ∣ d := by
  by_cases hqdiv : q ∣ d
  · obtain ⟨k, hk⟩ := hqdiv
    have hk1 : k ≠ 1 := by
      intro heq
      subst k
      simp only [Nat.mul_one] at hk
      omega
    obtain ⟨ell, hell, hlk⟩ := Nat.exists_prime_and_dvd hk1
    have hkd : k ∣ d := ⟨q, by simpa [Nat.mul_comm] using hk⟩
    refine ⟨ell, hell, ?_, dvd_trans hlk hkd⟩
    intro heq
    subst ell
    apply hsq
    obtain ⟨a, ha⟩ := hlk
    refine ⟨a, ?_⟩
    calc
      d = q * k := hk
      _ = q * (q * a) := by rw [ha]
      _ = q ^ 2 * a := by simp [pow_two, Nat.mul_assoc]
  · have hd1 : d ≠ 1 := by
      have hq2 := hq.two_le
      omega
    obtain ⟨ell, hell, hld⟩ := Nat.exists_prime_and_dvd hd1
    refine ⟨ell, hell, ?_, hld⟩
    intro heq
    apply hqdiv
    simpa [heq] using hld

/-- A geometric sum with base greater than one and at least two terms strictly
exceeds its number of terms. -/
theorem lt_geometricSum {a q : ℕ} (ha : 1 < a) (hq : 1 < q) :
    q < ∑ i ∈ Finset.range q, a ^ i := by
  calc
    q = ∑ _ ∈ Finset.range q, (1 : ℕ) := by simp
    _ < ∑ i ∈ Finset.range q, a ^ i := by
      refine Finset.sum_lt_sum (fun i _ => one_le_pow₀ (Nat.le_of_lt ha)) ?_
      exact ⟨1, Finset.mem_range.mpr hq, by simpa using ha⟩

end Huppert
