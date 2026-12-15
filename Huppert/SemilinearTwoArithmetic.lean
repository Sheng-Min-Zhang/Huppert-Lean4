import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

/-!
# The maximal two-power factor detects the half-degree Frobenius

The argument is symbolic. If the maximal two-power dividing `r^(2*t)-1`
already divided `r^t-1`, the even factor `r^t+1` would supply one more
factor of two. No fields, groups, or residue classes are enumerated.
-/

namespace Huppert.SemilinearTwoArithmetic

/-- A nonzero even natural number has an actual maximal two-power
divisor, with positive exponent. -/
theorem exists_maximal_two_power (N : ℕ) (hN : N ≠ 0) (heven : 2 ∣ N) :
    ∃ k : ℕ, 2 ^ (k + 1) ∣ N ∧ ¬ 2 ^ (k + 2) ∣ N := by
  have hv : 1 ≤ padicValNat 2 N := one_le_padicValNat_of_dvd hN heven
  have hv1 : padicValNat 2 N - 1 + 1 = padicValNat 2 N :=
    Nat.sub_add_cancel hv
  have hv2 : padicValNat 2 N - 1 + 2 = padicValNat 2 N + 1 := by omega
  refine ⟨padicValNat 2 N - 1, ?_, ?_⟩
  · rw [hv1]
    exact (padicValNat_dvd_iff_le hN).mpr le_rfl
  · rw [hv2]
    exact pow_succ_padicValNat_not_dvd hN

/-- The half-power is not one modulo the full two-part. The maximality
hypothesis is the only arithmetic property of that two-part needed here. -/
theorem half_power_ne_one_of_maximal {r t k : ℕ} (hr : 1 ≤ r) (hodd : Odd r)
    (hmax : ¬ 2 ^ (k + 1) ∣ r ^ (2 * t) - 1) :
    (r : ZMod (2 ^ k)) ^ t ≠ 1 := by
  intro hcongr
  have hpos : 0 < r ^ t := pow_pos (by omega) t
  have hle : 1 ≤ r ^ t := by omega
  have hdiv : 2 ^ k ∣ r ^ t - 1 := by
    apply (ZMod.natCast_eq_zero_iff (r ^ t - 1) (2 ^ k)).mp
    rw [Nat.cast_sub hle, Nat.cast_one, Nat.cast_pow, hcongr, sub_self]
  have heven : 2 ∣ r ^ t + 1 := ((hodd.pow : Odd (r ^ t)).add_one).two_dvd
  have hsquare : (r ^ t - 1) * (r ^ t + 1) = r ^ (2 * t) - 1 := by
    rw [Nat.mul_comm 2 t, pow_mul, pow_two]
    have hsub := Nat.sub_add_cancel hle
    have hsq : 1 ≤ r ^ t * r ^ t := by nlinarith
    have hsubsq := Nat.sub_add_cancel hsq
    nlinarith
  apply hmax
  have hprod := Nat.mul_dvd_mul hdiv heven
  rwa [← pow_succ, hsquare] at hprod

end Huppert.SemilinearTwoArithmetic
