import Huppert.PrimeFactor
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The prime-selection lemma

This file proves the arithmetic prime-selection lemma from the manuscript.
The argument uses a geometric sum and its congruence modulo the square of an
odd prime.  All witnesses are obtained symbolically; no primes are enumerated.
-/

namespace Huppert.PrimeSelection

open Finset

/-- An odd prime square never divides the corresponding geometric sum.
Fermat first forces the base to be one modulo the prime; the geometric-sum
congruence then makes its valuation exactly one. -/
theorem prime_sq_not_dvd_geometricSum {a q : ℕ} (hq : q.Prime)
    (hodd : Odd q) : ¬q ^ 2 ∣ ∑ i ∈ range q, a ^ i := by
  letI : Fact q.Prime := ⟨hq⟩
  intro hsq
  have hqd : q ∣ ∑ i ∈ range q, a ^ i :=
    dvd_trans (by simp [pow_two]) hsq
  have hsum : (∑ i ∈ range q, (a : ZMod q) ^ i) = 0 := by
    have hcast := (ZMod.natCast_eq_zero_iff (∑ i ∈ range q, a ^ i) q).2 hqd
    simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
  have haone : (a : ZMod q) = 1 := by
    have hgeom := geom_sum_mul (a : ZMod q) q
    rw [hsum, zero_mul, ZMod.pow_card] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hsub : (q : ℤ) ∣ (a : ℤ) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - 1) q).mp
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, haone, sub_self]
  obtain ⟨k, hk⟩ := hsub
  have ha : (a : ℤ) = 1 + (q : ℤ) * k := by omega
  have hcongr := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) k hodd
  rw [← ha] at hcongr
  have hdiff : (q : ℤ) ^ 2 ∣ (∑ i ∈ range q, (a : ℤ) ^ i) - q := by
    simpa only [one_pow, mul_one] using hcongr
  have hdiv : (q : ℤ) ^ 2 ∣ ∑ i ∈ range q, (a : ℤ) ^ i := by
    exact_mod_cast hsq
  have hqdiv : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    simpa only [sub_sub_cancel] using dvd_sub hdiv hdiff
  have hqdiv_nat : q ^ 2 ∣ q := by exact_mod_cast hqdiv
  have hle := Nat.le_of_dvd hq.pos hqdiv_nat
  have htwo := hq.two_le
  nlinarith

/-- A prime different from the exponent prime divides the geometric sum. -/
theorem exists_prime_ne_dvd_geometricSum {a q : ℕ} (ha : 1 < a)
    (hq : q.Prime) (hodd : Odd q) :
    ∃ ell, ell.Prime ∧ ell ≠ q ∧ ell ∣ ∑ i ∈ range q, a ^ i := by
  exact Huppert.exists_prime_ne_of_lt_of_not_sq_dvd hq
    (Huppert.lt_geometricSum ha hq.one_lt)
    (prime_sq_not_dvd_geometricSum hq hodd)

/-- The prime-selection conclusion for a positive exponent written as a successor.
The base need only exceed one; its primality is not needed. -/
theorem exists_odd_prime_orderOf_prime_pow_succ {r q n : ℕ}
    (hr : 1 < r) (hq : q.Prime) (hodd : Odd q) :
    ∃ ell, ell.Prime ∧ Odd ell ∧ orderOf (r : ZMod ell) = q ^ (n + 1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have ha : 1 < r ^ (q ^ n) := one_lt_pow' hr (pow_ne_zero _ hq.ne_zero)
  obtain ⟨ell, hell, hellne, helld⟩ := exists_prime_ne_dvd_geometricSum ha hq hodd
  letI : Fact ell.Prime := ⟨hell⟩
  have hsum : (∑ i ∈ range q, ((r ^ (q ^ n) : ℕ) : ZMod ell) ^ i) = 0 := by
    have hcast := (ZMod.natCast_eq_zero_iff
      (∑ i ∈ range q, (r ^ (q ^ n)) ^ i) ell).2 helld
    simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
  have hne : ((r ^ (q ^ n) : ℕ) : ZMod ell) ≠ 1 := by
    intro h
    have hqzero : (q : ZMod ell) = 0 := by simpa only [h, one_pow,
      sum_const, card_range, nsmul_eq_mul, mul_one] using hsum
    have helldq : ell ∣ q := (ZMod.natCast_eq_zero_iff q ell).mp hqzero
    exact hellne ((hq.dvd_iff_eq hell.ne_one).mp helldq).symm
  have hpow : ((r ^ (q ^ n) : ℕ) : ZMod ell) ^ q = 1 := by
    have hgeom := geom_sum_mul ((r ^ (q ^ n) : ℕ) : ZMod ell) q
    rw [hsum, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hlow : (r : ZMod ell) ^ (q ^ n) ≠ 1 := by
    simpa only [Nat.cast_pow] using hne
  have hhigh : (r : ZMod ell) ^ (q ^ (n + 1)) = 1 := by
    rw [pow_succ, pow_mul]
    simpa only [Nat.cast_pow] using hpow
  have horder : orderOf (r : ZMod ell) = q ^ (n + 1) :=
    orderOf_eq_prime_pow hlow hhigh
  have hnzero : (r : ZMod ell) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ hq.ne_zero)] at hhigh
    exact zero_ne_one hhigh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hnzero
  rw [horder] at hdiv
  have helltwo : ell ≠ 2 := by
    intro ht
    have hone : q ^ (n + 1) = 1 := Nat.dvd_one.mp (by simpa [ht] using hdiv)
    have hlarge : 1 < q ^ (n + 1) := one_lt_pow' hq.one_lt (by omega)
    omega
  exact ⟨ell, hell, hell.odd_of_ne_two helltwo, horder⟩

/-- The manuscript's prime-selection lemma, in fact for every base greater than one. -/
theorem exists_odd_prime_orderOf_prime_pow {r q v : ℕ}
    (hr : 1 < r) (hq : q.Prime) (hodd : Odd q) (hv : 0 < v) :
    ∃ ell, ell.Prime ∧ Odd ell ∧ orderOf (r : ZMod ell) = q ^ v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  exact exists_odd_prime_orderOf_prime_pow_succ hr hq hodd

/-- Lemma 3.2 for a prime base. -/
theorem manuscript_prime_selection {r q v : ℕ}
    (hr : r.Prime) (hq : q.Prime) (hodd : Odd q) (hv : 0 < v) :
    ∃ ell, ell.Prime ∧ Odd ell ∧ orderOf (r : ZMod ell) = q ^ v :=
  exists_odd_prime_orderOf_prime_pow hr.one_lt hq hodd hv

end Huppert.PrimeSelection
