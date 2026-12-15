import Huppert.PrimeSelection

/-!
# Arithmetic of the moduli used in the linear-group argument

The multiplicative-order equation supplied by `PrimeSelection` forces the
modulus to exceed the order prime, detects its unique prime divisor, and gives
the required divisibility of the finite-field multiplicative-group order.
Different order primes give different, hence coprime, prime moduli.
-/

namespace Huppert.PrimeModuli

/-- An element of nonzero prime-power order is nonzero in the residue field. -/
theorem base_ne_zero {r q ell v : ℕ} (hq : q.Prime) (hell : ell.Prime)
    (horder : orderOf (r : ZMod ell) = q ^ v) : (r : ZMod ell) ≠ 0 := by
  letI : Fact ell.Prime := ⟨hell⟩
  have hpow : (r : ZMod ell) ^ (q ^ v) = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one _
  intro hz
  rw [hz, zero_pow (pow_ne_zero _ hq.ne_zero)] at hpow
  exact zero_ne_one hpow

/-- The base is relatively prime to the selected prime modulus. -/
theorem base_coprime_modulus {r q ell v : ℕ} (hq : q.Prime) (hell : ell.Prime)
    (horder : orderOf (r : ZMod ell) = q ^ v) : r.Coprime ell := by
  apply Nat.Coprime.symm
  apply hell.coprime_iff_not_dvd.mpr
  intro hd
  exact base_ne_zero hq hell horder ((ZMod.natCast_eq_zero_iff r ell).mpr hd)

/-- Lagrange's theorem in the residue field bounds the full prime-power order. -/
theorem prime_pow_dvd_modulus_sub_one {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime)
    (horder : orderOf (r : ZMod ell) = q ^ v) : q ^ v ∣ ell - 1 := by
  letI : Fact ell.Prime := ⟨hell⟩
  simpa only [horder] using
    ZMod.orderOf_dvd_card_sub_one (base_ne_zero hq hell horder)

/-- In particular, the order prime divides one less than the selected modulus. -/
theorem prime_dvd_modulus_sub_one {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) : q ∣ ell - 1 :=
  dvd_trans (dvd_pow_self q (Nat.ne_of_gt hv))
    (prime_pow_dvd_modulus_sub_one hq hell horder)

/-- The selected modulus strictly exceeds the order prime. -/
theorem prime_lt_modulus {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) : q < ell := by
  have helltwo := hell.two_le
  have hle := Nat.le_of_dvd (show 0 < ell - 1 by omega)
    (prime_dvd_modulus_sub_one hq hell hv horder)
  omega

/-- The order prime cannot equal its selected modulus. -/
theorem modulus_ne_prime {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) : ell ≠ q :=
  ne_of_gt (prime_lt_modulus hq hell hv horder)

/-- Positive prime-power order forces the selected prime modulus to be odd,
even when the order prime itself is two. -/
theorem modulus_odd {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) : Odd ell := by
  apply hell.odd_of_ne_two
  have hlt := prime_lt_modulus hq hell hv horder
  have hq2 := hq.two_le
  omega

/-- The order equation detects exactly which powers of the base are one. -/
theorem pow_eq_one_iff {r q ell v n : ℕ}
    (horder : orderOf (r : ZMod ell) = q ^ v) :
    (r : ZMod ell) ^ n = 1 ↔ q ^ v ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, horder]

/-- The selected modulus divides the integer finite-field multiplicative order
whenever the degree is divisible by the prescribed prime power. -/
theorem modulus_dvd_int_pow_sub_one {r q ell v n : ℕ}
    (horder : orderOf (r : ZMod ell) = q ^ v) (hn : q ^ v ∣ n) :
    (ell : ℤ) ∣ (r : ℤ) ^ n - 1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((r : ℤ) ^ n - 1) ell).mp
  have hp := (pow_eq_one_iff horder).mpr hn
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, hp,
    sub_self]

/-- The same divisibility with natural-number subtraction. -/
theorem modulus_dvd_pow_sub_one {r q ell v n : ℕ}
    (hq : q.Prime) (hell : ell.Prime)
    (horder : orderOf (r : ZMod ell) = q ^ v) (hn : q ^ v ∣ n) :
    ell ∣ r ^ n - 1 := by
  have hr : 1 ≤ r := by
    have hz := base_ne_zero hq hell horder
    by_contra h
    have hrzero : r = 0 := by omega
    exact hz (by simp [hrzero])
  apply (ZMod.natCast_eq_zero_iff (r ^ n - 1) ell).mp
  have hp := (pow_eq_one_iff horder).mpr hn
  rw [Nat.cast_sub (one_le_pow₀ hr), Nat.cast_pow, Nat.cast_one, hp, sub_self]

/-- The order prime is the unique prime divisor of the multiplicative order. -/
theorem prime_dvd_order_iff {r q ell v p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) :
    p ∣ orderOf (r : ZMod ell) ↔ p = q := by
  rw [horder]
  constructor
  · exact Nat.prime_eq_prime_of_dvd_pow hp hq
  · intro h
    subst p
    exact dvd_pow_self q (Nat.ne_of_gt hv)

/-- Distinct primes occurring as the sole prime divisors of the two orders
force the residue moduli to be different. -/
theorem moduli_ne_of_primes_ne {r q s ell ell' v w : ℕ}
    (hq : q.Prime) (hs : s.Prime) (hv : 0 < v) (hqs : q ≠ s)
    (horder : orderOf (r : ZMod ell) = q ^ v)
    (horder' : orderOf (r : ZMod ell') = s ^ w) : ell ≠ ell' := by
  intro heq
  subst ell'
  have hpow : q ^ v = s ^ w := horder.symm.trans horder'
  have hdiv : q ∣ s ^ w := by
    rw [← hpow]
    exact dvd_pow_self q (Nat.ne_of_gt hv)
  exact hqs (Nat.prime_eq_prime_of_dvd_pow hq hs hdiv)

/-- Distinct order primes give coprime prime moduli. -/
theorem coprime_moduli {r q s ell ell' v w : ℕ}
    (hq : q.Prime) (hs : s.Prime) (hell : ell.Prime) (hell' : ell'.Prime)
    (hv : 0 < v) (hqs : q ≠ s)
    (horder : orderOf (r : ZMod ell) = q ^ v)
    (horder' : orderOf (r : ZMod ell') = s ^ w) : ell.Coprime ell' :=
  (Nat.coprime_primes hell hell').mpr
    (moduli_ne_of_primes_ne hq hs hv hqs horder horder')

/-- An indexed family of selected prime moduli is pairwise coprime whenever
the indexing primes are distinct.  No finite enumeration is used. -/
theorem pairwise_coprime_moduli {ι : Type*} {r : ℕ} {q ell v : ι → ℕ}
    (hq : ∀ i, (q i).Prime) (hell : ∀ i, (ell i).Prime)
    (hv : ∀ i, 0 < v i) (hinj : Function.Injective q)
    (horder : ∀ i, orderOf (r : ZMod (ell i)) = q i ^ v i) :
    Pairwise fun i j => (ell i).Coprime (ell j) := by
  intro i j hij
  exact coprime_moduli (hq i) (hq j) (hell i) (hell j) (hv i)
    (fun h => hij (hinj h)) (horder i) (horder j)

/-- The prime-selection theorem with its useful divisibility and size consequences. -/
theorem exists_prime_modulus {r q v n : ℕ}
    (hr : 1 < r) (hq : q.Prime) (hodd : Odd q) (hv : 0 < v)
    (hn : q ^ v ∣ n) :
    ∃ ell, ell.Prime ∧ Odd ell ∧ q < ell ∧ r.Coprime ell ∧
      orderOf (r : ZMod ell) = q ^ v ∧ ell ∣ r ^ n - 1 := by
  obtain ⟨ell, hell, hello, horder⟩ :=
    Huppert.PrimeSelection.exists_odd_prime_orderOf_prime_pow hr hq hodd hv
  exact ⟨ell, hell, hello, prime_lt_modulus hq hell hv horder,
    base_coprime_modulus hq hell horder, horder,
    modulus_dvd_pow_sub_one hq hell horder hn⟩

end Huppert.PrimeModuli
