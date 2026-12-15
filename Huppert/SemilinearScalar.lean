import Huppert.SemilinearFixedPoint

/-!
# Scalar consequences for a fixed-point-free central prime-order element

Once the field-automorphism part is trivial, the semilinear coefficient is
an actual scalar of the original prime order. Every element commuting with
the original element fixes this scalar under its field-automorphism part.
-/

namespace Huppert.SemilinearScalar

variable {G E : Type*} [Group G] [Field E]

variable (theta : G →* (E ≃+* E)) (a : G → Eˣ)
    (ha : ∀ g h, (a (g * h) : E) = (a g : E) * theta g (a h : E))

include ha

theorem coefficient_one : a 1 = 1 := by
  have h := ha (1 : G) 1
  simp only [one_mul, map_one] at h
  change (a 1 : E) = (a 1 : E) * (a 1 : E) at h
  apply Units.ext
  apply mul_left_cancel₀ (Units.ne_zero (a 1))
  simpa only [Units.val_one, mul_one] using h.symm

theorem coefficient_pow_of_automorphism_eq_one (z : G) (hz : theta z = 1)
    (n : ℕ) : (a (z ^ n) : E) = (a z : E) ^ n := by
  induction n with
  | zero => simp [coefficient_one theta a ha]
  | succ n ih =>
    rw [pow_succ, ha, map_pow, hz, one_pow]
    change (a (z ^ n) : E) * (a z : E) = (a z : E) ^ (n + 1)
    rw [ih, pow_succ]

theorem automorphism_fixes_coefficient (z g : G) (hz : theta z = 1)
    (hcomm : Commute g z) : theta g (a z : E) = (a z : E) := by
  have h := congrArg (fun t : G => (a t : E)) hcomm.eq
  rw [ha, ha, hz] at h
  change (a g : E) * theta g (a z : E) = (a z : E) * (a g : E) at h
  exact mul_left_cancel₀ (Units.ne_zero (a g)) (h.trans (mul_comm _ _))

/-- The scalar has exactly the original prime order, not merely a divisor
of that order. Nonzero fixed-point freeness excludes the identity scalar. -/
theorem scalar_order_eq [Finite G] (z : G) (hz : (orderOf z).Prime)
    (hfixed : ∀ y : E, (a z : E) * theta z y = y → y = 0) :
    orderOf (a z : E) = orderOf z := by
  letI : Fact (orderOf z).Prime := ⟨hz⟩
  have htheta := SemilinearFixedPoint.automorphismPart_eq_one_of_prime_order
    theta a ha z hz hfixed
  apply orderOf_eq_prime
  · rw [← coefficient_pow_of_automorphism_eq_one theta a ha z htheta,
      pow_orderOf_eq_one, coefficient_one theta a ha]
    rfl
  · intro hone
    have h := hfixed 1 (by rw [map_one, hone, one_mul])
    exact one_ne_zero h

/-- The complete scalar conclusion used when choosing colours in the
semilinear proof. -/
theorem scalar_and_central_automorphism_invariance [Finite G]
    (z : G) (hz : (orderOf z).Prime)
    (hfixed : ∀ y : E, (a z : E) * theta z y = y → y = 0)
    (hcentral : ∀ g : G, Commute g z) :
    theta z = 1 ∧ orderOf (a z : E) = orderOf z ∧
      ∀ g, theta g (a z : E) = (a z : E) := by
  have htheta := SemilinearFixedPoint.automorphismPart_eq_one_of_prime_order
    theta a ha z hz hfixed
  exact ⟨htheta, scalar_order_eq theta a ha z hz hfixed,
    fun g => automorphism_fixes_coefficient theta a ha z g htheta (hcentral g)⟩

end Huppert.SemilinearScalar
