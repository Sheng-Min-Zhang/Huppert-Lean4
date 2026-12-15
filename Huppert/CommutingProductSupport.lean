import Huppert.CosetPowers

/-!
# Class-prime support of commuting products of coprime order

CRT produces a positive power recovering either commuting factor. Class
size divisibility for powers and epimorphisms then transfers the prime
support to the product and to every lift of that product.
-/

namespace Huppert

variable {G : Type*} [Group G]

theorem exists_pos_pow_mul_eq_left [Finite G] (w a : G)
    (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a)) :
    ∃ e : ℕ, 0 < e ∧ (w * a) ^ e = w := by
  obtain ⟨e, he, hew, hea⟩ := exists_coset_power_exponent
    (orderOf w) (orderOf a) (orderOf_pos w) (orderOf_pos a) hcop
  refine ⟨e, he, ?_⟩
  have hw : w ^ e = w := by
    simpa only [pow_one] using (pow_eq_pow_iff_modEq.mpr hew : w ^ e = w ^ 1)
  have ha : a ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp hea
  rw [hcomm.mul_pow, hw, ha, mul_one]

theorem classSize_left_dvd_mul_of_commute_of_coprime [Finite G] (w a : G)
    (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a)) :
    classSize w ∣ classSize (w * a) := by
  obtain ⟨e, _, he⟩ := exists_pos_pow_mul_eq_left w a hcomm hcop
  have hd := classSize_pow_dvd (w * a) e
  rw [he] at hd
  exact hd

theorem primeSupport_left_subset_mul_of_commute_of_coprime [Fintype G] (w a : G)
    (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a)) :
    primeSupport w ⊆ primeSupport (w * a) :=
  Nat.primeFactors_mono (classSize_left_dvd_mul_of_commute_of_coprime w a hcomm hcop)
    (classSize_ne_zero (w * a))

theorem primeSupport_right_subset_mul_of_commute_of_coprime [Fintype G] (w a : G)
    (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a)) :
    primeSupport a ⊆ primeSupport (w * a) := by
  have h := primeSupport_left_subset_mul_of_commute_of_coprime a w hcomm.symm hcop.symm
  rwa [← hcomm.eq] at h

/-- Any lift of the commuting product detects every prime detected by
the first factor. This is the wa-to-g0 step of Proposition 4.2. -/
theorem primeSupport_left_subset_lift_of_commute_of_coprime
    {X : Type*} [Group X] [Fintype G] [Fintype X]
    (theta : G →* X) (htheta : Function.Surjective theta)
    (w a : X) (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a))
    (g : G) (hg : theta g = w * a) : primeSupport w ⊆ primeSupport g := by
  have hmap := primeSupport_map_subset theta htheta g
  rw [hg] at hmap
  exact (primeSupport_left_subset_mul_of_commute_of_coprime w a hcomm hcop).trans hmap

end Huppert
