import Huppert.AffineDichotomyFixed
import Huppert.AffineSemidirect
import Huppert.AffineEquivariance
import Huppert.LinearHallPrimes
import Huppert.ProductFrobenius
import Mathlib.FieldTheory.Finite.Basic

/-!
# The whole-group affine quotient or a forbidden statistic value

The multiplier is extracted from the actual affine homomorphism. Its
image is identified with the image of an ambient Sylow by the proved
J_q Q factorization. The two kernel branches then give either a single
forbidden statistic or the required whole-group Frobenius epimorphism.
-/

namespace Huppert.AffineOrbitAlternative

open AffineDichotomy AffineSemidirect

variable {H A R : Type*} [Group H] [Group A] [CommRing R]

/-- The multiplier extracted from an affine formula is its stated unit. -/
theorem multiplier_of_formula (f : affineGroup R) (d : Rˣ) (c : R)
    (hf : ∀ y, (f : Equiv.Perm R) y = (d : R) * y + c) : multiplier f = d := by
  apply Units.ext
  change (multiplierUnit f : R) = (d : R)
  rw [multiplierUnit_val, hf, hf]
  simp

/-- The actual multiplier image of an affine group image is the range
of the whole-group multiplier homomorphism. -/
theorem multiplierOn_range_eq (phi : H →* affineGroup R) (chi : H →* Rˣ)
    (hchi : ∀ h, multiplier (phi h) = chi h) :
    (multiplierOn phi.range).range = chi.range := by
  ext u
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := f.property
    refine ⟨g, ?_⟩
    change multiplier (f : affineGroup R) = u at hf
    rw [← hg, hchi] at hf
    exact hf
  · rintro ⟨g, rfl⟩
    exact ⟨phi.rangeRestrict g, hchi g⟩

/-- Killing J_q identifies the whole image with the image of every
ambient q-Sylow; no surjectivity of a block stabilizer is assumed. -/
theorem range_eq_sylow_map [Fintype H] (q : ℕ) (hq : q.Prime)
    (Q : Sylow q H) (chi : H →* A)
    (hkill : ∀ j ∈ LinearHallPrimes.primeComplement q hq, chi j = 1) :
    chi.range = Q.toSubgroup.map chi := by
  ext a
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨j, x, hjx⟩ := LinearHallPrimes.exists_primeComplement_mul_sylow q hq Q h
    refine ⟨(x : H), x.property, ?_⟩
    rw [← hjx, map_mul, hkill (j : H) j.property, one_mul]
  · rintro ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

/-- The faithful cyclic action and epimorphism are constructed from the
actual affine image when its translation kernel is nontrivial. -/
theorem quotient_or_forbidden_value {ell q a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (ha : 0 < a) (phi : H →* affineGroup (ZMod ell))
    (horder : Nat.card (multiplierOn phi.range).range = q ^ a) :
    (∃ y₀ : ZMod ell, ∀ y, y ≠ y₀ →
      q ∣ (MulAction.stabilizer phi.range y).index) ∨
    (∃ action : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)),
      Function.Injective action ∧
      ∃ psi : H →* ProductFrobenius.Factor ell q a action,
        Function.Surjective psi ∧
        ∀ y : ZMod ell, ell ∣ (MulAction.stabilizer phi.range y).index) := by
  letI : Fact ell.Prime := ⟨hell⟩
  by_cases hker : (multiplierOn phi.range).ker = ⊥
  · left
    have hpos : 1 < q ^ a := one_lt_pow₀ hq.one_lt ha.ne'
    obtain ⟨_, _, y₀, _, _, hindex⟩ :=
      prime_power_orbits_of_trivial_kernel phi.range hker q a horder hpos
    refine ⟨y₀, fun y hy => ?_⟩
    rw [hindex y hy]
    exact dvd_pow_self q ha.ne'
  · right
    refine ⟨primePowerAction phi.range q a horder,
      primePowerAction_injective phi.range q a horder,
      cyclicEpimorphism hell phi hker q a horder,
      cyclicEpimorphism_surjective hell phi hker q a horder, ?_⟩
    intro y
    rw [stabilizer_index_of_nontrivial_kernel hell phi.range hker y]

section Vector

variable {D : Type*} [MulAction H D]

/-- A statistic equivariant for the actual whole-group homomorphism
transfers both alternatives to orbit indices of the original vectors. -/
theorem quotient_or_forbidden_value_on_vectors {ell q a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (ha : 0 < a) (phi : H →* affineGroup (ZMod ell))
    (horder : Nat.card (multiplierOn phi.range).range = q ^ a)
    (s : D → ZMod ell) (hs : ∀ h w, s (h • w) = (phi h : Equiv.Perm (ZMod ell)) (s w)) :
    (∃ y₀ : ZMod ell, ∀ w, s w ≠ y₀ → q ∣ (MulAction.stabilizer H w).index) ∨
    (∃ action : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)),
      Function.Injective action ∧
      ∃ psi : H →* ProductFrobenius.Factor ell q a action,
        Function.Surjective psi ∧ ∀ w : D, ell ∣ (MulAction.stabilizer H w).index) := by
  have hdiv (w : D) : (MulAction.stabilizer phi.range (s w)).index ∣
      (MulAction.stabilizer H w).index :=
    stabilizer_index_dvd_of_surjective_equivariant
      phi.rangeRestrict phi.rangeRestrict_surjective s hs w
  rcases quotient_or_forbidden_value hell hq ha phi horder with hforbid | hquot
  · obtain ⟨y₀, hy⟩ := hforbid
    exact Or.inl ⟨y₀, fun w hw => (hy (s w) hw).trans (hdiv w)⟩
  · obtain ⟨action, hfaithful, psi, hsurj, hindex⟩ := hquot
    exact Or.inr ⟨action, hfaithful, psi, hsurj, fun w => (hindex (s w)).trans (hdiv w)⟩

end Vector
end Huppert.AffineOrbitAlternative
