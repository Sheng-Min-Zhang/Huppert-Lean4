import Huppert.ProductFrobeniusConjugacy
import Huppert.QuotientBridge
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Derived subgroups and prime supports of the Frobenius products

The derived subgroup of each faithful prime-order cyclic-by-cyclic
factor is exactly its translation subgroup. Its complement order divides
ell - 1. All cardinality and prime-support calculations are symbolic.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators commutatorElement

section General

variable {N K : Type*} [CommGroup N] [CommGroup K] [Nontrivial K]

theorem commutator_eq_translations (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime) :
    commutator (N ⋊[phi] K) =
      (SemidirectProduct.inl : N →* N ⋊[phi] K).range := by
  apply le_antisymm
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Abelianization.commutator_subset_ker SemidirectProduct.rightHom
  · obtain ⟨k, hk⟩ := exists_ne (1 : K)
    have hphi : phi k ≠ 1 := by
      intro h
      apply hk
      apply hfaithful
      simpa only [map_one] using h
    rintro g ⟨n, rfl⟩
    obtain ⟨d, hd⟩ := displacementHom_surjective hprime (phi k) hphi n
    change d * (phi k d)⁻¹ = n at hd
    have heq : ⁅(SemidirectProduct.inl d : N ⋊[phi] K),
        (SemidirectProduct.inr k : N ⋊[phi] K)⁆ = SemidirectProduct.inl n := by
      apply SemidirectProduct.ext
      · simpa only [commutatorElement_def, SemidirectProduct.mul_left,
          SemidirectProduct.mul_right, SemidirectProduct.inv_left,
          SemidirectProduct.inv_right, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, SemidirectProduct.left_inr,
          SemidirectProduct.right_inr, map_one, map_inv, MulAut.one_apply,
          mul_one, one_mul, inv_one] using hd
      · simp only [commutatorElement_def, SemidirectProduct.mul_right,
          SemidirectProduct.inv_right, SemidirectProduct.right_inl,
          SemidirectProduct.right_inr, mul_one, one_mul, inv_one, mul_inv_cancel]
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end General

theorem factor_commutator_eq_translations {ell q a : ℕ}
    (hell : ell.Prime) (hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) :
    commutator (Factor ell q a phi) =
      (SemidirectProduct.inl : Multiplicative (ZMod ell) →* Factor ell q a phi).range := by
  letI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod (q ^ a))) = q ^ a := Nat.card_zmod _
  letI : Nontrivial (Multiplicative (ZMod (q ^ a))) :=
    Finite.one_lt_card_iff_nontrivial.mp
      (hcard.symm ▸ one_lt_pow₀ hq.one_lt (ne_of_gt ha))
  apply commutator_eq_translations phi hfaithful
  change (Nat.card (ZMod ell)).Prime
  simpa only [Nat.card_zmod] using hell

theorem factor_commutator_card {ell q a : ℕ}
    (hell : ell.Prime) (hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) :
    Nat.card (commutator (Factor ell q a phi)) = ell := by
  rw [factor_commutator_eq_translations hell hq ha phi hfaithful]
  exact (Nat.card_congr (MonoidHom.ofInjective
    (SemidirectProduct.inl_injective (φ := phi))).toEquiv).symm.trans (Nat.card_zmod ell)

/-- The prime of the translation subgroup is a derived prime in every
finite group mapping onto the factor. -/
theorem translation_prime_dvd_source_commutator
    {G : Type*} [Group G] {ell q a : ℕ}
    (hell : ell.Prime) (hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi)
    (psi : G →* Factor ell q a phi) (hpsi : Function.Surjective psi) :
    ell ∣ Nat.card (commutator G) := by
  rw [← factor_commutator_card hell hq ha phi hfaithful]
  exact derived_card_dvd_of_surjective psi hpsi

theorem complement_card_dvd_pred {ell q a : ℕ} (hell : ell.Prime)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) : q ^ a ∣ ell - 1 := by
  letI : Fact ell.Prime := ⟨hell⟩
  have h := Subgroup.card_dvd_of_injective phi hfaithful
  rw [IsCyclic.card_mulAut] at h
  change Nat.card (ZMod (q ^ a)) ∣ (Nat.card (ZMod ell)).totient at h
  simpa only [Nat.card_zmod, Nat.totient_prime hell] using h

theorem complement_prime_lt_translation_prime {ell q a : ℕ}
    (hell : ell.Prime) (_hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) : q < ell := by
  have hdiv : q ∣ ell - 1 :=
    (dvd_pow_self q (ne_of_gt ha)).trans (complement_card_dvd_pred hell phi hfaithful)
  have hellgt : 1 < ell := hell.one_lt
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hellgt) hdiv
  omega

theorem product_card {ι : Type*} [Fintype ι] (ell q a : ι → ℕ)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i)))) :
    Nat.card (∀ i, Factor (ell i) (q i) (a i) (phi i)) =
      (∏ i, ell i) * ∏ i, q i ^ a i := by
  rw [Nat.card_pi]
  simp only [factor_card, Finset.prod_mul_distrib]

theorem product_card_primeFactors {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i)))) :
    (Nat.card (∀ i, Factor (ell i) (q i) (a i) (phi i))).primeFactors =
      Finset.univ.image ell ∪ Finset.univ.image q := by
  classical
  rw [product_card, Nat.primeFactors_mul
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (hell i).ne_zero))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hq i).ne_zero)),
    primeFactors_product_prime_powers q a hq ha]
  have he := primeFactors_product_prime_powers ell (fun _ => 1) hell (fun _ => by omega)
  simpa only [pow_one] using congrArg (fun s => s ∪ Finset.univ.image q) he

end Huppert.ProductFrobenius
