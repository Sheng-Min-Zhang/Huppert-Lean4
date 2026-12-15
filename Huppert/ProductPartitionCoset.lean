import Huppert.ProductFrobeniusDerived
import Huppert.LeastPrime
import Huppert.CosetPowers
import Huppert.CosetCounting

/-!
# The beta coset and its least-prime coprimality

An actual epimorphism onto a product of faithful Frobenius factors gives
a coset all of whose elements detect every complement prime. A nonzero
translation tuple supplies the coset. Its quotient order has only the
translation primes, all strictly larger than the least class prime.

The construction uses only the indicated surjective homomorphisms.
-/

namespace Huppert.ProductFrobenius

section Epimorphism

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

omit [Fintype G] in
/-- Every element of a kernel coset has the same image. -/
theorem image_eq_of_mem_kernel_coset {L : Type*} [Group L]
    (psi : G →* L) (x g : G) (hg : x⁻¹ * g ∈ psi.ker) : psi g = psi x := by
  have h : (psi x)⁻¹ * psi g = 1 := by
    simpa only [MonoidHom.mem_ker, map_mul, map_inv] using hg
  exact (inv_mul_eq_one.mp h).symm

omit [Fintype G] in
/-- The quotient representative has precisely the order of its image,
without needing surjectivity of the homomorphism. -/
theorem orderOf_kernel_quotient_eq {L : Type*} [Group L]
    (psi : G →* L) (x : G) :
    orderOf (QuotientGroup.mk' psi.ker x) = orderOf (psi x) := by
  exact (orderOf_injective (QuotientGroup.kerLift psi)
    (QuotientGroup.kerLift_injective psi) (QuotientGroup.mk' psi.ker x)).symm

/-- The beta coverage and coprimality conclusions of the structural
partition, from an actual Frobenius-product quotient. The empty product
is included. No assumption beta subset tau is needed for this step. -/
theorem exists_partition_coset_of_product_epimorphism
    (hne : (classPrimes G).Nonempty)
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : G →* (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi) :
    ∃ x : G,
      (∀ g : CosetSample psi.ker x, Finset.univ.image q ⊆ primeSupport g.val) ∧
      (orderOf (QuotientGroup.mk' psi.ker x)).Coprime (leastClassPrime G hne) := by
  classical
  letI : ∀ i, Fact (ell i).Prime := fun i => ⟨hell i⟩
  let n (i : ι) : Multiplicative (ZMod (ell i)) := Multiplicative.ofAdd 1
  have hn : ∀ i, n i ≠ 1 := by
    intro i
    change (1 : ZMod (ell i)) ≠ 0
    exact one_ne_zero
  let u := translationVector phi n
  have hform := translation_vector_formulas ell q a hell hq ha phi hfaithful n hn
  obtain ⟨x, hx⟩ := hpsi u
  have hbeta : ∀ g : CosetSample psi.ker x,
      Finset.univ.image q ⊆ primeSupport g.val := by
    intro g
    have hg : psi g.val = u :=
      (image_eq_of_mem_kernel_coset psi x g.val g.property).trans hx
    have hsub := primeSupport_map_subset psi hpsi g.val
    rw [hg, hform.2.2.2] at hsub
    exact hsub
  have hbetax : Finset.univ.image q ⊆ primeSupport x :=
    hbeta ⟨x, by simp⟩
  have hp0 : (leastClassPrime G hne).Prime := leastClassPrime_prime hne
  have hp0lt : ∀ i, leastClassPrime G hne < ell i := by
    intro i
    have hqmem : q i ∈ classPrimes G := primeSupport_subset_classPrimes x
      (hbetax (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    exact (leastClassPrime_le hne hqmem).trans_lt
      (complement_prime_lt_translation_prime (hell i) (hq i) (ha i) (phi i) (hfaithful i))
  have hnot : leastClassPrime G hne ∉ (orderOf u).primeFactors := by
    rw [hform.2.2.1]
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact (ne_of_gt (hp0lt i)) hi
  have hune : orderOf u ≠ 0 := by
    rw [hform.1]
    exact Finset.lcm_ne_zero_iff.mpr (fun i _ => (hell i).ne_zero)
  have hcop : (orderOf u).Coprime (leastClassPrime G hne) := by
    apply Nat.Coprime.symm
    apply hp0.coprime_iff_not_dvd.mpr
    intro hd
    exact hnot ((Nat.mem_primeFactors_of_ne_zero hune).mpr ⟨hp0, hd⟩)
  refine ⟨x, hbeta, ?_⟩
  rw [orderOf_kernel_quotient_eq, hx]
  exact hcop

end Epimorphism

/-- The same coset construction from the individual factor epimorphisms.
The full product epimorphism is proved by the existing product lemma. -/
theorem exists_partition_coset_of_factor_epimorphisms
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (hne : (classPrimes G).Nonempty)
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : ∀ i, G →* Factor (ell i) (q i) (a i) (phi i))
    (hpsi : ∀ i, Function.Surjective (psi i)) :
    ∃ x : G,
      (∀ g : CosetSample (MonoidHom.pi psi).ker x,
        Finset.univ.image q ⊆ primeSupport g.val) ∧
      (orderOf (QuotientGroup.mk' (MonoidHom.pi psi).ker x)).Coprime
        (leastClassPrime G hne) :=
  exists_partition_coset_of_product_epimorphism hne ell q a hell hq ha phi hfaithful
    (MonoidHom.pi psi)
    (product_epimorphism_surjective ell q a hell hq ha hqin hell_avoid phi hfaithful psi hpsi)

end Huppert.ProductFrobenius
