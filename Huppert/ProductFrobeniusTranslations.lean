import Huppert.ProductFrobenius
import Huppert.GroupDefinitions
import Mathlib.Algebra.BigOperators.Associated

/-!
# Translation vectors in the product of Frobenius factors

This file proves Lemma 4.1 (2). A nonidentity element of the
prime-order translation group has centralizer exactly that group. For a
product vector the centralizer is the kernel of the product projection
to the complements, giving the exact class size and both prime supports.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

section PrimeOrder

variable {N K : Type*} [CommGroup N] [Group K]

theorem aut_eq_one_of_fixed_prime_order (hprime : (Nat.card N).Prime)
    (n : N) (hn : n ≠ 1) (A : MulAut N) (hfix : A n = n) : A = 1 := by
  letI : Fact (Nat.card N).Prime := ⟨hprime⟩
  have hgen : Subgroup.zpowers n = ⊤ := zpowers_eq_top_of_prime_card rfl hn
  apply MulEquiv.ext
  intro x
  have hx : x ∈ Subgroup.zpowers n := by rw [hgen]; trivial
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  change A (n ^ z) = n ^ z
  rw [map_zpow, hfix]

/-- Every nonidentity translation has centralizer the translation kernel. -/
theorem centralizer_inl_eq_ker (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (n : N) (hn : n ≠ 1) :
    Subgroup.centralizer ({SemidirectProduct.inl n} : Set (N ⋊[phi] K)) =
      (SemidirectProduct.rightHom : (N ⋊[phi] K) →* K).ker := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, MonoidHom.mem_ker]
  change g * SemidirectProduct.inl n = SemidirectProduct.inl n * g ↔ g.right = 1
  constructor
  · intro h
    have heq : g.left * phi g.right n = n * g.left := by
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] using
        congrArg SemidirectProduct.left h
    have hfix : phi g.right n = n := mul_left_cancel (heq.trans (mul_comm n g.left))
    apply hfaithful
    simpa only [map_one] using aut_eq_one_of_fixed_prime_order hprime n hn (phi g.right) hfix
  · intro h
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, h, map_one, MulAut.one_apply]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, one_mul]

theorem centralizer_inl_eq_translations (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (n : N) (hn : n ≠ 1) :
    Subgroup.centralizer ({SemidirectProduct.inl n} : Set (N ⋊[phi] K)) =
      (SemidirectProduct.inl : N →* N ⋊[phi] K).range :=
  (centralizer_inl_eq_ker phi hfaithful hprime n hn).trans
    SemidirectProduct.range_inl_eq_ker_rightHom.symm

theorem classSize_inl (phi : K →* MulAut N) (hfaithful : Function.Injective phi)
    (hprime : (Nat.card N).Prime) (n : N) (hn : n ≠ 1) :
    classSize (SemidirectProduct.inl n : N ⋊[phi] K) = Nat.card K := by
  rw [classSize, centralizer_inl_eq_ker phi hfaithful hprime n hn, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr SemidirectProduct.rightHom_surjective, Subgroup.card_top]

theorem orderOf_of_prime_card (hprime : (Nat.card N).Prime) (n : N) (hn : n ≠ 1) :
    orderOf n = Nat.card N :=
  ((Nat.dvd_prime hprime).mp (orderOf_dvd_natCard n)).resolve_left
    (fun h => hn (orderOf_eq_one_iff.mp h))

theorem orderOf_inl_prime (phi : K →* MulAut N) (hprime : (Nat.card N).Prime)
    (n : N) (hn : n ≠ 1) :
    orderOf (SemidirectProduct.inl n : N ⋊[phi] K) = Nat.card N := by
  rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  exact orderOf_of_prime_card hprime n hn

end PrimeOrder

section Product

variable {ι : Type*} {N K : ι → Type*} [∀ i, CommGroup (N i)] [∀ i, Group (K i)]

def productRight (phi : ∀ i, K i →* MulAut (N i)) :
    (∀ i, N i ⋊[phi i] K i) →* (∀ i, K i) where
  toFun g i := (g i).right
  map_one' := rfl
  map_mul' _ _ := rfl

theorem productRight_surjective (phi : ∀ i, K i →* MulAut (N i)) :
    Function.Surjective (productRight phi) := by
  intro b
  exact ⟨fun i => SemidirectProduct.inr (b i), rfl⟩

def translationVector (phi : ∀ i, K i →* MulAut (N i)) (n : ∀ i, N i) :
    ∀ i, N i ⋊[phi i] K i := fun i => SemidirectProduct.inl (n i)

theorem translationVector_centralizer (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (n : ∀ i, N i) (hn : ∀ i, n i ≠ 1) :
    Subgroup.centralizer ({translationVector phi n} : Set (∀ i, N i ⋊[phi i] K i)) =
      (productRight phi).ker := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, MonoidHom.mem_ker]
  constructor
  · intro h
    funext i
    have hi : g i ∈ Subgroup.centralizer
        ({SemidirectProduct.inl (n i)} : Set (N i ⋊[phi i] K i)) :=
      Subgroup.mem_centralizer_singleton_iff.mpr (congrFun h i)
    rw [centralizer_inl_eq_ker (phi i) (hfaithful i) (hprime i) (n i) (hn i)] at hi
    exact hi
  · intro h
    funext i
    apply Subgroup.mem_centralizer_singleton_iff.mp
    change g i ∈ Subgroup.centralizer
      ({SemidirectProduct.inl (n i)} : Set (N i ⋊[phi i] K i))
    rw [centralizer_inl_eq_ker (phi i) (hfaithful i) (hprime i) (n i) (hn i)]
    exact congrFun h i

theorem translationVector_classSize [Fintype ι] (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (n : ∀ i, N i) (hn : ∀ i, n i ≠ 1) :
    classSize (translationVector phi n) = ∏ i, Nat.card (K i) := by
  rw [classSize, translationVector_centralizer phi hfaithful hprime n hn,
    Subgroup.index_ker, MonoidHom.range_eq_top.mpr (productRight_surjective phi),
    Subgroup.card_top, Nat.card_pi]

theorem translationVector_orderOf [Fintype ι] (phi : ∀ i, K i →* MulAut (N i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (n : ∀ i, N i) (hn : ∀ i, n i ≠ 1) :
    orderOf (translationVector phi n) = Finset.univ.lcm (fun i => Nat.card (N i)) := by
  rw [Pi.orderOf]
  apply Finset.lcm_congr rfl
  intro i _
  exact orderOf_inl_prime (phi i) (hprime i) (n i) (hn i)

end Product

section Arithmetic

variable {ι : Type*} [Fintype ι]

theorem primeFactors_product_prime_powers (q a : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (ha : ∀ i, 0 < a i) :
    (∏ i, q i ^ a i).primeFactors = Finset.univ.image q := by
  classical
  have hzero : (∏ i, q i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hq i).ne_zero)
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hzero]
  constructor
  · rintro ⟨hp, hdiv⟩
    obtain ⟨i, hi, hdi⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun i => q i ^ a i) |>.mp hdiv
    exact Finset.mem_image.mpr ⟨i, hi,
      ((Nat.prime_dvd_prime_iff_eq hp (hq i)).mp (hp.dvd_of_dvd_pow hdi)).symm⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hq i, (dvd_pow_self (q i) (ne_of_gt (ha i))).trans
      (Finset.dvd_prod_of_mem (fun j => q j ^ a j) hi)⟩

theorem primeFactors_lcm_primes (ell : ι → ℕ) (hell : ∀ i, (ell i).Prime) :
    (Finset.univ.lcm ell).primeFactors = Finset.univ.image ell := by
  classical
  have hzero : Finset.univ.lcm ell ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr (fun i _ => (hell i).ne_zero)
  have hdiv : Finset.univ.lcm ell ∣ ∏ i, ell i :=
    Finset.lcm_dvd (fun i hi => Finset.dvd_prod_of_mem ell hi)
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hzero]
  constructor
  · rintro ⟨hp, hpdiv⟩
    obtain ⟨i, hi, hdi⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff ell |>.mp (hpdiv.trans hdiv)
    exact Finset.mem_image.mpr ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hp (hell i)).mp hdi).symm⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hell i, Finset.dvd_lcm hi⟩

end Arithmetic

/-- Lemma 4.1 (2), in concrete translation coordinates. The
ell_i may repeat; no pairwise-coprimality assumption on them is used. -/
theorem translation_vector_formulas {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (n : ∀ i, Multiplicative (ZMod (ell i))) (hn : ∀ i, n i ≠ 1) :
    orderOf (translationVector phi n) = Finset.univ.lcm ell ∧
    classSize (translationVector phi n) = ∏ i, q i ^ a i ∧
    (orderOf (translationVector phi n)).primeFactors = Finset.univ.image ell ∧
    primeSupport (translationVector phi n) = Finset.univ.image q := by
  have hprime : ∀ i, (Nat.card (Multiplicative (ZMod (ell i)))).Prime := by
    intro i
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  have horder : orderOf (translationVector phi n) = Finset.univ.lcm ell := by
    rw [translationVector_orderOf phi hprime n hn]
    apply Finset.lcm_congr rfl
    intro i _
    exact Nat.card_zmod (ell i)
  have hclass : classSize (translationVector phi n) = ∏ i, q i ^ a i := by
    rw [translationVector_classSize phi hfaithful hprime n hn]
    apply Finset.prod_congr rfl
    intro i _
    exact Nat.card_zmod (q i ^ a i)
  refine ⟨horder, hclass, ?_, ?_⟩
  · rw [horder]
    exact primeFactors_lcm_primes ell hell
  · rw [primeSupport, hclass]
    exact primeFactors_product_prime_powers q a hq ha

end Huppert.ProductFrobenius
