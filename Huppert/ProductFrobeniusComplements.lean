import Huppert.ProductFrobeniusTranslations

/-!
# Complement centralizers in the Frobenius factors

Every nonidentity element of the abelian complement has centralizer
exactly that complement. Applied coordinatewise this proves the class-size
formula for a generator of the canonical product complement, once its
coordinates are known to be nonidentity. The claim about arbitrary Hall
subgroups requires a separate Hall-conjugacy connection.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

section Factor

variable {N K : Type*} [CommGroup N] [CommGroup K]

theorem centralizer_inr_eq_complement (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (k : K) (hk : k ≠ 1) :
    Subgroup.centralizer ({SemidirectProduct.inr k} : Set (N ⋊[phi] K)) =
      (SemidirectProduct.inr : K →* N ⋊[phi] K).range := by
  ext g
  constructor
  · intro hg
    have heq := Subgroup.mem_centralizer_singleton_iff.mp hg
    have hfix : phi k g.left = g.left := by
      have hleft := congrArg SemidirectProduct.left heq
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, mul_one, one_mul] using hleft.symm
    have hleft : g.left = 1 := by
      by_contra hne
      apply hk
      apply hfaithful
      simpa only [map_one] using
        aut_eq_one_of_fixed_prime_order hprime g.left hne (phi k) hfix
    refine ⟨g.right, ?_⟩
    apply SemidirectProduct.ext
    · exact hleft.symm
    · rfl
  · rintro ⟨b, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [map_mul] using
      congrArg (SemidirectProduct.inr : K →* N ⋊[phi] K) (mul_comm b k)

theorem index_complement [Finite K] (phi : K →* MulAut N) :
    (SemidirectProduct.inr : K →* N ⋊[phi] K).range.index = Nat.card N := by
  let B := (SemidirectProduct.inr : K →* N ⋊[phi] K).range
  have hcard : Nat.card B = Nat.card K :=
    (Nat.card_congr (MonoidHom.ofInjective
      (SemidirectProduct.inr_injective (φ := phi))).toEquiv).symm
  have heq := B.card_mul_index
  rw [hcard, SemidirectProduct.card] at heq
  exact mul_left_cancel₀ (Nat.card_pos.ne') (heq.trans (mul_comm _ _))

theorem classSize_inr [Finite K] (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (k : K) (hk : k ≠ 1) :
    classSize (SemidirectProduct.inr k : N ⋊[phi] K) = Nat.card N := by
  rw [classSize, centralizer_inr_eq_complement phi hfaithful hprime k hk]
  exact index_complement phi

end Factor

section Product

variable {ι : Type*} {N K : ι → Type*} [∀ i, CommGroup (N i)] [∀ i, CommGroup (K i)]

def productInr (phi : ∀ i, K i →* MulAut (N i)) :
    (∀ i, K i) →* (∀ i, N i ⋊[phi i] K i) where
  toFun b i := SemidirectProduct.inr (b i)
  map_one' := rfl
  map_mul' b c := by
    funext i
    exact (SemidirectProduct.inr : K i →* N i ⋊[phi i] K i).map_mul (b i) (c i)

theorem productInr_injective (phi : ∀ i, K i →* MulAut (N i)) :
    Function.Injective (productInr phi) := by
  intro b c h
  exact congrArg (productRight phi) h

theorem productInr_centralizer (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (b : ∀ i, K i) (hb : ∀ i, b i ≠ 1) :
    Subgroup.centralizer ({productInr phi b} : Set (∀ i, N i ⋊[phi i] K i)) =
      (productInr phi).range := by
  ext g
  constructor
  · intro hg
    have heq := Subgroup.mem_centralizer_singleton_iff.mp hg
    have hmem (i : ι) : g i ∈ (SemidirectProduct.inr : K i →* N i ⋊[phi i] K i).range := by
      rw [← centralizer_inr_eq_complement (phi i) (hfaithful i) (hprime i) (b i) (hb i)]
      exact Subgroup.mem_centralizer_singleton_iff.mpr (congrFun heq i)
    refine ⟨fun i => (g i).right, ?_⟩
    funext i
    obtain ⟨c, hc⟩ := hmem i
    change SemidirectProduct.inr (g i).right = g i
    rw [← hc]
    rfl
  · rintro ⟨c, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [map_mul] using congrArg (productInr phi) (mul_comm c b)

theorem productInr_classSize [Fintype ι] [∀ i, Finite (K i)]
    (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (b : ∀ i, K i) (hb : ∀ i, b i ≠ 1) :
    classSize (productInr phi b) = ∏ i, Nat.card (N i) := by
  rw [classSize, productInr_centralizer phi hfaithful hprime b hb]
  let B := (productInr phi).range
  have hBcard : Nat.card B = Nat.card (∀ i, K i) :=
    (Nat.card_congr (MonoidHom.ofInjective (productInr_injective phi)).toEquiv).symm
  have hgroup : Nat.card (∀ i, N i ⋊[phi i] K i) =
      (∏ i, Nat.card (N i)) * Nat.card (∀ i, K i) := by
    simp only [Nat.card_pi, SemidirectProduct.card, Finset.prod_mul_distrib]
  have heq := B.card_mul_index
  rw [hBcard, hgroup] at heq
  exact mul_left_cancel₀ (Nat.card_pos.ne') (heq.trans (mul_comm _ _))

end Product

/-- The canonical complement version of the class-size assertion in
Lemma 4.1 (3). A generator has all coordinates nonidentity, a fact
handled separately from Hall conjugacy. -/
theorem complement_vector_classSize {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (b : ∀ i, Multiplicative (ZMod (q i ^ a i))) (hb : ∀ i, b i ≠ 1) :
    classSize (productInr phi b) = ∏ i, ell i ∧
      primeSupport (productInr phi b) = Finset.univ.image ell := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  have hprime : ∀ i, (Nat.card (Multiplicative (ZMod (ell i)))).Prime := by
    intro i
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  have hclass : classSize (productInr phi b) = ∏ i, ell i := by
    rw [productInr_classSize phi hfaithful hprime b hb]
    apply Finset.prod_congr rfl
    intro i _
    exact Nat.card_zmod (ell i)
  refine ⟨hclass, ?_⟩
  rw [primeSupport, hclass]
  simpa only [pow_one] using
    primeFactors_product_prime_powers ell (fun _ => 1) hell (fun _ => Nat.zero_lt_one)

end Huppert.ProductFrobenius
