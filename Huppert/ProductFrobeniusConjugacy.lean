import Huppert.ProductFrobeniusNormalClosure
import Huppert.Divisibility

/-!
# Translation conjugacy for nontrivial complement projections

A nonidentity automorphism of a prime-order group has no nonidentity
fixed points. Therefore n ↦ n * A(n)⁻¹ is a bijection, which explicitly
conjugates any element with nontrivial complement projection into the
canonical complement. This replaces the Hall-conjugacy step for the
class-size calculation.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

section Factor

variable {N K : Type*} [CommGroup N] [CommGroup K]

def displacementHom (A : MulAut N) : N →* N where
  toFun n := n * (A n)⁻¹
  map_one' := by simp
  map_mul' n m := by
    simp only [map_mul, mul_inv_rev]
    ac_rfl

theorem displacementHom_surjective (hprime : (Nat.card N).Prime)
    (A : MulAut N) (hA : A ≠ 1) : Function.Surjective (displacementHom A) := by
  letI : Finite N := Nat.finite_of_card_ne_zero hprime.ne_zero
  apply Finite.surjective_of_injective
  apply (MonoidHom.ker_eq_bot_iff (displacementHom A)).mp
  apply bot_unique
  intro n hn
  apply Subgroup.mem_bot.mpr
  by_contra hne
  have hfix : A n = n := by
    have heq : n * (A n)⁻¹ = 1 := hn
    exact (mul_inv_eq_one.mp heq).symm
  exact hA (aut_eq_one_of_fixed_prime_order hprime n hne A hfix)

/-- The conjugating element is an actual translation. -/
theorem exists_translation_conjugacy (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (g : N ⋊[phi] K) (hg : g.right ≠ 1) :
    ∃ n : N, MulAut.conj (SemidirectProduct.inl n : N ⋊[phi] K)
      (SemidirectProduct.inr g.right) = g := by
  have hphi : phi g.right ≠ 1 := by
    intro h
    apply hg
    apply hfaithful
    simpa only [map_one] using h
  obtain ⟨n, hn⟩ := displacementHom_surjective hprime (phi g.right) hphi g.left
  change n * (phi g.right n)⁻¹ = g.left at hn
  refine ⟨n, ?_⟩
  apply SemidirectProduct.ext
  · simpa only [MulAut.conj_apply, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, map_inv, MulAut.one_apply, mul_one, one_mul, inv_one] using hn
  · simp only [MulAut.conj_apply, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, mul_one, one_mul, inv_one]

end Factor

theorem classSize_aut {G : Type*} [Group G] (e : MulAut G) (g : G) :
    classSize (e g) = classSize g := by
  apply Nat.dvd_antisymm
  · exact classSize_map_dvd e.toMonoidHom e.surjective g
  · simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      classSize_map_dvd e.symm.toMonoidHom e.symm.surjective (e g)

section Product

variable {ι : Type*} {N K : ι → Type*} [∀ i, CommGroup (N i)] [∀ i, CommGroup (K i)]

theorem product_translation_conjugacy (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime)
    (c : ∀ i, N i ⋊[phi i] K i) (hc : ∀ i, (c i).right ≠ 1) :
    ∃ n : ∀ i, N i, MulAut.conj (translationVector phi n)
      (productInr phi (productRight phi c)) = c := by
  let n (i : ι) := Classical.choose
    (exists_translation_conjugacy (phi i) (hfaithful i) (hprime i) (c i) (hc i))
  refine ⟨n, ?_⟩
  funext i
  exact Classical.choose_spec
    (exists_translation_conjugacy (phi i) (hfaithful i) (hprime i) (c i) (hc i))

/-- The exact class-size formula holds for every element with all
complement projections nontrivial, not just elements in the chosen
canonical complement. -/
theorem classSize_of_nontrivial_projections [Fintype ι] [∀ i, Finite (K i)]
    (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime)
    (c : ∀ i, N i ⋊[phi i] K i) (hc : ∀ i, (c i).right ≠ 1) :
    classSize c = ∏ i, Nat.card (N i) := by
  obtain ⟨n, hn⟩ := product_translation_conjugacy phi hfaithful hprime c hc
  calc
    classSize c = classSize (MulAut.conj (translationVector phi n)
        (productInr phi (productRight phi c))) := congrArg classSize hn.symm
    _ = classSize (productInr phi (productRight phi c)) := classSize_aut _ _
    _ = ∏ i, Nat.card (N i) :=
      productInr_classSize phi hfaithful hprime (productRight phi c) hc

/-- Both conclusions needed for a generator of any subgroup whose
projection is the full complement. No Hall conjugacy is assumed. -/
theorem projection_generator_conclusions [Fintype ι] [∀ i, Finite (K i)]
    [∀ i, Nontrivial (K i)] (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime)
    (c : ∀ i, N i ⋊[phi i] K i)
    (hc : Subgroup.zpowers (productRight phi c) = ⊤) :
    Subgroup.normalClosure ({c} : Set (∀ i, N i ⋊[phi i] K i)) = ⊤ ∧
      classSize c = ∏ i, Nat.card (N i) := by
  refine ⟨normalClosure_eq_top_of_projection_generator phi hfaithful hprime c hc, ?_⟩
  exact classSize_of_nontrivial_projections phi hfaithful hprime c
    (generator_coordinate_ne_one (productRight phi c) hc)

end Product

end Huppert.ProductFrobenius
