import Huppert.ProductFrobeniusHall

/-!
# A single entry point for all three parts of Lemma 4.1

The final theorem has the manuscript's hypotheses on the concrete cyclic
semidirect-product factors. Each conclusion is about the actual product
group, its elements, and its Hall subgroups. No normal-generation,
cross-prime-avoidance, centralizer, or Hall-conjugacy conclusion is supplied
as an extra premise.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

/-- The translation formulas for arbitrary elements in the translation
subgroups, rather than already chosen translation coordinates. -/
theorem translation_tuple_formulas {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (u : ∀ i, Factor (ell i) (q i) (a i) (phi i))
    (hu : ∀ i, u i ∈ (SemidirectProduct.inl : Multiplicative (ZMod (ell i)) →*
      Factor (ell i) (q i) (a i) (phi i)).range)
    (hne : ∀ i, u i ≠ 1) :
    orderOf u = Finset.univ.lcm ell ∧
    classSize u = ∏ i, q i ^ a i ∧
    (orderOf u).primeFactors = Finset.univ.image ell ∧
    primeSupport u = Finset.univ.image q := by
  let n (i : ι) : Multiplicative (ZMod (ell i)) := Classical.choose (hu i)
  have hn (i : ι) : (SemidirectProduct.inl (n i) : Factor (ell i) (q i) (a i) (phi i)) = u i :=
    Classical.choose_spec (hu i)
  have hnne (i : ι) : n i ≠ 1 := by
    intro hi
    apply hne i
    rw [← hn i, hi, map_one]
  have heq : translationVector phi n = u := funext hn
  simpa only [heq] using translation_vector_formulas ell q a hell hq ha phi hfaithful n hnne

/-- All three conclusions of the manuscript's product lemma. -/
theorem product_lemma {ι H : Type*} [Fintype ι] [Group H] [Finite H]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : ∀ i, H →* Factor (ell i) (q i) (a i) (phi i))
    (hsurjective : ∀ i, Function.Surjective (psi i)) :
    Function.Surjective (MonoidHom.pi psi) ∧
    (∀ u : ∀ i, Factor (ell i) (q i) (a i) (phi i),
      (∀ i, u i ∈ (SemidirectProduct.inl : Multiplicative (ZMod (ell i)) →*
        Factor (ell i) (q i) (a i) (phi i)).range) →
      (∀ i, u i ≠ 1) →
      (orderOf u).primeFactors = Finset.univ.image ell ∧
        primeSupport u = Finset.univ.image q) ∧
    (∀ B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)),
      IsHallFor (Set.range q) B → IsCyclic B ∧
      ∀ c : B, Subgroup.zpowers c = ⊤ →
        Subgroup.normalClosure ({(c : ∀ i, Factor (ell i) (q i) (a i) (phi i))} :
          Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
        classSize (c : ∀ i, Factor (ell i) (q i) (a i) (phi i)) = ∏ i, ell i) := by
  refine ⟨product_epimorphism_surjective ell q a hell hq ha hqin hell_avoid
    phi hfaithful psi hsurjective, ?_, ?_⟩
  · intro u hu hne
    exact (translation_tuple_formulas ell q a hell hq ha phi hfaithful u hu hne).2.2
  · intro B hB
    exact hall_subgroup_and_generators ell q a hell hq ha hqin hell_avoid phi hfaithful B hB

end Huppert.ProductFrobenius
