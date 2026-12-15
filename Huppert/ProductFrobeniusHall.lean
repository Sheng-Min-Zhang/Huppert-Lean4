import Huppert.ProductFrobeniusConjugacy

/-!
# Every Hall beta subgroup of the Frobenius product

Hall subgroups are described by the standard prime-divisor conditions on
their order and index. Projection to the canonical complement is proved
bijective on every such subgroup. Cyclicity and the generator conclusions
then follow without invoking a Hall-conjugacy theorem.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

/-- The usual order/index definition of a Hall beta subgroup, for a finite
ambient group and a set beta of primes. -/
def IsHallFor {G : Type*} [Group G] (beta : Set ℕ) (B : Subgroup G) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ Nat.card B → p ∈ beta) ∧
  (∀ p ∈ beta, ¬ p ∣ B.index)

section Projection

variable {ι : Type*} [Fintype ι]
  (ell q a : ι → ℕ)
  (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
    MulAut (Multiplicative (ZMod (ell i))))

omit [Fintype ι] in
/-- Order-prime avoidance makes the Hall subgroup disjoint from the
translation kernel, hence projection is injective on it. -/
theorem projection_restrict_injective (hell : ∀ i, (ell i).Prime)
    (B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (havoid : ∀ i, ¬ ell i ∣ Nat.card B) :
    Function.Injective ((productRight phi).restrict B) := by
  apply (MonoidHom.ker_eq_bot_iff ((productRight phi).restrict B)).mp
  apply bot_unique
  intro b hb
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  funext i
  have hmem : (b : ∀ j, Factor (ell j) (q j) (a j) (phi j)) i ∈
      (SemidirectProduct.inl : Multiplicative (ZMod (ell i)) →*
        Factor (ell i) (q i) (a i) (phi i)).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact congrFun hb i
  obtain ⟨n, hn⟩ := hmem
  by_contra hne
  have hnne : n ≠ 1 := by
    intro hnone
    apply hne
    rw [← hn, hnone, map_one]
    rfl
  have hprime : (Nat.card (Multiplicative (ZMod (ell i)))).Prime := by
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  have hord : orderOf ((b : ∀ j, Factor (ell j) (q j) (a j) (phi j)) i) = ell i := by
    rw [← hn, orderOf_inl_prime (phi i) hprime n hnne]
    exact Nat.card_zmod _
  have hpow : ((b : ∀ j, Factor (ell j) (q j) (a j) (phi j)) i) ^ Nat.card B = 1 :=
    congrArg (fun x : B => (x : ∀ j, Factor (ell j) (q j) (a j) (phi j)) i)
      (pow_card_eq_one' (x := b))
  exact havoid i (hord ▸ orderOf_dvd_of_pow_eq_one hpow)

/-- The index-prime condition forces the projection image to have index
one, since its index divides both the Hall index and the complement order. -/
theorem projection_restrict_surjective (hq : ∀ i, (q i).Prime)
    (B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (havoid : ∀ i, ¬ q i ∣ B.index) :
    Function.Surjective ((productRight phi).restrict B) := by
  let f := productRight phi
  have hcard : Nat.card (∀ i, Multiplicative (ZMod (q i ^ a i))) = ∏ i, q i ^ a i := by
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact Nat.card_zmod _
  have hindex : (B.map f).index = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hdiv : p ∣ ∏ i, q i ^ a i :=
      hcard ▸ hpdvd.trans (B.map f).index_dvd_card
    obtain ⟨i, _, hdi⟩ :=
      (Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun i => q i ^ a i) |>.mp hdiv
    have heq : p = q i :=
      (Nat.prime_dvd_prime_iff_eq hp (hq i)).mp (hp.dvd_of_dvd_pow hdi)
    exact havoid i (heq ▸ hpdvd.trans (B.index_map_dvd (productRight_surjective phi)))
  apply MonoidHom.range_eq_top.mp
  rw [MonoidHom.restrict_range]
  exact Subgroup.index_eq_one.mp hindex

end Projection

/-- Projection explicitly identifies any Hall beta subgroup with the
canonical complement. This is stronger than just proving cyclicity. -/
noncomputable def hallProjectionEquiv {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hB : IsHallFor (Set.range q) B) :
    B ≃* (∀ i, Multiplicative (ZMod (q i ^ a i))) := by
  apply MulEquiv.ofBijective ((productRight phi).restrict B)
  constructor
  · apply projection_restrict_injective ell q a phi hell B
    intro i hdiv
    obtain ⟨j, hj⟩ := hB.1 (ell i) (hell i) hdiv
    exact hell_avoid i j hj.symm
  · apply projection_restrict_surjective ell q a phi hq B
    intro i
    exact hB.2 (q i) ⟨i, rfl⟩

/-- Lemma 4.1 (3), with every Hall subgroup quantified directly.
The conclusions require neither a Hall-conjugacy input nor an assumed
normal-generation property. -/
theorem hall_subgroup_and_generators {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hB : IsHallFor (Set.range q) B) :
    IsCyclic B ∧ ∀ c : B, Subgroup.zpowers c = ⊤ →
      Subgroup.normalClosure ({(c : ∀ i, Factor (ell i) (q i) (a i) (phi i))} :
        Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
      classSize (c : ∀ i, Factor (ell i) (q i) (a i) (phi i)) = ∏ i, ell i := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  letI : ∀ i, Nontrivial (Multiplicative (ZMod (q i ^ a i))) := fun i =>
    Finite.one_lt_card_iff_nontrivial.mp (by
      change 1 < Nat.card (ZMod (q i ^ a i))
      rw [Nat.card_zmod]
      exact one_lt_pow₀ (hq i).one_lt (ne_of_gt (ha i)))
  let e := hallProjectionEquiv ell q a hell hq hell_avoid phi B hB
  letI : IsCyclic (∀ i, Multiplicative (ZMod (q i ^ a i))) := complement_isCyclic q a hq hqin
  refine ⟨isCyclic_of_injective e.toMonoidHom e.injective, ?_⟩
  intro c hc
  let f := (productRight phi).restrict B
  have hf : Function.Surjective f := e.surjective
  have hgen : Subgroup.zpowers (productRight phi (c : ∀ i,
      Factor (ell i) (q i) (a i) (phi i))) = ⊤ := by
    have hm := congrArg (Subgroup.map f) hc
    rw [MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf] at hm
    exact hm
  have hprime : ∀ i, (Nat.card (Multiplicative (ZMod (ell i)))).Prime := by
    intro i
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  obtain ⟨hnormal, hclass⟩ := projection_generator_conclusions phi hfaithful hprime
    (c : ∀ i, Factor (ell i) (q i) (a i) (phi i)) hgen
  refine ⟨hnormal, hclass.trans ?_⟩
  apply Finset.prod_congr rfl
  intro i _
  exact Nat.card_zmod _

end Huppert.ProductFrobenius
