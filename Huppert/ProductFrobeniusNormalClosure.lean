import Huppert.ProductFrobeniusCyclic
import Huppert.PrimeNormalGeneration

/-!
# Normal closure of a projected complement generator

An element whose projection generates the product complement normally
generates the whole Frobenius product. Commuting with a single-coordinate
translation produces a nonidentity element of that prime-order factor in
the normal closure. This proves the result without Hall conjugacy.
-/

namespace Huppert.ProductFrobenius

open scoped commutatorElement

theorem normalClosure_eq_top_of_projection_generator
    {ι : Type*} [Finite ι] {N K : ι → Type*}
    [∀ i, CommGroup (N i)] [∀ i, Group (K i)] [∀ i, Nontrivial (K i)]
    (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime)
    (c : ∀ i, N i ⋊[phi i] K i)
    (hgen : Subgroup.zpowers (productRight phi c) = ⊤) :
    Subgroup.normalClosure ({c} : Set (∀ i, N i ⋊[phi i] K i)) = ⊤ := by
  classical
  let G := ∀ i, N i ⋊[phi i] K i
  let C : Subgroup G := Subgroup.normalClosure ({c} : Set G)
  have hc : c ∈ C := Subgroup.subset_normalClosure (Set.mem_singleton c)
  let f := productRight phi
  have hcright (i : ι) : (c i).right ≠ 1 :=
    generator_coordinate_ne_one (productRight phi c) hgen i
  have htranslations (i : ι) :
      (SemidirectProduct.inl : N i →* N i ⋊[phi i] K i).range ≤
        C.comap (MonoidHom.mulSingle (fun j => N j ⋊[phi j] K j) i) := by
    let U := (SemidirectProduct.inl : N i →* N i ⋊[phi i] K i).range
    let S := C.comap (MonoidHom.mulSingle (fun j => N j ⋊[phi j] K j) i)
    have hUcard : Nat.card U = Nat.card (N i) :=
      (Nat.card_congr (MonoidHom.ofInjective
        (SemidirectProduct.inl_injective (φ := phi i))).toEquiv).symm
    letI : Finite (N i) := Nat.finite_of_card_ne_zero (hprime i).ne_zero
    letI : Nontrivial (N i) := Finite.one_lt_card_iff_nontrivial.mp (hprime i).one_lt
    obtain ⟨n, hn⟩ := exists_ne (1 : N i)
    let d : N i ⋊[phi i] K i :=
      ⁅(SemidirectProduct.inl n : N i ⋊[phi i] K i), c i⁆
    have hdU : d ∈ U := by
      change d ∈ (SemidirectProduct.inl : N i →* N i ⋊[phi i] K i).range
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      change (SemidirectProduct.rightHom : (N i ⋊[phi i] K i) →* K i)
        ⁅(SemidirectProduct.inl n : N i ⋊[phi i] K i), c i⁆ = 1
      rw [map_commutatorElement]
      simp
    have hdne : d ≠ 1 := by
      intro hdone
      have heq : SemidirectProduct.inl n * c i = c i * SemidirectProduct.inl n :=
        commutatorElement_eq_one_iff_mul_comm.mp hdone
      have hcent : c i ∈ Subgroup.centralizer
          ({SemidirectProduct.inl n} : Set (N i ⋊[phi i] K i)) :=
        Subgroup.mem_centralizer_singleton_iff.mpr heq.symm
      rw [centralizer_inl_eq_ker (phi i) (hfaithful i) (hprime i) n hn] at hcent
      exact hcright i hcent
    have hdS : d ∈ S := by
      change Pi.mulSingle i d ∈ C
      have heq : (Pi.mulSingle i d : G) =
          ⁅(Pi.mulSingle i (SemidirectProduct.inl n : N i ⋊[phi i] K i) : G), c⁆ := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [d, commutatorElement_def]
        · simp [commutatorElement_def, Pi.mulSingle, hji]
      rw [heq]
      exact (Subgroup.commutator_le_right (⊤ : Subgroup G) C)
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hc)
    have hne : U ⊓ S ≠ ⊥ := by
      intro hbot
      have hmem : d ∈ U ⊓ S := ⟨hdU, hdS⟩
      rw [hbot] at hmem
      exact hdne (Subgroup.mem_bot.mp hmem)
    have heq : U ⊓ S = U := ProductSurjectivity.eq_of_le_prime_card U (U ⊓ S)
      (hUcard.symm ▸ hprime i) inf_le_left hne
    exact heq.symm.trans_le inf_le_right
  have hker : f.ker ≤ C := by
    intro x hx
    apply Subgroup.pi_mem_of_mulSingle_mem x
    intro i
    apply htranslations i
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact congrFun hx i
  have hmap : C.map f = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact Subgroup.zpowers_le.mpr (Subgroup.mem_map.mpr ⟨c, hc, rfl⟩)
  have heq := congrArg (Subgroup.comap f) hmap
  rw [Subgroup.comap_map_eq, Subgroup.comap_top, sup_eq_left.mpr hker] at heq
  exact heq

/-- In particular a generator of the canonical complement normally
generates the whole product. -/
theorem canonical_generator_normalClosure {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (b : ∀ i, Multiplicative (ZMod (q i ^ a i))) (hb : Subgroup.zpowers b = ⊤) :
    Subgroup.normalClosure ({productInr phi b} :
      Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  letI : ∀ i, Nontrivial (Multiplicative (ZMod (q i ^ a i))) := fun i =>
    Finite.one_lt_card_iff_nontrivial.mp (by
      change 1 < Nat.card (ZMod (q i ^ a i))
      rw [Nat.card_zmod]
      exact one_lt_pow₀ (hq i).one_lt (ne_of_gt (ha i)))
  apply normalClosure_eq_top_of_projection_generator phi hfaithful
  · intro i
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  · exact hb

end Huppert.ProductFrobenius
