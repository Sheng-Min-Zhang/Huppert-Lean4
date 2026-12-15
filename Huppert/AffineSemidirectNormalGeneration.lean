import Huppert.AffineSemidirect
import Huppert.PrimeNormalGeneration

/-!
# Sylow normal generation in the affine semidirect-product factors

The Sylow subgroup projects onto the p-group complement, so it and the
normal prime-order translation group generate the product. A faithful
nontrivial action makes their commutator nontrivial. The prime-order
normal-factor theorem then gives full normal closure.
-/

namespace Huppert.AffineSemidirect

open AffineDichotomy

section General

variable {N K : Type*} [CommGroup N] [Group K] [Finite N] [Finite K] [Nontrivial K]

/-- Every Sylow q subgroup normally generates a faithful semidirect
product of a prime-order abelian group by a nontrivial q-group. -/
theorem sylow_normalClosure_eq_top (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    {q : ℕ} (hq : q.Prime) (hK : IsPGroup q K)
    (P : Sylow q (N ⋊[phi] K)) :
    Subgroup.normalClosure (P.toSubgroup : Set (N ⋊[phi] K)) = ⊤ := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Finite (N ⋊[phi] K) :=
    Finite.of_equiv (N × K) (SemidirectProduct.equivProd (φ := phi)).symm
  let f : (N ⋊[phi] K) →* K := SemidirectProduct.rightHom
  have hf : Function.Surjective f := SemidirectProduct.rightHom_surjective
  let U : Subgroup (N ⋊[phi] K) := (SemidirectProduct.inl : N →* N ⋊[phi] K).range
  have hUker : U = f.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  letI : U.Normal := by rw [hUker]; infer_instance
  have hUcard : Nat.card U = Nat.card N :=
    (Nat.card_congr (MonoidHom.ofInjective
      (SemidirectProduct.inl_injective (φ := phi))).toEquiv).symm
  have hUprime : (Nat.card U).Prime := hUcard.symm ▸ hprime
  have hPmap : P.toSubgroup.map f = ⊤ := by
    let Q : Sylow q K := P.mapSurjective hf
    exact (Q.is_maximal' (hK.to_subgroup ⊤) le_top).symm
  have hcover : U ⊔ P.toSubgroup = ⊤ := by
    have hc := congrArg (Subgroup.comap f) hPmap
    rw [Subgroup.comap_map_eq, Subgroup.comap_top] at hc
    rw [hUker, sup_comm]
    exact hc
  have hcomm : ⁅U, P.toSubgroup⁆ ≠ ⊥ := by
    intro hbot
    have hcentral : U ≤ Subgroup.centralizer (P.toSubgroup : Set (N ⋊[phi] K)) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot
    have hPker : P.toSubgroup ≤ f.ker := by
      intro g hg
      have hphi : phi (f g) = 1 := by
        apply MulEquiv.ext
        intro n
        change phi g.right n = n
        have hmem : (SemidirectProduct.inl n : N ⋊[phi] K) ∈ U := ⟨n, rfl⟩
        have heq : g * SemidirectProduct.inl n = SemidirectProduct.inl n * g :=
          hcentral hmem g hg
        have hleft : g.left * phi g.right n = n * g.left := by
          simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
            SemidirectProduct.right_inl, map_one, MulAut.one_apply] using
            congrArg SemidirectProduct.left heq
        exact mul_left_cancel (hleft.trans (mul_comm n g.left))
      apply hfaithful
      simpa only [map_one] using hphi
    obtain ⟨k, hk⟩ := exists_ne (1 : K)
    have hmem : k ∈ P.toSubgroup.map f := by rw [hPmap]; trivial
    obtain ⟨g, hg, hfg⟩ := Subgroup.mem_map.mp hmem
    exact hk (hfg.symm.trans (hPker hg))
  exact ProductSurjectivity.normalClosure_eq_top_of_prime_normal_factor
    U P.toSubgroup hUprime hcover hcomm

end General

/-- The actual multiplier-image target of `epimorphism` satisfies the
normal-generation hypothesis needed by `ProductSurjectivity`. -/
theorem affineProduct_sylow_normalClosure_eq_top {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) {q : ℕ} (hq : q.Prime) (a : ℕ)
    (horder : Nat.card (multiplierOn L).range = q ^ a) (hpos : 1 < q ^ a)
    (P : Sylow q (AffineProduct L)) :
    Subgroup.normalClosure (P.toSubgroup : Set (AffineProduct L)) = ⊤ := by
  letI : Fact ell.Prime := ⟨hell⟩
  letI : Fact q.Prime := ⟨hq⟩
  letI : Nontrivial (multiplierOn L).range :=
    Finite.one_lt_card_iff_nontrivial.mp (horder.symm ▸ hpos)
  apply sylow_normalClosure_eq_top (multiplierAction L) (multiplierAction_injective L)
  · change (Nat.card (ZMod ell)).Prime
    simpa only [Nat.card_zmod] using hell
  · exact hq
  · exact IsPGroup.of_card horder

/-- The cyclic-factor target of `cyclicEpimorphism` also satisfies the
same normal-generation condition, for every Sylow q subgroup. -/
theorem cyclicProduct_sylow_normalClosure_eq_top {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) {q : ℕ} (hq : q.Prime) (a : ℕ)
    (horder : Nat.card (multiplierOn L).range = q ^ a) (hpos : 1 < q ^ a)
    [IsCyclic (multiplierOn L).range]
    (P : Sylow q (Multiplicative (ZMod ell) ⋊[primePowerAction L q a horder]
      Multiplicative (ZMod (q ^ a)))) :
    Subgroup.normalClosure (P.toSubgroup : Set
      (Multiplicative (ZMod ell) ⋊[primePowerAction L q a horder]
        Multiplicative (ZMod (q ^ a)))) = ⊤ := by
  letI : Fact ell.Prime := ⟨hell⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hcard : Nat.card (Multiplicative (ZMod (q ^ a))) = q ^ a := by
    change Nat.card (ZMod (q ^ a)) = q ^ a
    exact Nat.card_zmod _
  letI : NeZero (q ^ a) := ⟨ne_of_gt (lt_trans Nat.zero_lt_one hpos)⟩
  letI : Nontrivial (Multiplicative (ZMod (q ^ a))) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ hpos)
  apply sylow_normalClosure_eq_top (primePowerAction L q a horder)
    (primePowerAction_injective L q a horder)
  · change (Nat.card (ZMod ell)).Prime
    simpa only [Nat.card_zmod] using hell
  · exact hq
  · exact IsPGroup.of_card hcard

end Huppert.AffineSemidirect
