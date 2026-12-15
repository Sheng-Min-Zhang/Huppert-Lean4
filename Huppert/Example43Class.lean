import Huppert.CommutingProductSupport
import Huppert.SemidirectPartitionCentralizer
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Example 4.3: the class of the commuting product

Here N represents the additive group V × T in multiplicative notation.
The stabilizer and fixed-point data are hypotheses on the action. We
derive the centralizer and the class size, without enumerating elements.
-/

namespace Huppert.Example43

open SemidirectPartition

variable {N H : Type*} [CommGroup N] [Group H]

/-- In the example the centralizer consists exactly of pairs whose first
coordinate is fixed by a and whose second belongs to the cyclic group of a. -/
theorem mem_centralizer_wa [Finite N] [Finite H]
    (φ : H →* MulAut N) (w : N) (a : H)
    (hstab : complementCentralizer φ w = Subgroup.zpowers a)
    (hcop : (orderOf w).Coprime (orderOf a)) (g : N ⋊[φ] H) :
    g ∈ Subgroup.centralizer
      ({SemidirectProduct.inl w * SemidirectProduct.inr a} : Set (N ⋊[φ] H)) ↔
      φ a g.left = g.left ∧ g.right ∈ Subgroup.zpowers a := by
  letI : Finite (N ⋊[φ] H) :=
    Finite.of_equiv (N × H) (SemidirectProduct.equivProd (φ := φ)).symm
  let W : N ⋊[φ] H := SemidirectProduct.inl w
  let A : N ⋊[φ] H := SemidirectProduct.inr a
  have hmem : a ∈ complementCentralizer φ w := hstab.symm ▸ Subgroup.mem_zpowers a
  have hc : Commute A W := Subgroup.mem_centralizer_singleton_iff.mp
    (show A ∈ Subgroup.centralizer ({W} : Set (N ⋊[φ] H)) from hmem)
  have horders : (orderOf W).Coprime (orderOf A) := by
    unfold W A
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
        orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    exact hcop
  have hW : g ∈ Subgroup.centralizer ({W} : Set (N ⋊[φ] H)) ↔
      g.right ∈ Subgroup.zpowers a := by
    unfold W
    rw [centralizer_inl_eq_comap, hstab]
    rfl
  constructor
  · intro hg
    obtain ⟨e, _, he⟩ := exists_pos_pow_mul_eq_left W A hc.symm horders
    obtain ⟨f, _, hf⟩ := exists_pos_pow_mul_eq_left A W hc horders.symm
    rw [hc.eq] at hf
    have hgW := centralizer_le_centralizer_pow (W * A) e hg
    have hgA := centralizer_le_centralizer_pow (W * A) f hg
    rw [he] at hgW
    rw [hf] at hgA
    refine ⟨?_, hW.mp hgW⟩
    have h := congrArg SemidirectProduct.left (Subgroup.mem_centralizer_singleton_iff.mp hgA)
    simpa only [A, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, mul_one, one_mul] using h.symm
  · rintro ⟨hfix, hpow⟩
    have hcentral : Subgroup.zpowers a ≤ Subgroup.centralizer ({a} : Set H) :=
      Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have hgA : Commute g A := by
      apply (commute_iff_eq _ _).mpr
      apply SemidirectProduct.ext
      · simp only [A, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
          SemidirectProduct.right_inr, map_one, mul_one, one_mul, hfix]
      · exact Subgroup.mem_centralizer_singleton_iff.mp (hcentral hpow)
    have hgW : Commute g W := Subgroup.mem_centralizer_singleton_iff.mp (hW.mpr hpow)
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hgW.mul_right hgA).eq

/-- With the orders and fixed-point data of the example, the class of wa
has size 21700 and is divisible by 7. -/
theorem classSize_wa [Finite N] [Finite H]
    (φ : H →* MulAut N) (w : N) (a : H)
    (hN : Nat.card N = 125 * 7) (hH : Nat.card H = 124 * 3)
    (ha : orderOf a = 3) (hstab : complementCentralizer φ w = Subgroup.zpowers a)
    (hfix : Nat.card {n : N // φ a n = n} = 5) :
    let g : N ⋊[φ] H := SemidirectProduct.inl w * SemidirectProduct.inr a
    Nat.card (Subgroup.centralizer ({g} : Set (N ⋊[φ] H))) = 15 ∧
    classSize g = 21700 ∧ 7 ∣ classSize g := by
  intro g
  have hcop : (orderOf w).Coprime (orderOf a) := by
    apply Nat.Coprime.coprime_dvd_left (orderOf_dvd_natCard w)
    rw [ha, hN]
    decide
  let C := Subgroup.centralizer ({g} : Set (N ⋊[φ] H))
  have hmem := mem_centralizer_wa φ w a hstab hcop
  let e : C ≃ {n : N // φ a n = n} × ↥(Subgroup.zpowers a) :=
    { toFun := fun z => (⟨z.val.left, ((hmem z.val).mp z.property).1⟩,
          ⟨z.val.right, ((hmem z.val).mp z.property).2⟩)
      invFun := fun z => ⟨⟨z.1.val, z.2.val⟩, (hmem _).mpr ⟨z.1.property, z.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hC : Nat.card C = 15 := by
    rw [Nat.card_congr e, Nat.card_prod, hfix, Nat.card_zpowers, ha]
  have hindex : classSize g * Nat.card C = Nat.card (N ⋊[φ] H) := C.index_mul_card
  rw [hC, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hN, hH] at hindex
  have hclass : classSize g = 21700 := by omega
  exact ⟨hC, hclass, by rw [hclass]; decide⟩

/-- The orbit of w in the quotient has size 124, leaving just 3 from
the two primes in τ. This calculation requires only the stabilizer in H. -/
theorem classSize_w (φ : H →* MulAut N) (w : N) (a : H)
    (hH : Nat.card H = 124 * 3) (ha : orderOf a = 3)
    (hstab : complementCentralizer φ w = Subgroup.zpowers a) :
    let x : N ⋊[φ] H := SemidirectProduct.inl w
    classSize x = 124 ∧ ({2, 3} : Finset ℕ) \ primeSupport x = {3} := by
  intro x
  have hclass : classSize x = 124 := by
    unfold x
    rw [classSize_inl_eq_index, hstab]
    have h := (Subgroup.zpowers a).index_mul_card
    rw [Nat.card_zpowers, ha, hH] at h
    omega
  refine ⟨hclass, ?_⟩
  unfold primeSupport
  rw [hclass]
  have htwo : 2 ∈ (124 : ℕ).primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero (by decide : (124 : ℕ) ≠ 0)).mpr (by decide)
  have hthree : 3 ∉ (124 : ℕ).primeFactors := fun h =>
    (by decide : ¬ (3 : ℕ) ∣ 124) (Nat.dvd_of_mem_primeFactors h)
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hp, hn⟩
    · exact (hn htwo).elim
    · exact hp
  · rintro rfl
    exact ⟨Or.inr rfl, hthree⟩

/-- In the quotient V ⋊ H, the order and all conjugacy class sizes avoid 7. -/
theorem quotient_avoids_seven {V : Type*} [Group V] (ψ : H →* MulAut V)
    (hV : Nat.card V = 125) (hH : Nat.card H = 124 * 3) :
    Nat.card (V ⋊[ψ] H) = 46500 ∧ ¬ 7 ∣ Nat.card (V ⋊[ψ] H) ∧
    ∀ x : V ⋊[ψ] H, ¬ 7 ∣ classSize x := by
  have hX : Nat.card (V ⋊[ψ] H) = 46500 := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hV, hH]
  have hn : ¬ 7 ∣ Nat.card (V ⋊[ψ] H) := by rw [hX]; decide
  exact ⟨hX, hn, fun x hx => hn (hx.trans (classSize_dvd_card x))⟩

end Huppert.Example43
