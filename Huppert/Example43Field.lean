import Huppert.Example43Class
import Huppert.SemilinearAction
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Example 4.3 over the field with 125 elements

The complement is the actual semilinear group. Frobenius acts by squaring
on the cyclic group of order seven, written multiplicatively. We determine
the stabilizer and fixed points used in the class-size computation.
-/

noncomputable section
namespace Huppert.Example43

open SemilinearAction SemidirectProduct SemidirectPartition

scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev k := ZMod 5
abbrev E := GaloisField 5 3
abbrev A := E ≃ₐ[k] E
abbrev V := Multiplicative E
abbrev T := Multiplicative (ZMod 7)
abbrev H := GroupModel k E

instance : Finite H := Finite.of_equiv (Eˣ × A) (SemidirectProduct.equivProd).symm

def frob : A := FiniteField.frobeniusAlgEquivOfAlgebraic k E

theorem frob_order : orderOf frob = 3 :=
  (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k E).trans
    (GaloisField.finrank 5 (by decide))

theorem frob_generates (s : A) : s ∈ Subgroup.zpowers frob := by
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).2 s
  rw [← hn]
  exact Subgroup.npow_mem_zpowers frob n

theorem card_E : Nat.card E = 125 := GaloisField.card 5 3 (by decide)
theorem card_V : Nat.card V = 125 := (Nat.card_congr Multiplicative.toAdd).trans card_E
theorem card_T : Nat.card T = 7 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 7)

theorem card_H : Nat.card H = 124 * 3 := by
  have h : Nat.card A = 3 :=
    (IsGalois.card_aut_eq_finrank k E).trans (GaloisField.finrank 5 (by decide))
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_units, card_E, h]

def dbl : MulAut T :=
  AddEquiv.toMultiplicative
    (Units.mulLeftLinearEquiv (ZMod 7) (ZMod 7)
      (Units.mk0 (2 : ZMod 7) (by decide))).toAddEquiv

theorem dbl_apply (x : T) : (dbl x).toAdd = 2 * x.toAdd := rfl

theorem dbl_order : orderOf dbl ∣ orderOf frob := by
  rw [frob_order, orderOf_dvd_iff_pow_eq_one]
  ext x
  apply Multiplicative.toAdd.injective
  rw [pow_succ, sq, MulAut.mul_apply, MulAut.mul_apply, dbl_apply, dbl_apply,
    dbl_apply, ← mul_assoc, ← mul_assoc,
    show (2 : ZMod 7) * 2 * 2 = 1 by decide, one_mul, MulAut.one_apply]

def onT : A →* MulAut T := monoidHomOfForallMemZpowers frob_generates dbl_order

theorem onT_frob : onT frob = dbl :=
  monoidHomOfForallMemZpowers_apply_gen frob_generates dbl_order

def onV : H →* MulAut V where
  toFun h := AddEquiv.toMultiplicative (linearAction k E h).toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def action : H →* MulAut (V × T) where
  toFun h := (onV h).prodCongr (onT h.right)
  map_one' := by rw [map_one, one_right, map_one]; rfl
  map_mul' g h := by rw [map_mul, mul_right, map_mul]; rfl

abbrev G := (V × T) ⋊[action] H
abbrev X := V ⋊[onV] H
def a : H := inr frob
def w : V := Multiplicative.ofAdd 1
def g₀ : G := inl (w, (1 : T)) * inr a

theorem a_order : orderOf a = 3 := by
  unfold a
  rw [orderOf_injective inr inr_injective, frob_order]

theorem stabilizer_V : complementCentralizer onV w = Subgroup.zpowers a := by
  ext h
  rw [mem_complementCentralizer_iff]
  have hfix : onV h w = w ↔ h.left = 1 := by
    rw [← Multiplicative.toAdd.injective.eq_iff]
    change (h.left : E) * h.right 1 = 1 ↔ _
    rw [map_one, mul_one]
    exact ⟨fun he => Units.ext he, fun he => congrArg Units.val he⟩
  rw [hfix]
  constructor
  · intro h1
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (frob_generates h.right)
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
    unfold a
    rw [← map_zpow, hn]
    exact SemidirectProduct.ext h1.symm rfl
  · intro hh
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    unfold a
    rw [← map_zpow, left_inr]

theorem stabilizer : complementCentralizer action (w, 1) = Subgroup.zpowers a := by
  rw [← stabilizer_V]
  ext h
  rw [mem_complementCentralizer_iff, mem_complementCentralizer_iff]
  change (onV h w, onT h.right 1) = (w, 1) ↔ _
  rw [map_one, Prod.mk.injEq]
  exact and_iff_left rfl

theorem fixed_frob (v : E) :
    frob v = v ↔ v ∈ Set.range (algebraMap k E) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · intro h s
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).2 s
    have hp : ∀ i : ℕ, (frob ^ i) v = v := by
      intro i
      induction i with
      | zero => rw [pow_zero]; rfl
      | succ i hi =>
        rw [pow_succ]
        change (frob ^ i) (frob v) = v
        rw [h, hi]
    rw [← hn]
    exact hp n
  · exact fun h => h frob

theorem fixed_dbl (t : T) : dbl t = t ↔ t = 1 := by
  rw [← Multiplicative.toAdd.injective.eq_iff, dbl_apply, two_mul]
  change t.toAdd + t.toAdd = t.toAdd ↔ t = 1
  rw [add_eq_right]
  exact Multiplicative.toAdd.injective.eq_iff

theorem fixed_action (n : V × T) :
    action a n = n ↔ n.1.toAdd ∈ Set.range (algebraMap k E) ∧ n.2 = 1 := by
  change (onV a n.1, onT frob n.2) = (n.1, n.2) ↔ _
  rw [Prod.mk.injEq, onT_frob, fixed_dbl, ← fixed_frob]
  rw [← Multiplicative.toAdd.injective.eq_iff (a := onV a n.1)]
  change 1 * frob n.1.toAdd = n.1.toAdd ∧ n.2 = 1 ↔ _
  rw [one_mul]

theorem card_fixed : Nat.card {n : V × T // action a n = n} = 5 := by
  let e : k → {n : V × T // action a n = n} := fun u =>
    ⟨(Multiplicative.ofAdd (algebraMap k E u), 1), (fixed_action _).mpr ⟨⟨u,rfl⟩,rfl⟩⟩
  have hinj : Function.Injective e := by
    intro i j hij
    exact (algebraMap k E).injective
      (congrArg (fun z : {n : V × T // action a n = n} => z.val.1.toAdd) hij)
  have hsurj : Function.Surjective e := by
    intro n
    obtain ⟨⟨u, hu⟩, ht⟩ := (fixed_action n.val).mp n.property
    exact ⟨u, Subtype.ext (Prod.ext (congrArg Multiplicative.ofAdd hu) ht.symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩).symm).trans (Nat.card_zmod 5)

theorem classSize_g₀ : Nat.card (Subgroup.centralizer ({g₀} : Set G)) = 15 ∧
    classSize g₀ = 21700 ∧ 7 ∣ classSize g₀ := by
  exact classSize_wa action (w,1) a (by rw [Nat.card_prod, card_V, card_T])
    card_H a_order stabilizer card_fixed

theorem quotient_class :
    classSize (inl w : X) = 124 ∧ ({2, 3} : Finset ℕ) \ primeSupport (inl w : X) = {3} :=
  classSize_w onV w a card_H a_order stabilizer_V

theorem quotient_order : Nat.card X = 46500 ∧ ¬ 7 ∣ Nat.card X ∧
    ∀ x : X, ¬ 7 ∣ classSize x :=
  quotient_avoids_seven onV card_V card_H

/-- Forget the C₇ coordinate, keeping both the vector and its complement. -/
def projection : G →* X where
  toFun g := ⟨g.left.1, g.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem projection_surjective : Function.Surjective projection :=
  fun x => ⟨⟨(x.left, 1), x.right⟩, rfl⟩

theorem projection_ker (g : G) : g ∈ projection.ker ↔
    ∃ t : T, g = inl ((1 : V), t) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hv : g.left.1 = 1 := congrArg SemidirectProduct.left h
    have hh : g.right = 1 := congrArg SemidirectProduct.right h
    exact ⟨g.left.2, SemidirectProduct.ext (Prod.ext hv rfl) hh⟩
  · rintro ⟨t,rfl⟩
    rfl

def quotientEquiv : (G ⧸ projection.ker) ≃* X :=
  QuotientGroup.quotientKerEquivOfSurjective projection projection_surjective

/-- The extra prime occurs in the class of the specified lift, despite being
absent from the order of the quotient. -/
theorem example43 :
    Nat.card G = 325500 ∧ Nat.card (G ⧸ projection.ker) = 46500 ∧
    ¬ 7 ∣ Nat.card (G ⧸ projection.ker) ∧ classSize g₀ = 21700 ∧
    7 ∣ classSize g₀ ∧ ¬ 7 ∣ classSize (projection g₀) := by
  rw [Nat.card_congr quotientEquiv.toEquiv]
  refine ⟨?_, quotient_order.1, quotient_order.2.1, classSize_g₀.2.1,
    classSize_g₀.2.2, quotient_order.2.2 _⟩
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_prod,
    card_V, card_T, card_H]

end Huppert.Example43
end
