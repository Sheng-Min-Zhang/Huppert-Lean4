import Huppert.AffineDichotomy
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The explicit affine semidirect-product quotient

Coordinates send an actual affine permutation to its displacement at zero
and its multiplier. If a subgroup contains all translations, these
coordinates give an isomorphism onto the semidirect product of the
translation group and the actual multiplier image. Over a prime field,
the previously proved nontrivial-kernel criterion supplies all translations.

No semidirect-product decomposition is assumed. The cyclic form of the
complement is obtained afterwards by transporting the proved action along
the cyclic-group isomorphism from mathlib.
-/

namespace Huppert.AffineSemidirect

open AffineDichotomy

variable {R : Type*} [CommRing R]

/-- Multiplication by a unit, viewed as an automorphism of the additive
group written with multiplicative notation. -/
def scalarAut (d : Rˣ) : MulAut (Multiplicative R) where
  toFun x := Multiplicative.ofAdd ((d : R) * x.toAdd)
  invFun x := Multiplicative.ofAdd (((d⁻¹ : Rˣ) : R) * x.toAdd)
  left_inv x := by
    change Multiplicative.ofAdd (((d⁻¹ : Rˣ) : R) * ((d : R) * x.toAdd)) = x
    simp
  right_inv x := by
    change Multiplicative.ofAdd ((d : R) * (((d⁻¹ : Rˣ) : R) * x.toAdd)) = x
    simp
  map_mul' x y := by
    change Multiplicative.ofAdd ((d : R) * (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd ((d : R) * x.toAdd + (d : R) * y.toAdd)
    rw [mul_add]

/-- The scalar representation of the unit group. -/
def scalarAction : Rˣ →* MulAut (Multiplicative R) where
  toFun := scalarAut
  map_one' := by
    ext x
    change Multiplicative.ofAdd ((1 : R) * x.toAdd) = x
    simp
  map_mul' d e := by
    ext x
    change Multiplicative.ofAdd (((d * e : Rˣ) : R) * x.toAdd) =
      Multiplicative.ofAdd ((d : R) * ((e : R) * x.toAdd))
    simp only [Units.val_mul, mul_assoc]

/-- The action of the actual multiplier image on translations. -/
noncomputable def multiplierAction (L : Subgroup (affineGroup R)) :
    (multiplierOn L).range →* MulAut (Multiplicative R) :=
  scalarAction.comp (multiplierOn L).range.subtype

/-- The multiplier action is faithful: evaluating at the translation by
one recovers the multiplier. -/
theorem multiplierAction_injective (L : Subgroup (affineGroup R)) :
    Function.Injective (multiplierAction L) := by
  intro d e h
  apply Subtype.ext
  apply Units.ext
  have heq := congrArg
    (fun f : MulAut (Multiplicative R) => (f (Multiplicative.ofAdd (1 : R))).toAdd) h
  change ((d : Rˣ) : R) * 1 = ((e : Rˣ) : R) * 1 at heq
  simpa only [mul_one] using heq

/-- The target uses the actual multiplier image, not an abstract group
postulated to be isomorphic to it. -/
abbrev AffineProduct (L : Subgroup (affineGroup R)) :=
  Multiplicative R ⋊[multiplierAction L] (multiplierOn L).range

/-- Coordinates on an actual affine subgroup. -/
noncomputable def coordinates (L : Subgroup (affineGroup R)) : L →* AffineProduct L where
  toFun a := ⟨Multiplicative.ofAdd (((a : affineGroup R) : Equiv.Perm R) 0),
    (multiplierOn L).rangeRestrict a⟩
  map_one' := by
    apply SemidirectProduct.ext
    · rfl
    · exact (multiplierOn L).rangeRestrict.map_one
  map_mul' a b := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd
        (((a : affineGroup R) : Equiv.Perm R) (((b : affineGroup R) : Equiv.Perm R) 0)) =
        Multiplicative.ofAdd ((((a : affineGroup R) : Equiv.Perm R) 0) +
          (multiplier (a : affineGroup R) : R) * (((b : affineGroup R) : Equiv.Perm R) 0))
      rw [formula]
      congr 1
      exact add_comm _ _
    · exact (multiplierOn L).rangeRestrict.map_mul a b

theorem coordinates_injective (L : Subgroup (affineGroup R)) :
    Function.Injective (coordinates L) := by
  intro a b hab
  have hzero : (((a : affineGroup R) : Equiv.Perm R) 0) =
      (((b : affineGroup R) : Equiv.Perm R) 0) :=
    congrArg (fun x : AffineProduct L => x.left.toAdd) hab
  have hmult : multiplier (a : affineGroup R) = multiplier (b : affineGroup R) :=
    congrArg (fun x : AffineProduct L => (x.right : Rˣ)) hab
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro y
  calc
    ((a : affineGroup R) : Equiv.Perm R) y =
        (multiplier (a : affineGroup R) : R) * y +
          (((a : affineGroup R) : Equiv.Perm R) 0) := formula _ _
    _ = (multiplier (b : affineGroup R) : R) * y +
          (((b : affineGroup R) : Equiv.Perm R) 0) := by rw [hzero, hmult]
    _ = ((b : affineGroup R) : Equiv.Perm R) y := (formula _ _).symm

/-- Translating an element changes its displacement arbitrarily while
preserving its multiplier, proving coordinate surjectivity. -/
theorem coordinates_surjective (L : Subgroup (affineGroup R))
    (htrans : ∀ c : R, translation c ∈ L) : Function.Surjective (coordinates L) := by
  rintro ⟨c, d⟩
  obtain ⟨a, ha⟩ := d.property
  let t := c.toAdd - (((a : affineGroup R) : Equiv.Perm R) 0)
  let k : L := ⟨translation t * (a : affineGroup R), L.mul_mem (htrans t) a.property⟩
  refine ⟨k, ?_⟩
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd
      ((((a : affineGroup R) : Equiv.Perm R) 0) +
        (c.toAdd - (((a : affineGroup R) : Equiv.Perm R) 0))) = c
    have heq : (((a : affineGroup R) : Equiv.Perm R) 0) +
        (c.toAdd - (((a : affineGroup R) : Equiv.Perm R) 0)) = c.toAdd := by ring
    exact congrArg Multiplicative.ofAdd heq
  · apply Subtype.ext
    change multiplier (translation t * (a : affineGroup R)) = (d : Rˣ)
    rw [map_mul, multiplier_translation, one_mul]
    exact ha

/-- The explicit internal semidirect-product decomposition, with no field
assumption beyond the availability of all translations. -/
noncomputable def equivOfAllTranslations (L : Subgroup (affineGroup R))
    (htrans : ∀ c : R, translation c ∈ L) : L ≃* AffineProduct L :=
  MulEquiv.ofBijective (coordinates L)
    ⟨coordinates_injective L, coordinates_surjective L htrans⟩

/-- Over a prime field, a nontrivial multiplier kernel implies the actual
semidirect-product isomorphism required in the manuscript. -/
noncomputable def equivOfNontrivialKernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥) :
    L ≃* AffineProduct L :=
  equivOfAllTranslations L (all_translations_of_nontrivial_kernel hell L hker)

/-- The original group maps onto the explicit semidirect product of its
affine image. -/
noncomputable def epimorphism {H : Type*} [Group H] {ell : ℕ} (hell : ell.Prime)
    (phi : H →* affineGroup (ZMod ell)) (hker : (multiplierOn phi.range).ker ≠ ⊥) :
    H →* AffineProduct phi.range :=
  (equivOfNontrivialKernel hell phi.range hker).toMonoidHom.comp phi.rangeRestrict

theorem epimorphism_surjective {H : Type*} [Group H] {ell : ℕ} (hell : ell.Prime)
    (phi : H →* affineGroup (ZMod ell)) (hker : (multiplierOn phi.range).ker ≠ ⊥) :
    Function.Surjective (epimorphism hell phi hker) :=
  (equivOfNontrivialKernel hell phi.range hker).surjective.comp phi.rangeRestrict_surjective

/-- Identification of a cyclic multiplier image with C_(q^a). -/
noncomputable def cyclicComplementEquiv (L : Subgroup (affineGroup R))
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    Multiplicative (ZMod (q ^ a)) ≃* (multiplierOn L).range := by
  rw [← horder]
  exact zmodCyclicMulEquiv (inferInstance : IsCyclic (multiplierOn L).range)

/-- The faithful action after naming the cyclic complement C_(q^a). -/
noncomputable def primePowerAction (L : Subgroup (affineGroup R))
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative R) :=
  (multiplierAction L).comp (cyclicComplementEquiv L q a horder).toMonoidHom

theorem primePowerAction_injective (L : Subgroup (affineGroup R))
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    Function.Injective (primePowerAction L q a horder) :=
  (multiplierAction_injective L).comp (cyclicComplementEquiv L q a horder).injective

/-- Changing only the name of the cyclic complement preserves the proved
semidirect product and its action. -/
noncomputable def cyclicProductEquiv (L : Subgroup (affineGroup R))
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    (Multiplicative R ⋊[primePowerAction L q a horder] Multiplicative (ZMod (q ^ a))) ≃*
      AffineProduct L :=
  SemidirectProduct.congr (MulEquiv.refl _) (cyclicComplementEquiv L q a horder)
    (by intro d; ext c; rfl)

/-- The source's concrete C_ell semidirect C_(q^a), with faithful action. -/
noncomputable def cyclicEquivOfNontrivialKernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥)
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    L ≃* (Multiplicative (ZMod ell) ⋊[primePowerAction L q a horder]
      Multiplicative (ZMod (q ^ a))) :=
  (equivOfNontrivialKernel hell L hker).trans (cyclicProductEquiv L q a horder).symm

theorem card_of_nontrivial_kernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥)
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a) :
    Nat.card L = ell * q ^ a := by
  rw [Nat.card_congr (equivOfNontrivialKernel hell L hker).toEquiv,
    SemidirectProduct.card, horder]
  change Nat.card (ZMod ell) * q ^ a = ell * q ^ a
  rw [Nat.card_zmod]

/-- The epimorphism in precisely the cyclic-factor notation of the
manuscript. Its action is proved faithful by `primePowerAction_injective`. -/
noncomputable def cyclicEpimorphism {H : Type*} [Group H] {ell : ℕ} (hell : ell.Prime)
    (phi : H →* affineGroup (ZMod ell)) (hker : (multiplierOn phi.range).ker ≠ ⊥)
    (q a : ℕ) (horder : Nat.card (multiplierOn phi.range).range = q ^ a)
    [IsCyclic (multiplierOn phi.range).range] :
    H →* (Multiplicative (ZMod ell) ⋊[primePowerAction phi.range q a horder]
      Multiplicative (ZMod (q ^ a))) :=
  (cyclicEquivOfNontrivialKernel hell phi.range hker q a horder).toMonoidHom.comp
    phi.rangeRestrict

theorem cyclicEpimorphism_surjective {H : Type*} [Group H] {ell : ℕ} (hell : ell.Prime)
    (phi : H →* affineGroup (ZMod ell)) (hker : (multiplierOn phi.range).ker ≠ ⊥)
    (q a : ℕ) (horder : Nat.card (multiplierOn phi.range).range = q ^ a)
    [IsCyclic (multiplierOn phi.range).range] :
    Function.Surjective (cyclicEpimorphism hell phi hker q a horder) :=
  (cyclicEquivOfNontrivialKernel hell phi.range hker q a horder).surjective.comp
    phi.rangeRestrict_surjective

end Huppert.AffineSemidirect
