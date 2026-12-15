import Huppert.AffineGroup
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The multiplier and translation kernel of an actual affine subgroup

The ambient group is `Huppert.affineGroup R`, a subgroup of `Equiv.Perm R`.
The multiplier is extracted from the affine formula and proved unique by
evaluation at 0 and 1. No abstract affine model is assumed in the results.
-/

namespace Huppert.AffineDichotomy

variable {R : Type*} [CommRing R]

/-- The unit in an affine permutation's formula. Its uniqueness is proved
below, so the arbitrary witness used here has no mathematical effect. -/
noncomputable def multiplierUnit (a : affineGroup R) : Rˣ :=
  Classical.choose a.property

theorem affine_formula (a : affineGroup R) (y : R) :
    (a : Equiv.Perm R) y = (multiplierUnit a : R) * y + (a : Equiv.Perm R) 0 := by
  obtain ⟨c, hc⟩ := Classical.choose_spec a.property
  change (a : Equiv.Perm R) y =
    ((Classical.choose a.property : Rˣ) : R) * y + (a : Equiv.Perm R) 0
  rw [hc y, hc 0]
  simp

theorem multiplierUnit_val (a : affineGroup R) :
    (multiplierUnit a : R) = (a : Equiv.Perm R) 1 - (a : Equiv.Perm R) 0 := by
  rw [affine_formula a 1]
  simp

/-- The actual affine multiplier homomorphism. -/
noncomputable def multiplier : affineGroup R →* Rˣ where
  toFun := multiplierUnit
  map_one' := by
    apply Units.ext
    rw [multiplierUnit_val]
    change (1 : R) - 0 = 1
    simp
  map_mul' a b := by
    apply Units.ext
    rw [multiplierUnit_val]
    change (a : Equiv.Perm R) ((b : Equiv.Perm R) 1) -
      (a : Equiv.Perm R) ((b : Equiv.Perm R) 0) =
      (multiplierUnit a : R) * (multiplierUnit b : R)
    rw [affine_formula a ((b : Equiv.Perm R) 1),
      affine_formula a ((b : Equiv.Perm R) 0), affine_formula b 1]
    ring

theorem formula (a : affineGroup R) (y : R) :
    (a : Equiv.Perm R) y = (multiplier a : R) * y + (a : Equiv.Perm R) 0 :=
  affine_formula a y

/-- Translation by c, as an actual affine permutation. -/
def translation (c : R) : affineGroup R :=
  ⟨{ toFun := fun y => y + c
     invFun := fun y => y - c
     left_inv := by intro y; simp
     right_inv := by intro y; simp },
   ⟨1, c, by intro y; simp⟩⟩

@[simp] theorem translation_apply (c y : R) :
    (translation c : Equiv.Perm R) y = y + c := rfl

@[simp] theorem translation_zero : translation (0 : R) = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro y
  simp

theorem translation_injective : Function.Injective (translation : R → affineGroup R) := by
  intro c d h
  have heq := congrArg (fun a : affineGroup R => (a : Equiv.Perm R) 0) h
  simpa using heq

/-- The additive translation group, written multiplicatively for the
subgroup and kernel API. -/
def translationHom : Multiplicative R →* affineGroup R where
  toFun := fun c => translation c.toAdd
  map_one' := translation_zero
  map_mul' c d := by
    apply Subtype.ext
    apply Equiv.ext
    intro y
    change y + (c.toAdd + d.toAdd) = (y + d.toAdd) + c.toAdd
    ring

@[simp] theorem multiplier_translation (c : R) : multiplier (translation c) = 1 := by
  apply Units.ext
  change (multiplierUnit (translation c) : R) = (1 : R)
  rw [multiplierUnit_val]
  simp

theorem eq_translation_of_multiplier_eq_one (a : affineGroup R)
    (ha : multiplier a = 1) : a = translation ((a : Equiv.Perm R) 0) := by
  apply Subtype.ext
  apply Equiv.ext
  intro y
  rw [formula a y]
  simp [ha]

theorem multiplier_eq_one_iff_translation (a : affineGroup R) :
    multiplier a = 1 ↔ ∃ c : R, a = translation c := by
  constructor
  · intro ha
    exact ⟨(a : Equiv.Perm R) 0, eq_translation_of_multiplier_eq_one a ha⟩
  · rintro ⟨c, rfl⟩
    exact multiplier_translation c

/-- The kernel is exactly the concrete translation group. -/
theorem multiplier_ker : (multiplier (R := R)).ker = (translationHom (R := R)).range := by
  ext a
  constructor
  · intro ha
    obtain ⟨c, rfl⟩ := (multiplier_eq_one_iff_translation a).mp ha
    exact ⟨Multiplicative.ofAdd c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact multiplier_translation c.toAdd

/-- The multiplier map on a given affine subgroup. -/
noncomputable def multiplierOn (L : Subgroup (affineGroup R)) : L →* Rˣ :=
  (multiplier (R := R)).restrict L

/-- The translations which lie in L, identified with their displacement. -/
def translationPart (L : Subgroup (affineGroup R)) : Subgroup (Multiplicative R) :=
  L.comap translationHom

theorem translationPart_eq_bot_iff (L : Subgroup (affineGroup R)) :
    translationPart L = ⊥ ↔ (multiplierOn L).ker = ⊥ := by
  constructor
  · intro hpart
    apply bot_unique
    intro a ha
    have heq := eq_translation_of_multiplier_eq_one (a : affineGroup R) ha
    have hmem : Multiplicative.ofAdd (((a : affineGroup R) : Equiv.Perm R) 0) ∈
        translationPart L := by
      change translation (((a : affineGroup R) : Equiv.Perm R) 0) ∈ L
      rw [← heq]
      exact a.property
    rw [hpart] at hmem
    have hzero : (((a : affineGroup R) : Equiv.Perm R) 0) = 0 :=
      congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    simpa [hzero] using heq
  · intro hker
    apply bot_unique
    intro c hc
    have hmem : (⟨translation c.toAdd, hc⟩ : L) ∈ (multiplierOn L).ker :=
      multiplier_translation c.toAdd
    rw [hker] at hmem
    have heq : translation c.toAdd = (1 : affineGroup R) :=
      congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
    have hzero : c.toAdd = 0 := translation_injective (heq.trans translation_zero.symm)
    exact Subgroup.mem_bot.mpr (congrArg Multiplicative.ofAdd hzero)

theorem translation_mem_of_translationPart_eq_top
    (L : Subgroup (affineGroup R)) (htop : translationPart L = ⊤) (c : R) :
    translation c ∈ L := by
  have hmem : Multiplicative.ofAdd c ∈ translationPart L := by
    rw [htop]
    exact Subgroup.mem_top _
  exact hmem

theorem orbit_eq_univ_of_all_translations (L : Subgroup (affineGroup R))
    (htrans : ∀ c : R, translation c ∈ L) (y : R) :
    MulAction.orbit L y = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  refine ⟨⟨translation (z - y), htrans (z - y)⟩, ?_⟩
  change y + (z - y) = z
  ring

/-- Over a prime field, a nontrivial multiplier kernel forces all
translations to belong to L. This uses the prime-order subgroup theorem,
not a case enumeration. -/
theorem all_translations_of_nontrivial_kernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥) :
    ∀ c : ZMod ell, translation c ∈ L := by
  letI : Fact (Nat.card (Multiplicative (ZMod ell))).Prime :=
    ⟨by change (Nat.card (ZMod ell)).Prime; simpa only [Nat.card_zmod] using hell⟩
  have hpart : translationPart L ≠ ⊥ :=
    fun h => hker ((translationPart_eq_bot_iff L).mp h)
  have htop : translationPart L = ⊤ :=
    (translationPart L).eq_bot_or_eq_top_of_prime_card.resolve_left hpart
  exact translation_mem_of_translationPart_eq_top L htop

/-- The nontrivial-kernel branch has every orbit of length ell. -/
theorem orbit_card_of_nontrivial_kernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥)
    (y : ZMod ell) : (MulAction.orbit L y).ncard = ell := by
  rw [orbit_eq_univ_of_all_translations L
    (all_translations_of_nontrivial_kernel hell L hker), Set.ncard_univ, Nat.card_zmod]

theorem stabilizer_index_of_nontrivial_kernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥)
    (y : ZMod ell) : (MulAction.stabilizer L y).index = ell := by
  rw [MulAction.index_stabilizer]
  exact orbit_card_of_nontrivial_kernel hell L hker y

/-- Trivial kernel identifies L with its actual multiplier image. -/
noncomputable def multiplierEquivRange (L : Subgroup (affineGroup R))
    (hker : (multiplierOn L).ker = ⊥) : L ≃* (multiplierOn L).range :=
  MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff (multiplierOn L)).mp hker)

theorem card_eq_multiplier_range (L : Subgroup (affineGroup R))
    (hker : (multiplierOn L).ker = ⊥) :
    Nat.card L = Nat.card (multiplierOn L).range :=
  Nat.card_congr (multiplierEquivRange L hker).toEquiv

theorem isCyclic_of_trivial_kernel (L : Subgroup (affineGroup R))
    (hker : (multiplierOn L).ker = ⊥) [IsCyclic (multiplierOn L).range] : IsCyclic L :=
  isCyclic_of_injective (multiplierEquivRange L hker).toMonoidHom
    (multiplierEquivRange L hker).injective

end Huppert.AffineDichotomy
