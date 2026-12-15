import Huppert.SemilinearActionResidue
import Huppert.SemilinearPrimePowerAffine
import Huppert.SemilinearTwoArithmetic
import Huppert.SemilinearTwoGalois
import Mathlib.GroupTheory.Sylow

/-!
# The two-primary residue action of an actual semilinear representation

An even-order Galois image contains the half-degree Frobenius. For an odd
base-field order that automorphism has nontrivial multiplier modulo the
maximal two-part of `|E|-1`. The actual affine image is a two-group, so every
Sylow two-subgroup maps onto that same image. A single residue is therefore
moved by every Sylow two-subgroup.
-/

namespace Huppert.SemilinearTwoAction

open SemilinearAction SemilinearActionResidue

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]

theorem field_card_eq_base_pow_degree :
    Nat.card E = Fintype.card K ^ Module.finrank K E := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]

theorem two_dvd_field_card_sub_one (hodd : Odd (Fintype.card K)) :
    2 ∣ Nat.card E - 1 := by
  have hfield : Odd (Nat.card E) := by
    rw [field_card_eq_base_pow_degree K E]
    exact hodd.pow
  obtain ⟨d, hd⟩ := hfield.exists_bit1
  rw [hd, Nat.add_sub_cancel]
  exact dvd_mul_right 2 d

theorem exists_maximal_residue_modulus (hodd : Odd (Fintype.card K)) :
    ∃ k : ℕ, 2 ^ (k + 1) ∣ Nat.card E - 1 ∧
      ¬ 2 ^ (k + 2) ∣ Nat.card E - 1 :=
  SemilinearTwoArithmetic.exists_maximal_two_power (Nat.card E - 1)
    (Nat.sub_pos_of_lt (Finite.one_lt_card (α := E))).ne'
    (two_dvd_field_card_sub_one K E hodd)

theorem half_frobenius_multiplier_ne_one (hodd : Odd (Fintype.card K))
    (heven : 2 ∣ Module.finrank K E) {k : ℕ}
    (hm : 2 ^ (k + 1) ∣ Nat.card E - 1)
    (hmax : ¬ 2 ^ (k + 2) ∣ Nat.card E - 1) :
    galoisMultiplier K E hm (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
      (Module.finrank K E / 2)) ≠ 1 := by
  intro h
  have hval := congrArg (fun u : (ZMod (2 ^ (k + 1)))ˣ =>
    (u : ZMod (2 ^ (k + 1)))) h
  rw [galoisMultiplier_frobenius_pow, Units.val_one] at hval
  obtain ⟨t, ht⟩ := heven
  have hhalf : Module.finrank K E / 2 = t := by omega
  rw [hhalf] at hval
  rw [field_card_eq_base_pow_degree K E, ht] at hmax
  exact SemilinearTwoArithmetic.half_power_ne_one_of_maximal
    (le_of_lt (Fintype.one_lt_card (α := K))) hodd hmax hval

variable {H : Type*} [Group H] (beta : H →* GroupModel K E)
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- The even Galois image supplies an actual group element with nontrivial
multiplier at the chosen maximal two-power modulus. -/
theorem exists_nontrivial_multiplier_on (hodd : Odd (Fintype.card K))
    {k : ℕ} (hm : 2 ^ (k + 1) ∣ Nat.card E - 1)
    (hmax : ¬ 2 ^ (k + 2) ∣ Nat.card E - 1)
    (P : Subgroup H) (hP : 2 ∣ Nat.card (P.map (galoisPart K E beta))) :
    ∃ g : H, g ∈ P ∧ multiplier K E hm beta g ≠ 1 := by
  have hmem := SemilinearTwoGalois.half_frobenius_mem_of_even_subgroup K E
    (P.map (galoisPart K E beta)) hP
  obtain ⟨g, hg, hgalois⟩ := Subgroup.mem_map.mp hmem
  refine ⟨g, hg, ?_⟩
  change galoisMultiplier K E hm ((galoisPart K E beta) g) ≠ 1
  rw [hgalois]
  exact half_frobenius_multiplier_ne_one K E hodd
    (SemilinearTwoGalois.two_dvd_degree_of_even_subgroup K E
      (P.map (galoisPart K E beta)) hP) hm hmax

theorem exists_moved_residue (hodd : Odd (Fintype.card K))
    {k : ℕ} (hm : 2 ^ (k + 1) ∣ Nat.card E - 1)
    (hmax : ¬ 2 ^ (k + 2) ∣ Nat.card E - 1)
    (P : Subgroup H) (hP : 2 ∣ Nat.card (P.map (galoisPart K E beta))) :
    ∃ y : ZMod (2 ^ (k + 1)), ∃ g : H, g ∈ P ∧
      (affineHom K E hm xi hxi beta g : Equiv.Perm _) y ≠ y := by
  classical
  obtain ⟨g, hg, hmult⟩ := exists_nontrivial_multiplier_on K E beta hodd hm hmax P hP
  have hne : affineHom K E hm xi hxi beta g ≠ 1 := by
    intro heq
    apply hmult
    rw [← affineHom_multiplier K E hm xi hxi beta g, heq, map_one]
  have hn : ¬ ∀ y : ZMod (2 ^ (k + 1)),
      (affineHom K E hm xi hxi beta g : Equiv.Perm _) y = y := by
    intro hall
    apply hne
    apply Subtype.ext
    apply Equiv.ext
    exact hall
  obtain ⟨y, hy⟩ := not_forall.mp hn
  exact ⟨y, g, hg, hy⟩

section Sylow

variable [Finite H]

/-- Every Sylow two-subgroup maps onto the complete actual two-group
image, even though the codomain of the homomorphism may be larger. -/
theorem sylow_map_eq_range_of_two_group {A : Type*} [Group A]
    (f : H →* A) (himage : IsPGroup 2 f.range) (P : Sylow 2 H) :
    P.toSubgroup.map f = f.range := by
  let Q : Sylow 2 f.range := P.mapSurjective f.rangeRestrict_surjective
  have htop : Q.toSubgroup = ⊤ :=
    (Q.is_maximal' (himage.to_subgroup ⊤) le_top).symm
  have hmap := congrArg (Subgroup.map f.range.subtype) htop
  change (P.toSubgroup.map f.rangeRestrict).map f.range.subtype =
    (⊤ : Subgroup f.range).map f.range.subtype at hmap
  simpa only [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype] using hmap

theorem exists_residue_moved_by_every_sylow (hodd : Odd (Fintype.card K))
    {k : ℕ} (hm : 2 ^ (k + 1) ∣ Nat.card E - 1)
    (hmax : ¬ 2 ^ (k + 2) ∣ Nat.card E - 1)
    (P : Subgroup H) (hP : 2 ∣ Nat.card (P.map (galoisPart K E beta))) :
    ∃ y : ZMod (2 ^ (k + 1)), ∀ Q : Sylow 2 H,
      ∃ g : H, g ∈ Q ∧ (affineHom K E hm xi hxi beta g : Equiv.Perm _) y ≠ y := by
  obtain ⟨y, g, _, hmove⟩ := exists_moved_residue K E beta xi hxi hodd hm hmax P hP
  refine ⟨y, ?_⟩
  intro Q
  let f := affineHom K E hm xi hxi beta
  have himage : IsPGroup 2 f.range :=
    SemilinearPrimePowerAffine.affine_two_power_isPGroup k f.range
  have hmem : f g ∈ Q.toSubgroup.map f := by
    rw [sylow_map_eq_range_of_two_group f himage Q]
    exact ⟨g, rfl⟩
  obtain ⟨gQ, hgQ, heq⟩ := Subgroup.mem_map.mp hmem
  refine ⟨gQ, hgQ, ?_⟩
  change (f gQ : Equiv.Perm _) y ≠ y
  rw [heq]
  exact hmove

variable {W : Type*} [AddCommGroup W] [Module K W] {rho : Representation K H W}

/-- A residue constraint on the current representation excludes every
Sylow two-subgroup from its vector stabilizer. The modulus and the residue
are produced by the proof, rather than supplied as a new assumption. -/
theorem exists_model_residue_excluding_every_sylow (model : Model K E rho)
    (hodd : Odd (Fintype.card K)) (P : Subgroup H)
    (hP : 2 ∣ Nat.card (P.map (galoisPart K E model.hom))) :
    ∃ k : ℕ, ∃ hm : 2 ^ (k + 1) ∣ Nat.card E - 1,
      ∃ y : ZMod (2 ^ (k + 1)), ∀ w : NonzeroVector W,
        model.residue K E xi hxi hm w = y → ∀ Q : Sylow 2 H,
          ∃ g : H, g ∈ Q ∧ rho g (w : W) ≠ (w : W) := by
  obtain ⟨k, hm, hmax⟩ := exists_maximal_residue_modulus K E hodd
  obtain ⟨y, hy⟩ := exists_residue_moved_by_every_sylow
    K E model.hom xi hxi hodd hm hmax P hP
  refine ⟨k, hm, y, ?_⟩
  intro w hw Q
  obtain ⟨g, hg, hmove⟩ := hy Q
  refine ⟨g, hg, ?_⟩
  intro hfixed
  have hvector : nonzeroAction K rho g w = w := Subtype.ext hfixed
  have heq := model_equivariance K E hm xi hxi model g w
  rw [hvector, hw] at heq
  exact hmove heq.symm

end Sylow

end Huppert.SemilinearTwoAction
