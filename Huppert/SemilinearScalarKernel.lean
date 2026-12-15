import Huppert.SemilinearActionModel
import Huppert.FiniteFieldMultiplier
import Mathlib.GroupTheory.Sylow

/-!
# The scalar-kernel alternative for an actual semilinear model

A nonidentity element in the Galois kernel is a nonidentity scalar in a
faithful model, and therefore moves every nonzero vector. If one Sylow
subgroup meets this kernel nontrivially, conjugacy gives the same conclusion
for every Sylow subgroup. A subgroup with trivial intersection embeds in
the actual Galois group, preserving its exact prime-power order.
-/

namespace Huppert.SemilinearScalarKernel

open SemilinearAction
open scoped Pointwise

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
variable {H W : Type*} [Group H] [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} (model : Model K E rho)

theorem model_hom_injective (hfaithful : Function.Injective rho) :
    Function.Injective model.hom := by
  intro g h heq
  apply hfaithful
  ext w
  obtain ⟨x, rfl⟩ := model.coordinate.surjective w
  rw [model.intertwine, model.intertwine, heq]

/-- A genuine nonidentity scalar in the faithful current representation
cannot fix a nonzero vector. -/
theorem scalar_kernel_moves_nonzero (hfaithful : Function.Injective rho)
    (g : H) (hg : g ∈ (galoisPart K E model.hom).ker) (hne : g ≠ 1)
    (w : W) (hw : w ≠ 0) : rho g w ≠ w := by
  intro hfixed
  have hx : model.coordinate.symm w ≠ 0 := model.coordinate.symm.map_ne_zero_iff.mpr hw
  have hright : (model.hom g).right = 1 := hg
  have hcoord := model.coordinate_action K E g w
  rw [hfixed, linearAction_apply, hright] at hcoord
  change model.coordinate.symm w =
    ((model.hom g).left : E) * model.coordinate.symm w at hcoord
  have hleft : (model.hom g).left = 1 := by
    apply Units.ext
    exact mul_right_cancel₀ hx (hcoord.symm.trans (one_mul (model.coordinate.symm w)).symm)
  have hmodel : model.hom g = 1 := SemidirectProduct.ext hleft hright
  apply hne
  apply model_hom_injective K E model hfaithful
  exact hmodel.trans model.hom.map_one.symm

theorem inf_scalar_kernel_moves_nonzero (hfaithful : Function.Injective rho)
    (P : Subgroup H) (hP : P ⊓ (galoisPart K E model.hom).ker ≠ ⊥)
    (w : W) (hw : w ≠ 0) : ∃ g : H, g ∈ P ∧ rho g w ≠ w := by
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hP
  have hgne : (g : H) ≠ 1 := fun h => hg (Subtype.ext h)
  exact ⟨g, g.property.1,
    scalar_kernel_moves_nonzero K E model hfaithful g g.property.2 hgne w hw⟩

/-- The scalar kernel is normal, so the obstruction is shared by all
Sylow subgroups of the same prime. -/
theorem all_sylows_move_of_scalar_intersection [Finite H]
    (hfaithful : Function.Injective rho) {q : ℕ} (hq : q.Prime)
    (P : Sylow q H) (hP : P.toSubgroup ⊓ (galoisPart K E model.hom).ker ≠ ⊥)
    (Q : Sylow q H) (w : W) (hw : w ≠ 0) :
    ∃ g : H, g ∈ Q ∧ rho g w ≠ w := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨s, hs⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hP
  have hsne : (s : H) ≠ 1 := fun h => hs (Subtype.ext h)
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq H P Q
  have hmem : t * (s : H) * t⁻¹ ∈ t • P := by
    change t * (s : H) * t⁻¹ ∈ MulAut.conj t • P.toSubgroup
    exact Subgroup.smul_mem_pointwise_smul (s : H) (MulAut.conj t) P.toSubgroup s.property.1
  rw [ht] at hmem
  have hker : t * (s : H) * t⁻¹ ∈ (galoisPart K E model.hom).ker := by
    change galoisPart K E model.hom (t * (s : H) * t⁻¹) = 1
    have hsone : galoisPart K E model.hom (s : H) = 1 := s.property.2
    rw [map_mul, map_mul, map_inv, hsone, mul_one, mul_inv_cancel]
  have hne : t * (s : H) * t⁻¹ ≠ 1 := by
    intro heq
    apply hsne
    have h := congrArg (fun x : H => t⁻¹ * x * t) heq
    simpa [mul_assoc] using h
  exact ⟨_, hmem, scalar_kernel_moves_nonzero K E model hfaithful _ hker hne w hw⟩

variable (beta : H →* GroupModel K E)

theorem galois_injective_on_of_inf_kernel_bot (P : Subgroup H)
    (hP : P ⊓ (galoisPart K E beta).ker = ⊥) :
    Function.Injective ((galoisPart K E beta).comp P.subtype) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  have hmem : (x : H) ∈ P ⊓ (galoisPart K E beta).ker := ⟨x.property, hx⟩
  rw [hP, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (Subtype.ext hmem)

theorem galois_image_card_of_inf_kernel_bot (P : Subgroup H)
    (hP : P ⊓ (galoisPart K E beta).ker = ⊥) :
    Nat.card (P.map (galoisPart K E beta)) = Nat.card P := by
  have e := MonoidHom.ofInjective (galois_injective_on_of_inf_kernel_bot K E beta P hP)
  have hc := (Nat.card_congr e.toEquiv).symm
  simpa only [MonoidHom.range_comp, Subgroup.range_subtype] using hc

/-- The nontrivial q-subgroup and its Galois image have exactly the same
positive q-power order. In particular q divides the extension degree. -/
theorem galois_image_positive_prime_power [Finite H] [Fintype K] [Finite E]
    {q : ℕ} (hq : q.Prime) (P : Subgroup H) (hP : IsPGroup q P) (hne : P ≠ ⊥)
    (hker : P ⊓ (galoisPart K E beta).ker = ⊥) :
    ∃ a : ℕ, 0 < a ∧ Nat.card P = q ^ a ∧
      Nat.card (P.map (galoisPart K E beta)) = q ^ a ∧ q ∣ Module.finrank K E := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := hP.exists_card_eq
  have hapos : 0 < a := by
    by_contra h
    have hazero : a = 0 := by omega
    apply hne
    apply Subgroup.card_eq_one.mp
    simpa only [hazero, pow_zero] using ha
  have himage := (galois_image_card_of_inf_kernel_bot K E beta P hker).trans ha
  refine ⟨a, hapos, ha, himage, ?_⟩
  rw [← FiniteFieldMultiplier.galois_card K E]
  apply dvd_trans _ (P.map (galoisPart K E beta)).card_subgroup_dvd_card
  rw [himage]
  exact dvd_pow_self q hapos.ne'

end Huppert.SemilinearScalarKernel
