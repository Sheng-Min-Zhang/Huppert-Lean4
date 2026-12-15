import Huppert.SemilinearColorMultipliers
import Huppert.SemilinearPrimePowerAffine

/-!
# The prime-to-b block-stabilizer action on colour residues is trivial

The central prime-order scalar forces the actual affine residue image to
be a b-group. Every subgroup of order prime to b therefore fixes every
residue. This supplies the stabilizer-triviality step before transporting
colour coordinates between blocks.
-/

namespace Huppert.SemilinearColorKernel

open SemilinearAction SemilinearActionResidue

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {H W : Type*} [Group H] [Finite H] [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} (model : Model K E rho)
variable (z : H) (hz : (orderOf z).Prime)
variable (hfixed : ∀ w : W, rho z w = w → w = 0)
variable (hcentral : ∀ g : H, Commute g z)
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)
variable (k : ℕ) (hm : orderOf z ^ (k + 1) ∣ Nat.card E - 1)

include hz hfixed hcentral

theorem affine_image_isPGroup :
    IsPGroup (orderOf z) (affineHom K E hm xi hxi model.hom).range := by
  letI : Fact (orderOf z).Prime := ⟨hz⟩
  apply SemilinearPrimePowerAffine.isPGroup_of_multiplier_congruent_one
    (orderOf z) k (affineHom K E hm xi hxi model.hom).range
  intro a
  obtain ⟨g, hg⟩ := a.property
  rw [← hg, affineHom_multiplier]
  exact SemilinearColorMultipliers.reduced_multiplier_eq_one
    K E model z hz hfixed hcentral hm (dvd_pow_self _ (Nat.succ_ne_zero k)) g

/-- A subgroup whose order is coprime to the central prime has trivial
image in the actual affine group on colour residues. -/
theorem coprime_subgroup_le_affine_kernel (J : Subgroup H)
    (hJ : (Nat.card J).Coprime (orderOf z)) :
    J ≤ (affineHom K E hm xi hxi model.hom).ker := by
  letI : Fact (orderOf z).Prime := ⟨hz⟩
  let f := affineHom K E hm xi hxi model.hom
  have himage : IsPGroup (orderOf z) (J.map f) :=
    (affine_image_isPGroup K E model z hz hfixed hcentral xi hxi k hm).to_le
      (J.map_le_range f)
  have hnotdvd : ¬ orderOf z ∣ Nat.card J := hz.coprime_iff_not_dvd.mp hJ.symm
  have hcard : Nat.card (J.map f) = 1 := by
    rcases himage.card_eq_or_dvd with h | h
    · exact h
    · exact False.elim (hnotdvd (dvd_trans h (Subgroup.card_map_dvd J f)))
  exact (Subgroup.map_eq_bot_iff J).mp (Subgroup.card_eq_one.mp hcard)

/-- Directly on the original representation: the chosen prime-power
residue of every nonzero vector is unchanged by a prime-to-b subgroup. -/
theorem coprime_subgroup_fixes_residue (J : Subgroup H)
    (hJ : (Nat.card J).Coprime (orderOf z)) (g : H) (hg : g ∈ J)
    (w : NonzeroVector W) :
    model.residue K E xi hxi hm (nonzeroAction K rho g w) =
      model.residue K E xi hxi hm w := by
  have hk := coprime_subgroup_le_affine_kernel
    K E model z hz hfixed hcentral xi hxi k hm J hJ hg
  rw [model_equivariance K E hm xi hxi model g w]
  change (affineHom K E hm xi hxi model.hom g : Equiv.Perm _)
    (model.residue K E xi hxi hm w) = _
  rw [show affineHom K E hm xi hxi model.hom g = 1 from hk]
  rfl

end Huppert.SemilinearColorKernel
