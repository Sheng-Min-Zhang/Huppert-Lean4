import Huppert.SemilinearSelectedPrimes
import Huppert.SemilinearImageMultiplier
import Huppert.SemilinearColorMultipliers

/-!
# Selected odd moduli differ from the actual central prime

The residue multiplier has positive q-power image on the selected
scalar-free subgroup. At the order of the actual central fixed-point-free
element every multiplier is one. These two proved facts exclude equality
of the selected modulus with that central prime.
-/

namespace Huppert.SemilinearAction

open SemilinearActionResidue RepresentationImage

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {H W : Type*} [Group H] [Finite H] [AddCommGroup W] [Module K W]

/-- Positive multiplier image and the central scalar constraint exclude
the central order as the chosen modulus for the actual source action. -/
theorem image_modulus_ne_central_order
    (rho : Representation K H W)
    (model : Model K E (RepresentationImage.representation rho))
    (z : H) (hz : (orderOf z).Prime)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hcentral : ∀ g : H, Commute g z)
    {q v n0 ell : ℕ} (hq : q.Prime) (hm : ell ∣ Nat.card E - 1)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v) (hcop : q.Coprime n0)
    (P : Subgroup H) (hP : IsPGroup q P) (hne : P.map (toImage rho) ≠ ⊥)
    (hscalar : P.map (toImage rho) ⊓ (galoisPart K E model.hom).ker = ⊥) :
    ell ≠ orderOf z := by
  intro hell
  subst ell
  obtain ⟨a, ha, _himage, hmult⟩ := image_model_multiplier_positive_order K E rho model
    hq hm hdegree horder hcop P hP hne hscalar
  have hbot : P.map (multiplier K E hm (model.ofImage K E).hom) = ⊥ := by
    apply le_bot_iff.mp
    rintro g ⟨x, _hx, rfl⟩
    exact Subgroup.mem_bot.mpr
      (SemilinearColorMultipliers.multiplier_mod_central_order K E (model.ofImage K E)
        z hz hfixed hcentral hm x)
  rw [hbot, Subgroup.card_bot] at hmult
  have hd : q ∣ q ^ a := dvd_pow_self q ha.ne'
  rw [← hmult] at hd
  exact hq.not_dvd_one hd

end Huppert.SemilinearAction

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage SemilinearModulusFamily

variable {K H W : Type*} [Field K] [Fintype K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} [Representation.IsIrreducible rho]
variable (E : Type*) [Field E] [Algebra K E] [Finite E]

/-- Every member of the selected actual odd-prime family has modulus
different from the prime order of the original central element. -/
theorem System.selectedOddModuli_ne_central_prime
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (i : S.oddScalarFreePrimes E U model tau b) :
    (S.selectedOddModuli E U model tau b).ell i ≠ b := by
  let M := S.selectedOddModuli E U model tau b
  have hselected := ((S.mem_oddScalarFreePrimes E U model tau b i).mp i.property).2.2.2
  obtain ⟨hq, Q, hQ, hact, hscalar⟩ := hselected
  let B := blockRepresentation rho (U : Submodule K W)
  let P := Q.subtype (S.sylow_le_stabilizer hq Q hQ Q U)
  have hPne : P.toSubgroup.map (toImage B) ≠ ⊥ :=
    S.blockImageSylow_ne_bot hq Q hQ hact U
  let zB : stabilizer rho (U : Submodule K W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed U⟩
  have hzB : orderOf zB = b := by
    rw [← orderOf_injective (stabilizer rho (U : Submodule K W)).subtype
      Subtype.val_injective zB]
    exact hz
  have hcentralB : ∀ g : stabilizer rho (U : Submodule K W), Commute g zB := by
    intro g
    change g * zB = zB * g
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hcentral g
  have hfixedB : ∀ u : (U : Submodule K W), B zB u = u → u = 0 :=
    block_fixedPointFree rho U z zB.property hfixed
  have hne := image_modulus_ne_central_order K E B model zB (hzB.symm ▸ hb)
    hfixedB hcentralB hq (M.ell_dvd_card_sub_one i) (M.degree_eq i) (M.order_eq i)
    (M.cofactor_coprime i) P.toSubgroup P.isPGroup' hPne hscalar
  rw [hzB] at hne
  exact hne

end Huppert.RepresentationBlocks
