import Huppert.SemilinearOddMultiplier
import Huppert.SemilinearModelTransport
import Huppert.BlockSylowNontrivial

/-!
# Exact residue multiplier order on the original block stabilizer

The faithful-image model is pulled back along the actual representation
map. Its multiplier image on the actual local Sylow is exactly the image
already computed inside the faithful group, including its positive order.
-/

namespace Huppert.SemilinearAction

open SemilinearActionResidue RepresentationImage

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {H W : Type*} [Group H] [Finite H] [AddCommGroup W] [Module K W]
variable (rho : Representation K H W)
variable (model : Model K E (RepresentationImage.representation rho))

omit [Finite H] in
/-- Pulling the model back pulls its actual residue multiplier back. -/
theorem image_model_multiplier {ell : ℕ} (hm : ell ∣ Nat.card E - 1) (g : H) :
    multiplier K E hm (model.ofImage K E).hom g =
      multiplier K E hm model.hom (toImage rho g) := rfl

omit [Finite H] in
/-- The multiplier image on an actual source subgroup equals the
multiplier image on its actual faithful image. -/
theorem image_model_multiplier_map {ell : ℕ} (hm : ell ∣ Nat.card E - 1)
    (P : Subgroup H) :
    P.map (multiplier K E hm (model.ofImage K E).hom) =
      (P.map (toImage rho)).map (multiplier K E hm model.hom) := by
  rw [Subgroup.map_map]
  rfl

/-- A nontrivial scalar-free faithful image supplies the precise positive
q-power order of the actual source multiplier image. -/
theorem image_model_multiplier_positive_order {q v n0 ell : ℕ} (hq : q.Prime)
    (hm : ell ∣ Nat.card E - 1)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (hcop : q.Coprime n0)
    (P : Subgroup H) (hP : IsPGroup q P)
    (hne : P.map (toImage rho) ≠ ⊥)
    (hscalar : P.map (toImage rho) ⊓ (galoisPart K E model.hom).ker = ⊥) :
    ∃ a : ℕ, 0 < a ∧ Nat.card (P.map (toImage rho)) = q ^ a ∧
      Nat.card (P.map (multiplier K E hm (model.ofImage K E).hom)) = q ^ a := by
  obtain ⟨a, ha, hcard, _, _⟩ :=
    SemilinearScalarKernel.galois_image_positive_prime_power K E model.hom
      hq (P.map (toImage rho)) (hP.map _) hne hscalar
  refine ⟨a, ha, hcard, ?_⟩
  rw [image_model_multiplier_map]
  exact (SemilinearOddMultiplier.multiplier_image_card_of_scalar_free K E hm model.hom
    hq hdegree horder hcop (P.map (toImage rho)) (hP.map _) hscalar).trans hcard

end Huppert.SemilinearAction

namespace Huppert.SemilinearOddMultiplier

open SemilinearAction SemilinearActionResidue

variable {H L : Type*} [Group H] [Group L]
variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]

/-- An injective subgroup inclusion preserves the prime-avoidance needed
to kill the local part of the actual normal q-complement. -/
theorem multiplier_kills_comap {q v ell : ℕ}
    (hq : q.Prime) (hm : ell ∣ Nat.card E - 1)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (beta : L →* GroupModel K E) (f : L →* H) (hf : Function.Injective f)
    (J : Subgroup H) (hJ : ¬ q ∣ Nat.card J) :
    ∀ g : L, f g ∈ J → multiplier K E hm beta g = 1 := by
  have hcop : (Nat.card (J.comap f)).Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (fun hd =>
      hJ (hd.trans (Subgroup.card_comap_dvd_of_injective J f hf)))).symm
  have hle := coprime_subgroup_le_multiplier_kernel K E hm beta horder (J.comap f) hcop
  intro g hg
  exact hle hg

end Huppert.SemilinearOddMultiplier
