import Huppert.SemilinearAffineExtension
import Huppert.SemilinearImageMultiplier
import Huppert.SemilinearBlockSylow

/-!
# Actual whole-group affine data for a prescribed odd-prime modulus

All local image-order and normal-complement conditions are derived from
the actual ambient Sylow, faithful block image, and Hall data. The
modulus is kept explicit so one choice for each relevant prime can later
be combined in a single CRT construction.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates RepresentationImage

variable {K H W : Type*} [Field K] [Fintype K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} [Representation.IsIrreducible rho]
variable (S : System rho) (E : Type*) [Field E] [Algebra K E] [Finite E]
variable (U : S.blocks)
variable (model : Model K E (RepresentationImage.representation
  (blockRepresentation rho (U : Submodule K W))))
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- One prescribed full-q-part modulus gives an actual affine homomorphism
on H with exact positive q-power multiplier image and the original block
statistic. The local Sylow and Hall hypotheses are fully discharged. -/
theorem System.exists_odd_affine_data {q v n0 ell : ℕ} (hq : q.Prime)
    (hm : ell ∣ Nat.card E - 1)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (hcop : q.Coprime n0)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hY : ¬ q ∣ Nat.card Y)
    (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w)
    (hscalar : (S.blockImageSylow hq Q hQ U).toSubgroup ⊓
      (galoisPart K E model.hom).ker = ⊥) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule K W)
    let hV := assemble_bijective V S.internal
    let f := S.blockResidue E U (model.ofImage K E) xi hxi hm
    ∃ a : ℕ, 0 < a ∧ ∃ t : S.blocks → H, ∃ ht : ∀ B, t B • U = B,
      (∀ B, t B ∈ LinearHallPrimes.primeComplement q hq) ∧
      ∃ (chi : H →* (ZMod ell)ˣ) (phi : H →* affineGroup (ZMod ell)),
        (∀ s : stabilizer rho (U : Submodule K W),
          chi (s : H) = multiplier K E hm (model.ofImage K E).hom s) ∧
        (∀ g ∈ LinearHallPrimes.primeComplement q hq, chi g = 1) ∧
        (∀ g, AffineDichotomy.multiplier (phi g) = chi g) ∧
        Nat.card (AffineDichotomy.multiplierOn phi.range).range = q ^ a ∧
        (∀ g w, blockStatistic V hV S.permutes U t ht f (g • w) =
          (phi g : Equiv.Perm (ZMod ell)) (blockStatistic V hV S.permutes U t ht f w)) ∧
        Function.Surjective (blockStatistic V hV S.permutes U t ht f) ∧
        (∀ w : fullSupport V hV S.permutes,
          (MulAction.stabilizer phi.range (blockStatistic V hV S.permutes U t ht f w)).index ∣
            (MulAction.stabilizer H w.val).index) := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  let B := blockRepresentation rho (U : Submodule K W)
  let localModel := model.ofImage K E
  let hQU := S.sylow_le_stabilizer hq Q hQ Q U
  let P := Q.subtype hQU
  have hne : P.toSubgroup.map (toImage B) ≠ ⊥ :=
    S.blockImageSylow_ne_bot hq Q hQ hnontrivial U
  obtain ⟨a, ha, _, hlocalOrder⟩ := image_model_multiplier_positive_order K E B model
    hq hm hdegree horder hcop P.toSubgroup P.isPGroup' hne hscalar
  let J := LinearHallPrimes.primeComplement (H := H) q hq
  letI : MulAction.IsPretransitive J S.blocks :=
    LinearHallPrimes.primeComplement_transitive_on_blocks rho S q hq Q hQ
  have hJ : ¬ q ∣ Nat.card J :=
    LinearHallPrimes.not_dvd_card_primeComplement Y q hq hY
  have hkill : ∀ s : stabilizer rho (U : Submodule K W),
      (s : H) ∈ J → multiplier K E hm localModel.hom s = 1 :=
    SemilinearOddMultiplier.multiplier_kills_comap K E hq hm horder localModel.hom
      (stabilizer rho (U : Submodule K W)).subtype Subtype.val_injective J hJ
  choose tJ htJ using fun B' : S.blocks => MulAction.exists_smul_eq J U B'
  let t : S.blocks → H := fun B' => (tJ B' : H)
  have ht : ∀ B', t B' • U = B' := htJ
  have htmem : ∀ B', t B' ∈ J := fun B' => (tJ B').property
  obtain ⟨chi, phi, hext, hkillChi, hmult, hequiv, hsurj, hdiv⟩ :=
    S.affine_block_of_model_with_multiplier E U localModel xi hxi hm J t ht htmem hkill
  refine ⟨a, ha, t, ht, htmem, chi, phi, hext, hkillChi, hmult, ?_, hequiv, hsurj, hdiv⟩
  rw [AffineOrbitAlternative.multiplierOn_range_eq phi chi hmult]
  exact (S.extended_multiplier_image_card E U localModel hm q hq Q hQU chi hext hkillChi).trans
    hlocalOrder

end Huppert.RepresentationBlocks
