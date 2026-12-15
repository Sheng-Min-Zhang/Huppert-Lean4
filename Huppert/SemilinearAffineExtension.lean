import Huppert.SemilinearBlockCoordinates
import Huppert.AffineOrbitAlternative

/-!
# Keeping the actual multiplier in the whole-group affine construction

This strengthens the existing model-to-affine interface by retaining the
proved affine formula. The actual multiplier of the constructed image is
therefore exactly the extension of the local residue multiplier.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Fintype k] [Group H]
  [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)
variable (E : Type*) [Field E] [Algebra k E] [Finite E]
variable (U : S.blocks) (model : Model k E (blockRepresentation rho (U : Submodule k W)))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- The constructed whole-group affine action has exactly the extended
local multiplier, with the statistic on actual full-support vectors. -/
theorem System.affine_block_of_model_with_multiplier :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J S.blocks]
      (t : S.blocks → H) (ht : ∀ V, t V • U = V)
      (_htJ : ∀ V, t V ∈ J)
      (_hkill : ∀ s : stabilizer rho (U : Submodule k W),
        (s : H) ∈ J → multiplier k E hm model.hom s = 1),
    let V := fun B : S.blocks => (B : Submodule k W)
    let hs := assemble_bijective V S.internal
    let f := S.blockResidue E U model xi hxi hm
    ∃ (chi : H →* (ZMod m)ˣ) (phi : H →* affineGroup (ZMod m)),
      (∀ s : stabilizer rho (U : Submodule k W),
        chi (s : H) = multiplier k E hm model.hom s) ∧
      (∀ g ∈ J, chi g = 1) ∧
      (∀ g, AffineDichotomy.multiplier (phi g) = chi g) ∧
      (∀ g w, blockStatistic V hs S.permutes U t ht f (g • w) =
        (phi g : Equiv.Perm (ZMod m)) (blockStatistic V hs S.permutes U t ht f w)) ∧
      Function.Surjective (blockStatistic V hs S.permutes U t ht f) ∧
      (∀ w : fullSupport V hs S.permutes,
        (MulAction.stabilizer phi.range (blockStatistic V hs S.permutes U t ht f w)).index ∣
          (MulAction.stabilizer H w.val).index) := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro J _ _ t ht htJ hkill
  let V := fun B : S.blocks => (B : Submodule k W)
  let e := S.indexStabilizerEquiv U
  let lambda : MulAction.stabilizer H U →* (ZMod m)ˣ :=
    (multiplier k E hm model.hom).comp e.toMonoidHom
  let c : MulAction.stabilizer H U → ZMod m :=
    fun g => translation k E hm xi hxi model.hom (e g)
  let f := S.blockResidue E U model xi hxi hm
  have hkill' : ∀ g : MulAction.stabilizer H U, (g : H) ∈ J → lambda g = 1 := by
    intro g hg
    exact hkill (e g) hg
  have hc : ∀ a b, c (a * b) = (lambda a : ZMod m) * c b + c a := by
    intro a b
    change translation k E hm xi hxi model.hom (e (a * b)) = _
    rw [map_mul]
    exact translation_mul k E hm xi hxi model.hom (e a) (e b)
  have hf : ∀ g u, f (stabilizerAct V S.permutes U g u) =
      (lambda g : ZMod m) * f u + c g :=
    S.blockResidue_stabilizerAct E U model xi hxi hm
  obtain ⟨chi, phi, hext, hJ, hformula, heq, hsurj, hdiv⟩ :=
    affine_block_lemma_of_internal V S.permutes U t ht S.internal J htJ
      lambda hkill' c hc f (S.blockResidue_surjective E U model xi hxi hm) hf
  refine ⟨chi, phi, ?_, hJ, ?_, heq, hsurj, hdiv⟩
  · intro s
    have h := hext (e.symm s)
    change chi (s : H) = multiplier k E hm model.hom (e (e.symm s)) at h
    simpa only [e.apply_symm_apply] using h
  · intro g
    exact AffineOrbitAlternative.multiplier_of_formula (phi g) (chi g) _ (hformula g)

variable [Fintype H]

/-- Exact local image order transfers to the constructed whole-group
multiplier, using the actual q-complement decomposition. -/
theorem System.extended_multiplier_image_card
    (q : ℕ) (hq : q.Prime) (Q : Sylow q H)
    (hQU : Q.toSubgroup ≤ stabilizer rho (U : Submodule k W))
    (chi : H →* (ZMod m)ˣ)
    (hext : ∀ s : stabilizer rho (U : Submodule k W),
      chi (s : H) = multiplier k E hm model.hom s)
    (hkill : ∀ g ∈ LinearHallPrimes.primeComplement q hq, chi g = 1) :
    Nat.card chi.range = Nat.card
      ((Q.subtype hQU).toSubgroup.map (multiplier k E hm model.hom)) := by
  rw [AffineOrbitAlternative.range_eq_sylow_map q hq Q chi hkill]
  have heq : Q.toSubgroup.map chi =
      (Q.subtype hQU).toSubgroup.map (multiplier k E hm model.hom) := by
    ext d
    constructor
    · rintro ⟨g, hg, rfl⟩
      let s : stabilizer rho (U : Submodule k W) := ⟨g, hQU hg⟩
      exact ⟨s, hg, (hext s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(s : H), hs, hext s⟩
  rw [heq]

end Huppert.RepresentationBlocks
