import Huppert.SemilinearOddTarget
import Huppert.SemilinearOptionalTwo
import Huppert.SemilinearSelectedPrimeSeparation
import Huppert.SemilinearResidueColoring
import Huppert.SemilinearCRTAssembly
import Huppert.SemilinearLinearVerification

/-!
# The complete actual semilinear vector construction

All residue moduli, transporter families, affine homomorphisms, and
targets are constructed from the given representation and its actual
semilinear block model. A single CRT application produces one ambient
vector. The only external propositions used are the named Gluck and
Sabatini coloring inputs.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage SemilinearAction BlockCoordinates

variable {H W : Type*} [Group H] [Fintype H] [IsSolvable H] [AddCommGroup W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]
variable (S : System rho) (E : Type*) [Field E] [Algebra (ZMod r) E] [Finite E]
variable (U : S.blocks)
variable (model : Model (ZMod r) E (RepresentationImage.representation
  (blockRepresentation rho (U : Submodule (ZMod r) W))))
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

include E U model xi hxi

/-- The entire semilinear case of the manuscript's linear proposition,
with no unproved internal branch or selected-vector assumption. -/
theorem exists_semilinear_linearConclusion
    (tau : Set ℕ) (hprime : ∀ q ∈ tau, q.Prime) (hr : r ∉ tau)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ q ∈ tau, ¬ q ∣ Nat.card Y)
    (z : H) (b : ℕ) (hb : b.Prime) (hbtau : b ∈ tau) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hGluck : letI := S.indexAction
      ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
        Coloring.GluckRegularSubsetInput N S.blocks)
    (hSabatini : letI := S.indexAction
      Coloring.SabatiniThreeColourInput (Coloring.PermutationImage H S.blocks) S.blocks) :
    ∃ w : W, LinearConclusion rho tau w := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  letI := S.isPretransitive
  let V := fun B : S.blocks => (B : Submodule (ZMod r) W)
  let hV := assemble_bijective V S.internal
  let base := model.ofImage (ZMod r) E
  choose t htIndex using fun B : S.blocks => MulAction.exists_smul_eq H U B
  have ht : ∀ B, translate rho (t B) (U : Submodule (ZMod r) W) = B :=
    fun B => congrArg Subtype.val (htIndex B)
  let J := LinearHallPrimes.primeComplement (H := H) b hb
  have hJ : ¬ b ∣ Nat.card J :=
    LinearHallPrimes.not_dvd_card_primeComplement Y b hb (havoid b hbtau)
  obtain ⟨hbdiv, color, hcolor⟩ :=
    S.exists_prime_residue_color_constraint E U base t ht xi hxi z b hb hz
      hcentral hfixed tau hbtau Y havoid J hJ hGluck hSabatini
  obtain ⟨a2, hm2, y2, hallowed, htwo⟩ :=
    S.exists_optional_two_constraint r E U model xi hxi tau hr b
  let I := S.oddScalarFreePrimes E U model tau b
  let mods := S.selectedOddModuli E U model tau b
  have hne : ∀ i : I, mods.ell i ≠ b :=
    S.selectedOddModuli_ne_central_prime E U model tau z b hb hz hcentral hfixed
  have htargets : ∀ i : I,
      ∃ ti : S.blocks → H, ∃ hti : ∀ B, ti B • U = B,
        ∃ yi : ZMod (mods.ell i), ∀ w : fullSupport V hV S.permutes,
          blockStatistic V hV S.permutes U ti hti
            (S.blockResidue E U base xi hxi (mods.ell_dvd_card_sub_one i)) w = yi →
          ¬ (i : ℕ) ∣ (vectorStabilizer rho w.val).index →
          ∃ F : FrobeniusData H (i : ℕ), F.ell = mods.ell i ∧
            F.ell ∣ (vectorStabilizer rho w.val).index := by
    intro i
    have hi := (S.mem_oddScalarFreePrimes E U model tau b i).mp i.property
    obtain ⟨hq, Q, hQ, hact, hscalar⟩ := hi.2.2.2
    exact S.exists_odd_statistic_target E U model xi hxi hq
      (S.oddScalarFreePrime_odd E U model tau b i) (mods.ell_prime i)
      (mods.ell_dvd_card_sub_one i) (mods.degree_eq i) (mods.order_eq i)
      (mods.cofactor_coprime i) Y (havoid i hi.2.2.1) Q hQ hact hscalar
  choose tOdd htOdd yOdd hyOdd using htargets
  have htOdd' : ∀ i B, translate rho (tOdd i B) (U : Submodule (ZMod r) W) = B :=
    fun i B => congrArg Subtype.val (htOdd i B)
  obtain ⟨w, hwcolor, hwtwo, hwodd⟩ :=
    S.exists_fullSupport_color_two_odd_statistics U t ht E base xi hxi
      (fun i : I => (i : ℕ)) mods b hb hbdiv hne J color a2 hallowed hm2 y2
      tOdd htOdd' yOdd
  refine ⟨w.val, S.linearConclusion_of_semilinear_block_constraints E U model tau hprime
    z b hb hz hcentral hfixed w ?_ ?_ ?_⟩
  · intro q hqtau hqb Q hQfix
    exact hcolor w hwcolor q hqtau (hprime q hqtau) hqb Q
      (LinearHallPrimes.sylow_le_primeComplement b hb (hprime q hqtau) hqb Q) hQfix
  · intro h2 hb2 hscalar Q hQ
    let u := (nonzeroVectorEquiv V U).symm (nonzeroCoordinate V S.permutes hV w U)
    exact htwo h2 hb2 hscalar u hwtwo Q hQ
  · intro i hmissing
    obtain ⟨F, _hell, hdiv⟩ := hyOdd i w (hwodd i) hmissing
    exact ⟨F, hdiv⟩

end Huppert.LinearClassification
