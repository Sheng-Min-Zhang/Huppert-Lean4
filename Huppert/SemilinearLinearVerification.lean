import Huppert.SemilinearRelevantPrimes
import Huppert.SemilinearBlockCoordinates
import Huppert.SylowMovementTransport
import Huppert.CentralPrimeOrbit
import Huppert.LinearInput

/-!
# Final verification of simultaneous semilinear block constraints

This is an internal composition theorem. The vector, color consequence,
two-primary exclusion, and odd-prime quotient consequences are the
constructed data, not literature inputs. A missing orbit prime selects
an actual fixing Sylow, transfers nontriviality from the originally given
Sylow, and forces a scalar-free relevant-prime witness on the actual
nonzero base coordinate. The central and two-primary cases are excluded;
the odd-prime family then supplies the precise LinearConclusion.
-/

namespace Huppert.RepresentationBlocks

open BlockCoordinates SemilinearAction RepresentationImage LinearClassification

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}
variable (E : Type*) [Field E] [Algebra K E]

/-- Verify the whole linear conclusion for the single actual full-support
vector satisfying the already constructed semilinear constraints. -/
theorem System.linearConclusion_of_semilinear_block_constraints
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ v : W, rho z v = v → v = 0) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule K W)
    let hV := assemble_bijective V S.internal
    ∀ w : fullSupport V hV S.permutes,
      (∀ q ∈ tau, q ≠ b → ∀ Q : Sylow q H,
        (∀ g ∈ Q, rho g w.val = w.val) →
        ∀ g ∈ Q, ∀ B : S.blocks, translate rho g (B : Submodule K W) = B) →
      (2 ∈ tau → b ≠ 2 → S.ScalarFreeAmbientPrime E U model 2 →
        ∀ Q : Sylow 2 H,
          (∀ g ∈ Q, ∀ B : S.blocks, translate rho g (B : Submodule K W) = B) →
          ∃ g ∈ Q, rho g (coordinates V hV w.val U : W) ≠
            (coordinates V hV w.val U : W)) →
      (∀ i : S.oddScalarFreePrimes E U model tau b,
        ¬ (i : ℕ) ∣ (vectorStabilizer rho w.val).index →
        ∃ F : FrobeniusData H (i : ℕ), F.ell ∣ (vectorStabilizer rho w.val).index) →
      LinearConclusion rho tau w.val := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  let V := fun B : S.blocks => (B : Submodule K W)
  let hV := assemble_bijective V S.internal
  dsimp only
  intro w hblocks htwo hodd
  have hw : w.val ≠ 0 := by
    intro hwzero
    have hzero : assemble V (fun B => (0 : V B)) = 0 := by simp [assemble]
    have hc := coordinates_assemble V hV (fun B => (0 : V B))
    rw [hzero] at hc
    apply w.property U
    rw [hwzero, hc]
    rfl
  refine ⟨hw, ?_⟩
  intro q hqtau Q hQnontrivial hmissing
  have hq := hprime q hqtau
  by_cases hqb : q = b
  · subst q
    exact False.elim (hmissing
      (central_prime_dvd_vectorStabilizer_index rho z b hb hz hcentral hfixed w.val hw))
  obtain ⟨R, hRfix⟩ :=
    (not_dvd_index_iff_exists_sylow_le hq (vectorStabilizer rho w.val)).mp hmissing
  have hRnontrivial : ∃ g ∈ R, ∃ v : W, rho g v ≠ v :=
    sylow_acts_nontrivially_of_one hq Q hQnontrivial R
  have hRblocks : ∀ g ∈ R, ∀ B : S.blocks, translate rho g (B : Submodule K W) = B :=
    hblocks q hqtau hqb R (fun g hg => hRfix hg)
  let u : (U : Submodule K W) := coordinates V hV w.val U
  have hu : u ≠ 0 := fun h => w.property U (congrArg Subtype.val h)
  have hRu : ∀ g ∈ R, rho g (u : W) = (u : W) := by
    intro g hg
    have hc := coordinates_smul V hV S.permutes g w.val U
    have hgw : g • w.val = w.val := hRfix hg
    have hgU : g • U = U := Subtype.ext (hRblocks g hg U)
    rw [hgw, hgU] at hc
    exact hc.symm
  have hscalar : S.ScalarFreeAmbientPrime E U model q :=
    S.scalarFreeAmbientPrime_of_fixed_nonzero_coordinate E U model hq R hRblocks
      hRnontrivial u hu hRu
  by_cases hq2 : q = 2
  · subst q
    obtain ⟨g, hg, hmove⟩ := htwo hqtau (Ne.symm hqb) hscalar R hRblocks
    exact False.elim (hmove (hRu g hg))
  · have hmem : q ∈ S.oddScalarFreePrimes E U model tau b :=
      (S.mem_oddScalarFreePrimes E U model tau b q).mpr ⟨hq2, hqb, hqtau, hscalar⟩
    exact hodd ⟨q, hmem⟩ hmissing

end Huppert.RepresentationBlocks
