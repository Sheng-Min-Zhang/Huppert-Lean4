import Huppert.NonsemilinearBlock
import Huppert.BlockModelTransport
import Huppert.SylowMovementTransport
import Huppert.CentralBlockColorVector
import Huppert.ColorVectorSylowExclusion
import Huppert.LinearHallPrimes
import Huppert.CentralPrimeOrbit
import Huppert.SemilinearBlockCoordinates

/-!
# The nonsemilinear branch of the actual linear proposition

The only external results are the explicitly named Liu--Yang, Clifford,
Gluck, and Sabatini inputs. Nonsemilinearity propagates from the chosen
base block by the proved linear conjugacy. Full prime support supplies
good vectors in all actual blocks. The good-point transport theorem,
three-color vector construction, and coloring theorem then give one
nonzero vector detecting every nontrivial Sylow action for the specified
prime set. No transport or coloring conclusion is an extra hypothesis.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage BlockCoordinates
open scoped IsMulCommutative

variable {H W : Type*} [Group H] [Fintype H] [IsSolvable H]
  [AddCommGroup W] [Finite W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]

/-- The base nonsemilinear alternative and the named literature inputs
give good nonzero vectors on every actual block. -/
theorem exists_nonsemilinear_good_block_vectors
    (S : System rho) (hS : S.IsMinimal) (U₀ : S.blocks)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H) (hY : ¬ b ∣ Nat.card Y)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hLiuYang : ∀ U : S.blocks, LiuYangQuotedInput r
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hClifford : ∀ U : S.blocks, CliffordHomogeneousDecompositionInput
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hnonsemi : ¬ IsSemilinear r
      (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W)))) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∃ u : ∀ U : S.blocks, (U : Submodule (ZMod r) W),
      (∀ U, (u U : W) ≠ 0) ∧
      ∀ U, GoodSylowPoint (H := H) (Ω := S.blocks) (u U : W) := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  letI := S.isPretransitive
  have hnonsemiAll : ∀ U : S.blocks, ¬ IsSemilinear r
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W))) := by
    intro U hsemi
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq H U₀ U
    exact hnonsemi ((isSemilinear_block_image_iff r rho U₀ U t
      (congrArg Subtype.val ht)).mpr hsemi)
  choose u hu hfull using fun U : S.blocks =>
    exists_actual_block_full_support r rho S hS U Y z b hb hz hcentral hY hfixed
      (hLiuYang U) (hClifford U) (hnonsemiAll U)
  refine ⟨u, fun U h => hu U (Subtype.ext h), ?_⟩
  intro U p hp Q hQblocks hQnontrivial
  exact block_full_support_moves_ambient_sylow r rho S U (u U) (hfull U) p hp Q
    (fun g hg V => congrArg Subtype.val (hQblocks g hg V)) hQnontrivial

/-- In the nonsemilinear case one actual nonzero vector has every
relevant orbit prime. This is stronger than the required exceptional-
quotient alternative of the linear proposition in this branch. -/
theorem exists_nonsemilinear_vector_detecting_sylows
    (S : System rho) (hS : S.IsMinimal) (U₀ : S.blocks)
    (tau : Set ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ q ∈ tau, ¬ q ∣ Nat.card Y)
    (z : H) (b : ℕ) (hbtau : b ∈ tau) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hLiuYang : ∀ U : S.blocks, LiuYangQuotedInput r
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hClifford : ∀ U : S.blocks, CliffordHomogeneousDecompositionInput
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hGluck : letI := S.indexAction
      ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
        Coloring.GluckRegularSubsetInput N S.blocks)
    (hSabatini : letI := S.indexAction
      Coloring.SabatiniThreeColourInput (Coloring.PermutationImage H S.blocks) S.blocks)
    (hnonsemi : ¬ IsSemilinear r
      (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W)))) :
    ∃ w : W, w ≠ 0 ∧ ∀ q ∈ tau, ∀ Q : Sylow q H,
      (∃ g ∈ Q, ∃ v : W, rho g v ≠ v) → q ∣ (vectorStabilizer rho w).index := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  letI : Nonempty S.blocks := ⟨U₀⟩
  let V := fun U : S.blocks => (U : Submodule (ZMod r) W)
  have hV : Function.Bijective (assemble V) := assemble_bijective V S.internal
  have hperm : ∀ (g : H) (U : S.blocks) (w : W), w ∈ V U → g • w ∈ V (g • U) :=
    S.permutes
  have hb : b.Prime := hprime b hbtau
  let J := LinearHallPrimes.primeComplement (H := H) b hb
  have hJ : ¬ b ∣ Nat.card J :=
    LinearHallPrimes.not_dvd_card_primeComplement Y b hb (havoid b hbtau)
  have hzblocks : ∀ U : S.blocks, z • U = U :=
    fun U => Subtype.ext (prime_order_stabilizes_blocks rho S z b hb hz hfixed U)
  obtain ⟨u, hu, hugood⟩ := exists_nonsemilinear_good_block_vectors r rho S hS U₀ Y
    z b hb hz hcentral (havoid b hbtau) hfixed hLiuYang hClifford hnonsemi
  let P : ∀ U : S.blocks, V U → Prop :=
    fun _ v => GoodSylowPoint (H := H) (Ω := S.blocks) (v : W)
  have hzuP : ∀ U, P U ⟨z • (u U : W), by
      simpa only [hzblocks U] using hperm z U (u U) (u U).property⟩ :=
    fun U => goodSylowPoint_smul (u U : W) (hugood U) z
  have htransport : ∀ (g : J) (i j : S.blocks) (hg : (g : H) • i = j) (v : V i),
      P i v → P j ⟨(g : H) • (v : W), by
        simpa only [hg] using hperm (g : H) i v v.property⟩ := by
    intro g i j hg v hv
    exact goodSylowPoint_smul (v : W) hv (g : H)
  obtain ⟨color, hcolor⟩ := Coloring.three_coloring tau Y havoid hGluck hSabatini
  obtain ⟨w, hw, hwcolor, j, _hjnonzero, hjgood⟩ :=
    exists_central_threeColor_vector V hperm hV z hzblocks b hb hz hcentral hfixed J hJ
      u hu P hugood hzuP htransport color
  refine ⟨w, hw, ?_⟩
  intro q hqtau Q hQnontrivial
  have hq : q.Prime := hprime q hqtau
  by_cases hqb : q = b
  · subst q
    exact central_prime_dvd_vectorStabilizer_index rho z b hb hz hcentral hfixed w hw
  · have hindex : q ∣ (MulAction.stabilizer H w).index :=
      prime_dvd_vectorStabilizer_index_of_local_support V hperm hV w color J q hq
        (fun R => LinearHallPrimes.sylow_le_primeComplement b hb hq hqb R)
        hwcolor (hcolor q hqtau hq) j
        (fun R hRblocks => hjgood q hq R hRblocks
          (sylow_acts_nontrivially_of_one hq Q hQnontrivial R))
    have hstab : vectorStabilizer rho w = MulAction.stabilizer H w := by
      ext g
      rfl
    rw [hstab]
    exact hindex

end Huppert.LinearClassification
