import Huppert.BlockColorRepresentatives
import Huppert.Coloring
import Huppert.SylowCriterion

/-!
# From a moved good coordinate to an actual orbit-size prime

Color preservation forces a Sylow subgroup fixing the whole vector to
fix every block. The proved coordinate transformation law then transfers
movement of one good coordinate to movement of the whole vector.
The subgroup-index criterion converts exclusion of every Sylow subgroup
into the required prime divisor of the actual vector-stabilizer index.
-/

namespace Huppert.BlockCoordinates

variable {k W Ω H C : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Group H] [MulAction H Ω] [DistribMulAction H W] [Fintype Ω]
variable (V : Ω → Submodule k W)
variable (hperm : ∀ (g : H) (j : Ω) (v : W), v ∈ V j → g • v ∈ V (g • j))
variable (hV : Function.Bijective (assemble V))

include hperm in
/-- A Sylow subgroup cannot fix the assembled vector when color
preservation forces fixed blocks and one coordinate is then moved. -/
theorem sylow_not_le_vectorStabilizer_of_moved_coordinate
    (w : W) (color : Ω → C) (J : Subgroup H) {p : ℕ} (Q : Sylow p H)
    (hQJ : Q.toSubgroup ≤ J)
    (hcolor : ∀ g : H, g ∈ J → g • w = w → ∀ i, color (g • i) = color i)
    (hblocks : Q.toSubgroup ≤ Coloring.colorStabilizer (H := H) color →
      ∀ g ∈ Q, ∀ i : Ω, g • i = i)
    (j : Ω)
    (hmove : (∀ g ∈ Q, ∀ i : Ω, g • i = i) →
      ∃ g ∈ Q, g • (coordinates V hV w j : W) ≠ (coordinates V hV w j : W)) :
    ¬ Q.toSubgroup ≤ MulAction.stabilizer H w := by
  intro hQfix
  have hQcolor : Q.toSubgroup ≤ Coloring.colorStabilizer (H := H) color := by
    intro g hg
    exact hcolor g (hQJ hg) (MulAction.mem_stabilizer_iff.mp (hQfix hg))
  have hfixed := hblocks hQcolor
  obtain ⟨g, hg, hgmoved⟩ := hmove hfixed
  exact vector_moved_of_fixed_block_coordinate_moved V hperm hV w g j
    (hfixed g hg j) hgmoved (MulAction.mem_stabilizer_iff.mp (hQfix hg))

include hperm in
/-- A local movement property on one actual coordinate gives the prime
divisor of the vector orbit, once all ambient Sylows lie in J. -/
theorem prime_dvd_vectorStabilizer_index_of_local_support [Finite H]
    (w : W) (color : Ω → C) (J : Subgroup H) (p : ℕ) (hp : p.Prime)
    (hQJ : ∀ Q : Sylow p H, Q.toSubgroup ≤ J)
    (hcolor : ∀ g : H, g ∈ J → g • w = w → ∀ i, color (g • i) = color i)
    (hblocks : ∀ Q : Sylow p H,
      Q.toSubgroup ≤ Coloring.colorStabilizer (H := H) color →
      ∀ g ∈ Q, ∀ i : Ω, g • i = i)
    (j : Ω)
    (hmove : ∀ Q : Sylow p H, (∀ g ∈ Q, ∀ i : Ω, g • i = i) →
      ∃ g ∈ Q, g • (coordinates V hV w j : W) ≠ (coordinates V hV w j : W)) :
    p ∣ (MulAction.stabilizer H w).index := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  by_contra hnot
  obtain ⟨Q, hQ⟩ :=
    (not_dvd_index_iff_exists_sylow_le hp (MulAction.stabilizer H w)).mp hnot
  exact sylow_not_le_vectorStabilizer_of_moved_coordinate V hperm hV w color J Q
    (hQJ Q) hcolor (hblocks Q) j (hmove Q) hQ

end Huppert.BlockCoordinates
