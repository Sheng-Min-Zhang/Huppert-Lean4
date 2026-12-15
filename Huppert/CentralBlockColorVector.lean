import Huppert.CentralThreeRepresentatives

/-!
# The actual three-color vector with a good nonzero coordinate

On each orbit source the representatives are 0, u, and zu. Their
separation is deduced from the central coprime-action argument. A color
re-encoding ensures a nonzero coordinate occurs. Any local property
already proved to survive z and actual block transport is retained on
that coordinate, including full prime support when its model-transport
lemma is supplied.
-/

namespace Huppert.BlockCoordinates

variable {k W Ω H : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Group H] [MulAction H Ω] [DistribMulAction H W]
variable (V : Ω → Submodule k W)
variable (hperm : ∀ (g : H) (j : Ω) (v : W), v ∈ V j → g • v ∈ V (g • j))

/-- The three local representatives, living in the actual block subtypes. -/
def centralBlockRepresentative (z : H) (hzblocks : ∀ j : Ω, z • j = j)
    (u : ∀ j, V j) (j : Ω) : Option Bool → V j
  | none => 0
  | some false => u j
  | some true => ⟨z • (u j : W), by
      simpa only [hzblocks j] using hperm z j (u j) (u j).property⟩

theorem centralBlockRepresentative_val (z : H) (hzblocks : ∀ j : Ω, z • j = j)
    (u : ∀ j, V j) (j : Ω) (c : Option Bool) :
    (centralBlockRepresentative V hperm z hzblocks u j c : W) =
      threeRepresentative (u j : W) (z • (u j : W)) c := by
  cases c with
  | none => rfl
  | some c => cases c <;> rfl

/-- Every nonzero color is represented by a nonzero block vector. -/
theorem centralBlockRepresentative_ne_zero (z : H) (hzblocks : ∀ j : Ω, z • j = j)
    (u : ∀ j, V j) (hu : ∀ j, (u j : W) ≠ 0) (j : Ω)
    (c : Option Bool) (hc : c ≠ none) :
    (centralBlockRepresentative V hperm z hzblocks u j c : W) ≠ 0 := by
  rw [centralBlockRepresentative_val]
  exact threeRepresentative_property (u j : W) (z • (u j : W)) (fun w => w ≠ 0)
    (hu j) ((smul_ne_zero_iff_ne z).mpr (hu j)) c hc

/-- A local property shared by u and zu is available for either nonzero color. -/
theorem centralBlockRepresentative_property (z : H) (hzblocks : ∀ j : Ω, z • j = j)
    (u : ∀ j, V j) (P : ∀ j, V j → Prop)
    (hu : ∀ j, P j (u j))
    (hzu : ∀ j, P j ⟨z • (u j : W), by
      simpa only [hzblocks j] using hperm z j (u j) (u j).property⟩)
    (j : Ω) (c : Option Bool) (hc : c ≠ none) :
    P j (centralBlockRepresentative V hperm z hzblocks u j c) := by
  cases c with
  | none => exact False.elim (hc rfl)
  | some c =>
    cases c
    · exact hu j
    · exact hzu j

variable [Finite H]

/-- The local stabilizer-orbit separation needed by the block transport
construction follows from the actual central-prime hypotheses. -/
theorem centralBlockRepresentative_separated
    (z : H) (hzblocks : ∀ j : Ω, z • j = j) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, z • w = w → w = 0)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J)
    (u : ∀ j, V j) (hu : ∀ j, (u j : W) ≠ 0)
    (j : Ω) (g : MulAction.stabilizer H j) (hg : (g : H) ∈ J) (c d : Option Bool)
    (heq : (g : H) • (centralBlockRepresentative V hperm z hzblocks u j c : W) =
      (centralBlockRepresentative V hperm z hzblocks u j d : W)) : c = d := by
  rw [centralBlockRepresentative_val, centralBlockRepresentative_val] at heq
  exact central_threeRepresentative_separated z b hb hz hcentral hfixed J hJ
    (u j : W) (hu j) (⟨(g : H), hg⟩ : J) c d heq

variable [Fintype Ω] [Nonempty Ω]

/-- Complete actual vector construction for the nonsemilinear coloring
step, retaining a transport-stable good property on a nonzero coordinate. -/
theorem exists_central_threeColor_vector
    (hV : Function.Bijective (assemble V))
    (z : H) (hzblocks : ∀ j : Ω, z • j = j) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, z • w = w → w = 0)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J)
    (u : ∀ j, V j) (hu : ∀ j, (u j : W) ≠ 0)
    (P : ∀ j, V j → Prop) (huP : ∀ j, P j (u j))
    (hzuP : ∀ j, P j ⟨z • (u j : W), by
      simpa only [hzblocks j] using hperm z j (u j) (u j).property⟩)
    (hP : ∀ (g : J) (i j : Ω) (hg : (g : H) • i = j) (v : V i), P i v →
      P j ⟨(g : H) • (v : W), by simpa only [hg] using hperm (g : H) i v v.property⟩)
    (color : Ω → Option Bool) :
    ∃ w : W, w ≠ 0 ∧
      (∀ (g : H), g ∈ J → g • w = w → ∀ j, color (g • j) = color j) ∧
      ∃ j, (coordinates V hV w j : W) ≠ 0 ∧ P j (coordinates V hV w j) := by
  classical
  let reps := centralBlockRepresentative V hperm z hzblocks u
  obtain ⟨e, j, hj⟩ := exists_threeColor_reencoding color
  let d : Ω → Option Bool := fun i => e (color i)
  let w := coloredVector V hperm J reps d
  have hsep : ∀ i (g : MulAction.stabilizer H i), (g : H) ∈ J → ∀ c d,
      (g : H) • (reps i c : W) = (reps i d : W) → c = d :=
    centralBlockRepresentative_separated V hperm z hzblocks b hb hz hcentral hfixed J hJ u hu
  have hjnonzero : (coordinates V hV w j : W) ≠ 0 := by
    rw [coordinates_coloredVector]
    exact blockColorRepresentative_ne_zero V hperm J reps (d j)
      (fun i => centralBlockRepresentative_ne_zero V hperm z hzblocks u hu i (d j) hj) j
  have hjP : P j (coordinates V hV w j) := by
    rw [coordinates_coloredVector]
    exact blockColorRepresentative_property V hperm J reps P hP (d j)
      (fun i => centralBlockRepresentative_property V hperm z hzblocks u P huP hzuP i (d j) hj) j
  have hw : w ≠ 0 := by
    intro hwzero
    have hzero : assemble V (fun i => (0 : V i)) = 0 := by simp [assemble]
    have hc := coordinates_assemble V hV (fun i => (0 : V i))
    rw [hzero] at hc
    apply hjnonzero
    rw [hwzero, hc]
    rfl
  refine ⟨w, hw, ?_, j, hjnonzero, hjP⟩
  intro g hg hgw i
  apply e.injective
  exact fixed_coloredVector_preserves_color V hperm hV J reps hsep d g hg hgw i

end Huppert.BlockCoordinates
