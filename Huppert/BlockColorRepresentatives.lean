import Huppert.BlockCoordinates
import Huppert.OrbitColorRepresentatives

/-!
# Actual direct-sum vectors from orbit-separated color representatives

Zero coordinates are allowed in this construction. One nonzero color
guarantees a nonzero coordinate and hence a nonzero vector. The stabilizer
of the assembled vector inside J preserves the coloring by coordinate
uniqueness and the proved orbit separation of transported representatives.
-/

namespace Huppert.BlockCoordinates

variable {k W Ω H C : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Group H] [MulAction H Ω] [DistribMulAction H W]
variable (V : Ω → Submodule k W)
variable (hperm : ∀ (g : H) (j : Ω) (v : W), v ∈ V j → g • v ∈ V (g • j))

/-- Transport the representatives selected on the J-orbit source of a block. -/
noncomputable def blockColorRepresentative (J : Subgroup H)
    (u : ∀ j, C → V j) (j : Ω) (c : C) : V j :=
  OrbitLabels.colorRepresentative (fun i => (V i : Set W))
    (fun (g : J) i w hw => hperm (g : H) i w hw) u j c

@[simp] theorem blockColorRepresentative_val (J : Subgroup H)
    (u : ∀ j, C → V j) (j : Ω) (c : C) :
    (blockColorRepresentative V hperm J u j c : W) =
      (OrbitLabels.transporter J j : H) • (u (OrbitLabels.representative J j) c : W) := rfl

/-- A J-action taking one transported representative to another forces
the colors to agree, from local stabilizer-orbit separation alone. -/
theorem blockColorRepresentative_separated (J : Subgroup H) (u : ∀ j, C → V j)
    (hsep : ∀ j (g : MulAction.stabilizer H j), (g : H) ∈ J → ∀ c d,
      (g : H) • (u j c : W) = (u j d : W) → c = d)
    (g : H) (hg : g ∈ J) (j : Ω) (c d : C)
    (heq : g • (blockColorRepresentative V hperm J u j c : W) =
      (blockColorRepresentative V hperm J u (g • j) d : W)) : c = d := by
  let S : Ω → Set W := fun i => (V i : Set W)
  have hS : ∀ (s : J) (i : Ω) (w : W), w ∈ S i → s • w ∈ S (s • i) :=
    fun s i w hw => hperm (s : H) i w hw
  have hlocal : OrbitLabels.StabilizerSeparated S hS u := by
    intro i s hs c d h
    let sH : MulAction.stabilizer H i := ⟨(s : H), MulAction.mem_stabilizer_iff.mpr hs⟩
    exact hsep i sH s.property c d (congrArg Subtype.val h)
  exact OrbitLabels.colorRepresentative_separated S hS u hlocal (⟨g, hg⟩ : J) j c d
    (Subtype.ext heq)

/-- Any local coordinate property preserved by the actual transports is
retained by the transported representative of that color. -/
theorem blockColorRepresentative_property (J : Subgroup H) (u : ∀ j, C → V j)
    (P : ∀ j, V j → Prop)
    (hP : ∀ (g : J) (i j : Ω) (hg : (g : H) • i = j) (v : V i), P i v →
      P j ⟨(g : H) • (v : W), by simpa only [hg] using hperm (g : H) i v v.property⟩)
    (c : C) (hu : ∀ i, P i (u i c)) (j : Ω) :
    P j (blockColorRepresentative V hperm J u j c) :=
  OrbitLabels.colorRepresentative_property (fun i => (V i : Set W))
    (fun (g : J) i w hw => hperm (g : H) i w hw) u P hP c hu j

/-- Transport does not turn a nonzero local representative into zero. -/
theorem blockColorRepresentative_ne_zero (J : Subgroup H) (u : ∀ j, C → V j)
    (c : C) (hu : ∀ i, (u i c : W) ≠ 0) (j : Ω) :
    (blockColorRepresentative V hperm J u j c : W) ≠ 0 := by
  rw [blockColorRepresentative_val]
  exact (smul_ne_zero_iff_ne (OrbitLabels.transporter J j : H)).mpr (hu _)

section Assembly

variable [Fintype Ω]

/-- The actual vector assembled from one transported representative per block. -/
noncomputable def coloredVector (J : Subgroup H) (u : ∀ j, C → V j) (color : Ω → C) : W :=
  assemble V (fun j => blockColorRepresentative V hperm J u j (color j))

variable (hV : Function.Bijective (assemble V))

/-- The prescribed representatives are exactly the vector's block coordinates. -/
theorem coordinates_coloredVector (J : Subgroup H) (u : ∀ j, C → V j)
    (color : Ω → C) (j : Ω) :
    coordinates V hV (coloredVector V hperm J u color) j =
      blockColorRepresentative V hperm J u j (color j) := by
  unfold coloredVector
  rw [coordinates_assemble]

include hV in
/-- Actual fixed vectors yield color-preserving elements, without taking
the desired global color invariance as an input. -/
theorem fixed_coloredVector_preserves_color (J : Subgroup H) (u : ∀ j, C → V j)
    (hsep : ∀ j (g : MulAction.stabilizer H j), (g : H) ∈ J → ∀ c d,
      (g : H) • (u j c : W) = (u j d : W) → c = d)
    (color : Ω → C) (g : H) (hg : g ∈ J)
    (hfix : g • coloredVector V hperm J u color = coloredVector V hperm J u color) :
    ∀ j, color (g • j) = color j := by
  intro j
  have hc := coordinates_smul V hV hperm g (coloredVector V hperm J u color) j
  rw [hfix, coordinates_coloredVector, coordinates_coloredVector] at hc
  exact (blockColorRepresentative_separated V hperm J u hsep g hg j
    (color j) (color (g • j)) hc.symm).symm

/-- A color occurring at a block keeps any transport-stable local
property on that actual coordinate of the assembled vector. -/
theorem coloredVector_coordinate_property (J : Subgroup H) (u : ∀ j, C → V j)
    (P : ∀ j, V j → Prop)
    (hP : ∀ (g : J) (i j : Ω) (hg : (g : H) • i = j) (v : V i), P i v →
      P j ⟨(g : H) • (v : W), by simpa only [hg] using hperm (g : H) i v v.property⟩)
    (color : Ω → C) (c : C) (hu : ∀ i, P i (u i c))
    (hoccurs : ∃ j, color j = c) :
    ∃ j, P j (coordinates V hV (coloredVector V hperm J u color) j) := by
  obtain ⟨j, hj⟩ := hoccurs
  refine ⟨j, ?_⟩
  rw [coordinates_coloredVector, hj]
  exact blockColorRepresentative_property V hperm J u P hP c hu j

/-- If at least one occurring color has nonzero local representatives,
the assembled vector has a nonzero coordinate. -/
theorem coloredVector_has_nonzero_coordinate (J : Subgroup H) (u : ∀ j, C → V j)
    (color : Ω → C) (c₀ : C)
    (hu : ∀ i c, c ≠ c₀ → (u i c : W) ≠ 0)
    (hoccurs : ∃ j, color j ≠ c₀) :
    ∃ j, (coordinates V hV (coloredVector V hperm J u color) j : W) ≠ 0 := by
  obtain ⟨j, hj⟩ := hoccurs
  refine ⟨j, ?_⟩
  rw [coordinates_coloredVector]
  exact blockColorRepresentative_ne_zero V hperm J u (color j) (fun i => hu i (color j) hj) j

include hperm in
/-- A moved coordinate in a fixed block forces movement of the whole vector. -/
theorem vector_moved_of_fixed_block_coordinate_moved (w : W) (g : H) (j : Ω)
    (hj : g • j = j)
    (hmove : g • (coordinates V hV w j : W) ≠ (coordinates V hV w j : W)) :
    g • w ≠ w := by
  intro hfix
  have hc := coordinates_smul V hV hperm g w j
  rw [hfix, hj] at hc
  exact hmove hc.symm

end Assembly

end Huppert.BlockCoordinates
