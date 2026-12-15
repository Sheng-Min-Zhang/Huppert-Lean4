import Mathlib.Algebra.DirectSum.Module
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Coordinates on an actual internal direct sum

The coordinate transformation law is proved from uniqueness of the direct
sum decomposition and the hypothesis that the group permutes its subspaces.
The full-support domain consists of actual vectors in the ambient module.
-/

namespace Huppert.BlockCoordinates

open Finset
variable {k W Ω H : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Fintype Ω] [DecidableEq Ω] [Group H] [MulAction H Ω] [DistribMulAction H W]

variable (V : Ω → Submodule k W)

/-- The finite direct-sum map, with codomain the original vector space. -/
def assemble (u : ∀ j, V j) : W := ∑ j, (u j : W)

/-- The usual internal-direct-sum hypothesis implies bijectivity of the
finite assembly map. -/
theorem assemble_bijective (hV : DirectSum.IsInternal V) :
    Function.Bijective (assemble V) := by
  let e := (DirectSum.linearEquivFunOnFintype k Ω (fun j => V j)).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV)
  have he : (e : (∀ j, V j) → W) = assemble V := by
    funext u
    let d := (DirectSum.linearEquivFunOnFintype k Ω (fun j => V j)).symm u
    change DirectSum.coeLinearMap V d = ∑ j, (u j : W)
    rw [← DirectSum.sum_univ_of d, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [DirectSum.coeLinearMap_of]
    rfl
  rw [← he]
  exact e.bijective

variable (hV : Function.Bijective (assemble V))

/-- Unique coordinates supplied by the direct-sum decomposition. -/
noncomputable def coordinates (w : W) : ∀ j, V j :=
  (Equiv.ofBijective (assemble V) hV).symm w

omit [DecidableEq Ω] in
@[simp] theorem assemble_coordinates (w : W) :
    assemble V (coordinates V hV w) = w :=
  (Equiv.ofBijective (assemble V) hV).apply_symm_apply w

omit [DecidableEq Ω] in
@[simp] theorem coordinates_assemble (u : ∀ j, V j) :
    coordinates V hV (assemble V u) = u :=
  (Equiv.ofBijective (assemble V) hV).symm_apply_apply u

variable (hperm : ∀ (g : H) (j : Ω) (v : W), v ∈ V j → g • v ∈ V (g • j))

omit [DecidableEq Ω] in
include hperm in
/-- Permuting the blocks and acting on each vector determines the
coordinates of the transformed ambient vector. -/
theorem coordinates_smul (g : H) (w : W) (j : Ω) :
    (coordinates V hV (g • w) (g • j) : W) = g • (coordinates V hV w j : W) := by
  let u : ∀ i, V i := fun i =>
    ⟨g • (coordinates V hV w (g⁻¹ • i) : W), by
      simpa using hperm g (g⁻¹ • i) _ (coordinates V hV w (g⁻¹ • i)).property⟩
  have hu : assemble V u = g • w := by
    calc
      assemble V u = ∑ i, g • (coordinates V hV w (g⁻¹ • i) : W) := rfl
      _ = ∑ i, g • (coordinates V hV w i : W) :=
        Equiv.sum_comp (MulAction.toPerm g⁻¹)
          (fun i => g • (coordinates V hV w i : W))
      _ = g • assemble V (coordinates V hV w) := (smul_sum ..).symm
      _ = g • w := by rw [assemble_coordinates]
  have hc : coordinates V hV (g • w) = u := by
    rw [← hu, coordinates_assemble]
  rw [hc]
  change g • (coordinates V hV w (g⁻¹ • (g • j)) : W) = _
  exact congrArg (fun i => g • (coordinates V hV w i : W)) (inv_smul_smul g j)

/-- Vectors whose every block component is nonzero form an invariant set. -/
def fullSupport : SubMulAction H W where
  carrier := {w | ∀ j, (coordinates V hV w j : W) ≠ 0}
  smul_mem' g w hw j := by
    have h := coordinates_smul V hV hperm g w (g⁻¹ • j)
    have hj := congrArg (fun i => (coordinates V hV (g • w) i : W))
      (smul_inv_smul g j)
    rw [hj] at h
    rw [h]
    exact (smul_ne_zero_iff_ne g).mpr (hw (g⁻¹ • j))

/-- The nonzero part of one block, as actual ambient vectors. -/
def NonzeroBlock (j : Ω) := {w : W // w ∈ V j ∧ w ≠ 0}

/-- Transport along a group element maps one punctured block to another. -/
def transport (g : H) (j : Ω) (u : NonzeroBlock V j) : NonzeroBlock V (g • j) :=
  ⟨g • u.val, hperm g j _ u.property.1, (smul_ne_zero_iff_ne g).mpr u.property.2⟩

/-- The block stabilizer acts on its nonzero vectors. -/
abbrev nonzeroBlockAction (j : Ω) :
    MulAction (MulAction.stabilizer H j) (NonzeroBlock V j) where
  smul g u := ⟨(g : H) • u.val, by
    constructor
    · simpa only [MulAction.mem_stabilizer_iff.mp g.property] using
        hperm (g : H) j u.val u.property.1
    · exact (smul_ne_zero_iff_ne (g : H)).mpr u.property.2⟩
  one_smul u := Subtype.ext (one_smul H u.val)
  mul_smul g h u := Subtype.ext (mul_smul (g : H) (h : H) u.val)

/-- The concrete stabilizer action, exposed without a local instance. -/
def stabilizerAct (j : Ω) (g : MulAction.stabilizer H j)
    (u : NonzeroBlock V j) : NonzeroBlock V j :=
  (nonzeroBlockAction V hperm j).smul g u

/-- Pull the j-th nonzero coordinate back to the chosen base block. -/
noncomputable def baseCoordinate (j₀ : Ω) (t : Ω → H)
    (ht : ∀ j, t j • j₀ = j)
    (w : fullSupport V hV hperm) (j : Ω) : NonzeroBlock V j₀ :=
  ⟨(t j)⁻¹ • (coordinates V hV w.val j : W), by
    constructor
    · have h := hperm (t j)⁻¹ j _ (coordinates V hV w.val j).property
      have heq : (t j)⁻¹ • j = j₀ :=
        (congrArg (fun i => (t j)⁻¹ • i) (ht j)).symm.trans (inv_smul_smul (t j) j₀)
      simpa only [heq] using h
    · exact (smul_ne_zero_iff_ne (t j)⁻¹).mpr (w.property j)⟩

/-- Prescribing one nonzero base-block vector for each block gives a
full-support ambient vector, by transport and summation. -/
noncomputable def fromBaseCoordinates (j₀ : Ω) (t : Ω → H)
    (ht : ∀ j, t j • j₀ = j) (u : Ω → NonzeroBlock V j₀) :
    fullSupport V hV hperm := by
  let a : ∀ j, V j := fun j => ⟨t j • (u j).val, by
    simpa only [ht j] using hperm (t j) j₀ _ (u j).property.1⟩
  refine ⟨assemble V a, ?_⟩
  intro j
  rw [coordinates_assemble]
  exact (smul_ne_zero_iff_ne (t j)).mpr (u j).property.2

omit [DecidableEq Ω] in
theorem baseCoordinate_fromBaseCoordinates (j₀ : Ω) (t : Ω → H)
    (ht : ∀ j, t j • j₀ = j) (u : Ω → NonzeroBlock V j₀) (j : Ω) :
    baseCoordinate V hV hperm j₀ t ht
      (fromBaseCoordinates V hV hperm j₀ t ht u) j = u j := by
  apply Subtype.ext
  change (t j)⁻¹ • (coordinates V hV (assemble V _) j : W) = (u j).val
  rw [coordinates_assemble]
  exact inv_smul_smul (t j) (u j).val

/-- Every prescribed value of the summed statistic is obtained by an
actual vector with all block components nonzero. No division by the
number of blocks is involved. -/
theorem sum_baseCoordinate_surjective {R : Type*} [AddCommGroup R]
    (j₀ : Ω) (t : Ω → H) (ht : ∀ j, t j • j₀ = j)
    (f : NonzeroBlock V j₀ → R) (hf : Function.Surjective f) :
    Function.Surjective (fun w : fullSupport V hV hperm =>
      ∑ j, f (baseCoordinate V hV hperm j₀ t ht w j)) := by
  intro y
  obtain ⟨u₀, hu₀⟩ := hf 0
  obtain ⟨u₁, hu₁⟩ := hf y
  let u : Ω → NonzeroBlock V j₀ := fun j => if j = j₀ then u₁ else u₀
  refine ⟨fromBaseCoordinates V hV hperm j₀ t ht u, ?_⟩
  simp only [baseCoordinate_fromBaseCoordinates]
  simp [u, apply_ite f, hu₀, hu₁]

end Huppert.BlockCoordinates
