import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Semiconj.Basic
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Aut
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Minimal
import Mathlib.Order.ModularLattice
import Mathlib.Order.SupIndep
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Huppert's ρ–σ problem for class sizes, finite solvable groups
Lean 4.31.0, mathlib fabf563a7c95a166b8d7b6efca11c8b4dc9d911f.
This file contains the proofs and imports only Mathlib and Lean.
Search for “namespace Huppert.Paper” for the numbered results.
The four cited results are explicit parameters, see FourLiteratureInputs.
-/
set_option maxHeartbeats 0

/- Huppert.BlockCoordinates -/
section File0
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
end File0

/- Huppert.AffineSum -/
section File1
/-!
# Summing local affine translations

This file checks the algebraic core of the manuscript's affine-sum lemma.
The multiplier on the whole acting group and the local translation identity
are explicit inputs.  Their construction from block stabilizers, and the
equivariance of the original vector statistic, are not asserted here.
-/

namespace Huppert.AffineSum

open Finset

variable {H Ω R : Type*} [Group H] [Fintype Ω] [MulAction H Ω] [CommRing R]

/-- The sum of local translations over all blocks. -/
def kappa (c : H → Ω → R) (g : H) : R := ∑ j, c g j

/-- A permutation of the block set preserves a symbolic finite sum. -/
theorem sum_smul (f : Ω → R) (h : H) :
    (∑ j, f (h • j)) = ∑ j, f j :=
  Equiv.sum_comp (MulAction.toPerm h) f

/-- The blockwise affine composition identity sums to a cocycle identity
on the whole acting group. -/
theorem kappa_mul (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (g h : H) :
    kappa c (g * h) = (χ g : R) * kappa c h + kappa c g := by
  calc
    kappa c (g * h) = ∑ j, ((χ g : R) * c h j + c g (h • j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hc g h j
    _ = (χ g : R) * (∑ j, c h j) + ∑ j, c g (h • j) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (χ g : R) * kappa c h + kappa c g := by
      rw [sum_smul]
      rfl

/-- The cocycle vanishes at the identity; no separate normalization
assumption on the local translations is needed. -/
theorem kappa_one (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j)) :
    kappa c 1 = 0 := by
  have h := kappa_mul χ c hc (1 : H) (1 : H)
  simp only [one_mul, map_one, Units.val_one] at h
  have hcancel : kappa c 1 + kappa c 1 = kappa c 1 + 0 := by
    simpa only [add_zero] using h.symm
  exact add_left_cancel hcancel

/-- The affine map determined by the multiplier and the summed translation. -/
def affineMap (χ : H →* Rˣ) (c : H → Ω → R) (g : H) (y : R) : R :=
  (χ g : R) * y + kappa c g

theorem affineMap_one (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (y : R) : affineMap χ c 1 y = y := by
  simp only [affineMap, map_one, Units.val_one, one_mul, kappa_one χ c hc, add_zero]

/-- Composition of the affine maps follows the multiplication in H. -/
theorem affineMap_mul (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (g h : H) (y : R) :
    affineMap χ c (g * h) y = affineMap χ c g (affineMap χ c h y) := by
  simp only [affineMap, map_mul, Units.val_mul, kappa_mul χ c hc,
    mul_add, mul_assoc, add_assoc]

/-- The summed affine formulas define a genuine group action on R. -/
@[reducible] def action (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j)) :
    MulAction H R where
  smul := affineMap χ c
  one_smul := affineMap_one χ c hc
  mul_smul := affineMap_mul χ c hc

/-- The action gives a homomorphism on H itself, not only on a block stabilizer. -/
def permHom (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j)) :
    H →* Equiv.Perm R := by
  letI : MulAction H R := action χ c hc
  exact MulAction.toPermHom H R

/-- The permutation homomorphism has precisely the desired affine formula. -/
theorem permHom_apply (χ : H →* Rˣ) (c : H → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (g : H) (y : R) :
    permHom χ c hc g y = (χ g : R) * y + kappa c g :=
  rfl

end Huppert.AffineSum
end File1

/- Huppert.MultiplierExtension -/
section File2
/-!
# Extending a multiplier from a block stabilizer

If H = J*S with J normal, a homomorphism on S which kills J ∩ S descends
through the surjective map S → H/J and hence extends to H while killing J.
No finiteness or commutativity of the target group is required.
-/

namespace Huppert

variable {H A : Type*} [Group H] [Group A]

/-- Multiplication coverage makes the restriction of the quotient map
to S surjective. -/
theorem quotient_subtype_surjective_of_coverage
    (J S : Subgroup H) [J.Normal]
    (hcover : ∀ h : H, ∃ j ∈ J, ∃ s : S, j * (s : H) = h) :
    Function.Surjective ((QuotientGroup.mk' J).comp S.subtype) := by
  intro q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective J q
  obtain ⟨j, hj, s, hs⟩ := hcover h
  refine ⟨s, ?_⟩
  change QuotientGroup.mk' J (s : H) = QuotientGroup.mk' J h
  have hjq : QuotientGroup.mk' J j = 1 := (QuotientGroup.eq_one_iff j).mpr hj
  rw [← hs, map_mul, hjq, one_mul]

/-- The multiplier extends to the whole group and is trivial on J.
The extension is constructed through H/J, rather than postulated. -/
theorem exists_multiplier_extension
    (J S : Subgroup H) [J.Normal]
    (hcover : ∀ h : H, ∃ j ∈ J, ∃ s : S, j * (s : H) = h)
    (lambda : S →* A)
    (hkill : ∀ s : S, (s : H) ∈ J → lambda s = 1) :
    ∃ chi : H →* A,
      (∀ s : S, chi (s : H) = lambda s) ∧ (∀ j ∈ J, chi j = 1) := by
  classical
  let q : S →* H ⧸ J := (QuotientGroup.mk' J).comp S.subtype
  have hq : Function.Surjective q :=
    quotient_subtype_surjective_of_coverage J S hcover
  have hker : q.ker ≤ lambda.ker := by
    intro s hs
    apply MonoidHom.mem_ker.mpr
    apply hkill s
    exact (QuotientGroup.eq_one_iff (s : H)).mp (MonoidHom.mem_ker.mp hs)
  let psi : H ⧸ J →* A := q.liftOfSurjective hq ⟨lambda, hker⟩
  have hpsi (s : S) : psi (q s) = lambda s := by
    exact q.liftOfRightInverse_comp_apply (Function.surjInv hq)
      (Function.rightInverse_surjInv hq) ⟨lambda, hker⟩ s
  let chi : H →* A := psi.comp (QuotientGroup.mk' J)
  refine ⟨chi, ?_, ?_⟩
  · intro s
    exact hpsi s
  · intro j hj
    change psi (QuotientGroup.mk' J j) = 1
    have hjq : QuotientGroup.mk' J j = 1 := (QuotientGroup.eq_one_iff j).mpr hj
    rw [hjq, map_one]

/-- The extension is unique: its values on a product j*s are forced. -/
theorem multiplier_extension_unique
    (J S : Subgroup H)
    (hcover : ∀ h : H, ∃ j ∈ J, ∃ s : S, j * (s : H) = h)
    (lambda : S →* A) (chi chi' : H →* A)
    (hext : ∀ s : S, chi (s : H) = lambda s)
    (hext' : ∀ s : S, chi' (s : H) = lambda s)
    (hkill : ∀ j ∈ J, chi j = 1)
    (hkill' : ∀ j ∈ J, chi' j = 1) :
    chi = chi' := by
  apply MonoidHom.ext
  intro h
  obtain ⟨j, hj, s, hs⟩ := hcover h
  rw [← hs, map_mul, map_mul, hkill j hj, hkill' j hj, hext s, hext' s]

/-- Transitivity of J on the block set gives H = J*Stab_H(j0). -/
theorem normal_subgroup_stabilizer_coverage {Omega : Type*} [MulAction H Omega]
    (J : Subgroup H) [MulAction.IsPretransitive J Omega] (j0 : Omega) :
    ∀ h : H, ∃ j ∈ J, ∃ s : MulAction.stabilizer H j0, j * (s : H) = h := by
  intro h
  obtain ⟨j, hj⟩ := MulAction.exists_smul_eq J j0 (h • j0)
  change (j : H) • j0 = h • j0 at hj
  have hs : (j : H)⁻¹ * h ∈ MulAction.stabilizer H j0 := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, ← hj, inv_smul_smul]
  refine ⟨(j : H), j.property, ⟨(j : H)⁻¹ * h, hs⟩, ?_⟩
  simp

/-- The block-stabilizer form used at the start of the affine-sum lemma. -/
theorem exists_multiplier_extension_of_transitive_normal
    {Omega : Type*} [MulAction H Omega]
    (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J Omega] (j0 : Omega)
    (lambda : MulAction.stabilizer H j0 →* A)
    (hkill : ∀ s : MulAction.stabilizer H j0, (s : H) ∈ J → lambda s = 1) :
    ∃ chi : H →* A,
      (∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s) ∧
      (∀ j ∈ J, chi j = 1) :=
  exists_multiplier_extension J (MulAction.stabilizer H j0)
    (normal_subgroup_stabilizer_coverage J j0) lambda hkill

end Huppert
end File2

/- Huppert.BlockTransitions -/
section File3
/-!
# Transport between blocks and the global affine cocycle

Transports from a base block define transition elements in its stabilizer.
Their exact multiplication identity turns a local affine translation cocycle
into the blockwise cocycle required by `AffineSum`.
-/

namespace Huppert

variable {H Omega : Type*} [Group H] [MulAction H Omega]

/-- The transition element associated to chosen transports from the base block. -/
def blockTransition (j0 : Omega) (t : Omega → H)
    (ht : ∀ j, t j • j0 = j) (g : H) (j : Omega) : MulAction.stabilizer H j0 :=
  ⟨(t (g • j))⁻¹ * g * t j, by
    apply MulAction.mem_stabilizer_iff.mpr
    calc
      ((t (g • j))⁻¹ * g * t j) • j0 = (t (g • j))⁻¹ • (g • j) := by
        rw [mul_smul, mul_smul, ht j]
      _ = (t (g • j))⁻¹ • (t (g • j) • j0) :=
        congrArg (fun z => (t (g • j))⁻¹ • z) (ht (g • j)).symm
      _ = j0 := inv_smul_smul (t (g • j)) j0⟩

@[simp] theorem blockTransition_val (j0 : Omega) (t : Omega → H)
    (ht : ∀ j, t j • j0 = j) (g : H) (j : Omega) :
    (blockTransition j0 t ht g j : H) = (t (g • j))⁻¹ * g * t j :=
  rfl

/-- The transport cancellations give the exact transition multiplication law. -/
theorem blockTransition_mul (j0 : Omega) (t : Omega → H)
    (ht : ∀ j, t j • j0 = j) (g h : H) (j : Omega) :
    blockTransition j0 t ht (g * h) j =
      blockTransition j0 t ht g (h • j) * blockTransition j0 t ht h j := by
  apply Subtype.ext
  change (t ((g * h) • j))⁻¹ * (g * h) * t j =
    ((t (g • (h • j)))⁻¹ * g * t (h • j)) *
      ((t (h • j))⁻¹ * h * t j)
  simp only [mul_smul, mul_assoc, mul_inv_cancel_left]

/-- A global multiplier trivial on all transports evaluates every transition
over g to the same value chi(g), independently of the block. -/
theorem blockTransition_multiplier {A : Type*} [Group A]
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (chi : H →* A) (lambda : MulAction.stabilizer H j0 →* A)
    (hext : ∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1) (g : H) (j : Omega) :
    lambda (blockTransition j0 t ht g j) = chi g := by
  rw [← hext (blockTransition j0 t ht g j)]
  change chi ((t (g • j))⁻¹ * g * t j) = chi g
  simp only [map_mul, map_inv, htrans, inv_one, one_mul, mul_one]

section AffineTranslations

variable {R : Type*} [CommRing R]

/-- Local translations evaluated on the transition elements. -/
def blockTranslations (j0 : Omega) (t : Omega → H)
    (ht : ∀ j, t j • j0 = j)
    (c0 : MulAction.stabilizer H j0 → R) (g : H) (j : Omega) : R :=
  c0 (blockTransition j0 t ht g j)

/-- The lifted translations satisfy precisely the blockwise hypothesis of
`AffineSum.kappa_mul`. -/
theorem blockTranslations_mul
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (chi : H →* Rˣ) (lambda : MulAction.stabilizer H j0 →* Rˣ)
    (hext : ∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1)
    (c0 : MulAction.stabilizer H j0 → R)
    (hc0 : ∀ a b, c0 (a * b) = (lambda a : R) * c0 b + c0 a)
    (g h : H) (j : Omega) :
    blockTranslations j0 t ht c0 (g * h) j =
      (chi g : R) * blockTranslations j0 t ht c0 h j +
        blockTranslations j0 t ht c0 g (h • j) := by
  unfold blockTranslations
  rw [blockTransition_mul, hc0,
    blockTransition_multiplier j0 t ht chi lambda hext htrans g (h • j)]

variable [Fintype Omega]

/-- The actual affine permutation homomorphism on the entire acting group. -/
def blockAffinePermHom
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (chi : H →* Rˣ) (lambda : MulAction.stabilizer H j0 →* Rˣ)
    (hext : ∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1)
    (c0 : MulAction.stabilizer H j0 → R)
    (hc0 : ∀ a b, c0 (a * b) = (lambda a : R) * c0 b + c0 a) :
    H →* Equiv.Perm R :=
  AffineSum.permHom chi (blockTranslations j0 t ht c0)
    (blockTranslations_mul j0 t ht chi lambda hext htrans c0 hc0)

theorem blockAffinePermHom_apply
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (chi : H →* Rˣ) (lambda : MulAction.stabilizer H j0 →* Rˣ)
    (hext : ∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1)
    (c0 : MulAction.stabilizer H j0 → R)
    (hc0 : ∀ a b, c0 (a * b) = (lambda a : R) * c0 b + c0 a)
    (g : H) (y : R) :
    blockAffinePermHom j0 t ht chi lambda hext htrans c0 hc0 g y =
      (chi g : R) * y + ∑ j, c0 (blockTransition j0 t ht g j) :=
  rfl

/-- Combining multiplier extension and block transitions constructs both
the global multiplier and the global affine homomorphism from local data. -/
theorem exists_block_affine_hom_of_transitive_normal
    (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J Omega]
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (htJ : ∀ j, t j ∈ J)
    (lambda : MulAction.stabilizer H j0 →* Rˣ)
    (hkill : ∀ s : MulAction.stabilizer H j0, (s : H) ∈ J → lambda s = 1)
    (c0 : MulAction.stabilizer H j0 → R)
    (hc0 : ∀ a b, c0 (a * b) = (lambda a : R) * c0 b + c0 a) :
    ∃ chi : H →* Rˣ,
      (∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s) ∧
      (∀ j ∈ J, chi j = 1) ∧
      ∃ phi : H →* Equiv.Perm R,
        ∀ g y, phi g y = (chi g : R) * y +
          ∑ j, c0 (blockTransition j0 t ht g j) := by
  obtain ⟨chi, hext, hJ⟩ :=
    exists_multiplier_extension_of_transitive_normal J j0 lambda hkill
  have htrans : ∀ j, chi (t j) = 1 := fun j => hJ (t j) (htJ j)
  exact ⟨chi, hext, hJ,
    blockAffinePermHom j0 t ht chi lambda hext htrans c0 hc0,
    blockAffinePermHom_apply j0 t ht chi lambda hext htrans c0 hc0⟩

end AffineTranslations

end Huppert
end File3

/- Huppert.AffineEquivariance -/
section File4
namespace Huppert.AffineSum
open Finset
variable {H Ω R D : Type*} [Group H] [Fintype Ω] [MulAction H Ω]
  [CommRing R] [MulAction H D]

/-- The statistic obtained by adding the coordinates on the blocks. -/
def statistic (F : D → Ω → R) (w : D) : R := ∑ j, F w j

/-- Local affine transformation laws give the required global equivariance
without dividing by the number of blocks. -/
theorem statistic_smul (χ : H →* Rˣ) (c : H → Ω → R) (F : D → Ω → R)
    (hF : ∀ g w j, F (g • w) (g • j) = (χ g : R) * F w j + c g j)
    (g : H) (w : D) :
    statistic F (g • w) = affineMap χ c g (statistic F w) := by
  calc
    statistic F (g • w) = ∑ j, F (g • w) (g • j) := (sum_smul _ g).symm
    _ = ∑ j, ((χ g : R) * F w j + c g j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hF g w j
    _ = affineMap χ c g (statistic F w) := by
      simp only [affineMap, statistic, kappa, Finset.sum_add_distrib, Finset.mul_sum]

/-- The same formula is expressed by the actual permutation homomorphism. -/
theorem statistic_equivariant (χ : H →* Rˣ) (c : H → Ω → R) (F : D → Ω → R)
    (hc : ∀ g h j, c (g * h) j = (χ g : R) * c h j + c g (h • j))
    (hF : ∀ g w j, F (g • w) (g • j) = (χ g : R) * F w j + c g j)
    (g : H) (w : D) :
    statistic F (g • w) = permHom χ c hc g (statistic F w) :=
  statistic_smul χ c F hF g w

end Huppert.AffineSum

namespace Huppert
variable {H L D Y : Type*} [Group H] [Group L] [MulAction H D] [MulAction L Y]

/-- Equivariance gives an inclusion of stabilizers in the same ambient
group. This is the valid source of the orbit divisibility in the manuscript. -/
theorem stabilizer_le_comap_of_equivariant (φ : H →* L) (s : D → Y)
    (heq : ∀ g w, s (g • w) = φ g • s w) (w : D) :
    MulAction.stabilizer H w ≤ (MulAction.stabilizer L (s w)).comap φ := by
  intro g hg
  change φ g • s w = s w
  rw [← heq, MulAction.mem_stabilizer_iff.mp hg]

/-- A surjection onto the induced acting group turns the stabilizer
inclusion into the precise index divisibility used in the affine lemma. -/
theorem stabilizer_index_dvd_of_surjective_equivariant
    (φ : H →* L) (hφ : Function.Surjective φ) (s : D → Y)
    (heq : ∀ g w, s (g • w) = φ g • s w) (w : D) :
    (MulAction.stabilizer L (s w)).index ∣ (MulAction.stabilizer H w).index := by
  have h := Subgroup.index_dvd_of_le (stabilizer_le_comap_of_equivariant φ s heq w)
  rw [(MulAction.stabilizer L (s w)).index_comap_of_surjective hφ] at h
  exact h

/-- Orbit-cardinality form of the same argument. -/
theorem orbit_ncard_dvd_of_surjective_equivariant
    (φ : H →* L) (hφ : Function.Surjective φ) (s : D → Y)
    (heq : ∀ g w, s (g • w) = φ g • s w) (w : D) :
    (MulAction.orbit L (s w)).ncard ∣ (MulAction.orbit H w).ncard := by
  rw [← MulAction.index_stabilizer L, ← MulAction.index_stabilizer H]
  exact stabilizer_index_dvd_of_surjective_equivariant φ hφ s heq w

end Huppert
end File4

/- Huppert.AffineGroup -/
section File5
/-! The one-dimensional affine group as a concrete subgroup of permutations. -/

namespace Huppert

variable (R : Type*) [CommRing R]

/-- The affine group consists exactly of the permutations y ↦ d*y+c,
with d a unit. For R = ZMod ell and ell prime this is AGL(1,ell). -/
def affineGroup : Subgroup (Equiv.Perm R) where
  carrier := {a | ∃ (d : Rˣ) (c : R), ∀ y, a y = (d : R) * y + c}
  one_mem' := ⟨1, 0, fun y => by simp⟩
  mul_mem' := by
    rintro a b ⟨d, c, ha⟩ ⟨e, f, hb⟩
    refine ⟨d * e, (d : R) * f + c, ?_⟩
    intro y
    change a (b y) = _
    rw [ha, hb]
    simp only [Units.val_mul, mul_add, mul_assoc, add_assoc]
  inv_mem' := by
    rintro a ⟨d, c, ha⟩
    refine ⟨d⁻¹, -(d⁻¹ : Rˣ) * c, ?_⟩
    intro y
    have heq : y = (d : R) * a⁻¹ y + c := by
      simpa using ha (a⁻¹ y)
    have hsub : (d : R) * a⁻¹ y = y - c := eq_sub_of_add_eq heq.symm
    calc
      a⁻¹ y = (d⁻¹ : Rˣ) * ((d : R) * a⁻¹ y) := by simp
      _ = (d⁻¹ : Rˣ) * (y - c) :=
        congrArg (fun z : R => ((d⁻¹ : Rˣ) : R) * z) hsub
      _ = (d⁻¹ : Rˣ) * y + -(d⁻¹ : Rˣ) * c := by ring

/-- A permutation homomorphism with affine formulas has codomain AGL. -/
def affineCodRestrict {H : Type*} [Group H] (phi : H →* Equiv.Perm R)
    (hphi : ∀ g, ∃ (d : Rˣ) (c : R), ∀ y, phi g y = (d : R) * y + c) :
    H →* affineGroup R :=
  phi.codRestrict (affineGroup R) hphi

end Huppert
end File5

/- Huppert.AffineBlocks -/
section File6
/-!
# The affine block lemma on actual vectors

This connects the manuscript's internal direct sum to the constructed affine
action. Coordinate equivariance and surjectivity are proved, not assumed.
-/

namespace Huppert.BlockCoordinates

open Finset
variable {k W Ω H R : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Fintype Ω] [DecidableEq Ω] [Group H] [MulAction H Ω] [DistribMulAction H W]
  [CommRing R]
variable (V : Ω → Submodule k W) (hV : Function.Bijective (assemble V))
  (hperm : ∀ (g : H) (j : Ω) (v : W), v ∈ V j → g • v ∈ V (g • j))
  (j₀ : Ω) (t : Ω → H) (ht : ∀ j, t j • j₀ = j)

omit [DecidableEq Ω] in
/-- The transported coordinate transforms by the actual transition
element in the base-block stabilizer. -/
theorem baseCoordinate_smul (g : H) (w : fullSupport V hV hperm) (j : Ω) :
    baseCoordinate V hV hperm j₀ t ht (g • w) (g • j) =
      stabilizerAct V hperm j₀ (blockTransition j₀ t ht g j)
        (baseCoordinate V hV hperm j₀ t ht w j) := by
  apply Subtype.ext
  change (t (g • j))⁻¹ • (coordinates V hV (g • w.val) (g • j) : W) =
    ((t (g • j))⁻¹ * g * t j) • ((t j)⁻¹ • (coordinates V hV w.val j : W))
  rw [coordinates_smul V hV hperm]
  simp only [mul_smul, smul_inv_smul]

/-- The sum in Lemma 3.3, evaluated on ambient vectors. -/
noncomputable def blockStatistic (f : NonzeroBlock V j₀ → R)
    (w : fullSupport V hV hperm) : R :=
  ∑ j, f (baseCoordinate V hV hperm j₀ t ht w j)

theorem blockStatistic_surjective (f : NonzeroBlock V j₀ → R)
    (hf : Function.Surjective f) :
    Function.Surjective (blockStatistic V hV hperm j₀ t ht f) :=
  sum_baseCoordinate_surjective V hV hperm j₀ t ht f hf

omit [DecidableEq Ω] in
theorem blockStatistic_smul
    (chi : H →* Rˣ) (lambda : MulAction.stabilizer H j₀ →* Rˣ)
    (hext : ∀ s : MulAction.stabilizer H j₀, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1)
    (c₀ : MulAction.stabilizer H j₀ → R)
    (f : NonzeroBlock V j₀ → R)
    (hf : ∀ h u, f (stabilizerAct V hperm j₀ h u) =
      (lambda h : R) * f u + c₀ h)
    (g : H) (w : fullSupport V hV hperm) :
    blockStatistic V hV hperm j₀ t ht f (g • w) =
      (chi g : R) * blockStatistic V hV hperm j₀ t ht f w +
        ∑ j, c₀ (blockTransition j₀ t ht g j) := by
  apply AffineSum.statistic_smul chi (blockTranslations j₀ t ht c₀)
    (fun w j => f (baseCoordinate V hV hperm j₀ t ht w j))
  intro a v i
  rw [baseCoordinate_smul, hf,
    blockTransition_multiplier j₀ t ht chi lambda hext htrans]
  rfl

/-- The full affine lemma, including its image-group index divisibility.
The only hypotheses are the manuscript's decomposition, block permutation,
normal transitivity, local multiplier/cocycle, and local equivariant map.
Every image permutation has the displayed invertible affine formula. -/
theorem affine_block_lemma
    (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J Ω]
    (htJ : ∀ j, t j ∈ J)
    (lambda : MulAction.stabilizer H j₀ →* Rˣ)
    (hkill : ∀ s : MulAction.stabilizer H j₀, (s : H) ∈ J → lambda s = 1)
    (c₀ : MulAction.stabilizer H j₀ → R)
    (hc₀ : ∀ a b, c₀ (a * b) = (lambda a : R) * c₀ b + c₀ a)
    (f : NonzeroBlock V j₀ → R) (honto : Function.Surjective f)
    (hf : ∀ h u, f (stabilizerAct V hperm j₀ h u) =
      (lambda h : R) * f u + c₀ h) :
    ∃ (chi : H →* Rˣ) (phi : H →* Equiv.Perm R),
      (∀ s : MulAction.stabilizer H j₀, chi (s : H) = lambda s) ∧
      (∀ a ∈ J, chi a = 1) ∧
      (∀ g y, phi g y = (chi g : R) * y +
        ∑ j, c₀ (blockTransition j₀ t ht g j)) ∧
      (∀ g w, blockStatistic V hV hperm j₀ t ht f (g • w) =
        phi g (blockStatistic V hV hperm j₀ t ht f w)) ∧
      Function.Surjective (blockStatistic V hV hperm j₀ t ht f) ∧
      (∀ w : fullSupport V hV hperm,
        (MulAction.stabilizer phi.range (blockStatistic V hV hperm j₀ t ht f w)).index ∣
          (MulAction.stabilizer H w.val).index) := by
  obtain ⟨chi, hext, hJ⟩ :=
    exists_multiplier_extension_of_transitive_normal J j₀ lambda hkill
  have htrans : ∀ j, chi (t j) = 1 := fun j => hJ (t j) (htJ j)
  let phi := blockAffinePermHom j₀ t ht chi lambda hext htrans c₀ hc₀
  have hformula : ∀ g y, phi g y = (chi g : R) * y +
      ∑ j, c₀ (blockTransition j₀ t ht g j) := fun _ _ => rfl
  have heq : ∀ g w, blockStatistic V hV hperm j₀ t ht f (g • w) =
      phi g (blockStatistic V hV hperm j₀ t ht f w) := by
    intro g w
    exact blockStatistic_smul V hV hperm j₀ t ht chi lambda hext htrans c₀ f hf g w
  refine ⟨chi, phi, hext, hJ, hformula, heq,
    blockStatistic_surjective V hV hperm j₀ t ht f honto, ?_⟩
  intro w
  have hd := stabilizer_index_dvd_of_surjective_equivariant
    phi.rangeRestrict phi.rangeRestrict_surjective
    (blockStatistic V hV hperm j₀ t ht f) heq w
  have hstab : MulAction.stabilizer H w = MulAction.stabilizer H w.val := by
    ext g
    exact Subtype.ext_iff
  rw [hstab] at hd
  exact hd

/-- The internal direct sum formulation, with the homomorphism
landing in the actual one-dimensional affine group. Specialize R to
ZMod ell (ell prime) to obtain exactly the manuscript's AGL(1,ell). -/
theorem affine_block_lemma_of_internal
    (hd : DirectSum.IsInternal V)
    (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J Ω]
    (htJ : ∀ j, t j ∈ J)
    (lambda : MulAction.stabilizer H j₀ →* Rˣ)
    (hkill : ∀ s : MulAction.stabilizer H j₀, (s : H) ∈ J → lambda s = 1)
    (c₀ : MulAction.stabilizer H j₀ → R)
    (hc₀ : ∀ a b, c₀ (a * b) = (lambda a : R) * c₀ b + c₀ a)
    (f : NonzeroBlock V j₀ → R) (honto : Function.Surjective f)
    (hf : ∀ h u, f (stabilizerAct V hperm j₀ h u) =
      (lambda h : R) * f u + c₀ h) :
    let hs := assemble_bijective V hd
    ∃ (chi : H →* Rˣ) (phi : H →* affineGroup R),
      (∀ s : MulAction.stabilizer H j₀, chi (s : H) = lambda s) ∧
      (∀ a ∈ J, chi a = 1) ∧
      (∀ g y, (phi g : Equiv.Perm R) y = (chi g : R) * y +
        ∑ j, c₀ (blockTransition j₀ t ht g j)) ∧
      (∀ g w, blockStatistic V hs hperm j₀ t ht f (g • w) =
        (phi g : Equiv.Perm R) (blockStatistic V hs hperm j₀ t ht f w)) ∧
      Function.Surjective (blockStatistic V hs hperm j₀ t ht f) ∧
      (∀ w : fullSupport V hs hperm,
        (MulAction.stabilizer phi.range (blockStatistic V hs hperm j₀ t ht f w)).index ∣
          (MulAction.stabilizer H w.val).index) := by
  let hs := assemble_bijective V hd
  obtain ⟨chi, phi, hext, hJ, hformula, heq, hsurj, _⟩ :=
    affine_block_lemma V hs hperm j₀ t ht J htJ lambda hkill c₀ hc₀ f honto hf
  let psi : H →* affineGroup R := affineCodRestrict R phi
    (fun g => ⟨chi g, ∑ j, c₀ (blockTransition j₀ t ht g j), hformula g⟩)
  refine ⟨chi, psi, hext, hJ, hformula, heq, hsurj, ?_⟩
  intro w
  have hdiv := stabilizer_index_dvd_of_surjective_equivariant
    psi.rangeRestrict psi.rangeRestrict_surjective
    (blockStatistic V hs hperm j₀ t ht f) heq w
  have hstab : MulAction.stabilizer H w = MulAction.stabilizer H w.val := by
    ext g
    exact Subtype.ext_iff
  rw [hstab] at hdiv
  exact hdiv

end Huppert.BlockCoordinates
end File6

/- Huppert.AffineDichotomy -/
section File7
/-!
# The multiplier and translation kernel of an actual affine subgroup

The ambient group is `Huppert.affineGroup R`, a subgroup of `Equiv.Perm R`.
The multiplier is extracted from the affine formula and proved unique by
evaluation at 0 and 1. No abstract affine model is assumed in the results.
-/

namespace Huppert.AffineDichotomy

variable {R : Type*} [CommRing R]

/-- The unit in an affine permutation's formula. Its uniqueness is proved
below, so the arbitrary witness used here has no mathematical effect. -/
noncomputable def multiplierUnit (a : affineGroup R) : Rˣ :=
  Classical.choose a.property

theorem affine_formula (a : affineGroup R) (y : R) :
    (a : Equiv.Perm R) y = (multiplierUnit a : R) * y + (a : Equiv.Perm R) 0 := by
  obtain ⟨c, hc⟩ := Classical.choose_spec a.property
  change (a : Equiv.Perm R) y =
    ((Classical.choose a.property : Rˣ) : R) * y + (a : Equiv.Perm R) 0
  rw [hc y, hc 0]
  simp

theorem multiplierUnit_val (a : affineGroup R) :
    (multiplierUnit a : R) = (a : Equiv.Perm R) 1 - (a : Equiv.Perm R) 0 := by
  rw [affine_formula a 1]
  simp

/-- The actual affine multiplier homomorphism. -/
noncomputable def multiplier : affineGroup R →* Rˣ where
  toFun := multiplierUnit
  map_one' := by
    apply Units.ext
    rw [multiplierUnit_val]
    change (1 : R) - 0 = 1
    simp
  map_mul' a b := by
    apply Units.ext
    rw [multiplierUnit_val]
    change (a : Equiv.Perm R) ((b : Equiv.Perm R) 1) -
      (a : Equiv.Perm R) ((b : Equiv.Perm R) 0) =
      (multiplierUnit a : R) * (multiplierUnit b : R)
    rw [affine_formula a ((b : Equiv.Perm R) 1),
      affine_formula a ((b : Equiv.Perm R) 0), affine_formula b 1]
    ring

theorem formula (a : affineGroup R) (y : R) :
    (a : Equiv.Perm R) y = (multiplier a : R) * y + (a : Equiv.Perm R) 0 :=
  affine_formula a y

/-- Translation by c, as an actual affine permutation. -/
def translation (c : R) : affineGroup R :=
  ⟨{ toFun := fun y => y + c
     invFun := fun y => y - c
     left_inv := by intro y; simp
     right_inv := by intro y; simp },
   ⟨1, c, by intro y; simp⟩⟩

@[simp] theorem translation_apply (c y : R) :
    (translation c : Equiv.Perm R) y = y + c := rfl

@[simp] theorem translation_zero : translation (0 : R) = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro y
  simp

theorem translation_injective : Function.Injective (translation : R → affineGroup R) := by
  intro c d h
  have heq := congrArg (fun a : affineGroup R => (a : Equiv.Perm R) 0) h
  simpa using heq

/-- The additive translation group, written multiplicatively for the
subgroup and kernel API. -/
def translationHom : Multiplicative R →* affineGroup R where
  toFun := fun c => translation c.toAdd
  map_one' := translation_zero
  map_mul' c d := by
    apply Subtype.ext
    apply Equiv.ext
    intro y
    change y + (c.toAdd + d.toAdd) = (y + d.toAdd) + c.toAdd
    ring

@[simp] theorem multiplier_translation (c : R) : multiplier (translation c) = 1 := by
  apply Units.ext
  change (multiplierUnit (translation c) : R) = (1 : R)
  rw [multiplierUnit_val]
  simp

theorem eq_translation_of_multiplier_eq_one (a : affineGroup R)
    (ha : multiplier a = 1) : a = translation ((a : Equiv.Perm R) 0) := by
  apply Subtype.ext
  apply Equiv.ext
  intro y
  rw [formula a y]
  simp [ha]

theorem multiplier_eq_one_iff_translation (a : affineGroup R) :
    multiplier a = 1 ↔ ∃ c : R, a = translation c := by
  constructor
  · intro ha
    exact ⟨(a : Equiv.Perm R) 0, eq_translation_of_multiplier_eq_one a ha⟩
  · rintro ⟨c, rfl⟩
    exact multiplier_translation c

/-- The kernel is exactly the concrete translation group. -/
theorem multiplier_ker : (multiplier (R := R)).ker = (translationHom (R := R)).range := by
  ext a
  constructor
  · intro ha
    obtain ⟨c, rfl⟩ := (multiplier_eq_one_iff_translation a).mp ha
    exact ⟨Multiplicative.ofAdd c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact multiplier_translation c.toAdd

/-- The multiplier map on a given affine subgroup. -/
noncomputable def multiplierOn (L : Subgroup (affineGroup R)) : L →* Rˣ :=
  (multiplier (R := R)).restrict L

/-- The translations which lie in L, identified with their displacement. -/
def translationPart (L : Subgroup (affineGroup R)) : Subgroup (Multiplicative R) :=
  L.comap translationHom

theorem translationPart_eq_bot_iff (L : Subgroup (affineGroup R)) :
    translationPart L = ⊥ ↔ (multiplierOn L).ker = ⊥ := by
  constructor
  · intro hpart
    apply bot_unique
    intro a ha
    have heq := eq_translation_of_multiplier_eq_one (a : affineGroup R) ha
    have hmem : Multiplicative.ofAdd (((a : affineGroup R) : Equiv.Perm R) 0) ∈
        translationPart L := by
      change translation (((a : affineGroup R) : Equiv.Perm R) 0) ∈ L
      rw [← heq]
      exact a.property
    rw [hpart] at hmem
    have hzero : (((a : affineGroup R) : Equiv.Perm R) 0) = 0 :=
      congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    simpa [hzero] using heq
  · intro hker
    apply bot_unique
    intro c hc
    have hmem : (⟨translation c.toAdd, hc⟩ : L) ∈ (multiplierOn L).ker :=
      multiplier_translation c.toAdd
    rw [hker] at hmem
    have heq : translation c.toAdd = (1 : affineGroup R) :=
      congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
    have hzero : c.toAdd = 0 := translation_injective (heq.trans translation_zero.symm)
    exact Subgroup.mem_bot.mpr (congrArg Multiplicative.ofAdd hzero)

theorem translation_mem_of_translationPart_eq_top
    (L : Subgroup (affineGroup R)) (htop : translationPart L = ⊤) (c : R) :
    translation c ∈ L := by
  have hmem : Multiplicative.ofAdd c ∈ translationPart L := by
    rw [htop]
    exact Subgroup.mem_top _
  exact hmem

theorem orbit_eq_univ_of_all_translations (L : Subgroup (affineGroup R))
    (htrans : ∀ c : R, translation c ∈ L) (y : R) :
    MulAction.orbit L y = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  refine ⟨⟨translation (z - y), htrans (z - y)⟩, ?_⟩
  change y + (z - y) = z
  ring

/-- Over a prime field, a nontrivial multiplier kernel forces all
translations to belong to L. This uses the prime-order subgroup theorem,
not a case enumeration. -/
theorem all_translations_of_nontrivial_kernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥) :
    ∀ c : ZMod ell, translation c ∈ L := by
  letI : Fact (Nat.card (Multiplicative (ZMod ell))).Prime :=
    ⟨by change (Nat.card (ZMod ell)).Prime; simpa only [Nat.card_zmod] using hell⟩
  have hpart : translationPart L ≠ ⊥ :=
    fun h => hker ((translationPart_eq_bot_iff L).mp h)
  have htop : translationPart L = ⊤ :=
    (translationPart L).eq_bot_or_eq_top_of_prime_card.resolve_left hpart
  exact translation_mem_of_translationPart_eq_top L htop

/-- The nontrivial-kernel branch has every orbit of length ell. -/
theorem orbit_card_of_nontrivial_kernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥)
    (y : ZMod ell) : (MulAction.orbit L y).ncard = ell := by
  rw [orbit_eq_univ_of_all_translations L
    (all_translations_of_nontrivial_kernel hell L hker), Set.ncard_univ, Nat.card_zmod]

theorem stabilizer_index_of_nontrivial_kernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥)
    (y : ZMod ell) : (MulAction.stabilizer L y).index = ell := by
  rw [MulAction.index_stabilizer]
  exact orbit_card_of_nontrivial_kernel hell L hker y

/-- Trivial kernel identifies L with its actual multiplier image. -/
noncomputable def multiplierEquivRange (L : Subgroup (affineGroup R))
    (hker : (multiplierOn L).ker = ⊥) : L ≃* (multiplierOn L).range :=
  MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff (multiplierOn L)).mp hker)

theorem card_eq_multiplier_range (L : Subgroup (affineGroup R))
    (hker : (multiplierOn L).ker = ⊥) :
    Nat.card L = Nat.card (multiplierOn L).range :=
  Nat.card_congr (multiplierEquivRange L hker).toEquiv

theorem isCyclic_of_trivial_kernel (L : Subgroup (affineGroup R))
    (hker : (multiplierOn L).ker = ⊥) [IsCyclic (multiplierOn L).range] : IsCyclic L :=
  isCyclic_of_injective (multiplierEquivRange L hker).toMonoidHom
    (multiplierEquivRange L hker).injective

end Huppert.AffineDichotomy
end File7

/- Huppert.AffineDichotomyFixed -/
section File8
/-!
# The trivial-translation-kernel branch of the affine argument

Over a field, any nontrivial affine subgroup with injective multiplier has
a unique common fixed point. Away from this point every stabilizer is
trivial, so every orbit has length equal to the order of the multiplier
image. The proof uses injectivity and uniqueness of an affine fixed point;
it does not enumerate powers of a cyclic generator.
-/

namespace Huppert.AffineDichotomy

variable {F : Type*} [Field F]

/-- The fixed point of an affine map with nonidentity multiplier. -/
noncomputable def affineFixedPoint (a : affineGroup F) : F :=
  (a : Equiv.Perm F) 0 / (1 - (multiplier a : F))

theorem fixed_iff_eq_affineFixedPoint (a : affineGroup F)
    (ha : multiplier a ≠ 1) (y : F) :
    (a : Equiv.Perm F) y = y ↔ y = affineFixedPoint a := by
  have hd : (multiplier a : F) ≠ 1 := fun h => ha (Units.ext h)
  have hden : 1 - (multiplier a : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  constructor
  · intro hy
    apply (eq_div_iff hden).mpr
    have heq : (multiplier a : F) * y + (a : Equiv.Perm F) 0 = y :=
      (formula a y).symm.trans hy
    calc
      y * (1 - (multiplier a : F)) = y - (multiplier a : F) * y := by ring
      _ = ((multiplier a : F) * y + (a : Equiv.Perm F) 0) -
          (multiplier a : F) * y :=
        congrArg (fun t : F => t - (multiplier a : F) * y) heq.symm
      _ = (a : Equiv.Perm F) 0 := by ring
  · intro hy
    rw [hy, formula]
    unfold affineFixedPoint
    field_simp [hden]
    ring

/-- Injectivity of the multiplier makes the affine subgroup commutative,
whether or not its multiplier image has already been shown cyclic. -/
theorem commute_of_trivial_kernel (L : Subgroup (affineGroup F))
    (hker : (multiplierOn L).ker = ⊥) (a b : L) : a * b = b * a := by
  apply ((MonoidHom.ker_eq_bot_iff (multiplierOn L)).mp hker)
  simp only [map_mul]
  exact mul_comm _ _

/-- A nontrivial affine subgroup with trivial translation kernel has one
common fixed point, and no other point has a nonidentity stabilizer. -/
theorem fixed_point_and_free_complement (L : Subgroup (affineGroup F))
    (hL : L ≠ ⊥) (hker : (multiplierOn L).ker = ⊥) :
    ∃ y₀ : F,
      (∀ y : F, (∀ a : L, a • y = y) ↔ y = y₀) ∧
      (∀ y : F, y ≠ y₀ → MulAction.stabilizer L y = ⊥) := by
  have hinj : Function.Injective (multiplierOn L) :=
    (MonoidHom.ker_eq_bot_iff (multiplierOn L)).mp hker
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hL
  have hgm : multiplier (g : affineGroup F) ≠ 1 := by
    intro h
    apply hg
    apply hinj
    change multiplier (g : affineGroup F) = multiplier (1 : affineGroup F)
    simpa only [map_one] using h
  let y₀ := affineFixedPoint (g : affineGroup F)
  have hgfix : ((g : affineGroup F) : Equiv.Perm F) y₀ = y₀ :=
    (fixed_iff_eq_affineFixedPoint (g : affineGroup F) hgm y₀).mpr rfl
  have hfix : ∀ a : L, a • y₀ = y₀ := by
    intro a
    apply (fixed_iff_eq_affineFixedPoint (g : affineGroup F) hgm (a • y₀)).mp
    have hcomm := congrArg (fun k : L => k • y₀)
      (commute_of_trivial_kernel L hker g a)
    calc
      ((g : affineGroup F) : Equiv.Perm F) (a • y₀) = a • (g • y₀) := hcomm
      _ = a • y₀ := by rw [show g • y₀ = y₀ from hgfix]
  refine ⟨y₀, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      exact (fixed_iff_eq_affineFixedPoint (g : affineGroup F) hgm y).mp (hy g)
    · intro hy
      simpa only [hy] using hfix
  · intro y hy
    apply bot_unique
    intro a ha
    apply Subgroup.mem_bot.mpr
    by_cases ham : multiplier (a : affineGroup F) = 1
    · apply hinj
      change multiplier (a : affineGroup F) = multiplier (1 : affineGroup F)
      simpa only [map_one] using ham
    · have hyfix :=
        (fixed_iff_eq_affineFixedPoint (a : affineGroup F) ham y).mp ha
      have h₀fix :=
        (fixed_iff_eq_affineFixedPoint (a : affineGroup F) ham y₀).mp (hfix a)
      exact False.elim (hy (hyfix.trans h₀fix.symm))

/-- Outside the unique common fixed point, the orbit length is the order
of the actual multiplier image. -/
theorem orbit_card_of_trivial_kernel (L : Subgroup (affineGroup F))
    (hL : L ≠ ⊥) (hker : (multiplierOn L).ker = ⊥) :
    ∃ y₀ : F,
      (∀ y : F, (∀ a : L, a • y = y) ↔ y = y₀) ∧
      (∀ y : F, y ≠ y₀ →
        (MulAction.orbit L y).ncard = Nat.card (multiplierOn L).range) ∧
      (∀ y : F, y ≠ y₀ →
        (MulAction.stabilizer L y).index = Nat.card (multiplierOn L).range) := by
  obtain ⟨y₀, hfix, hfree⟩ := fixed_point_and_free_complement L hL hker
  have hindex : ∀ y : F, y ≠ y₀ →
      (MulAction.stabilizer L y).index = Nat.card (multiplierOn L).range := by
    intro y hy
    rw [hfree y hy, Subgroup.index_bot, card_eq_multiplier_range L hker]
  refine ⟨y₀, hfix, ?_, hindex⟩
  intro y hy
  rw [← MulAction.index_stabilizer]
  exact hindex y hy

/-- The precise q^a orbit conclusion used in the manuscript. The
nontriviality condition `1 < q^a` follows from q prime and a positive. -/
theorem prime_power_orbits_of_trivial_kernel (L : Subgroup (affineGroup F))
    (hker : (multiplierOn L).ker = ⊥) (q a : ℕ)
    (horder : Nat.card (multiplierOn L).range = q ^ a) (hpos : 1 < q ^ a)
    [IsCyclic (multiplierOn L).range] :
    IsCyclic L ∧ Nat.card L = q ^ a ∧
      ∃ y₀ : F,
        (∀ y : F, (∀ g : L, g • y = y) ↔ y = y₀) ∧
        (∀ y : F, y ≠ y₀ → (MulAction.orbit L y).ncard = q ^ a) ∧
        (∀ y : F, y ≠ y₀ → (MulAction.stabilizer L y).index = q ^ a) := by
  have hcard : Nat.card L = q ^ a := (card_eq_multiplier_range L hker).trans horder
  have hL : L ≠ ⊥ := by
    intro hbot
    have hone : Nat.card L = 1 := by rw [hbot, Subgroup.card_bot]
    exact (ne_of_gt hpos) (hcard.symm.trans hone)
  refine ⟨isCyclic_of_trivial_kernel L hker, hcard, ?_⟩
  simpa only [horder] using orbit_card_of_trivial_kernel L hL hker

end Huppert.AffineDichotomy
end File8

/- Huppert.AffineSemidirect -/
section File9
/-!
# The explicit affine semidirect-product quotient

Coordinates send an actual affine permutation to its displacement at zero
and its multiplier. If a subgroup contains all translations, these
coordinates give an isomorphism onto the semidirect product of the
translation group and the actual multiplier image. Over a prime field,
the previously proved nontrivial-kernel criterion supplies all translations.

No semidirect-product decomposition is assumed. The cyclic form of the
complement is obtained afterwards by transporting the proved action along
the cyclic-group isomorphism from mathlib.
-/

namespace Huppert.AffineSemidirect

open AffineDichotomy

variable {R : Type*} [CommRing R]

/-- Multiplication by a unit, viewed as an automorphism of the additive
group written with multiplicative notation. -/
def scalarAut (d : Rˣ) : MulAut (Multiplicative R) where
  toFun x := Multiplicative.ofAdd ((d : R) * x.toAdd)
  invFun x := Multiplicative.ofAdd (((d⁻¹ : Rˣ) : R) * x.toAdd)
  left_inv x := by
    change Multiplicative.ofAdd (((d⁻¹ : Rˣ) : R) * ((d : R) * x.toAdd)) = x
    simp
  right_inv x := by
    change Multiplicative.ofAdd ((d : R) * (((d⁻¹ : Rˣ) : R) * x.toAdd)) = x
    simp
  map_mul' x y := by
    change Multiplicative.ofAdd ((d : R) * (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd ((d : R) * x.toAdd + (d : R) * y.toAdd)
    rw [mul_add]

/-- The scalar representation of the unit group. -/
def scalarAction : Rˣ →* MulAut (Multiplicative R) where
  toFun := scalarAut
  map_one' := by
    ext x
    change Multiplicative.ofAdd ((1 : R) * x.toAdd) = x
    simp
  map_mul' d e := by
    ext x
    change Multiplicative.ofAdd (((d * e : Rˣ) : R) * x.toAdd) =
      Multiplicative.ofAdd ((d : R) * ((e : R) * x.toAdd))
    simp only [Units.val_mul, mul_assoc]

/-- The action of the actual multiplier image on translations. -/
noncomputable def multiplierAction (L : Subgroup (affineGroup R)) :
    (multiplierOn L).range →* MulAut (Multiplicative R) :=
  scalarAction.comp (multiplierOn L).range.subtype

/-- The multiplier action is faithful: evaluating at the translation by
one recovers the multiplier. -/
theorem multiplierAction_injective (L : Subgroup (affineGroup R)) :
    Function.Injective (multiplierAction L) := by
  intro d e h
  apply Subtype.ext
  apply Units.ext
  have heq := congrArg
    (fun f : MulAut (Multiplicative R) => (f (Multiplicative.ofAdd (1 : R))).toAdd) h
  change ((d : Rˣ) : R) * 1 = ((e : Rˣ) : R) * 1 at heq
  simpa only [mul_one] using heq

/-- The target uses the actual multiplier image, not an abstract group
postulated to be isomorphic to it. -/
abbrev AffineProduct (L : Subgroup (affineGroup R)) :=
  Multiplicative R ⋊[multiplierAction L] (multiplierOn L).range

/-- Coordinates on an actual affine subgroup. -/
noncomputable def coordinates (L : Subgroup (affineGroup R)) : L →* AffineProduct L where
  toFun a := ⟨Multiplicative.ofAdd (((a : affineGroup R) : Equiv.Perm R) 0),
    (multiplierOn L).rangeRestrict a⟩
  map_one' := by
    apply SemidirectProduct.ext
    · rfl
    · exact (multiplierOn L).rangeRestrict.map_one
  map_mul' a b := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd
        (((a : affineGroup R) : Equiv.Perm R) (((b : affineGroup R) : Equiv.Perm R) 0)) =
        Multiplicative.ofAdd ((((a : affineGroup R) : Equiv.Perm R) 0) +
          (multiplier (a : affineGroup R) : R) * (((b : affineGroup R) : Equiv.Perm R) 0))
      rw [formula]
      congr 1
      exact add_comm _ _
    · exact (multiplierOn L).rangeRestrict.map_mul a b

theorem coordinates_injective (L : Subgroup (affineGroup R)) :
    Function.Injective (coordinates L) := by
  intro a b hab
  have hzero : (((a : affineGroup R) : Equiv.Perm R) 0) =
      (((b : affineGroup R) : Equiv.Perm R) 0) :=
    congrArg (fun x : AffineProduct L => x.left.toAdd) hab
  have hmult : multiplier (a : affineGroup R) = multiplier (b : affineGroup R) :=
    congrArg (fun x : AffineProduct L => (x.right : Rˣ)) hab
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro y
  calc
    ((a : affineGroup R) : Equiv.Perm R) y =
        (multiplier (a : affineGroup R) : R) * y +
          (((a : affineGroup R) : Equiv.Perm R) 0) := formula _ _
    _ = (multiplier (b : affineGroup R) : R) * y +
          (((b : affineGroup R) : Equiv.Perm R) 0) := by rw [hzero, hmult]
    _ = ((b : affineGroup R) : Equiv.Perm R) y := (formula _ _).symm

/-- Translating an element changes its displacement arbitrarily while
preserving its multiplier, proving coordinate surjectivity. -/
theorem coordinates_surjective (L : Subgroup (affineGroup R))
    (htrans : ∀ c : R, translation c ∈ L) : Function.Surjective (coordinates L) := by
  rintro ⟨c, d⟩
  obtain ⟨a, ha⟩ := d.property
  let t := c.toAdd - (((a : affineGroup R) : Equiv.Perm R) 0)
  let k : L := ⟨translation t * (a : affineGroup R), L.mul_mem (htrans t) a.property⟩
  refine ⟨k, ?_⟩
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd
      ((((a : affineGroup R) : Equiv.Perm R) 0) +
        (c.toAdd - (((a : affineGroup R) : Equiv.Perm R) 0))) = c
    have heq : (((a : affineGroup R) : Equiv.Perm R) 0) +
        (c.toAdd - (((a : affineGroup R) : Equiv.Perm R) 0)) = c.toAdd := by ring
    exact congrArg Multiplicative.ofAdd heq
  · apply Subtype.ext
    change multiplier (translation t * (a : affineGroup R)) = (d : Rˣ)
    rw [map_mul, multiplier_translation, one_mul]
    exact ha

/-- The explicit internal semidirect-product decomposition, with no field
assumption beyond the availability of all translations. -/
noncomputable def equivOfAllTranslations (L : Subgroup (affineGroup R))
    (htrans : ∀ c : R, translation c ∈ L) : L ≃* AffineProduct L :=
  MulEquiv.ofBijective (coordinates L)
    ⟨coordinates_injective L, coordinates_surjective L htrans⟩

/-- Over a prime field, a nontrivial multiplier kernel implies the actual
semidirect-product isomorphism required in the manuscript. -/
noncomputable def equivOfNontrivialKernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥) :
    L ≃* AffineProduct L :=
  equivOfAllTranslations L (all_translations_of_nontrivial_kernel hell L hker)

/-- The original group maps onto the explicit semidirect product of its
affine image. -/
noncomputable def epimorphism {H : Type*} [Group H] {ell : ℕ} (hell : ell.Prime)
    (phi : H →* affineGroup (ZMod ell)) (hker : (multiplierOn phi.range).ker ≠ ⊥) :
    H →* AffineProduct phi.range :=
  (equivOfNontrivialKernel hell phi.range hker).toMonoidHom.comp phi.rangeRestrict

theorem epimorphism_surjective {H : Type*} [Group H] {ell : ℕ} (hell : ell.Prime)
    (phi : H →* affineGroup (ZMod ell)) (hker : (multiplierOn phi.range).ker ≠ ⊥) :
    Function.Surjective (epimorphism hell phi hker) :=
  (equivOfNontrivialKernel hell phi.range hker).surjective.comp phi.rangeRestrict_surjective

/-- Identification of a cyclic multiplier image with C_(q^a). -/
noncomputable def cyclicComplementEquiv (L : Subgroup (affineGroup R))
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    Multiplicative (ZMod (q ^ a)) ≃* (multiplierOn L).range := by
  rw [← horder]
  exact zmodCyclicMulEquiv (inferInstance : IsCyclic (multiplierOn L).range)

/-- The faithful action after naming the cyclic complement C_(q^a). -/
noncomputable def primePowerAction (L : Subgroup (affineGroup R))
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative R) :=
  (multiplierAction L).comp (cyclicComplementEquiv L q a horder).toMonoidHom

theorem primePowerAction_injective (L : Subgroup (affineGroup R))
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    Function.Injective (primePowerAction L q a horder) :=
  (multiplierAction_injective L).comp (cyclicComplementEquiv L q a horder).injective

/-- Changing only the name of the cyclic complement preserves the proved
semidirect product and its action. -/
noncomputable def cyclicProductEquiv (L : Subgroup (affineGroup R))
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    (Multiplicative R ⋊[primePowerAction L q a horder] Multiplicative (ZMod (q ^ a))) ≃*
      AffineProduct L :=
  SemidirectProduct.congr (MulEquiv.refl _) (cyclicComplementEquiv L q a horder)
    (by intro d; ext c; rfl)

/-- The source's concrete C_ell semidirect C_(q^a), with faithful action. -/
noncomputable def cyclicEquivOfNontrivialKernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥)
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a)
    [IsCyclic (multiplierOn L).range] :
    L ≃* (Multiplicative (ZMod ell) ⋊[primePowerAction L q a horder]
      Multiplicative (ZMod (q ^ a))) :=
  (equivOfNontrivialKernel hell L hker).trans (cyclicProductEquiv L q a horder).symm

theorem card_of_nontrivial_kernel {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) (hker : (multiplierOn L).ker ≠ ⊥)
    (q a : ℕ) (horder : Nat.card (multiplierOn L).range = q ^ a) :
    Nat.card L = ell * q ^ a := by
  rw [Nat.card_congr (equivOfNontrivialKernel hell L hker).toEquiv,
    SemidirectProduct.card, horder]
  change Nat.card (ZMod ell) * q ^ a = ell * q ^ a
  rw [Nat.card_zmod]

/-- The epimorphism in precisely the cyclic-factor notation of the
manuscript. Its action is proved faithful by `primePowerAction_injective`. -/
noncomputable def cyclicEpimorphism {H : Type*} [Group H] {ell : ℕ} (hell : ell.Prime)
    (phi : H →* affineGroup (ZMod ell)) (hker : (multiplierOn phi.range).ker ≠ ⊥)
    (q a : ℕ) (horder : Nat.card (multiplierOn phi.range).range = q ^ a)
    [IsCyclic (multiplierOn phi.range).range] :
    H →* (Multiplicative (ZMod ell) ⋊[primePowerAction phi.range q a horder]
      Multiplicative (ZMod (q ^ a))) :=
  (cyclicEquivOfNontrivialKernel hell phi.range hker q a horder).toMonoidHom.comp
    phi.rangeRestrict

theorem cyclicEpimorphism_surjective {H : Type*} [Group H] {ell : ℕ} (hell : ell.Prime)
    (phi : H →* affineGroup (ZMod ell)) (hker : (multiplierOn phi.range).ker ≠ ⊥)
    (q a : ℕ) (horder : Nat.card (multiplierOn phi.range).range = q ^ a)
    [IsCyclic (multiplierOn phi.range).range] :
    Function.Surjective (cyclicEpimorphism hell phi hker q a horder) :=
  (cyclicEquivOfNontrivialKernel hell phi.range hker q a horder).surjective.comp
    phi.rangeRestrict_surjective

end Huppert.AffineSemidirect
end File9

/- Huppert.GroupDefinitions -/
section File10
/-!
# Actual finite-group invariants

The definitions below use an arbitrary group and symbolic finite sets.  No
concrete group, list of group elements, or list of primes is evaluated.

`classSize x` is the index of the centralizer of `x`.  Its equality with the
cardinality of the conjugation orbit is proved below, so this definition has
the intended group-theoretic meaning.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The size of the conjugacy class, expressed as a centralizer index. -/
noncomputable def classSize (x : G) : ℕ :=
  (Subgroup.centralizer ({x} : Set G)).index

/-- The finite set of distinct prime divisors of a class size. -/
noncomputable def primeSupport (x : G) : Finset ℕ :=
  (classSize x).primeFactors

/-- The centralizer-index definition agrees with the conjugation orbit. -/
theorem classSize_eq_orbit_ncard (x : G) :
    classSize x = (MulAction.orbit (ConjAct G) x).ncard := by
  unfold classSize
  rw [Subgroup.centralizer_eq_comap_stabilizer]
  exact ((MulAction.stabilizer (ConjAct G) x).index_comap_of_surjective
    ConjAct.toConjAct.surjective).trans
      (MulAction.index_stabilizer (ConjAct G) x)

/-- Every class size divides the group order. -/
theorem classSize_dvd_card (x : G) : classSize x ∣ Nat.card G :=
  (Subgroup.centralizer ({x} : Set G)).index_dvd_card

@[simp] theorem classSize_one : classSize (1 : G) = 1 := by
  have hcentralizer : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ := by
    apply top_unique
    intro g _
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
  rw [classSize, hcentralizer, Subgroup.index_top]

@[simp] theorem primeSupport_one : primeSupport (1 : G) = ∅ := by
  simp [primeSupport]

section FiniteGroup

variable [Fintype G]

/-- A class size in a finite group is nonzero. -/
theorem classSize_ne_zero (x : G) : classSize x ≠ 0 :=
  (Subgroup.centralizer ({x} : Set G)).index_ne_zero_of_finite

/-- Membership in the prime support has the usual prime-divisor meaning. -/
theorem mem_primeSupport {x : G} {p : ℕ} :
    p ∈ primeSupport x ↔ p.Prime ∧ p ∣ classSize x :=
  Nat.mem_primeFactors_of_ne_zero (classSize_ne_zero x)

/-- The primes dividing at least one conjugacy class size. -/
noncomputable def classPrimes (G : Type*) [Group G] [Fintype G] : Finset ℕ :=
  Finset.univ.biUnion (fun x : G => primeSupport x)

/-- The number of primes dividing at least one conjugacy class size. -/
noncomputable def rho (G : Type*) [Group G] [Fintype G] : ℕ :=
  (classPrimes G).card

/-- The maximum number of distinct prime divisors of one class size. -/
noncomputable def sigma (G : Type*) [Group G] [Fintype G] : ℕ :=
  Finset.univ.sup (fun x : G => (primeSupport x).card)

theorem mem_classPrimes {p : ℕ} :
    p ∈ classPrimes G ↔ ∃ x : G, p ∈ primeSupport x := by
  simp [classPrimes]

/-- Prime supports of individual classes are contained in the full prime set. -/
theorem primeSupport_subset_classPrimes (x : G) :
    primeSupport x ⊆ classPrimes G := by
  intro p hp
  exact mem_classPrimes.mpr ⟨x, hp⟩

theorem prime_of_mem_classPrimes {p : ℕ} (hp : p ∈ classPrimes G) :
    p.Prime := by
  obtain ⟨x, hx⟩ := mem_classPrimes.mp hp
  exact (mem_primeSupport.mp hx).1

/-- The full class-prime set is contained in the prime divisors of the order. -/
theorem classPrimes_subset_order_primes :
    classPrimes G ⊆ (Nat.card G).primeFactors := by
  intro p hp
  obtain ⟨x, hx⟩ := mem_classPrimes.mp hp
  exact Nat.primeFactors_mono (classSize_dvd_card x) Nat.card_pos.ne' hx

/-- Every class has at most sigma distinct prime divisors. -/
theorem primeSupport_card_le_sigma (x : G) :
    (primeSupport x).card ≤ sigma G := by
  exact Finset.le_sup (f := fun y : G => (primeSupport y).card)
    (Finset.mem_univ x)

/-- Every class has at most rho distinct prime divisors. -/
theorem primeSupport_card_le_rho (x : G) :
    (primeSupport x).card ≤ rho G :=
  Finset.card_le_card (primeSupport_subset_classPrimes x)

theorem sigma_le_rho : sigma G ≤ rho G := by
  exact Finset.sup_le fun x _ => primeSupport_card_le_rho x

/-- The finite supremum defining sigma is attained by an element of the group. -/
theorem exists_primeSupport_card_eq_sigma :
    ∃ x : G, (primeSupport x).card = sigma G := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset G)
    ⟨1, Finset.mem_univ 1⟩ (fun y : G => (primeSupport y).card)
  exact ⟨x, hx.symm⟩

end FiniteGroup

end Huppert
end File10

/- Huppert.SylowCriterion -/
section File11
/-!
# Detecting class-size primes using Sylow centralizers

The proof first establishes the subgroup-index criterion for an arbitrary
subgroup, then specializes it to the centralizer of a group element.
All groups and prime variables are symbolic; no group is enumerated.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- Containment in the centralizer of one element is equivalent to that
element centralizing the entire subgroup. -/
theorem le_centralizer_singleton_iff_mem_centralizer (K : Subgroup G) (x : G) :
    K ≤ Subgroup.centralizer ({x} : Set G) ↔
      x ∈ Subgroup.centralizer (K : Set G) := by
  constructor
  · intro h
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    exact Subgroup.mem_centralizer_singleton_iff.mp (h hg)
  · intro h g hg
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact Subgroup.mem_centralizer_iff.mp h g hg

/-- The same containment expressed as pairwise commutation. -/
theorem le_centralizer_singleton_iff_forall_commute (K : Subgroup G) (x : G) :
    K ≤ Subgroup.centralizer ({x} : Set G) ↔
      ∀ g ∈ K, Commute g x := by
  constructor
  · intro h g hg
    exact (commute_iff_eq g x).mpr (Subgroup.mem_centralizer_singleton_iff.mp (h hg))
  · intro h g hg
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h g hg).eq

section FiniteGroup

variable [Fintype G] {p : ℕ}

/-- A finite-index subgroup has index indivisible by p exactly when it
contains a Sylow p-subgroup of the ambient finite group. -/
theorem not_dvd_index_iff_exists_sylow_le (hp : p.Prime) (K : Subgroup G) :
    ¬ p ∣ K.index ↔ ∃ P : Sylow p G, (P : Subgroup G) ≤ K := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hK
    let Q : Sylow p K := Sylow.nonempty.some
    let P : Subgroup G := Q.toSubgroup.map K.subtype
    have hP : IsPGroup p P := Q.isPGroup'.map K.subtype
    have hindex : ¬ p ∣ P.index := by
      change ¬ p ∣ (Q.toSubgroup.map K.subtype).index
      rw [Subgroup.index_map_subtype Q.toSubgroup]
      exact hp.not_dvd_mul Q.not_dvd_index hK
    exact ⟨hP.toSylow hindex, Subgroup.map_subtype_le Q.toSubgroup⟩
  · rintro ⟨P, hP⟩ hindex
    exact P.not_dvd_index (hindex.trans (Subgroup.index_dvd_of_le hP))

/-- A prime fails to divide a class size exactly when the element's
centralizer contains a Sylow subgroup for that prime. -/
theorem not_dvd_classSize_iff_exists_sylow_le_centralizer
    (hp : p.Prime) (x : G) :
    ¬ p ∣ classSize x ↔
      ∃ P : Sylow p G, (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) :=
  not_dvd_index_iff_exists_sylow_le hp (Subgroup.centralizer ({x} : Set G))

/-- The class-size criterion in the form used by the coset counting proof. -/
theorem not_dvd_classSize_iff_exists_sylow_centralized
    (hp : p.Prime) (x : G) :
    ¬ p ∣ classSize x ↔
      ∃ P : Sylow p G, x ∈ Subgroup.centralizer (P : Set G) := by
  rw [not_dvd_classSize_iff_exists_sylow_le_centralizer hp x]
  exact exists_congr fun P =>
    le_centralizer_singleton_iff_mem_centralizer (P : Subgroup G) x

/-- A class-size prime is precisely a prime for which the element centralizes
no Sylow subgroup. -/
theorem dvd_classSize_iff_forall_sylow_not_centralized
    (hp : p.Prime) (x : G) :
    p ∣ classSize x ↔
      ∀ P : Sylow p G, x ∉ Subgroup.centralizer (P : Set G) := by
  constructor
  · intro hdiv P hP
    exact ((not_dvd_classSize_iff_exists_sylow_centralized hp x).mpr ⟨P, hP⟩) hdiv
  · intro h
    by_contra hnot
    obtain ⟨P, hP⟩ := (not_dvd_classSize_iff_exists_sylow_centralized hp x).mp hnot
    exact h P hP

end FiniteGroup

end Huppert
end File11

/- Huppert.CosetIntersection -/
section File12
/-!
# Intersecting a left coset with a subgroup

Membership in the left coset xK is expressed by `x⁻¹ * g ∈ K`.
If y belongs to xK and to D, left multiplication by y gives an explicit
equivalence from K ∩ D to xK ∩ D.  No normality assumption is needed.

The equivalence is valid for arbitrary groups.  In a finite group the
`Nat.card` and `Set.ncard` conclusions are the ordinary finite cardinalities.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The intersection of the left coset xK with D, written by membership. -/
def cosetIntersection (K D : Subgroup G) (x : G) : Set G :=
  {g | x⁻¹ * g ∈ K ∧ g ∈ D}

theorem cosetIntersection_eq_inter (K D : Subgroup G) (x : G) :
    cosetIntersection K D x = {g : G | x⁻¹ * g ∈ K} ∩ (D : Set G) :=
  rfl

/-- Choosing one point of a nonempty coset intersection identifies the
intersection with K ∩ D.  The maps are h ↦ y*h and g ↦ y⁻¹*g. -/
def cosetIntersectionEquiv (K D : Subgroup G) (x y : G)
    (hy : y ∈ cosetIntersection K D x) :
    ↥(K ⊓ D) ≃ ↥(cosetIntersection K D x) where
  toFun h := ⟨y * (h : G), by
    constructor
    · simpa only [mul_assoc] using K.mul_mem hy.1 h.property.1
    · exact D.mul_mem hy.2 h.property.2⟩
  invFun g := ⟨y⁻¹ * (g : G), by
    constructor
    · change y⁻¹ * (g : G) ∈ K
      have hmem : (x⁻¹ * y)⁻¹ * (x⁻¹ * (g : G)) ∈ K :=
        K.mul_mem (K.inv_mem hy.1) g.property.1
      simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using hmem
    · exact D.mul_mem (D.inv_mem hy.2) g.property.2⟩
  left_inv h := by
    apply Subtype.ext
    simp
  right_inv g := by
    apply Subtype.ext
    simp

/-- Cardinality of the subtype underlying a nonempty coset intersection. -/
theorem cosetIntersection_card_eq (K D : Subgroup G) (x y : G)
    (hy : y ∈ cosetIntersection K D x) :
    Nat.card ↥(cosetIntersection K D x) = Nat.card ↥(K ⊓ D) :=
  (Nat.card_congr (cosetIntersectionEquiv K D x y hy)).symm

/-- Set-cardinality form used in counting elements of a coset. -/
theorem cosetIntersection_ncard_eq (K D : Subgroup G) (x y : G)
    (hy : y ∈ cosetIntersection K D x) :
    (cosetIntersection K D x).ncard = Nat.card ↥(K ⊓ D) :=
  cosetIntersection_card_eq K D x y hy

/-- The intersection is either empty or has exactly |K ∩ D| elements. -/
theorem cosetIntersection_empty_or_ncard_eq (K D : Subgroup G) (x : G) :
    cosetIntersection K D x = ∅ ∨
      (cosetIntersection K D x).ncard = Nat.card ↥(K ⊓ D) := by
  rcases (cosetIntersection K D x).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · exact Or.inl h
  · exact Or.inr (cosetIntersection_ncard_eq K D x y hy)

/-- In particular, any such intersection has at most |K ∩ D| elements. -/
theorem cosetIntersection_ncard_le (K D : Subgroup G) (x : G) :
    (cosetIntersection K D x).ncard ≤ Nat.card ↥(K ⊓ D) := by
  rcases cosetIntersection_empty_or_ncard_eq K D x with h | h
  · rw [h, Set.ncard_empty]
    exact Nat.zero_le _
  · exact h.le

end Huppert
end File12

/- Huppert.NormalSylow -/
section File13
/-!
# Sylow subgroups of a normal subgroup of prime-to-p index

This module proves the identification used at the start of Lemma 2.1.
Containment follows symbolically from relative-index divisibility and
coprimality; no group elements or Sylow subgroups are enumerated.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- Every p-subgroup lies in a normal subgroup whose index is not divisible
by p. -/
theorem isPGroup_le_normal_of_not_dvd_index (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index)
    {P : Subgroup G} (hP : IsPGroup p P) : P ≤ K := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  have hcop : K.index.Coprime (Nat.card P) := by
    rw [hn]
    exact hp.coprime_pow_of_not_dvd hK
  apply Subgroup.relIndex_eq_one.mp
  exact Nat.eq_one_of_dvd_coprimes hcop
    (K.relIndex_dvd_index_of_normal P) (Subgroup.relIndex_dvd_card K P)

/-- In particular, every ambient Sylow p-subgroup is contained in K. -/
theorem sylow_le_normal_of_not_dvd_index (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (P : Sylow p G) :
    (P : Subgroup G) ≤ K :=
  isPGroup_le_normal_of_not_dvd_index hp K hK P.isPGroup'

/-- A Sylow subgroup of a subgroup of prime-to-p index is an ambient Sylow
subgroup after applying the inclusion. Normality is not needed here. -/
noncomputable def sylowMapOfNotDvdIndex (hp : p.Prime)
    (K : Subgroup G) (hK : ¬ p ∣ K.index) (P : Sylow p K) : Sylow p G := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  exact (P.isPGroup'.map K.subtype).toSylow (by
    rw [Subgroup.index_map_subtype P.toSubgroup]
    exact hp.not_dvd_mul P.not_dvd_index hK)

@[simp]
theorem coe_sylowMapOfNotDvdIndex (hp : p.Prime)
    (K : Subgroup G) (hK : ¬ p ∣ K.index) (P : Sylow p K) :
    (sylowMapOfNotDvdIndex hp K hK P : Subgroup G) = P.toSubgroup.map K.subtype :=
  rfl

/-- Restricting an ambient Sylow subgroup to a normal prime-to-p-index
subgroup and then including it recovers the original subgroup. -/
theorem map_sylow_subtype_of_not_dvd_index (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (P : Sylow p G) :
    ((P.subtype (sylow_le_normal_of_not_dvd_index hp K hK P)).toSubgroup.map
      K.subtype) = P.toSubgroup := by
  change (P.toSubgroup.subgroupOf K).map K.subtype = P.toSubgroup
  exact Subgroup.map_subgroupOf_eq_of_le
    (sylow_le_normal_of_not_dvd_index hp K hK P)

/-- The Sylow p-subgroups of K and G correspond exactly when K is normal
and its index is prime to p. -/
noncomputable def sylowEquivNormalOfNotDvdIndex (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) :
    Sylow p K ≃ Sylow p G where
  toFun := sylowMapOfNotDvdIndex hp K hK
  invFun P := P.subtype (sylow_le_normal_of_not_dvd_index hp K hK P)
  left_inv P := by
    apply Sylow.ext
    change (P.toSubgroup.map K.subtype).comap K.subtype = P.toSubgroup
    exact Subgroup.comap_map_eq_self_of_injective K.subtype_injective P.toSubgroup
  right_inv P := by
    apply Sylow.ext
    exact map_sylow_subtype_of_not_dvd_index hp K hK P

theorem card_sylow_normal_of_not_dvd_index (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) :
    Nat.card (Sylow p K) = Nat.card (Sylow p G) :=
  Nat.card_congr (sylowEquivNormalOfNotDvdIndex hp K hK)

omit [Fintype G] in
/-- The centralizer inside K is the inverse image under inclusion of the
ambient centralizer of the included subgroup. -/
theorem centralizer_subtype_eq_comap (K : Subgroup G) (P : Subgroup K) :
    Subgroup.centralizer (P : Set K) =
      (Subgroup.centralizer (P.map K.subtype : Set G)).comap K.subtype := by
  ext y
  change y ∈ Subgroup.centralizer (P : Set K) ↔
    (y : G) ∈ Subgroup.centralizer (P.map K.subtype : Set G)
  constructor
  · intro hy
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hg
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hy z hz)
  · intro hy
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp hy z
      (Subgroup.mem_map.mpr ⟨z, hz, rfl⟩)

omit [Fintype G] in
/-- Including the local centralizer gives the intersection of K with the
ambient centralizer. -/
theorem map_centralizer_subtype_eq_inf (K : Subgroup G) (P : Subgroup K) :
    (Subgroup.centralizer (P : Set K)).map K.subtype =
      Subgroup.centralizer (P.map K.subtype : Set G) ⊓ K := by
  rw [centralizer_subtype_eq_comap K P]
  exact Subgroup.subgroupOf_map_subtype
    (Subgroup.centralizer (P.map K.subtype : Set G)) K

/-- The bad class-size event may be indexed by the Sylow subgroups of K,
as required by the normal-coset counting argument. -/
theorem not_dvd_classSize_iff_exists_sylow_normal_centralized
    (hp : p.Prime) (K : Subgroup G) [K.Normal]
    (hK : ¬ p ∣ K.index) (x : G) :
    ¬ p ∣ classSize x ↔ ∃ P : Sylow p K,
      x ∈ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) := by
  rw [not_dvd_classSize_iff_exists_sylow_centralized hp x]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P.subtype (sylow_le_normal_of_not_dvd_index hp K hK P), ?_⟩
    rw [map_sylow_subtype_of_not_dvd_index hp K hK P]
    exact hP
  · rintro ⟨P, hP⟩
    exact ⟨sylowMapOfNotDvdIndex hp K hK P, hP⟩

end Huppert
end File13

/- Huppert.SylowCentralizerCount -/
section File14
/-!
# Sylow centralizer volumes

The index used in the manuscript is [N_K(P) : C_K(P)].  This file proves
its positivity, the associated volume identity, and independence of the
centralizer cardinality from the choice of Sylow subgroup.

No relationship with the derived subgroup, and no Burnside theorem, is
assumed or asserted here.
-/

namespace Huppert

variable {K : Type*} [Group K] {p : ℕ}

/-- The normalizer-to-centralizer index attached to a Sylow subgroup. -/
noncomputable def normalizerCentralizerIndex (P : Sylow p K) : ℕ :=
  (Subgroup.centralizer (P : Set K)).relIndex
    (Subgroup.normalizer (P : Set K))

/-- A fixed choice of a Sylow subgroup, used only to give the invariant
a canonical definition.  Subsequent theorems remove dependence on this choice. -/
noncomputable def chosenSylow (p : ℕ) (K : Type*) [Group K] : Sylow p K :=
  Classical.choice (inferInstance : Nonempty (Sylow p K))

/-- The canonical value n_p(K) of the normalizer-to-centralizer index. -/
noncomputable def sylowNormalizerIndex (p : ℕ) (K : Type*) [Group K] : ℕ :=
  normalizerCentralizerIndex (chosenSylow p K)

/-- Transporting a set by a group automorphism transports its centralizer
bijectively. -/
def centralizerImageEquiv (e : K ≃* K) (s : Set K) :
    ↥(Subgroup.centralizer s) ≃ ↥(Subgroup.centralizer (e '' s)) where
  toFun a := ⟨e a, by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨z, hz, rfl⟩
    simpa only [map_mul] using
      congrArg e (Subgroup.mem_centralizer_iff.mp a.property z hz)⟩
  invFun a := ⟨e.symm a, by
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using
      (Subgroup.mem_centralizer_iff.mp a.property (e z) ⟨z, hz, rfl⟩)⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_apply a
  right_inv a := by
    apply Subtype.ext
    exact e.apply_symm_apply a

/-- Conjugating a Sylow subgroup preserves its centralizer cardinality. -/
theorem sylow_centralizer_card_smul (P : Sylow p K) (g : K) :
    Nat.card ↥(Subgroup.centralizer (P : Set K)) =
      Nat.card ↥(Subgroup.centralizer ((g • P : Sylow p K) : Set K)) := by
  change Nat.card ↥(Subgroup.centralizer (P : Set K)) =
    Nat.card ↥(Subgroup.centralizer ((MulAut.conj g) '' (P : Set K)))
  exact Nat.card_congr (centralizerImageEquiv (MulAut.conj g) (P : Set K))

section FiniteGroup

variable [Finite K]

/-- The normalizer-to-centralizer index is a positive integer. -/
theorem normalizerCentralizerIndex_pos (P : Sylow p K) :
    0 < normalizerCentralizerIndex P := by
  exact Nat.pos_of_ne_zero
    ((Subgroup.centralizer (P : Set K)).subgroupOf
      (Subgroup.normalizer (P : Set K))).index_ne_zero_of_finite

/-- The volume identity behind the uniform coset probability estimate. -/
theorem sylow_centralizer_volume (hp : p.Prime) (P : Sylow p K) :
    Nat.card (Sylow p K) * Nat.card ↥(Subgroup.centralizer (P : Set K)) *
      normalizerCentralizerIndex P = Nat.card K := by
  letI : Fact p.Prime := ⟨hp⟩
  let C : Subgroup K := Subgroup.centralizer (P : Set K)
  let N : Subgroup K := Subgroup.normalizer (P : Set K)
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer (P : Set K)
  have hSylow : Nat.card (Sylow p K) = N.index := P.card_eq_index_normalizer
  change Nat.card (Sylow p K) * Nat.card C * C.relIndex N = Nat.card K
  rw [hSylow]
  calc
    N.index * Nat.card C * C.relIndex N =
        Nat.card C * (C.relIndex N * N.index) := by ac_rfl
    _ = Nat.card C * C.index := by rw [Subgroup.relIndex_mul_index hCN]
    _ = Nat.card K := C.card_mul_index

/-- All Sylow subgroups for a fixed prime have centralizers of the same size. -/
theorem sylow_centralizer_card_eq (hp : p.Prime) (P Q : Sylow p K) :
    Nat.card ↥(Subgroup.centralizer (P : Set K)) =
      Nat.card ↥(Subgroup.centralizer (Q : Set K)) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K P Q
  rw [← hg]
  exact sylow_centralizer_card_smul P g

/-- The index itself is independent of the choice of Sylow subgroup. -/
theorem normalizerCentralizerIndex_eq (hp : p.Prime) (P Q : Sylow p K) :
    normalizerCentralizerIndex P = normalizerCentralizerIndex Q := by
  have hcentralizers := sylow_centralizer_card_eq hp P Q
  have hP := sylow_centralizer_volume hp P
  have hQ := sylow_centralizer_volume hp Q
  rw [← hcentralizers] at hQ
  have hpositive : 0 < Nat.card (Sylow p K) *
      Nat.card ↥(Subgroup.centralizer (P : Set K)) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpositive (hP.trans hQ.symm)

/-- Any Sylow subgroup computes the canonical index n_p(K). -/
theorem normalizerCentralizerIndex_eq_sylowNormalizerIndex
    (hp : p.Prime) (P : Sylow p K) :
    normalizerCentralizerIndex P = sylowNormalizerIndex p K :=
  normalizerCentralizerIndex_eq hp P (chosenSylow p K)

end FiniteGroup

/-- The canonical index is positive for every finite group. -/
theorem sylowNormalizerIndex_pos (p : ℕ) (K : Type*) [Group K] [Finite K] :
    0 < sylowNormalizerIndex p K :=
  normalizerCentralizerIndex_pos (chosenSylow p K)

end Huppert
end File14

/- Huppert.FiniteProbability -/
section File15
/-! Finite probability arguments from the manuscript. No group-theoretic
assertion is assumed or hidden in this module. All sums are symbolic. -/
namespace Huppert

open Finset

structure Distribution (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Distribution

variable {X : Type*} [Fintype X]

def expectation (μ : Distribution X) (f : X → ℝ) : ℝ :=
  ∑ x, μ.mass x * f x

theorem expectation_le (μ : Distribution X) (f : X → ℝ) (b : ℝ)
    (h : ∀ x, f x ≤ b) : μ.expectation f ≤ b := by
  calc
    μ.expectation f ≤ ∑ x, μ.mass x * b :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)
    _ = b := by rw [← Finset.sum_mul, μ.total, one_mul]

theorem exists_gt_of_expectation_gt (μ : Distribution X) (f : X → ℝ) (b : ℝ)
    (h : b < μ.expectation f) : ∃ x, b < f x := by
  by_contra hn
  have hle : ∀ x, f x ≤ b := fun x => le_of_not_gt (fun hx => hn ⟨x, hx⟩)
  exact (not_lt_of_ge (μ.expectation_le f b hle)) h

end Distribution
end Huppert
end File15

/- Huppert.Weighted -/
section File16
namespace Huppert.Distribution

open Finset
variable {X P : Type*} [Fintype X] [Fintype P]

noncomputable def event (μ : Huppert.Distribution X) (E : X → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then μ.mass x else 0

theorem event_nonneg (μ : Huppert.Distribution X) (E : X → Prop) :
    0 ≤ μ.event E := by
  classical
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact μ.nonneg x
  · rfl

theorem event_le_one (μ : Huppert.Distribution X) (E : X → Prop) :
    μ.event E ≤ 1 := by
  classical
  calc
    μ.event E ≤ ∑ x, μ.mass x := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs
      · exact le_rfl
      · exact μ.nonneg x
    _ = 1 := μ.total

theorem expectation_lt (μ : Huppert.Distribution X) (f : X → ℝ) (b : ℝ)
    (h : ∀ x, f x ≤ b) (hstrict : ∃ x, 0 < μ.mass x ∧ f x < b) :
    μ.expectation f < b := by
  obtain ⟨x, hx, hfx⟩ := hstrict
  calc
    μ.expectation f < ∑ y, μ.mass y * b := by
      apply Finset.sum_lt_sum
      · intro y _
        exact mul_le_mul_of_nonneg_left (h y) (μ.nonneg y)
      · exact ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left hfx hx⟩
    _ = b := by rw [← Finset.sum_mul, μ.total, one_mul]

noncomputable def score (E : P → X → Prop) (w : P → ℝ) (x : X) : ℝ := by
  classical
  exact ∑ p, if E p x then w p else 0

theorem weighted_sum_identity (μ : Huppert.Distribution X)
    (E : P → X → Prop) (w : P → ℝ) :
    (∑ p, w p * μ.event (E p)) = μ.expectation (score E w) := by
  classical
  simp only [event, expectation, score, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : E p x <;> simp [h, mul_comm]

/-- The same event distribution works for every nonnegative nonzero weight
vector. This is the finite expectation step in Theorem 1.2. -/
theorem exists_weighted_witness (μ : Huppert.Distribution X)
    (E : P → X → Prop) (w : P → ℝ) (c : ℝ)
    (hevent : ∀ p, c < μ.event (E p))
    (hw : ∀ p, 0 ≤ w p) (hwpos : ∃ p, 0 < w p) :
    ∃ x, c * (∑ p, w p) < score E w x := by
  apply μ.exists_gt_of_expectation_gt
  calc
    c * (∑ p, w p) = ∑ p, w p * c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      exact mul_comm _ _
    _ < ∑ p, w p * μ.event (E p) := by
      apply Finset.sum_lt_sum
      · intro p _
        exact mul_le_mul_of_nonneg_left (hevent p).le (hw p)
      · obtain ⟨p, hp⟩ := hwpos
        exact ⟨p, Finset.mem_univ p, mul_lt_mul_of_pos_left (hevent p) hp⟩
    _ = μ.expectation (score E w) := weighted_sum_identity μ E w

/-- The usual weighted inequality, with an element witnessing the upper
bound and hence also valid with a maximum over all elements. -/
theorem exists_weighted_witness_div (μ : Huppert.Distribution X)
    (E : P → X → Prop) (w : P → ℝ) (c : ℝ) (hc : 0 < c)
    (hevent : ∀ p, c < μ.event (E p))
    (hw : ∀ p, 0 ≤ w p) (hwpos : ∃ p, 0 < w p) :
    ∃ x, (∑ p, w p) < score E w x / c := by
  obtain ⟨x, hx⟩ := exists_weighted_witness μ E w c hevent hw hwpos
  exact ⟨x, (lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using hx)⟩

end Huppert.Distribution
end File16

/- Huppert.MassTransfer -/
section File17
/-!
# Moving mass between two points

This is the probability argument of Lemma 2.1. Given the transfer pairs,
we use induction on a finite set of events to obtain strict bounds.
-/

namespace Huppert.Distribution

open Finset
attribute [local instance] Classical.propDecidable

variable {X : Type*} [Fintype X]

/-- Move `ε` mass from `v` to `u`. The donor has enough mass, and the two
points are distinct. -/
noncomputable def transfer (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v) :
    Huppert.Distribution X := by
  classical
  exact {
    mass := fun x => μ.mass x + (if x = u then ε else 0) -
      (if x = v then ε else 0)
    nonneg := by
      intro x
      by_cases hxv : x = v
      · subst x
        simpa [Ne.symm huv] using sub_nonneg.mpr hbudget
      · by_cases hxu : x = u
        · simp only [if_pos hxu, if_neg hxv, sub_zero]
          exact add_nonneg (μ.nonneg x) hε
        · simpa [hxu, hxv] using μ.nonneg x
    total := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [μ.total]
  }

theorem transfer_mass (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v) (x : X) :
    (μ.transfer u v ε hε hbudget huv).mass x =
      μ.mass x + (if x = u then ε else 0) - (if x = v then ε else 0) := by
  classical
  rfl

/-- The probability of an event changes only at the donor and recipient. -/
theorem transfer_event (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v)
    (E : X → Prop) :
    (μ.transfer u v ε hε hbudget huv).event E =
      μ.event E + (if E u then ε else 0) - (if E v then ε else 0) := by
  classical
  have hpoint (x : X) :
      (if E x then (μ.transfer u v ε hε hbudget huv).mass x else 0) =
        (if E x then μ.mass x else 0) +
        (if x = u then (if E u then ε else 0) else 0) -
        (if x = v then (if E v then ε else 0) else 0) := by
    by_cases hx : E x <;> by_cases hu : x = u <;> by_cases hv : x = v <;>
      simp_all [transfer]
  unfold event
  simp_rw [hpoint]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

/-- If membership at the donor implies membership at the recipient, this
transfer cannot decrease the probability of the event. -/
theorem event_le_transfer_event (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v)
    (E : X → Prop) (hmonotone : E v → E u) :
    μ.event E ≤ (μ.transfer u v ε hε hbudget huv).event E := by
  rw [transfer_event]
  by_cases hu : E u <;> by_cases hv : E v <;> simp_all

/-- A positive transfer strictly improves an event that contains the
recipient and excludes the donor. -/
theorem event_lt_transfer_event (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v)
    (E : X → Prop) (hpositive : 0 < ε) (hu : E u) (hv : ¬ E v) :
    μ.event E < (μ.transfer u v ε hε hbudget huv).event E := by
  rw [transfer_event]
  simp only [if_pos hu, if_neg hv, sub_zero]
  exact lt_add_of_pos_right _ hpositive

/-- A transfer strictly smaller than the donor's mass preserves positive
mass at every point. -/
theorem transfer_mass_pos (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v)
    (hfull : ∀ x, 0 < μ.mass x) (hless : ε < μ.mass v) :
    ∀ x, 0 < (μ.transfer u v ε hε hbudget huv).mass x := by
  intro x
  rw [transfer_mass]
  by_cases hxv : x = v
  · subst x
    simpa [Ne.symm huv] using sub_pos.mpr hless
  · by_cases hxu : x = u
    · simp only [if_pos hxu, if_neg hxv, sub_zero]
      exact add_pos_of_pos_of_nonneg (hfull x) hε
    · simpa [hxu, hxv] using hfull x

/-- Simultaneously improve a finite collection of events. Each transfer pair
must preserve membership in every event in the family, including events
outside the target set. Previously achieved strict improvements survive all
subsequent transfers. -/
theorem exists_simultaneous_transfer {P : Type*}
    (μ : Huppert.Distribution X) (E : P → X → Prop) (s : Finset P)
    (hfull : ∀ x, 0 < μ.mass x)
    (hpairs : ∀ p ∈ s, ∃ u v, E p u ∧ ¬ E p v ∧
      ∀ q, E q v → E q u) :
    ∃ ν : Huppert.Distribution X,
      (∀ x, 0 < ν.mass x) ∧
      (∀ q, μ.event (E q) ≤ ν.event (E q)) ∧
      (∀ p ∈ s, μ.event (E p) < ν.event (E p)) := by
  classical
  revert hpairs
  induction s using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨μ, hfull, fun _ => le_rfl, ?_⟩
      simp
  | @insert p s hp ih =>
      intro hpairs
      obtain ⟨ν, hνfull, hνmono, hνstrict⟩ :=
        ih (fun q hq => hpairs q (Finset.mem_insert_of_mem hq))
      obtain ⟨u, v, hu, hv, hmonotone⟩ :=
        hpairs p (Finset.mem_insert_self p s)
      have huv : u ≠ v := by
        intro heq
        exact hv (heq ▸ hu)
      have hε : 0 < ν.mass v / 2 := by linarith [hνfull v]
      have hbudget : ν.mass v / 2 < ν.mass v := by linarith [hνfull v]
      let ξ := ν.transfer u v (ν.mass v / 2) hε.le hbudget.le huv
      have hξfull : ∀ x, 0 < ξ.mass x :=
        transfer_mass_pos ν u v (ν.mass v / 2) hε.le hbudget.le huv
          hνfull hbudget
      have hνξ : ∀ q, ν.event (E q) ≤ ξ.event (E q) := by
        intro q
        exact event_le_transfer_event ν u v (ν.mass v / 2) hε.le hbudget.le
          huv (E q) (hmonotone q)
      have hpξ : ν.event (E p) < ξ.event (E p) :=
        event_lt_transfer_event ν u v (ν.mass v / 2) hε.le hbudget.le huv
          (E p) hε hu hv
      refine ⟨ξ, hξfull, fun q => (hνmono q).trans (hνξ q), ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact lt_of_le_of_lt (hνmono q) hpξ
      · exact lt_of_lt_of_le (hνstrict q hq) (hνξ q)

/-- Weak lower bounds become simultaneous strict lower bounds when every
event at equality has a suitable transfer pair. This abstracts the final
probability step of Lemma 2.1(2). -/
theorem exists_strict_event_distribution {P : Type*}
    (μ : Huppert.Distribution X) (E : P → X → Prop) (s : Finset P)
    (c : P → ℝ) (hfull : ∀ x, 0 < μ.mass x)
    (hbound : ∀ p ∈ s, c p ≤ μ.event (E p))
    (hpairs : ∀ p ∈ s, μ.event (E p) = c p →
      ∃ u v, E p u ∧ ¬ E p v ∧ ∀ q, E q v → E q u) :
    ∃ ν : Huppert.Distribution X,
      (∀ x, 0 < ν.mass x) ∧
      (∀ q, μ.event (E q) ≤ ν.event (E q)) ∧
      (∀ p ∈ s, c p < ν.event (E p)) := by
  classical
  let t := s.filter (fun p => μ.event (E p) = c p)
  have ht : ∀ p ∈ t, ∃ u v, E p u ∧ ¬ E p v ∧
      ∀ q, E q v → E q u := by
    intro p hp
    obtain ⟨hps, hpeq⟩ := Finset.mem_filter.mp hp
    exact hpairs p hps hpeq
  obtain ⟨ν, hνfull, hνmono, hνstrict⟩ :=
    exists_simultaneous_transfer μ E t hfull ht
  refine ⟨ν, hνfull, hνmono, ?_⟩
  intro p hp
  by_cases heq : μ.event (E p) = c p
  · rw [← heq]
    exact hνstrict p (Finset.mem_filter.mpr ⟨hp, heq⟩)
  · have hlt : c p < μ.event (E p) := by
      have hle := hbound p hp
      exact lt_of_le_of_ne hle (Ne.symm heq)
    exact hlt.trans_le (hνmono p)

end Huppert.Distribution
end File17

/- Huppert.Mixing -/
section File18
namespace Huppert
open Finset

/-- A positive common margin for finitely many strict inequalities.
The induction is on a symbolic finite set, not an enumeration of groups. -/
theorem exists_common_margin {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε < f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    obtain ⟨ε, hε, hbound⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min (f a / 2) ε, lt_min (by linarith) hε, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (hbound i hi)

/-- The common mixing parameter used for all exceptional primes at once. -/
theorem exists_common_mixing_parameter {I : Type*} (s : Finset I)
    (v : I → ℝ) (c : ℝ) (hc : c < 1 / 2)
    (hv : ∀ i ∈ s, v i ≤ 1)
    (hgap : ∀ i ∈ s, c < (1 - c) * v i) :
    ∃ l : ℝ, c < l ∧ l < 1 - c ∧ ∀ i ∈ s, c < (1 - l) * v i := by
  obtain ⟨ε, hε, hεbound⟩ := exists_common_margin s
    (fun i => (1 - c) * v i - c) (fun i hi => sub_pos.mpr (hgap i hi))
  let d : ℝ := min ε ((1 - 2 * c) / 2)
  have hd : 0 < d := lt_min hε (by linarith)
  have hdε : d ≤ ε := min_le_left _ _
  have hdc : d ≤ (1 - 2 * c) / 2 := min_le_right _ _
  refine ⟨c + d, by linarith, by linarith, ?_⟩
  intro i hi
  have hgap' := hεbound i hi
  have hv' := hv i hi
  have hmul : d * v i ≤ d := by nlinarith
  nlinarith

namespace Distribution
variable {X : Type*} [Fintype X]
attribute [local instance] Classical.propDecidable

noncomputable def point (x : X) : Huppert.Distribution X := by
  classical
  exact ⟨fun y => if y = x then 1 else 0,
    fun y => by split_ifs <;> norm_num, by simp⟩

noncomputable def mixture (μ ν : Huppert.Distribution X) (l : ℝ)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) : Huppert.Distribution X where
  mass x := l * μ.mass x + (1 - l) * ν.mass x
  nonneg x := add_nonneg (mul_nonneg hl (μ.nonneg x))
    (mul_nonneg (sub_nonneg.mpr hl1) (ν.nonneg x))
  total := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    μ.total, ν.total]; ring

theorem event_point (x : X) (E : X → Prop) :
    (point x).event E = (if E x then 1 else 0) := by
  classical
  simp only [event, point]
  by_cases hx : E x
  · simp only [hx, if_true]
    have h : (fun y => if E y then (if y = x then (1 : ℝ) else 0) else 0) =
        (fun y => if y = x then (1 : ℝ) else 0) := by
      funext y
      by_cases hy : y = x <;> simp_all
    rw [h]
    simp
  · have h : (fun y => if E y then (if y = x then (1 : ℝ) else 0) else 0) =
        (fun _ => (0 : ℝ)) := by
      funext y
      by_cases hy : y = x <;> simp_all
    rw [h]
    simp [hx]

theorem event_mixture (μ ν : Huppert.Distribution X) (l : ℝ)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (E : X → Prop) :
    (mixture μ ν l hl hl1).event E = l * μ.event E + (1 - l) * ν.event E := by
  classical
  simp only [event, mixture, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x <;> simp [hx]

/-- The probabilistic conclusion of the partition construction, conditional
only on the explicitly stated event coverage and strict coset margins. -/
theorem exists_mixture_cover {P : Type*} (primes a b g : Finset P)
    (E : P → X → Prop) (x : X) (ν : Huppert.Distribution X) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c < 1 / 2)
    (hcover : ∀ p ∈ primes, p ∈ a ∨ p ∈ b ∨ p ∈ g)
    (ha : ∀ p ∈ a, E p x)
    (hb : ∀ p ∈ b, ν.event (E p) = 1)
    (hg : ∀ p ∈ g, c < (1 - c) * ν.event (E p)) :
    ∃ μ : Huppert.Distribution X, ∀ p ∈ primes, c < μ.event (E p) := by
  classical
  obtain ⟨l, hcl, hlc, hlg⟩ := exists_common_mixing_parameter g
    (fun p => ν.event (E p)) c hc (fun p _ => ν.event_le_one (E p)) hg
  have hl0 : 0 ≤ l := by linarith
  have hl1 : l ≤ 1 := by linarith
  refine ⟨mixture (point x) ν l hl0 hl1, ?_⟩
  intro p hp
  rw [event_mixture]
  rcases hcover p hp with hpa | hpb | hpg
  · have hx := ha p hpa
    rw [event_point, if_pos hx, mul_one]
    have hn := mul_nonneg (sub_nonneg.mpr hl1) (ν.event_nonneg (E p))
    linarith
  · rw [hb p hpb, mul_one]
    have hn := mul_nonneg hl0 ((point x).event_nonneg (E p))
    linarith
  · have hstrict := hlg p hpg
    have hn := mul_nonneg hl0 ((point x).event_nonneg (E p))
    linarith

end Distribution

/-- Numerical identities behind the least-prime mixing threshold. -/
theorem threshold_properties (r : ℝ) (hr : 2 ≤ r) :
    0 ≤ (r - 1) / (2 * r - 1) ∧
    (r - 1) / (2 * r - 1) < 1 / 2 ∧
    (1 - (r - 1) / (2 * r - 1)) * (1 - 1 / r) =
      (r - 1) / (2 * r - 1) := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < 2 * r - 1 := by linarith
  refine ⟨div_nonneg (by linarith) hd.le, (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
  have hc : ((r - 1) / (2 * r - 1)) * (2 * r - 1) = r - 1 :=
    div_mul_cancel₀ _ hd.ne'
  have ht : (1 / r) * r = 1 := one_div_mul_cancel hr0.ne'
  apply mul_right_cancel₀ hd.ne'
  calc
    ((1 - (r - 1) / (2 * r - 1)) * (1 - 1 / r)) * (2 * r - 1) =
        ((2 * r - 1) - ((r - 1) / (2 * r - 1)) * (2 * r - 1)) *
          (1 - 1 / r) := by ring
    _ = r * (1 - 1 / r) := by rw [hc]; ring
    _ = r - 1 := by nlinarith [ht]
    _ = ((r - 1) / (2 * r - 1)) * (2 * r - 1) := hc.symm

/-- The minimum in Theorem 1.2. Inserting 1 makes the definition valid
even if the exceptional prime set is empty. -/
noncomputable def cosetMinimum {P : Type*} (g : Finset P) (v : P → ℝ) : ℝ :=
  (insert 1 (g.image v)).min' ⟨1, mem_insert_self ..⟩

@[simp] theorem cosetMinimum_empty {P : Type*} (v : P → ℝ) :
    cosetMinimum ∅ v = 1 := by
  simp [cosetMinimum]

theorem cosetMinimum_bounds {P : Type*} (g : Finset P) (v : P → ℝ)
    (t : ℝ) (ht : t < 1) (hg : ∀ p ∈ g, t < v p) :
    t < cosetMinimum g v ∧ cosetMinimum g v ≤ 1 ∧
      ∀ p ∈ g, cosetMinimum g v ≤ v p := by
  have hm : cosetMinimum g v ∈ insert 1 (g.image v) := Finset.min'_mem _ _
  refine ⟨?_, Finset.min'_le _ 1 (mem_insert_self ..), ?_⟩
  · rcases mem_insert.mp hm with he | he
    · exact he.symm ▸ ht
    · obtain ⟨p, hp, he⟩ := mem_image.mp he
      rw [← he]
      exact hg p hp
  · intro p hp
    exact Finset.min'_le _ _ (mem_insert_of_mem (mem_image_of_mem v hp))

/-- The precise distribution used in the paper. The mass at every point
is (m times the point mass at x plus the coset mass) divided by 1 + m.
The probability of every class-prime event is at least m / (1 + m). -/
theorem explicit_mixture {X P : Type*} [Fintype X]
    (primes a b g : Finset P) (E : P → X → Prop) (x : X)
    (ν : Huppert.Distribution X) (r : ℝ) (hr : 2 ≤ r)
    (hcover : ∀ p ∈ primes, p ∈ a ∨ p ∈ b ∨ p ∈ g)
    (ha : ∀ p ∈ a, E p x)
    (hb : ∀ p ∈ b, ν.event (E p) = 1)
    (hg : ∀ p ∈ g, 1 - 1 / r < ν.event (E p)) :
    let m := cosetMinimum g (fun p => ν.event (E p))
    ∃ μ : Huppert.Distribution X,
      (∀ y, μ.mass y = (m * (Distribution.point x).mass y + ν.mass y) / (1 + m)) ∧
      (r - 1) / (2 * r - 1) < m / (1 + m) ∧
      ∀ p ∈ primes, m / (1 + m) ≤ μ.event (E p) := by
  classical
  let m := cosetMinimum g (fun p => ν.event (E p))
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < 2 * r - 1 := by linarith
  obtain ⟨hmt, hm1, hmg⟩ := cosetMinimum_bounds g (fun p => ν.event (E p))
    (1 - 1 / r) (sub_lt_self _ (one_div_pos.mpr hr0)) hg
  change 1 - 1 / r < m at hmt
  change m ≤ 1 at hm1
  have hmr : r - 1 < m * r := by
    have h := mul_lt_mul_of_pos_right hmt hr0
    rw [sub_mul, one_mul, one_div_mul_cancel hr0.ne'] at h
    exact h
  have hm0 : 0 < m := pos_of_mul_pos_left (lt_trans (by linarith) hmr) hr0.le
  have hd : 0 < 1 + m := by linarith
  have hl : 0 ≤ m / (1 + m) := div_nonneg hm0.le hd.le
  have hu : m / (1 + m) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : 1 - m / (1 + m) = 1 / (1 + m) := by
    apply mul_right_cancel₀ hd.ne'
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne', one_div_mul_cancel hd.ne']
    ring
  refine ⟨Distribution.mixture (Distribution.point x) ν _ hl hu, ?_, ?_, ?_⟩
  · intro y
    change m / (1 + m) * _ + (1 - m / (1 + m)) * _ = (_ + _) / (1 + m)
    rw [he, add_div, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  · exact (div_lt_div_iff₀ hr1 hd).mpr (by nlinarith only [hmr])
  · intro p hp
    rw [Distribution.event_mixture, he]
    rcases hcover p hp with hpa | hrest
    · rw [Distribution.event_point, if_pos (ha p hpa), mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (one_div_pos.mpr hd).le (ν.event_nonneg _))
    · have hpν : m ≤ ν.event (E p) := by
        rcases hrest with hpb | hpg
        · rw [hb p hpb]
          exact hm1
        · exact hmg p hpg
      apply le_add_of_nonneg_of_le (mul_nonneg hl ((Distribution.point x).event_nonneg _))
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right hpν hd.le

/-- Theorem 1.2, probability estimate before choosing weights. -/
theorem distribution_from_partition {X P : Type*} [Fintype X]
    (primes a b g : Finset P) (E : P → X → Prop) (x : X)
    (ν : Huppert.Distribution X) (r : ℝ) (hr : 2 ≤ r)
    (hcover : ∀ p ∈ primes, p ∈ a ∨ p ∈ b ∨ p ∈ g)
    (ha : ∀ p ∈ a, E p x)
    (hb : ∀ p ∈ b, ν.event (E p) = 1)
    (hg : ∀ p ∈ g, 1 - 1 / r < ν.event (E p)) :
    ∃ μ : Huppert.Distribution X,
      ∀ p ∈ primes, (r - 1) / (2 * r - 1) < μ.event (E p) := by
  obtain ⟨μ, _, hstrict, hall⟩ := explicit_mixture primes a b g E x ν r hr hcover ha hb hg
  exact ⟨μ, fun p hp => hstrict.trans_le (hall p hp)⟩

end Huppert
end File18

/- Huppert.Uniform -/
section File19
namespace Huppert.Distribution
open Finset
variable {X : Type*} [Fintype X] [Nonempty X]

noncomputable def uniform : Huppert.Distribution X where
  mass _ := 1 / (Fintype.card X : ℝ)
  nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card X : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hn]

theorem uniform_mass_pos (x : X) : 0 < (uniform : Huppert.Distribution X).mass x := by
  exact div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)

theorem uniform_event (E : X → Prop) [DecidablePred E] :
    (uniform : Huppert.Distribution X).event E =
      ((Finset.univ.filter E).card : ℝ) / Fintype.card X := by
  classical
  simp only [event, uniform, ← Finset.sum_filter]
  simp [div_eq_mul_inv]

/-- Use monotone pairs to obtain strict bounds from the uniform distribution. -/
theorem strictify_uniform {P : Type*} (E : P → X → Prop)
    (s : Finset P) (c : P → ℝ)
    (hbound : ∀ p ∈ s, c p ≤ (uniform : Huppert.Distribution X).event (E p))
    (hpairs : ∀ p ∈ s, (uniform : Huppert.Distribution X).event (E p) = c p →
      ∃ u v, E p u ∧ ¬ E p v ∧ ∀ q, E q v → E q u) :
    ∃ ν : Huppert.Distribution X, ∀ p ∈ s, c p < ν.event (E p) := by
  obtain ⟨ν, _, _, hν⟩ := exists_strict_event_distribution uniform E s c
    uniform_mass_pos hbound hpairs
  exact ⟨ν, hν⟩

/-- A uniformly averaged bounded function is strictly below its bound if it
is strictly below at even one point. The manuscript uses the identity. -/
theorem uniform_expectation_lt (f : X → ℝ) (b : ℝ)
    (h : ∀ x, f x ≤ b) (hstrict : ∃ x, f x < b) :
    (uniform : Huppert.Distribution X).expectation f < b := by
  obtain ⟨x, hx⟩ := hstrict
  exact expectation_lt uniform f b h ⟨x, uniform_mass_pos x, hx⟩

end Huppert.Distribution
end File19

/- Huppert.FiniteCover -/
section File20
namespace Huppert
open Finset

/-- Equality in the finite union bound forces pairwise disjointness. -/
theorem pairwiseDisjoint_of_card_biUnion_eq {I X : Type*} [DecidableEq X]
    (s : Finset I) (A : I → Finset X)
    (heq : (s.biUnion A).card = ∑ i ∈ s, (A i).card) :
    (s : Set I).PairwiseDisjoint A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha] at heq
    have hU := Finset.card_biUnion_le (s := s) (t := A)
    have hle := Finset.card_union_le (A a) (s.biUnion A)
    have heqU : (s.biUnion A).card = ∑ i ∈ s, (A i).card := by omega
    have hd : Disjoint (A a) (s.biUnion A) :=
      Finset.card_union_eq_card_add_card.mp (by omega)
    have hs := ih heqU
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact (hij rfl).elim
      · apply Finset.disjoint_left.mpr
        intro z hzi hzj
        exact Finset.disjoint_left.mp hd hzi
          (Finset.mem_biUnion.mpr ⟨j, hjS, hzj⟩)
    · rcases Finset.mem_insert.mp hj with rfl | hjS
      · apply Finset.disjoint_left.mpr
        intro z hzi hzj
        exact Finset.disjoint_left.mp hd hzj
          (Finset.mem_biUnion.mpr ⟨i, hiS, hzi⟩)
      · exact hs hiS hjS hij

/-- If every set has size at most c and the union reaches the total upper
bound, all individual bounds are equalities and the sets are disjoint. -/
theorem equality_in_finite_cover {I X : Type*} [DecidableEq X]
    (s : Finset I) (A : I → Finset X) (c : ℕ)
    (hbound : ∀ i ∈ s, (A i).card ≤ c)
    (heq : (s.biUnion A).card = s.card * c) :
    (∀ i ∈ s, (A i).card = c) ∧ (s : Set I).PairwiseDisjoint A := by
  have hU := Finset.card_biUnion_le (s := s) (t := A)
  have hsum : (∑ i ∈ s, (A i).card) ≤ s.card * c := by
    calc
      _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum hbound
      _ = _ := by simp
  have heqsum : (∑ i ∈ s, (A i).card) = s.card * c := by omega
  refine ⟨?_, pairwiseDisjoint_of_card_biUnion_eq s A (by omega)⟩
  apply (Finset.sum_eq_sum_iff_of_le hbound).mp
  simpa using heqsum

namespace Distribution
variable {X : Type*} [Fintype X]

/-- Complementary finite event probabilities sum to one. -/
theorem event_not (μ : Huppert.Distribution X) (E : X → Prop) :
    μ.event (fun x => ¬ E x) = 1 - μ.event E := by
  classical
  have h : μ.event E + μ.event (fun x => ¬ E x) = 1 := by
    calc
      _ = ∑ x, μ.mass x := by
        simp only [event, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : E x <;> simp [hx]
      _ = 1 := μ.total
  linarith

/-- A finite union bound with the exact denominator identity gives the
uniform event bound used in the normal-coset counting lemma. -/
theorem uniform_event_ge_of_finite_cover {I : Type*} [Fintype I] [Nonempty X]
    (A : I → Finset X) (E : X → Prop) (c n : ℕ) (hn : 0 < n)
    (hbad : ∀ x, ¬ E x ↔ ∃ i, x ∈ A i)
    (hbound : ∀ i, (A i).card ≤ c)
    (hvolume : Fintype.card X = n * (Fintype.card I * c)) :
    1 - 1 / (n : ℝ) ≤ (uniform : Huppert.Distribution X).event E := by
  classical
  let U := Finset.univ.biUnion A
  have hfilter : Finset.univ.filter (fun x => ¬ E x) = U := by
    ext x
    simp [U, hbad]
  have hU : U.card ≤ Fintype.card I * c := by
    exact Finset.card_biUnion_le_card_mul Finset.univ A c (fun i _ => hbound i)
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : (U.card : ℝ) * n ≤ Fintype.card X := by
    have hnat : U.card * n ≤ Fintype.card X := by
      rw [hvolume, mul_comm n]
      exact Nat.mul_le_mul_right n hU
    exact_mod_cast hnat
  have hprob : (uniform : Huppert.Distribution X).event (fun x => ¬ E x) ≤
      1 / (n : ℝ) := by
    rw [uniform_event, hfilter]
    apply (div_le_div_iff₀ hX hnR).mpr
    simpa only [one_mul] using hnum
  rw [event_not] at hprob
  linarith

/-- Equality in the probability bound forces every covering set to be full
size and pairwise disjoint, the equality case needed for mass transfer. -/
theorem equality_of_uniform_finite_cover {I : Type*} [Fintype I] [Nonempty X]
    (A : I → Finset X) (E : X → Prop) (c n : ℕ) (hn : 0 < n)
    (hbad : ∀ x, ¬ E x ↔ ∃ i, x ∈ A i)
    (hbound : ∀ i, (A i).card ≤ c)
    (hvolume : Fintype.card X = n * (Fintype.card I * c))
    (heq : (uniform : Huppert.Distribution X).event E = 1 - 1 / (n : ℝ)) :
    (∀ i, (A i).card = c) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) := by
  classical
  let U := Finset.univ.biUnion A
  have hfilter : Finset.univ.filter (fun x => ¬ E x) = U := by
    ext x
    simp [U, hbad]
  have hprob : (uniform : Huppert.Distribution X).event (fun x => ¬ E x) =
      1 / (n : ℝ) := by rw [event_not, heq]; ring
  rw [uniform_event, hfilter] at hprob
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmulR : (U.card : ℝ) * n = Fintype.card X := by
    simpa only [one_mul] using (div_eq_div_iff hX hnR).mp hprob
  have hmul : U.card * n = Fintype.card X := by exact_mod_cast hmulR
  have hU : U.card = Fintype.card I * c := by
    apply Nat.eq_of_mul_eq_mul_right hn
    rw [hmul, hvolume, mul_comm n]
  obtain ⟨hsizes, hdisjoint⟩ := equality_in_finite_cover Finset.univ A c
    (fun i _ => hbound i) (by simpa using hU)
  exact ⟨fun i => hsizes i (Finset.mem_univ i),
    fun i j hij => hdisjoint (Finset.mem_univ i) (Finset.mem_univ j) hij⟩

end Distribution
end Huppert
end File20

/- Huppert.CosetCounting -/
section File21
/-!
# Uniform class-prime probabilities on a normal coset

This is the actual group-theoretic count in part (1) of the manuscript's
coset lemma, together with the equality case of that count.  The only
group hypotheses are finiteness, normality, primality, and prime-to-p index.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The sample space of the left coset xK. -/
def CosetSample (K : Subgroup G) (x : G) := {g : G // x⁻¹ * g ∈ K}

instance cosetSampleNonempty (K : Subgroup G) (x : G) :
    Nonempty (CosetSample K x) :=
  ⟨⟨x, by simp⟩⟩

/-- Left multiplication identifies K with its left coset. -/
def cosetSampleEquiv (K : Subgroup G) (x : G) : K ≃ CosetSample K x where
  toFun k := ⟨x * (k : G), by simp⟩
  invFun g := ⟨x⁻¹ * g.val, g.property⟩
  left_inv k := by
    apply Subtype.ext
    simp
  right_inv g := by
    apply Subtype.ext
    simp

section FiniteGroup

variable [Fintype G] {p : ℕ}

/-- A fixed global finite-type instance keeps all coset distributions on the
same sample space and the same symbolic finite sum. -/
noncomputable instance cosetSampleFintype (K : Subgroup G) (x : G) :
    Fintype (CosetSample K x) := by
  classical
  unfold CosetSample
  infer_instance

theorem cosetSample_card (K : Subgroup G) (x : G) :
    Fintype.card (CosetSample K x) = Nat.card K := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (cosetSampleEquiv K x)).symm

/-- The cell of coset elements centralizing one included Sylow subgroup. -/
noncomputable def sylowCosetCell (K : Subgroup G) (x : G) (P : Sylow p K) :
    Finset (CosetSample K x) := by
  classical
  exact Finset.univ.filter (fun g =>
    g.val ∈ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G))

@[simp] theorem mem_sylowCosetCell (K : Subgroup G) (x : G) (P : Sylow p K)
    (g : CosetSample K x) :
    g ∈ sylowCosetCell K x P ↔
      g.val ∈ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) := by
  classical
  simp [sylowCosetCell]

/-- The finite cell is the same intersection as the ambient coset-intersection
set; this equivalence only rearranges subtype witnesses. -/
noncomputable def sylowCosetCellEquiv (K : Subgroup G) (x : G) (P : Sylow p K) :
    ↥(sylowCosetCell K x P) ≃
      ↥(cosetIntersection K
        (Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G)) x) where
  toFun g := ⟨g.val.val,
    ⟨g.val.property, (mem_sylowCosetCell K x P g.val).mp g.property⟩⟩
  invFun g := ⟨⟨g.val, g.property.1⟩,
    (mem_sylowCosetCell K x P ⟨g.val, g.property.1⟩).mpr g.property.2⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv g := by
    apply Subtype.ext
    rfl

theorem sylowCosetCell_card_eq_ncard (K : Subgroup G) (x : G) (P : Sylow p K) :
    (sylowCosetCell K x P).card =
      (cosetIntersection K
        (Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G)) x).ncard := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (sylowCosetCellEquiv K x P)

/-- Every cell has size at most the order of the centralizer inside K. -/
theorem sylowCosetCell_card_le (K : Subgroup G) (x : G) (P : Sylow p K) :
    (sylowCosetCell K x P).card ≤
      Nat.card ↥(Subgroup.centralizer (P : Set K)) := by
  rw [sylowCosetCell_card_eq_ncard]
  have hcard :
      Nat.card ↥(K ⊓ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G)) =
        Nat.card ↥(Subgroup.centralizer (P : Set K)) := by
    rw [inf_comm, ← map_centralizer_subtype_eq_inf K P.toSubgroup]
    exact Subgroup.card_map_of_injective K.subtype_injective
  exact (cosetIntersection_ncard_le K
    (Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G)) x).trans_eq hcard

/-- Sylow conjugacy gives a common cell-size bound using any fixed Sylow P. -/
theorem sylowCosetCell_card_le_fixed (hp : p.Prime)
    (K : Subgroup G) (x : G) (P Q : Sylow p K) :
    (sylowCosetCell K x Q).card ≤
      Nat.card ↥(Subgroup.centralizer (P : Set K)) := by
  exact (sylowCosetCell_card_le K x Q).trans_eq (sylow_centralizer_card_eq hp Q P)

/-- The complement of the desired divisibility event is exactly the union
of the Sylow centralizer cells. -/
theorem coset_bad_event_iff (hp : p.Prime) (K : Subgroup G) [K.Normal]
    (hK : ¬ p ∣ K.index) (x : G) (g : CosetSample K x) :
    ¬ p ∣ classSize g.val ↔ ∃ P : Sylow p K, g ∈ sylowCosetCell K x P := by
  simp only [mem_sylowCosetCell]
  exact not_dvd_classSize_iff_exists_sylow_normal_centralized hp K hK g.val

/-- The exact denominator identity for the finite probability cover. -/
theorem coset_counting_volume (hp : p.Prime) (K : Subgroup G) (x : G)
    [Fintype (Sylow p K)] (P : Sylow p K) :
    Fintype.card (CosetSample K x) = normalizerCentralizerIndex P *
      (Fintype.card (Sylow p K) * Nat.card ↥(Subgroup.centralizer (P : Set K))) := by
  rw [cosetSample_card]
  have hvolume := sylow_centralizer_volume hp P
  rw [Nat.card_eq_fintype_card (α := Sylow p K)] at hvolume
  calc
    Nat.card K = Fintype.card (Sylow p K) *
        Nat.card ↥(Subgroup.centralizer (P : Set K)) * normalizerCentralizerIndex P :=
      hvolume.symm
    _ = normalizerCentralizerIndex P *
        (Fintype.card (Sylow p K) * Nat.card ↥(Subgroup.centralizer (P : Set K))) := by
      ac_rfl

/-- Part (1) of the manuscript's coset lemma, with the exact normalizer index.
No counting estimate is an assumption: it follows from the cells above. -/
theorem uniform_coset_classSize_bound (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K) :
    1 - 1 / (normalizerCentralizerIndex P : ℝ) ≤
      (Distribution.uniform : Distribution (CosetSample K x)).event
        (fun g => p ∣ classSize g.val) := by
  classical
  letI : Fintype (Sylow p K) := Fintype.ofFinite _
  exact Distribution.uniform_event_ge_of_finite_cover
    (fun Q : Sylow p K => sylowCosetCell K x Q)
    (fun g : CosetSample K x => p ∣ classSize g.val)
    (Nat.card ↥(Subgroup.centralizer (P : Set K))) (normalizerCentralizerIndex P)
    (normalizerCentralizerIndex_pos P)
    (coset_bad_event_iff hp K hK x)
    (sylowCosetCell_card_le_fixed hp K x P)
    (coset_counting_volume hp K x P)

/-- Equality in the uniform bound forces every Sylow centralizer cell to
have full size, and distinct Sylow cells to be disjoint. -/
theorem uniform_coset_bound_equality (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K)
    (heq : (Distribution.uniform : Distribution (CosetSample K x)).event
      (fun g => p ∣ classSize g.val) = 1 - 1 / (normalizerCentralizerIndex P : ℝ)) :
    (∀ Q : Sylow p K, (sylowCosetCell K x Q).card =
      Nat.card ↥(Subgroup.centralizer (P : Set K))) ∧
    Pairwise (fun Q R : Sylow p K =>
      Disjoint (sylowCosetCell K x Q) (sylowCosetCell K x R)) := by
  classical
  letI : Fintype (Sylow p K) := Fintype.ofFinite _
  exact Distribution.equality_of_uniform_finite_cover
    (fun Q : Sylow p K => sylowCosetCell K x Q)
    (fun g : CosetSample K x => p ∣ classSize g.val)
    (Nat.card ↥(Subgroup.centralizer (P : Set K))) (normalizerCentralizerIndex P)
    (normalizerCentralizerIndex_pos P)
    (coset_bad_event_iff hp K hK x)
    (sylowCosetCell_card_le_fixed hp K x P)
    (coset_counting_volume hp K x P) heq

end FiniteGroup

end Huppert
end File21

/- Huppert.Divisibility -/
section File22
/-!
# Divisibility under powers and surjective homomorphisms

These are the genuine group-theoretic divisibility facts used at the start of
the manuscript.  The arguments compare subgroups of the same ambient group;
they do not infer divisibility merely from inclusion of two orbits.
-/

namespace Huppert

variable {G H : Type*} [Group G] [Group H]

/-- An element commuting with `x` also commutes with every natural power of `x`. -/
theorem centralizer_le_centralizer_pow (x : G) (n : ℕ) :
    Subgroup.centralizer ({x} : Set G) ≤
      Subgroup.centralizer ({x ^ n} : Set G) := by
  intro g hg
  have hcomm : Commute g x :=
    (commute_iff_eq g x).mpr (Subgroup.mem_centralizer_singleton_iff.mp hg)
  exact Subgroup.mem_centralizer_singleton_iff.mpr (hcomm.pow_right n).eq

/-- The conjugacy class size of a power divides the original class size. -/
theorem classSize_pow_dvd (x : G) (n : ℕ) :
    classSize (x ^ n) ∣ classSize x :=
  Subgroup.index_dvd_of_le (centralizer_le_centralizer_pow x n)

/-- A homomorphism sends elements centralizing `x` to elements centralizing
its image.  This statement itself does not require surjectivity. -/
theorem centralizer_le_comap_centralizer (φ : G →* H) (x : G) :
    Subgroup.centralizer ({x} : Set G) ≤
      (Subgroup.centralizer ({φ x} : Set H)).comap φ := by
  intro g hg
  change φ g ∈ Subgroup.centralizer ({φ x} : Set H)
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  have hcomm : g * x = x * g :=
    Subgroup.mem_centralizer_singleton_iff.mp hg
  simpa only [map_mul] using congrArg φ hcomm

/-- A surjective homomorphism makes the class size of the image divide the
class size of any preimage. -/
theorem classSize_map_dvd (φ : G →* H) (hφ : Function.Surjective φ) (x : G) :
    classSize (φ x) ∣ classSize x := by
  have hindex := Subgroup.index_dvd_of_le (centralizer_le_comap_centralizer φ x)
  have heq := (Subgroup.centralizer ({φ x} : Set H)).index_comap_of_surjective hφ
  unfold classSize
  rw [heq] at hindex
  exact hindex

section FiniteGroups

variable [Fintype G]

/-- Taking a power cannot introduce a new prime divisor of the class size. -/
theorem primeSupport_pow_subset (x : G) (n : ℕ) :
    primeSupport (x ^ n) ⊆ primeSupport x :=
  Nat.primeFactors_mono (classSize_pow_dvd x n) (classSize_ne_zero x)

/-- Every prime detected by a class in a quotient is detected by each preimage. -/
theorem primeSupport_map_subset (φ : G →* H) (hφ : Function.Surjective φ) (x : G) :
    primeSupport (φ x) ⊆ primeSupport x :=
  Nat.primeFactors_mono (classSize_map_dvd φ hφ x) (classSize_ne_zero x)

variable [Fintype H]

/-- Surjective images cannot acquire a class prime absent from the source. -/
theorem classPrimes_surjective_subset (φ : G →* H) (hφ : Function.Surjective φ) :
    classPrimes H ⊆ classPrimes G := by
  intro p hp
  obtain ⟨y, hy⟩ := mem_classPrimes.mp hp
  obtain ⟨x, rfl⟩ := hφ y
  exact primeSupport_subset_classPrimes x (primeSupport_map_subset φ hφ x hy)

/-- The rho invariant is monotone under surjective homomorphisms. -/
theorem rho_surjective_le (φ : G →* H) (hφ : Function.Surjective φ) :
    rho H ≤ rho G :=
  Finset.card_le_card (classPrimes_surjective_subset φ hφ)

/-- The sigma invariant is monotone under surjective homomorphisms. -/
theorem sigma_surjective_le (φ : G →* H) (hφ : Function.Surjective φ) :
    sigma H ≤ sigma G := by
  obtain ⟨y, hy⟩ := exists_primeSupport_card_eq_sigma (G := H)
  obtain ⟨x, rfl⟩ := hφ y
  rw [← hy]
  exact (Finset.card_le_card (primeSupport_map_subset φ hφ x)).trans
    (primeSupport_card_le_sigma x)

end FiniteGroups

end Huppert
end File22

/- Huppert.CosetPowers -/
section File23
namespace Huppert

/-- A positive simultaneous exponent: it fixes a coset of order m and kills
an automorphism whose order divides r. -/
theorem exists_coset_power_exponent (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hcop : m.Coprime r) :
    ∃ e : ℕ, 0 < e ∧ Nat.ModEq m e 1 ∧ r ∣ e := by
  obtain ⟨e, he, her⟩ := Nat.chineseRemainder hcop 1 0
  refine ⟨e + m * r, ?_, ?_, ?_⟩
  · have hmul := Nat.mul_pos hm hr
    omega
  · have hz : Nat.ModEq m (m * r) 0 := (dvd_mul_right m r).modEq_zero_nat
    simpa only [add_zero] using he.add hz
  · exact dvd_add (Nat.modEq_zero_iff_dvd.mp her) (dvd_mul_left r m)

variable {G : Type*} [Group G]

/-- The membership expression for xK agrees with equality in the quotient. -/
theorem mem_coset_iff_quotient_eq (K : Subgroup G) [K.Normal] (x g : G) :
    x⁻¹ * g ∈ K ↔ QuotientGroup.mk' K g = QuotientGroup.mk' K x := by
  change x⁻¹ * g ∈ K ↔ (g : G ⧸ K) = (x : G ⧸ K)
  exact QuotientGroup.eq.symm.trans eq_comm

/-- Exponent congruence modulo the order of xK keeps every element of xK
in the same coset after exponentiation. -/
theorem pow_mem_coset (K : Subgroup G) [K.Normal] (x u : G) (e : ℕ)
    (hu : x⁻¹ * u ∈ K)
    (he : Nat.ModEq (orderOf (QuotientGroup.mk' K x)) e 1) :
    x⁻¹ * u ^ e ∈ K := by
  apply (mem_coset_iff_quotient_eq K x (u ^ e)).mpr
  rw [map_pow, (mem_coset_iff_quotient_eq K x u).mp hu]
  simpa only [pow_one] using (pow_eq_pow_iff_modEq.mpr he :
    (QuotientGroup.mk' K x) ^ e = (QuotientGroup.mk' K x) ^ 1)

/-- Any class-size prime detected at a power was already detected before
the power. This is the event monotonicity required by all mass transfers. -/
theorem class_prime_of_power {q : ℕ} (u : G) (e : ℕ)
    (hq : q ∣ classSize (u ^ e)) : q ∣ classSize u :=
  hq.trans (classSize_pow_dvd u e)

end Huppert
end File23

/- Huppert.NormalizerAction -/
section File24
/-!
# Powers in normalizer-centralizer quotients

These universal group lemmas support the transfer-pair construction in
Lemma 2.1(2). They do not assume the existence of those pairs or any
conclusion of the manuscript. All exponents and groups remain symbolic.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The normalizer acts trivially on P exactly at the elements of its
centralizer. This exposes the kernel calculation in mathlib. -/
theorem normalizer_action_eq_one_iff (P : Subgroup G)
    (a : Subgroup.normalizer (P : Set G)) :
    P.normalizerMonoidHom a = 1 ↔ (a : G) ∈ Subgroup.centralizer (P : Set G) := by
  rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker]
  rfl

/-- Multiplying a normalizer element on the left by a centralizer element
does not change the induced automorphism of P. -/
theorem normalizer_action_mul_eq_right (P : Subgroup G)
    (y a : Subgroup.normalizer (P : Set G))
    (hy : (y : G) ∈ Subgroup.centralizer (P : Set G)) :
    P.normalizerMonoidHom (y * a) = P.normalizerMonoidHom a := by
  rw [map_mul, (normalizer_action_eq_one_iff P y).mpr hy, one_mul]

/-- A centralizer element times a normalizer element still normalizes P. -/
theorem mul_mem_normalizer_of_centralizer_mem (P : Subgroup G)
    {y a : G} (hy : y ∈ Subgroup.centralizer (P : Set G))
    (ha : a ∈ Subgroup.normalizer (P : Set G)) :
    y * a ∈ Subgroup.normalizer (P : Set G) :=
  (Subgroup.normalizer (P : Set G)).mul_mem
    (Subgroup.centralizer_le_normalizer (P : Set G) hy) ha

/-- If y centralizes P and a normalizes P, then every power of y*a induces
the same automorphism of P as the corresponding power of a. -/
theorem normalizer_action_mul_pow_eq (P : Subgroup G)
    (y a : Subgroup.normalizer (P : Set G))
    (hy : (y : G) ∈ Subgroup.centralizer (P : Set G)) (e : ℕ) :
    P.normalizerMonoidHom ((y * a) ^ e) = P.normalizerMonoidHom (a ^ e) := by
  rw [map_pow, map_pow, normalizer_action_mul_eq_right P y a hy]

/-- The corresponding ambient-group statement: if a^e centralizes P,
then (y*a)^e centralizes P. No commutativity of y and a is required. -/
theorem mul_pow_mem_centralizer_of_pow_mem (P : Subgroup G)
    {y a : G} (hy : y ∈ Subgroup.centralizer (P : Set G))
    (ha : a ∈ Subgroup.normalizer (P : Set G)) (e : ℕ)
    (hpow : a ^ e ∈ Subgroup.centralizer (P : Set G)) :
    (y * a) ^ e ∈ Subgroup.centralizer (P : Set G) := by
  let yN : Subgroup.normalizer (P : Set G) :=
    ⟨y, Subgroup.centralizer_le_normalizer (P : Set G) hy⟩
  let aN : Subgroup.normalizer (P : Set G) := ⟨a, ha⟩
  have haction : P.normalizerMonoidHom ((yN * aN) ^ e) = 1 := by
    rw [normalizer_action_mul_pow_eq P yN aN hy e]
    exact (normalizer_action_eq_one_iff P (aN ^ e)).mpr hpow
  exact (normalizer_action_eq_one_iff P ((yN * aN) ^ e)).mp haction

/-- An element of N(P), raised to [N(P):C(P)], centralizes P.
This is the power-to-index theorem in the quotient N(P)/C(P).
It is valid without a finiteness hypothesis, with mathlib's index convention. -/
theorem pow_normalizer_centralizer_index_mem (P : Subgroup G)
    {a : G} (ha : a ∈ Subgroup.normalizer (P : Set G)) :
    a ^ (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G)) ∈ Subgroup.centralizer (P : Set G) := by
  exact Subgroup.pow_index_mem
    ((Subgroup.centralizer (P : Set G)).subgroupOf
      (Subgroup.normalizer (P : Set G))) ⟨a, ha⟩

/-- Any multiple of the normalizer-centralizer index also gives a
centralizing power. -/
theorem pow_mem_centralizer_of_normalizer_index_dvd (P : Subgroup G)
    {a : G} (ha : a ∈ Subgroup.normalizer (P : Set G)) {e : ℕ}
    (he : (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G)) ∣ e) :
    a ^ e ∈ Subgroup.centralizer (P : Set G) := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_mul]
  exact (Subgroup.centralizer (P : Set G)).pow_mem
    (pow_normalizer_centralizer_index_mem P ha) k

/-- The local index inside K yields a centralizing power in the ambient
group after including the local subgroup P. -/
theorem pow_local_normalizer_index_mem_ambient_centralizer
    (K : Subgroup G) (P : Subgroup K) (a : K)
    (ha : a ∈ Subgroup.normalizer (P : Set K)) :
    (a : G) ^ (Subgroup.centralizer (P : Set K)).relIndex
      (Subgroup.normalizer (P : Set K)) ∈
      Subgroup.centralizer (P.map K.subtype : Set G) := by
  change a ^ (Subgroup.centralizer (P : Set K)).relIndex
    (Subgroup.normalizer (P : Set K)) ∈
    (Subgroup.centralizer (P.map K.subtype : Set G)).comap K.subtype
  rw [← centralizer_subtype_eq_comap K P]
  exact pow_normalizer_centralizer_index_mem P ha

/-- A form using the named local index r and an arbitrary multiple e. -/
theorem pow_mem_ambient_centralizer_of_local_index_dvd
    (K : Subgroup G) (P : Subgroup K) (a : K)
    (ha : a ∈ Subgroup.normalizer (P : Set K)) {r e : ℕ}
    (hr : (Subgroup.centralizer (P : Set K)).relIndex
      (Subgroup.normalizer (P : Set K)) = r) (he : r ∣ e) :
    (a : G) ^ e ∈ Subgroup.centralizer (P.map K.subtype : Set G) := by
  change a ^ e ∈
    (Subgroup.centralizer (P.map K.subtype : Set G)).comap K.subtype
  rw [← centralizer_subtype_eq_comap K P]
  exact pow_mem_centralizer_of_normalizer_index_dvd P ha (hr.symm ▸ he)

/-- A local normalizer element also normalizes the included subgroup in G. -/
theorem local_normalizer_mem_ambient_normalizer
    (K : Subgroup G) (P : Subgroup K) (a : K)
    (ha : a ∈ Subgroup.normalizer (P : Set K)) :
    (a : G) ∈ Subgroup.normalizer (P.map K.subtype : Set G) := by
  exact Subgroup.le_normalizer_map (H := P) K.subtype
    (Subgroup.mem_map.mpr ⟨a, ha, rfl⟩)

/-- Local and ambient centralization agree for elements of K. -/
theorem mem_ambient_centralizer_iff_mem_local_centralizer
    (K : Subgroup G) (P : Subgroup K) (a : K) :
    (a : G) ∈ Subgroup.centralizer (P.map K.subtype : Set G) ↔
      a ∈ Subgroup.centralizer (P : Set K) := by
  change a ∈ (Subgroup.centralizer (P.map K.subtype : Set G)).comap K.subtype ↔
    a ∈ Subgroup.centralizer (P : Set K)
  rw [centralizer_subtype_eq_comap K P]

/-- Failure to centralize locally remains failure to centralize after
including P and a in the ambient group. -/
theorem local_noncentralizer_not_mem_ambient_centralizer
    (K : Subgroup G) (P : Subgroup K) (a : K)
    (ha : a ∉ Subgroup.centralizer (P : Set K)) :
    (a : G) ∉ Subgroup.centralizer (P.map K.subtype : Set G) := by
  intro h
  exact ha ((mem_ambient_centralizer_iff_mem_local_centralizer K P a).mp h)

/-- Index greater than one supplies an element of the normalizer outside
the centralizer. Applied with ambient group K, this gives the required a:K. -/
theorem exists_normalizer_not_centralizer_of_one_lt_index (P : Subgroup G)
    (hindex : 1 < (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G))) :
    ∃ a : G, a ∈ Subgroup.normalizer (P : Set G) ∧
      a ∉ Subgroup.centralizer (P : Set G) := by
  by_contra hn
  have hle : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    intro a ha
    by_contra hnot
    exact hn ⟨a, ha, hnot⟩
  exact (ne_of_gt hindex) (Subgroup.relIndex_eq_one.mpr hle)

/-- Multiplying by an element that centralizes P cannot turn a
noncentralizing element into a centralizing one. -/
theorem mul_not_mem_centralizer_of_mem_of_not_mem (P : Subgroup G)
    {y a : G} (hy : y ∈ Subgroup.centralizer (P : Set G))
    (ha : a ∉ Subgroup.centralizer (P : Set G)) :
    y * a ∉ Subgroup.centralizer (P : Set G) := by
  intro hmul
  have hcancel := (Subgroup.centralizer (P : Set G)).mul_mem
    ((Subgroup.centralizer (P : Set G)).inv_mem hy) hmul
  exact ha (by simpa using hcancel)

end Huppert
end File24

/- Huppert.CosetStrict -/
section File25
namespace Huppert
variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- Replacing the exact index by any positive lower bound weakens the
probability estimate in the required direction. -/
theorem uniform_coset_bound_of_index_ge (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K)
    (r : ℕ) (hr : 0 < r) (hindex : r ≤ normalizerCentralizerIndex P) :
    1 - 1 / (r : ℝ) ≤
      (Distribution.uniform : Distribution (CosetSample K x)).event
        (fun g => p ∣ classSize g.val) := by
  have hbound := uniform_coset_classSize_bound hp K hK x P
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hindexR : (r : ℝ) ≤ normalizerCentralizerIndex P := Nat.cast_le.mpr hindex
  have hinv := one_div_le_one_div_of_le hrR hindexR
  linarith

/-- Equality in a weaker bound forces the exact normalizer index to equal
that bound. -/
theorem coset_index_eq_of_uniform_equality (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K)
    (r : ℕ) (hr : 0 < r) (hindex : r ≤ normalizerCentralizerIndex P)
    (heq : (Distribution.uniform : Distribution (CosetSample K x)).event
      (fun g => p ∣ classSize g.val) = 1 - 1 / (r : ℝ)) :
    normalizerCentralizerIndex P = r := by
  have hbound := uniform_coset_classSize_bound hp K hK x P
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnR : (0 : ℝ) < normalizerCentralizerIndex P :=
    Nat.cast_pos.mpr (normalizerCentralizerIndex_pos P)
  have hinv : 1 / (r : ℝ) ≤ 1 / (normalizerCentralizerIndex P : ℝ) := by
    rw [heq] at hbound
    linarith
  have hleR : (normalizerCentralizerIndex P : ℝ) ≤ r := by
    simpa only [one_mul] using (div_le_div_iff₀ hrR hnR).mp hinv
  exact Nat.le_antisymm (Nat.cast_le.mp hleR) hindex

/-- The actual group elements needed for strictification at equality.
The recipient detects p, the donor does not, and every class-size prime
at the donor is also detected at the recipient. -/
theorem coset_transfer_pair_at_equality (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K)
    (hindex : 1 < normalizerCentralizerIndex P)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (normalizerCentralizerIndex P))
    (heq : (Distribution.uniform : Distribution (CosetSample K x)).event
      (fun g => p ∣ classSize g.val) = 1 - 1 / (normalizerCentralizerIndex P : ℝ)) :
    ∃ u v : CosetSample K x,
      p ∣ classSize u.val ∧ ¬ p ∣ classSize v.val ∧
      ∀ q : ℕ, q ∣ classSize v.val → q ∣ classSize u.val := by
  classical
  obtain ⟨hsize, hdisj⟩ := uniform_coset_bound_equality hp K hK x P heq
  have hpos : 0 < (sylowCosetCell K x P).card := by
    rw [hsize P]
    exact Nat.card_pos
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hyC := (mem_sylowCosetCell K x P y).mp hy
  obtain ⟨a, haN, haC⟩ := exists_normalizer_not_centralizer_of_one_lt_index
    P.toSubgroup hindex
  obtain ⟨e, _, he, hne⟩ := exists_coset_power_exponent
    (orderOf (QuotientGroup.mk' K x)) (normalizerCentralizerIndex P)
    (orderOf_pos _) (normalizerCentralizerIndex_pos P) hcop
  let u : CosetSample K x := ⟨y.val * (a : G), by
    simpa only [mul_assoc] using K.mul_mem y.property a.property⟩
  let v : CosetSample K x := ⟨u.val ^ e, pow_mem_coset K x u.val e u.property he⟩
  have haN' := local_normalizer_mem_ambient_normalizer K P.toSubgroup a haN
  have haC' := local_noncentralizer_not_mem_ambient_centralizer K P.toSubgroup a haC
  have haPow : (a : G) ^ e ∈
      Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) :=
    pow_mem_ambient_centralizer_of_local_index_dvd K P.toSubgroup a haN rfl hne
  have huC : u.val ∉ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) :=
    mul_not_mem_centralizer_of_mem_of_not_mem (P.toSubgroup.map K.subtype) hyC haC'
  have hvC : v.val ∈ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) :=
    mul_pow_mem_centralizer_of_pow_mem (P.toSubgroup.map K.subtype) hyC haN' e haPow
  have huprime : p ∣ classSize u.val := by
    by_contra hnot
    obtain ⟨Q, hQ⟩ :=
      (not_dvd_classSize_iff_exists_sylow_normal_centralized hp K hK u.val).mp hnot
    have hvQ : v.val ∈ Subgroup.centralizer (Q.toSubgroup.map K.subtype : Set G) :=
      (Subgroup.centralizer (Q.toSubgroup.map K.subtype : Set G)).pow_mem hQ e
    have hQP : Q = P := by
      by_contra hneQP
      exact Finset.disjoint_left.mp (hdisj hneQP)
        ((mem_sylowCosetCell K x Q v).mpr hvQ)
        ((mem_sylowCosetCell K x P v).mpr hvC)
    rw [hQP] at hQ
    exact huC hQ
  have hvprime : ¬ p ∣ classSize v.val :=
    (not_dvd_classSize_iff_exists_sylow_normal_centralized hp K hK v.val).mpr ⟨P, hvC⟩
  exact ⟨u, v, huprime, hvprime, fun q hq => class_prime_of_power u.val e hq⟩

/-- A common distribution strictly improves the bound for every prime in
a finite prescribed set. All transfer pairs are constructed from the group;
the only index assumption is the one in the manuscript's coset lemma.
The proof in fact needs r ≥ 2, rather than primality of r. -/
theorem exists_strict_coset_distribution (K : Subgroup G) [K.Normal] (x : G)
    (s : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (Ps : (p : ℕ) → Sylow p K)
    (hprime : ∀ p ∈ s, p.Prime)
    (hK : ∀ p ∈ s, ¬ p ∣ K.index)
    (hindex : ∀ p ∈ s, r ≤ normalizerCentralizerIndex (Ps p))
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime r) :
    ∃ ν : Distribution (CosetSample K x),
      ∀ p ∈ s, 1 - 1 / (r : ℝ) < ν.event (fun g => p ∣ classSize g.val) := by
  apply Distribution.strictify_uniform (fun p (g : CosetSample K x) => p ∣ classSize g.val)
    s (fun _ => 1 - 1 / (r : ℝ))
  · intro p hp
    exact uniform_coset_bound_of_index_ge (hprime p hp) K (hK p hp) x (Ps p)
      r (by omega) (hindex p hp)
  · intro p hp heq
    have hni := coset_index_eq_of_uniform_equality (hprime p hp) K (hK p hp)
      x (Ps p) r (by omega) (hindex p hp) heq
    apply coset_transfer_pair_at_equality (hprime p hp) K (hK p hp) x (Ps p)
    · omega
    · simpa only [hni] using hcop
    · simpa only [hni] using heq

end Huppert
end File25

/- Huppert.CosetLemma -/
section File26
namespace Huppert

/-- Prime divisors of the derived subgroup order, using actual groups. -/
noncomputable def derivedPrimes (G : Type*) [Group G] : Finset ℕ :=
  (Nat.card (commutator G)).primeFactors

/-- The set gamma from the manuscript's coset lemma. Subgroup index is
the cardinality of the quotient when K is normal. -/
noncomputable def cosetGamma {G : Type*} [Group G] (K : Subgroup G) : Finset ℕ :=
  derivedPrimes K \ K.index.primeFactors

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
theorem prime_of_mem_cosetGamma (K : Subgroup G) {p : ℕ}
    (hp : p ∈ cosetGamma K) : p.Prime :=
  (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1

theorem not_dvd_index_of_mem_cosetGamma (K : Subgroup G) {p : ℕ}
    (hp : p ∈ cosetGamma K) : ¬ p ∣ K.index := by
  intro hdiv
  exact (Finset.mem_sdiff.mp hp).2
    ((Nat.mem_primeFactors_of_ne_zero K.index_ne_zero_of_finite).mpr
      ⟨prime_of_mem_cosetGamma K hp, hdiv⟩)

/-- The two uniform bounds in part (1) of the manuscript's coset lemma. -/
theorem coset_lemma_uniform (K : Subgroup G) [K.Normal] (x : G)
    (r : ℕ) (hr : r.Prime)
    (hindex : ∀ p ∈ cosetGamma K, r ≤ sylowNormalizerIndex p K) :
    ∀ p ∈ cosetGamma K,
      1 - 1 / (sylowNormalizerIndex p K : ℝ) ≤
        (Distribution.uniform : Distribution (CosetSample K x)).event
          (fun g => p ∣ classSize g.val) ∧
      1 - 1 / (r : ℝ) ≤
        (Distribution.uniform : Distribution (CosetSample K x)).event
          (fun g => p ∣ classSize g.val) := by
  intro p hp
  have hpprime := prime_of_mem_cosetGamma K hp
  have hK := not_dvd_index_of_mem_cosetGamma K hp
  exact ⟨uniform_coset_classSize_bound hpprime K hK x (chosenSylow p K),
    uniform_coset_bound_of_index_ge hpprime K hK x (chosenSylow p K) r
      hr.pos (hindex p hp)⟩

/-- Part (2) of the manuscript's coset lemma. This constructs one actual
probability distribution that works simultaneously for every prime in gamma.
No counting estimate or transfer pair is an unproved input. -/
theorem coset_lemma_strict (K : Subgroup G) [K.Normal] (x : G)
    (r : ℕ) (hr : r.Prime)
    (hindex : ∀ p ∈ cosetGamma K, r ≤ sylowNormalizerIndex p K)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime r) :
    ∃ ν : Distribution (CosetSample K x),
      ∀ p ∈ cosetGamma K, 1 - 1 / (r : ℝ) < ν.event (fun g => p ∣ classSize g.val) :=
  exists_strict_coset_distribution K x (cosetGamma K) r hr.two_le
    (fun p => chosenSylow p K)
    (fun _ hp => prime_of_mem_cosetGamma K hp)
    (fun _ hp => not_dvd_index_of_mem_cosetGamma K hp) hindex hcop

end Huppert
end File26

/- Huppert.NormalHallComplement -/
section File27
/-!
# A normal Hall complement from derived-prime exclusion

In the abelianization, elements whose orders avoid the prescribed prime
set form a subgroup. Its full inverse image contains the derived subgroup.
Cauchy's theorem and Sylow containment prove that its order avoids exactly
the prescribed primes, while its index has no other prime divisors. No
general Hall conjugacy or enumeration theorem is used.
-/

namespace Huppert.NormalHallComplement

variable (A : Type*) [CommGroup A]

/-- In an abelian group, elements with orders avoiding the given finite
set of primes form an actual subgroup. -/
def avoidingSubgroup (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) : Subgroup A where
  carrier := {a | ∀ q ∈ tau, ¬ q ∣ orderOf a}
  one_mem' := by
    intro q hq
    simpa only [orderOf_one] using (hprime q hq).not_dvd_one
  mul_mem' := by
    intro a b ha hb q hq hdiv
    have hmul := hdiv.trans (Commute.all a b).orderOf_mul_dvd_mul_orderOf
    rcases (hprime q hq).dvd_mul.mp hmul with hqa | hqb
    · exact ha q hq hqa
    · exact hb q hq hqb
  inv_mem' := by
    intro a ha q hq
    simpa only [orderOf_inv] using ha q hq

end Huppert.NormalHallComplement

namespace Huppert

variable {G : Type*} [Group G]

/-- The full inverse image of the prime-avoiding subgroup in the actual
abelianization. Under derived-prime exclusion this is the normal Hall
complement required in the manuscript. -/
def normalHallSubgroup (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) : Subgroup G :=
  (NormalHallComplement.avoidingSubgroup (Abelianization G) tau hprime).comap Abelianization.of

instance normalHallSubgroup_normal (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) :
    (normalHallSubgroup (G := G) tau hprime).Normal := by
  unfold normalHallSubgroup
  infer_instance

/-- The constructed subgroup contains the entire derived subgroup. -/
theorem commutator_le_normalHallSubgroup (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) :
    commutator G ≤ normalHallSubgroup (G := G) tau hprime := by
  intro g hg
  have hone : Abelianization.of g = 1 := by
    rw [← Abelianization.ker_of G] at hg
    exact hg
  change Abelianization.of g ∈ NormalHallComplement.avoidingSubgroup (Abelianization G) tau hprime
  rw [hone]
  exact Subgroup.one_mem _

/-- The quotient by the constructed normal subgroup is abelian. -/
theorem normalHallSubgroup_quotient_isMulCommutative
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) :
    IsMulCommutative (G ⧸ normalHallSubgroup (G := G) tau hprime) :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
    (commutator_le_normalHallSubgroup tau hprime)

/-- Every subgroup for a prime outside tau is contained in the constructed
subgroup, since the orders of its abelianization images are prime powers. -/
theorem pSubgroup_le_normalHallSubgroup
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    {r : ℕ} (hr : r.Prime) (hrnot : r ∉ tau)
    (P : Subgroup G) (hP : IsPGroup r P) : P ≤ normalHallSubgroup tau hprime := by
  intro g hg
  change ∀ q ∈ tau, ¬ q ∣ orderOf (Abelianization.of g)
  intro q hq hdiv
  obtain ⟨k, hk⟩ := hP ⟨g, hg⟩
  have hgpow : g ^ r ^ k = 1 := congrArg Subtype.val hk
  have himpow : Abelianization.of g ^ r ^ k = 1 := by
    rw [← map_pow, hgpow, map_one]
  have hqr : q = r := Nat.prime_eq_prime_of_dvd_pow (hprime q hq) hr
    (hdiv.trans (orderOf_dvd_of_pow_eq_one himpow))
  exact hrnot (hqr ▸ hq)

section Finite

variable [Finite G]

/-- Derived-prime exclusion ensures that the constructed subgroup itself
has no order divisor in the prescribed set of primes. -/
theorem not_dvd_card_normalHallSubgroup
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) {q : ℕ} (hqtau : q ∈ tau) :
    ¬ q ∣ Nat.card (normalHallSubgroup (G := G) tau hprime) := by
  intro hdiv
  have hq := hprime q hqtau
  letI : Fact q.Prime := ⟨hq⟩
  let Y := normalHallSubgroup (G := G) tau hprime
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Y) q hdiv
  have hyavoid : ∀ r ∈ tau, ¬ r ∣ orderOf (Abelianization.of (y : G)) := y.property
  have himagedvd : orderOf (Abelianization.of (y : G)) ∣ q := by
    have h := orderOf_map_dvd ((Abelianization.of : G →* Abelianization G).comp Y.subtype) y
    change orderOf (Abelianization.of (y : G)) ∣ orderOf y at h
    rw [hy] at h
    exact h
  have himageorder : orderOf (Abelianization.of (y : G)) = 1 := by
    rcases (Nat.dvd_prime hq).mp himagedvd with hone | heq
    · exact hone
    · exact False.elim (hyavoid q hqtau (by simpa only [heq] using (dvd_rfl : q ∣ q)))
  have hyderived : (y : G) ∈ commutator G := by
    rw [← Abelianization.ker_of G]
    exact orderOf_eq_one_iff.mp himageorder
  let d : commutator G := ⟨(y : G), hyderived⟩
  have hdorder : orderOf d = q := by
    calc
      orderOf d = orderOf (d : G) :=
        (orderOf_injective (commutator G).subtype (commutator G).subtype_injective d).symm
      _ = orderOf y := orderOf_injective Y.subtype Y.subtype_injective y
      _ = q := hy
  have hqderived : q ∣ Nat.card (commutator G) := hdorder ▸ orderOf_dvd_natCard d
  apply Finset.disjoint_left.mp hdis hqtau
  exact (Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := commutator G)).ne').mpr
    ⟨hq, hqderived⟩

end Finite

section Fintype

variable [Fintype G]

/-- No prime outside tau divides the index of the constructed subgroup. -/
theorem prime_mem_of_dvd_normalHallSubgroup_index
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    {q : ℕ} (hq : q.Prime) (hdiv : q ∣ (normalHallSubgroup (G := G) tau hprime).index) :
    q ∈ tau := by
  classical
  by_contra hqnot
  let P : Sylow q G := Sylow.nonempty.some
  have hP : (P : Subgroup G) ≤ normalHallSubgroup tau hprime :=
    pSubgroup_le_normalHallSubgroup tau hprime hq hqnot (P : Subgroup G) P.isPGroup'
  exact ((not_dvd_index_iff_exists_sylow_le hq (normalHallSubgroup tau hprime)).mpr
    ⟨P, hP⟩) hdiv

end Fintype

end Huppert
end File27

/- Huppert.NormalHallSplit -/
section File28
/-!
# An abelian Hall complement and ambient Sylow choices

The normal Hall subgroup already constructed from the abelianization has
order coprime to its index. Schur-Zassenhaus supplies an actual complement,
and the abelian quotient identifies that complement as abelian. Sylow
subgroups for the prescribed primes can then be chosen in this complement
while retaining their ambient Sylow type.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- A complement to a normal subgroup with abelian quotient is abelian. -/
theorem complement_isMulCommutative_of_quotient
    (N A : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (hcomp : N.IsComplement' A) : IsMulCommutative A := by
  let e : G ⧸ N ≃* A := hcomp.symm.QuotientMulEquiv
  refine ⟨⟨fun a b => ?_⟩⟩
  apply e.symm.injective
  simp only [map_mul]
  exact mul_comm _ _

variable [Fintype G]

/-- The constructed normal Hall subgroup has coprime order and index. -/
theorem normalHallSubgroup_card_coprime_index
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) :
    (Nat.card (normalHallSubgroup (G := G) tau hprime)).Coprime
      (normalHallSubgroup (G := G) tau hprime).index := by
  apply Nat.coprime_of_dvd
  intro q hq hqcard hqindex
  have hqtau := prime_mem_of_dvd_normalHallSubgroup_index tau hprime hq hqindex
  exact not_dvd_card_normalHallSubgroup tau hprime hdis hqtau hqcard

/-- Schur-Zassenhaus and the already proved abelian quotient supply an
actual abelian Hall complement. No additional Hall-theorem input is used. -/
theorem exists_abelian_normalHall_complement
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) :
    ∃ A : Subgroup G,
      (normalHallSubgroup (G := G) tau hprime).IsComplement' A ∧
      IsMulCommutative A := by
  obtain ⟨A, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime
    (normalHallSubgroup_card_coprime_index tau hprime hdis)
  letI : IsMulCommutative (G ⧸ normalHallSubgroup (G := G) tau hprime) :=
    normalHallSubgroup_quotient_isMulCommutative tau hprime
  exact ⟨A, hcomp, complement_isMulCommutative_of_quotient _ A hcomp⟩

/-- Every prime divisor of the complement order belongs to tau. -/
theorem prime_mem_of_dvd_normalHall_complement_card
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (A : Subgroup G) (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    {q : ℕ} (hq : q.Prime) (hdiv : q ∣ Nat.card A) : q ∈ tau := by
  apply prime_mem_of_dvd_normalHallSubgroup_index (G := G) tau hprime hq
  rw [hcomp.symm.index_eq_card]
  exact hdiv

/-- For a prescribed prime, a Sylow subgroup of the ambient group can be
chosen inside any complement to the constructed normal Hall subgroup. -/
theorem exists_ambient_sylow_le_normalHall_complement
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (hdis : Disjoint tau (derivedPrimes G))
    (A : Subgroup G) (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    {q : ℕ} (hqtau : q ∈ tau) :
    ∃ Q : Sylow q G, (Q : Subgroup G) ≤ A := by
  apply (not_dvd_index_iff_exists_sylow_le (hprime q hqtau) A).mp
  rw [hcomp.index_eq_card]
  exact not_dvd_card_normalHallSubgroup tau hprime hdis hqtau

/-- A prime outside tau does not divide the normal Hall subgroup index. -/
theorem not_dvd_normalHallSubgroup_index_of_not_mem
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpnot : p ∉ tau) :
    ¬ p ∣ (normalHallSubgroup (G := G) tau hprime).index :=
  fun h => hpnot (prime_mem_of_dvd_normalHallSubgroup_index tau hprime hp h)

omit [Fintype G] in
/-- Every ambient Sylow subgroup for a prime outside tau is contained in
the constructed normal Hall subgroup. -/
theorem ambient_sylow_le_normalHallSubgroup
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpnot : p ∉ tau) (P : Sylow p G) :
    (P : Subgroup G) ≤ normalHallSubgroup tau hprime :=
  pSubgroup_le_normalHallSubgroup tau hprime hp hpnot (P : Subgroup G) P.isPGroup'

end Huppert
end File28

/- Huppert.RepresentationBlocks -/
section File29
/-!
# Actual block systems of an irreducible representation

Blocks are nonzero subspaces forming an internal direct sum and permuted
by the given representation. Irreducibility implies transitivity on them.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- The invertible linear map supplied by an actual group representation. -/
def linearEquiv (g : H) : W ≃ₗ[k] W where
  toLinearMap := rho g
  invFun := rho g⁻¹
  left_inv w := by
    change (rho g⁻¹ * rho g) w = w
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv w := by
    change (rho g * rho g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl

/-- Image of a subspace under the given representation. -/
def translate (g : H) (U : Submodule k W) : Submodule k W := U.map (rho g)

@[simp] theorem translate_one (U : Submodule k W) : translate rho 1 U = U := by
  rw [translate, map_one]
  exact Submodule.map_id U

theorem translate_mul (g h : H) (U : Submodule k W) :
    translate rho (g * h) U = translate rho g (translate rho h U) := by
  simp only [translate, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

/-- The real action on subspaces; no permutation data is postulated. -/
abbrev subspaceAction : MulAction H (Submodule k W) where
  smul := translate rho
  one_smul := translate_one rho
  mul_smul := translate_mul rho

/-- A finite system of actual nonzero blocks. -/
structure System where
  blocks : Finset (Submodule k W)
  nonzero : ∀ U ∈ blocks, U ≠ ⊥
  independent : blocks.SupIndep id
  spans : blocks.sup id = ⊤
  stable : ∀ (g : H) (U : Submodule k W), U ∈ blocks → translate rho g U ∈ blocks

namespace System

variable {rho} (S : System rho)

/-- The action induced on the actual finite set of blocks. -/
abbrev indexAction : MulAction H S.blocks where
  smul g U := ⟨translate rho g U, S.stable g U U.property⟩
  one_smul U := Subtype.ext (translate_one rho U)
  mul_smul g h U := Subtype.ext (translate_mul rho g h U)

theorem internal : DirectSum.IsInternal (fun U : S.blocks => (U : Submodule k W)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact S.independent.independent
  · simpa only [Finset.sup_eq_iSup, id_eq, iSup_subtype] using S.spans

theorem permutes : letI := S.indexAction
    ∀ (g : H) (U : S.blocks) (w : W), w ∈ (U : Submodule k W) →
      rho g w ∈ ((g • U : S.blocks) : Submodule k W) := by
  intro g U w hw
  exact ⟨w, hw, rfl⟩

end System

section GeneralFamily

variable {Ω : Type*} [MulAction H Ω]
variable (V : Ω → Submodule k W)
variable (hperm : ∀ (g : H) (j : Ω) (w : W), w ∈ V j → rho g w ∈ V (g • j))

/-- Summing over an invariant set of blocks gives an actual subrepresentation. -/
def invariantSum (s : Set Ω) (hs : ∀ (g : H) (j : Ω), j ∈ s → g • j ∈ s) :
    Subrepresentation rho where
  toSubmodule := ⨆ j ∈ s, V j
  apply_mem_toSubmodule g := by
    intro w hw
    have hmap : (⨆ j ∈ s, V j).map (rho g) ≤ ⨆ j ∈ s, V j := by
      simp only [Submodule.map_iSup]
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      rintro x ⟨y, hy, rfl⟩
      have hv : V (g • j) ≤ ⨆ i ∈ s, V i :=
        le_iSup_of_le (g • j) (le_iSup_of_le (hs g j hj) le_rfl)
      exact hv (hperm g j y hy)
    exact hmap ⟨w, hw, rfl⟩

include hperm in
/-- Irreducibility makes a permuted independent spanning family transitive. -/
theorem exists_smul_eq [Representation.IsIrreducible rho]
    (hne : ∀ j, V j ≠ ⊥) (hind : iSupIndep V) (a b : Ω) :
    ∃ g : H, g • a = b := by
  let s : Set Ω := {j | ∃ g : H, g • a = j}
  have hs : ∀ (g : H) (j : Ω), j ∈ s → g • j ∈ s := by
    rintro g j ⟨h, rfl⟩
    exact ⟨g * h, mul_smul g h a⟩
  let T := invariantSum rho V hperm s hs
  have hTne : T ≠ ⊥ := by
    intro heq
    have hsub := congrArg (fun U : Subrepresentation rho => U.toSubmodule) heq
    have hle : V a ≤ T.toSubmodule := le_iSup_of_le a
      (le_iSup_of_le (show a ∈ s from ⟨1, one_smul H a⟩) le_rfl)
    change T.toSubmodule = ⊥ at hsub
    rw [hsub] at hle
    exact hne a (le_bot_iff.mp hle)
  have hTtop : T = ⊤ := (eq_bot_or_eq_top T).resolve_left hTne
  have hspan : ⨆ j ∈ s, V j = ⊤ :=
    congrArg (fun U : Subrepresentation rho => U.toSubmodule) hTtop
  exact hind.mem_of_biSup_eq_top hspan (hne b)

end GeneralFamily

namespace System

variable {rho} (S : System rho)

/-- The block action of an irreducible representation is transitive. -/
theorem isPretransitive [Representation.IsIrreducible rho] :
    letI := S.indexAction
    MulAction.IsPretransitive H S.blocks := by
  letI := S.indexAction
  constructor
  intro a b
  exact exists_smul_eq rho (fun U : S.blocks => (U : Submodule k W)) S.permutes
    (fun U => S.nonzero U U.property) S.independent.independent a b

end System
end Huppert.RepresentationBlocks
end File29

/- Huppert.LinearHallPrimes -/
section File30
/-!
# The normal q-complement needed by the linear block argument

Only the singleton `{q}` is passed to `normalHallSubgroup`. The prescribed
prime set tau may therefore be an arbitrary set. Normality of Y and an
abelian quotient give derived-prime avoidance from `q ∤ |Y|`. Every Sylow
q-subgroup supplements the constructed normal subgroup. If that Sylow
fixes the blocks, the normal subgroup inherits transitivity on them.
-/

namespace Huppert.LinearHallPrimes

open scoped Pointwise

variable {H : Type*} [Group H]

/-- Primality data for the singleton used in the actual construction. -/
def singletonPrimes (q : ℕ) (hq : q.Prime) : ∀ p ∈ ({q} : Finset ℕ), p.Prime := by
  intro p hp
  have he : p = q := Finset.mem_singleton.mp hp
  exact he.symm ▸ hq

/-- The actual normal q-complement, constructed in the abelianization. -/
def primeComplement (q : ℕ) (hq : q.Prime) : Subgroup H :=
  normalHallSubgroup {q} (singletonPrimes q hq)

instance primeComplement_normal (q : ℕ) (hq : q.Prime) :
    (primeComplement (H := H) q hq).Normal := by
  unfold primeComplement
  infer_instance

/-- Every p-subgroup for p distinct from q lies in J_q. -/
theorem pSubgroup_le_primeComplement (q : ℕ) (hq : q.Prime)
    {p : ℕ} (hp : p.Prime) (hpq : p ≠ q) (P : Subgroup H) (hP : IsPGroup p P) :
    P ≤ primeComplement q hq :=
  pSubgroup_le_normalHallSubgroup {q} (singletonPrimes q hq) hp
    (fun h => hpq (Finset.mem_singleton.mp h)) P hP

/-- In particular, all ambient p-Sylows for p distinct from q lie in J_q. -/
theorem sylow_le_primeComplement (q : ℕ) (hq : q.Prime)
    {p : ℕ} (hp : p.Prime) (hpq : p ≠ q) (P : Sylow p H) :
    P.toSubgroup ≤ primeComplement q hq :=
  pSubgroup_le_primeComplement q hq hp hpq P.toSubgroup P.isPGroup'

section Finite

variable [Fintype H]

omit [Fintype H] in
/-- The hypotheses on Y imply the singleton derived-prime exclusion. -/
theorem singleton_disjoint_derived (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] (q : ℕ) (hY : ¬ q ∣ Nat.card Y) :
    Disjoint ({q} : Finset ℕ) (derivedPrimes H) := by
  apply Finset.disjoint_left.mpr
  intro p hp hpd
  have he : p = q := Finset.mem_singleton.mp hp
  subst p
  have hle : commutator H ≤ Y :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  exact hY ((Nat.dvd_of_mem_primeFactors hpd).trans (Subgroup.card_dvd_of_le hle))

/-- The constructed J_q has order prime to q. -/
theorem not_dvd_card_primeComplement (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] (q : ℕ) (hq : q.Prime) (hY : ¬ q ∣ Nat.card Y) :
    ¬ q ∣ Nat.card (primeComplement (H := H) q hq) :=
  not_dvd_card_normalHallSubgroup {q} (singletonPrimes q hq)
    (singleton_disjoint_derived Y q hY) (Finset.mem_singleton_self q)

/-- Every Sylow q-subgroup supplements J_q. The proof uses only index
divisibility and the singleton prime support of the J_q index. -/
theorem primeComplement_sup_sylow (q : ℕ) (hq : q.Prime) (Q : Sylow q H) :
    primeComplement q hq ⊔ Q.toSubgroup = ⊤ := by
  letI : Fact q.Prime := ⟨hq⟩
  apply Subgroup.index_eq_one.mp
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hpdiv
  have hpJ : p ∣ (primeComplement (H := H) q hq).index :=
    hpdiv.trans (Subgroup.index_dvd_of_le le_sup_left)
  have hpq : p = q := Finset.mem_singleton.mp
    (prime_mem_of_dvd_normalHallSubgroup_index {q} (singletonPrimes q hq) hp hpJ)
  subst p
  exact Q.not_dvd_index (hpdiv.trans (Subgroup.index_dvd_of_le le_sup_right))

/-- Actual element-by-element decomposition H = J_q Q, for every Sylow Q. -/
theorem exists_primeComplement_mul_sylow (q : ℕ) (hq : q.Prime)
    (Q : Sylow q H) (h : H) :
    ∃ j : primeComplement (H := H) q hq, ∃ x : Q, (j : H) * (x : H) = h := by
  have hh : h ∈ (primeComplement (H := H) q hq : Set H) * (Q.toSubgroup : Set H) := by
    rw [← Subgroup.normal_mul, primeComplement_sup_sylow q hq Q]
    trivial
  obtain ⟨j, hj, x, hx, hjx⟩ := hh
  exact ⟨⟨j, hj⟩, ⟨x, hx⟩, hjx⟩

/-- Under the Y hypothesis, each Sylow Q is an actual complement of J_q. -/
theorem primeComplement_isComplement (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] (q : ℕ) (hq : q.Prime) (hY : ¬ q ∣ Nat.card Y)
    (Q : Sylow q H) : (primeComplement (H := H) q hq).IsComplement' Q.toSubgroup := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨n, hn⟩ := Q.isPGroup'.exists_card_eq
  have hcop : (Nat.card (primeComplement (H := H) q hq)).Coprime (Nat.card Q) := by
    rw [hn]
    exact hq.coprime_pow_of_not_dvd (not_dvd_card_primeComplement Y q hq hY)
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_of_coprime_natCard hcop)
  rw [← Subgroup.normal_mul, primeComplement_sup_sylow q hq Q]
  rfl

/-- A set-indexed version makes explicit that no finiteness of tau is
required to obtain the q-complement and every non-q Sylow containment. -/
theorem exists_primeComplement_for_set (tau : Set ℕ)
    (hprime : ∀ p ∈ tau, p.Prime) (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] (hY : ∀ p ∈ tau, ¬ p ∣ Nat.card Y)
    (q : ℕ) (hqtau : q ∈ tau) :
    ∃ J : Subgroup H, J.Normal ∧ ¬ q ∣ Nat.card J ∧
      (∀ p, p.Prime → p ≠ q → ∀ P : Sylow p H, P.toSubgroup ≤ J) ∧
      (∀ Q : Sylow q H, J.IsComplement' Q.toSubgroup) := by
  refine ⟨primeComplement q (hprime q hqtau), inferInstance,
    not_dvd_card_primeComplement Y q (hprime q hqtau) (hY q hqtau), ?_, ?_⟩
  · intro p hp hpq P
    exact sylow_le_primeComplement q (hprime q hqtau) hp hpq P
  · intro Q
    exact primeComplement_isComplement Y q (hprime q hqtau) (hY q hqtau) Q

section Action

variable {Ω : Type*} [MulAction H Ω] [MulAction.IsPretransitive H Ω]

/-- If Q fixes the index set pointwise, J_q inherits transitivity from H. -/
theorem primeComplement_isPretransitive (q : ℕ) (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ h ∈ Q, ∀ a : Ω, h • a = a) :
    MulAction.IsPretransitive (primeComplement (H := H) q hq) Ω := by
  constructor
  intro a b
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H a b
  obtain ⟨j, x, hjx⟩ := exists_primeComplement_mul_sylow q hq Q h
  refine ⟨j, ?_⟩
  change (j : H) • a = b
  rw [← hjx, mul_smul, hQ (x : H) x.property a] at hh
  exact hh

end Action

end Finite

section Blocks

open RepresentationBlocks

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [Fintype H]
  (rho : Representation k H W) [Representation.IsIrreducible rho]

/-- The actual block action of the normal q-complement is transitive
when the q-Sylow fixes every block. -/
theorem primeComplement_transitive_on_blocks (S : System rho)
    (q : ℕ) (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ h ∈ Q, ∀ U : S.blocks, translate rho h (U : Submodule k W) = U) :
    letI := S.indexAction
    MulAction.IsPretransitive (primeComplement (H := H) q hq) S.blocks := by
  letI := S.indexAction
  letI := S.isPretransitive
  apply primeComplement_isPretransitive q hq Q
  intro h hh U
  exact Subtype.ext (hQ h hh U)

end Blocks

end Huppert.LinearHallPrimes
end File30

/- Huppert.ProductSurjectivity -/
section File31
/-!
# Combining the factor epimorphisms

The slice of a subdirect product in a single factor is normal in that
factor. Isolated subgroups which normally generate the factors therefore
make the product map surjective. The isolation of Sylow subgroups is
deduced from the other factors having prime-to-p order.
-/

namespace Huppert.ProductSurjectivity

variable {ι H : Type*} {L : ι → Type*} [DecidableEq ι]
  [Group H] [∀ i, Group (L i)]

/-- Intersection of the image with the i-th direct factor, viewed in L i. -/
def slice (f : H →* ∀ i, L i) (i : ι) : Subgroup (L i) :=
  f.range.comap (MonoidHom.mulSingle L i)

/-- A subdirect product has normal single-coordinate slices. -/
theorem slice_normal (f : H →* ∀ i, L i) (i : ι)
    (hi : Function.Surjective (fun h => f h i)) : (slice f i).Normal := by
  constructor
  intro x hx g
  obtain ⟨h, hh⟩ := hi g
  have heq : Pi.mulSingle i (g * x * g⁻¹) =
      f h * Pi.mulSingle i x * (f h)⁻¹ := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [hh]
    · simp [Pi.mulSingle, hj]
  change Pi.mulSingle i (g * x * g⁻¹) ∈ f.range
  rw [heq]
  exact f.range.mul_mem (f.range.mul_mem ⟨h, rfl⟩ hx) (f.range.inv_mem ⟨h, rfl⟩)

/-- Isolated normally generating subgroups force surjectivity onto the
whole direct product; the index set is arbitrary finite. -/
theorem surjective_of_isolated_normal_generators [Finite ι]
    (f : (i : ι) → H →* L i) (hf : ∀ i, Function.Surjective (f i))
    (Q : ι → Subgroup H)
    (hisolate : ∀ i j, j ≠ i → ∀ h ∈ Q i, f j h = 1)
    (hgenerate : ∀ i, Subgroup.normalClosure ((f i) '' (Q i : Set H)) = ⊤) :
    Function.Surjective (MonoidHom.pi f) := by
  let phi := MonoidHom.pi f
  have hs (i : ι) : slice phi i = ⊤ := by
    letI : (slice phi i).Normal := slice_normal phi i (hf i)
    have himg : (f i) '' (Q i : Set H) ⊆ slice phi i := by
      rintro x ⟨h, hh, rfl⟩
      change Pi.mulSingle i (f i h) ∈ phi.range
      refine ⟨h, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simp [phi]
      · simpa [phi, Pi.mulSingle, hj] using hisolate i j hj h hh
    apply top_unique
    rw [← hgenerate i]
    exact Subgroup.normalClosure_le_normal himg
  intro x
  have hx : x ∈ phi.range := by
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    have hi : x i ∈ slice phi i := by rw [hs i]; trivial
    exact hi
  exact hx

/-- A p-subgroup has trivial image in any finite group of order prime to p. -/
theorem map_eq_one_of_pGroup {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G]
    (Q : Subgroup H) (hQ : IsPGroup p Q)
    (f : H →* G) (hnot : ¬ p ∣ Nat.card G) (h : H) (hh : h ∈ Q) : f h = 1 := by
  obtain ⟨n, hn⟩ := hQ (⟨h, hh⟩ : Q)
  have hpow : (f h) ^ (p ^ n) = 1 := by
    rw [← map_pow]
    have heq : h ^ (p ^ n) = 1 := congrArg Subtype.val hn
    rw [heq, map_one]
  have hdiv := orderOf_dvd_of_pow_eq_one hpow
  have hcard := orderOf_dvd_natCard (f h)
  have hcop : (p ^ n).Coprime (Nat.card G) :=
    (hp.coprime_iff_not_dvd.mpr hnot).pow_left n
  have hone : orderOf (f h) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop hdiv hcard
  exact orderOf_eq_one_iff.mp hone

/-- The product epimorphism assertion reduced precisely to the normal
generation property of a Sylow subgroup in each target factor. The
cross-coordinate Sylow isolation is proved here from target orders. -/
theorem surjective_of_sylow_normal_generators [Finite ι] [Finite H]
    [∀ i, Finite (L i)] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (f : (i : ι) → H →* L i) (hf : ∀ i, Function.Surjective (f i))
    (havoid : ∀ i j, j ≠ i → ¬ p i ∣ Nat.card (L j))
    (hgenerate : ∀ i, ∀ P : Sylow (p i) (L i),
      Subgroup.normalClosure (P.toSubgroup : Set (L i)) = ⊤) :
    Function.Surjective (MonoidHom.pi f) := by
  classical
  let Q : (i : ι) → Sylow (p i) H := fun i => Classical.choice inferInstance
  apply surjective_of_isolated_normal_generators f hf (fun i => (Q i).toSubgroup)
  · intro i j hji h hh
    exact map_eq_one_of_pGroup (hp i) (Q i).toSubgroup (Q i).isPGroup'
      (f j) (havoid i j hji) h hh
  · intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    exact hgenerate i ((Q i).mapSurjective (hf i))

end Huppert.ProductSurjectivity
end File31

/- Huppert.PrimeNormalGeneration -/
section File32
/-! The normal-generation step for a prime-order normal factor. -/

namespace Huppert.ProductSurjectivity

variable {G : Type*} [Group G]

/-- A nontrivial subgroup of a prime-order subgroup is that subgroup. -/
theorem eq_of_le_prime_card (U C : Subgroup G) (hprime : (Nat.card U).Prime)
    (hle : C ≤ U) (hne : C ≠ ⊥) : C = U := by
  letI : Fact (Nat.card U).Prime := ⟨hprime⟩
  have hsub : C.subgroupOf U ≠ ⊥ := by
    intro hbot
    have hdis := Subgroup.subgroupOf_eq_bot.mp hbot
    apply hne
    simpa only [inf_eq_left.mpr hle] using hdis.eq_bot
  have htop := (C.subgroupOf U).eq_bot_or_eq_top_of_prime_card.resolve_left hsub
  exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp htop)

/-- If U has prime order and U together with B generates the group,
nontrivial conjugation by B makes the normal closure of B the whole group.
This is the internal commutator step in the manuscript's product lemma. -/
theorem normalClosure_eq_top_of_prime_normal_factor
    (U B : Subgroup G) [U.Normal] (hprime : (Nat.card U).Prime)
    (hcover : U ⊔ B = ⊤) (hcomm : ⁅U, B⁆ ≠ ⊥) :
    Subgroup.normalClosure (B : Set G) = ⊤ := by
  let N := Subgroup.normalClosure (B : Set G)
  have hB : B ≤ N := Subgroup.subset_normalClosure
  have hCU : ⁅U, B⁆ = U := eq_of_le_prime_card U ⁅U, B⁆ hprime
    (Subgroup.commutator_le_left U B) hcomm
  have hCN : ⁅U, B⁆ ≤ N :=
    (Subgroup.commutator_mono le_rfl hB).trans (Subgroup.commutator_le_right U N)
  have hU : U ≤ N := by rwa [hCU] at hCN
  apply top_unique
  rw [← hcover]
  exact sup_le hU hB

end Huppert.ProductSurjectivity
end File32

/- Huppert.AffineSemidirectNormalGeneration -/
section File33
/-!
# Sylow normal generation in the affine semidirect-product factors

The Sylow subgroup projects onto the p-group complement, so it and the
normal prime-order translation group generate the product. A faithful
nontrivial action makes their commutator nontrivial. The prime-order
normal-factor theorem then gives full normal closure.
-/

namespace Huppert.AffineSemidirect

open AffineDichotomy

section General

variable {N K : Type*} [CommGroup N] [Group K] [Finite N] [Finite K] [Nontrivial K]

/-- Every Sylow q subgroup normally generates a faithful semidirect
product of a prime-order abelian group by a nontrivial q-group. -/
theorem sylow_normalClosure_eq_top (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    {q : ℕ} (hq : q.Prime) (hK : IsPGroup q K)
    (P : Sylow q (N ⋊[phi] K)) :
    Subgroup.normalClosure (P.toSubgroup : Set (N ⋊[phi] K)) = ⊤ := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Finite (N ⋊[phi] K) :=
    Finite.of_equiv (N × K) (SemidirectProduct.equivProd (φ := phi)).symm
  let f : (N ⋊[phi] K) →* K := SemidirectProduct.rightHom
  have hf : Function.Surjective f := SemidirectProduct.rightHom_surjective
  let U : Subgroup (N ⋊[phi] K) := (SemidirectProduct.inl : N →* N ⋊[phi] K).range
  have hUker : U = f.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  letI : U.Normal := by rw [hUker]; infer_instance
  have hUcard : Nat.card U = Nat.card N :=
    (Nat.card_congr (MonoidHom.ofInjective
      (SemidirectProduct.inl_injective (φ := phi))).toEquiv).symm
  have hUprime : (Nat.card U).Prime := hUcard.symm ▸ hprime
  have hPmap : P.toSubgroup.map f = ⊤ := by
    let Q : Sylow q K := P.mapSurjective hf
    exact (Q.is_maximal' (hK.to_subgroup ⊤) le_top).symm
  have hcover : U ⊔ P.toSubgroup = ⊤ := by
    have hc := congrArg (Subgroup.comap f) hPmap
    rw [Subgroup.comap_map_eq, Subgroup.comap_top] at hc
    rw [hUker, sup_comm]
    exact hc
  have hcomm : ⁅U, P.toSubgroup⁆ ≠ ⊥ := by
    intro hbot
    have hcentral : U ≤ Subgroup.centralizer (P.toSubgroup : Set (N ⋊[phi] K)) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot
    have hPker : P.toSubgroup ≤ f.ker := by
      intro g hg
      have hphi : phi (f g) = 1 := by
        apply MulEquiv.ext
        intro n
        change phi g.right n = n
        have hmem : (SemidirectProduct.inl n : N ⋊[phi] K) ∈ U := ⟨n, rfl⟩
        have heq : g * SemidirectProduct.inl n = SemidirectProduct.inl n * g :=
          hcentral hmem g hg
        have hleft : g.left * phi g.right n = n * g.left := by
          simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
            SemidirectProduct.right_inl, map_one, MulAut.one_apply] using
            congrArg SemidirectProduct.left heq
        exact mul_left_cancel (hleft.trans (mul_comm n g.left))
      apply hfaithful
      simpa only [map_one] using hphi
    obtain ⟨k, hk⟩ := exists_ne (1 : K)
    have hmem : k ∈ P.toSubgroup.map f := by rw [hPmap]; trivial
    obtain ⟨g, hg, hfg⟩ := Subgroup.mem_map.mp hmem
    exact hk (hfg.symm.trans (hPker hg))
  exact ProductSurjectivity.normalClosure_eq_top_of_prime_normal_factor
    U P.toSubgroup hUprime hcover hcomm

end General

/-- The actual multiplier-image target of `epimorphism` satisfies the
normal-generation hypothesis needed by `ProductSurjectivity`. -/
theorem affineProduct_sylow_normalClosure_eq_top {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) {q : ℕ} (hq : q.Prime) (a : ℕ)
    (horder : Nat.card (multiplierOn L).range = q ^ a) (hpos : 1 < q ^ a)
    (P : Sylow q (AffineProduct L)) :
    Subgroup.normalClosure (P.toSubgroup : Set (AffineProduct L)) = ⊤ := by
  letI : Fact ell.Prime := ⟨hell⟩
  letI : Fact q.Prime := ⟨hq⟩
  letI : Nontrivial (multiplierOn L).range :=
    Finite.one_lt_card_iff_nontrivial.mp (horder.symm ▸ hpos)
  apply sylow_normalClosure_eq_top (multiplierAction L) (multiplierAction_injective L)
  · change (Nat.card (ZMod ell)).Prime
    simpa only [Nat.card_zmod] using hell
  · exact hq
  · exact IsPGroup.of_card horder

/-- The cyclic-factor target of `cyclicEpimorphism` also satisfies the
same normal-generation condition, for every Sylow q subgroup. -/
theorem cyclicProduct_sylow_normalClosure_eq_top {ell : ℕ} (hell : ell.Prime)
    (L : Subgroup (affineGroup (ZMod ell))) {q : ℕ} (hq : q.Prime) (a : ℕ)
    (horder : Nat.card (multiplierOn L).range = q ^ a) (hpos : 1 < q ^ a)
    [IsCyclic (multiplierOn L).range]
    (P : Sylow q (Multiplicative (ZMod ell) ⋊[primePowerAction L q a horder]
      Multiplicative (ZMod (q ^ a)))) :
    Subgroup.normalClosure (P.toSubgroup : Set
      (Multiplicative (ZMod ell) ⋊[primePowerAction L q a horder]
        Multiplicative (ZMod (q ^ a)))) = ⊤ := by
  letI : Fact ell.Prime := ⟨hell⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hcard : Nat.card (Multiplicative (ZMod (q ^ a))) = q ^ a := by
    change Nat.card (ZMod (q ^ a)) = q ^ a
    exact Nat.card_zmod _
  letI : NeZero (q ^ a) := ⟨ne_of_gt (lt_trans Nat.zero_lt_one hpos)⟩
  letI : Nontrivial (Multiplicative (ZMod (q ^ a))) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ hpos)
  apply sylow_normalClosure_eq_top (primePowerAction L q a horder)
    (primePowerAction_injective L q a horder)
  · change (Nat.card (ZMod ell)).Prime
    simpa only [Nat.card_zmod] using hell
  · exact hq
  · exact IsPGroup.of_card hcard

end Huppert.AffineSemidirect
end File33

/- Huppert.ProductFrobenius -/
section File34
/-!
# The product epimorphism in Lemma 4.1 (1)

Factors have the actual form C_ell semidirect C_(q^a), with a faithful
action. Their orders, cross-prime avoidance, and Sylow normal generation
are all proved before applying the subdirect-product theorem. In
particular no `havoid` or `hgenerate` premise remains in the final theorem.
-/

namespace Huppert.ProductFrobenius

/-- A concrete cyclic-by-cyclic Frobenius factor. -/
abbrev Factor (ell q a : ℕ)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))) :=
  Multiplicative (ZMod ell) ⋊[phi] Multiplicative (ZMod (q ^ a))

theorem factor_card {ell q a : ℕ}
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))) :
    Nat.card (Factor ell q a phi) = ell * q ^ a := by
  rw [SemidirectProduct.card]
  change Nat.card (ZMod ell) * Nat.card (ZMod (q ^ a)) = ell * q ^ a
  rw [Nat.card_zmod, Nat.card_zmod]

theorem factor_finite {ell q a : ℕ} (hell : ell.Prime) (hq : q.Prime)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))) :
    Finite (Factor ell q a phi) :=
  Nat.finite_of_card_ne_zero (by
    rw [factor_card]
    exact Nat.mul_ne_zero hell.ne_zero (pow_ne_zero _ hq.ne_zero))

/-- Faithfulness and the nontrivial q-group complement prove the required
normal generation for every Sylow q subgroup of the factor. -/
theorem factor_sylow_normalClosure {ell q a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) (P : Sylow q (Factor ell q a phi)) :
    Subgroup.normalClosure (P.toSubgroup : Set (Factor ell q a phi)) = ⊤ := by
  letI : Fact ell.Prime := ⟨hell⟩
  letI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod (q ^ a))) = q ^ a := by
    change Nat.card (ZMod (q ^ a)) = q ^ a
    exact Nat.card_zmod _
  letI : Nontrivial (Multiplicative (ZMod (q ^ a))) :=
    Finite.one_lt_card_iff_nontrivial.mp
      (hcard.symm ▸ one_lt_pow₀ hq.one_lt (ne_of_gt ha))
  apply AffineSemidirect.sylow_normalClosure_eq_top phi hfaithful
  · change (Nat.card (ZMod ell)).Prime
    simpa only [Nat.card_zmod] using hell
  · exact hq
  · exact IsPGroup.of_card hcard

/-- The precise arithmetic exclusion needed for another coordinate. The
primes ell may repeat; only the q's are required to be distinct. -/
theorem not_dvd_factor_card {ell q r a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (hr : r.Prime) (hellne : ell ≠ r) (hqr : q ≠ r)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))) :
    ¬ r ∣ Nat.card (Factor ell q a phi) := by
  rw [factor_card]
  apply hr.not_dvd_mul
  · intro h
    exact hellne ((Nat.prime_dvd_prime_iff_eq hr hell).mp h).symm
  · intro h
    exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)).symm

/-- Lemma 4.1 (1), including the empty index type. This theorem
has only the manuscript's prime, positivity, faithfulness, and factor
epimorphism hypotheses. -/
theorem product_epimorphism_surjective {ι H : Type*} [Finite ι] [Group H] [Finite H]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hq_injective : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : ∀ i, H →* Factor (ell i) (q i) (a i) (phi i))
    (hsurjective : ∀ i, Function.Surjective (psi i)) :
    Function.Surjective (MonoidHom.pi psi) := by
  classical
  letI : ∀ i, Finite (Factor (ell i) (q i) (a i) (phi i)) :=
    fun i => factor_finite (hell i) (hq i) (phi i)
  apply ProductSurjectivity.surjective_of_sylow_normal_generators q hq psi hsurjective
  · intro i j hji
    exact not_dvd_factor_card (hell j) (hq j) (hq i) (hell_avoid j i)
      (fun heq => hji (hq_injective heq)) (phi j)
  · intro i P
    exact factor_sylow_normalClosure (hell i) (hq i) (ha i) (phi i) (hfaithful i) P

end Huppert.ProductFrobenius
end File34

/- Huppert.AffineOrbitAlternative -/
section File35
/-!
# The whole-group affine quotient or a forbidden statistic value

The multiplier is extracted from the actual affine homomorphism. Its
image is identified with the image of an ambient Sylow by the proved
J_q Q factorization. The two kernel branches then give either a single
forbidden statistic or the required whole-group Frobenius epimorphism.
-/

namespace Huppert.AffineOrbitAlternative

open AffineDichotomy AffineSemidirect

variable {H A R : Type*} [Group H] [Group A] [CommRing R]

/-- The multiplier extracted from an affine formula is its stated unit. -/
theorem multiplier_of_formula (f : affineGroup R) (d : Rˣ) (c : R)
    (hf : ∀ y, (f : Equiv.Perm R) y = (d : R) * y + c) : multiplier f = d := by
  apply Units.ext
  change (multiplierUnit f : R) = (d : R)
  rw [multiplierUnit_val, hf, hf]
  simp

/-- The actual multiplier image of an affine group image is the range
of the whole-group multiplier homomorphism. -/
theorem multiplierOn_range_eq (phi : H →* affineGroup R) (chi : H →* Rˣ)
    (hchi : ∀ h, multiplier (phi h) = chi h) :
    (multiplierOn phi.range).range = chi.range := by
  ext u
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := f.property
    refine ⟨g, ?_⟩
    change multiplier (f : affineGroup R) = u at hf
    rw [← hg, hchi] at hf
    exact hf
  · rintro ⟨g, rfl⟩
    exact ⟨phi.rangeRestrict g, hchi g⟩

/-- Killing J_q identifies the whole image with the image of every
ambient q-Sylow; no surjectivity of a block stabilizer is assumed. -/
theorem range_eq_sylow_map [Fintype H] (q : ℕ) (hq : q.Prime)
    (Q : Sylow q H) (chi : H →* A)
    (hkill : ∀ j ∈ LinearHallPrimes.primeComplement q hq, chi j = 1) :
    chi.range = Q.toSubgroup.map chi := by
  ext a
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨j, x, hjx⟩ := LinearHallPrimes.exists_primeComplement_mul_sylow q hq Q h
    refine ⟨(x : H), x.property, ?_⟩
    rw [← hjx, map_mul, hkill (j : H) j.property, one_mul]
  · rintro ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

/-- The faithful cyclic action and epimorphism are constructed from the
actual affine image when its translation kernel is nontrivial. -/
theorem quotient_or_forbidden_value {ell q a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (ha : 0 < a) (phi : H →* affineGroup (ZMod ell))
    (horder : Nat.card (multiplierOn phi.range).range = q ^ a) :
    (∃ y₀ : ZMod ell, ∀ y, y ≠ y₀ →
      q ∣ (MulAction.stabilizer phi.range y).index) ∨
    (∃ action : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)),
      Function.Injective action ∧
      ∃ psi : H →* ProductFrobenius.Factor ell q a action,
        Function.Surjective psi ∧
        ∀ y : ZMod ell, ell ∣ (MulAction.stabilizer phi.range y).index) := by
  letI : Fact ell.Prime := ⟨hell⟩
  by_cases hker : (multiplierOn phi.range).ker = ⊥
  · left
    have hpos : 1 < q ^ a := one_lt_pow₀ hq.one_lt ha.ne'
    obtain ⟨_, _, y₀, _, _, hindex⟩ :=
      prime_power_orbits_of_trivial_kernel phi.range hker q a horder hpos
    refine ⟨y₀, fun y hy => ?_⟩
    rw [hindex y hy]
    exact dvd_pow_self q ha.ne'
  · right
    refine ⟨primePowerAction phi.range q a horder,
      primePowerAction_injective phi.range q a horder,
      cyclicEpimorphism hell phi hker q a horder,
      cyclicEpimorphism_surjective hell phi hker q a horder, ?_⟩
    intro y
    rw [stabilizer_index_of_nontrivial_kernel hell phi.range hker y]

section Vector

variable {D : Type*} [MulAction H D]

/-- A statistic equivariant for the actual whole-group homomorphism
transfers both alternatives to orbit indices of the original vectors. -/
theorem quotient_or_forbidden_value_on_vectors {ell q a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (ha : 0 < a) (phi : H →* affineGroup (ZMod ell))
    (horder : Nat.card (multiplierOn phi.range).range = q ^ a)
    (s : D → ZMod ell) (hs : ∀ h w, s (h • w) = (phi h : Equiv.Perm (ZMod ell)) (s w)) :
    (∃ y₀ : ZMod ell, ∀ w, s w ≠ y₀ → q ∣ (MulAction.stabilizer H w).index) ∨
    (∃ action : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)),
      Function.Injective action ∧
      ∃ psi : H →* ProductFrobenius.Factor ell q a action,
        Function.Surjective psi ∧ ∀ w : D, ell ∣ (MulAction.stabilizer H w).index) := by
  have hdiv (w : D) : (MulAction.stabilizer phi.range (s w)).index ∣
      (MulAction.stabilizer H w).index :=
    stabilizer_index_dvd_of_surjective_equivariant
      phi.rangeRestrict phi.rangeRestrict_surjective s hs w
  rcases quotient_or_forbidden_value hell hq ha phi horder with hforbid | hquot
  · obtain ⟨y₀, hy⟩ := hforbid
    exact Or.inl ⟨y₀, fun w hw => (hy (s w) hw).trans (hdiv w)⟩
  · obtain ⟨action, hfaithful, psi, hsurj, hindex⟩ := hquot
    exact Or.inr ⟨action, hfaithful, psi, hsurj, fun w => (hindex (s w)).trans (hdiv w)⟩

end Vector
end Huppert.AffineOrbitAlternative
end File35

/- Huppert.SemilinearAction -/
section File36
/-!
# The actual one-dimensional semilinear group and its linear action

The group is the semidirect product of the units of an extension field and
its group of base-field automorphisms. Its action on the field is faithful
and linear over the base field. The coefficient cocycle and automorphism
homomorphism are obtained from this concrete multiplication law.
-/

namespace Huppert.SemilinearAction

variable (K E : Type*) [Field K] [Field E] [Algebra K E]

/-- Field automorphisms act on field units. -/
def unitAction : Gal(E/K) →* MulAut Eˣ where
  toFun s := Units.mapEquiv s.toRingEquiv.toMulEquiv
  map_one' := by ext u; rfl
  map_mul' s t := by ext u; rfl

@[simp] theorem unitAction_apply (s : Gal(E/K)) (u : Eˣ) :
    (unitAction K E s u : E) = s (u : E) := rfl

/-- The one-dimensional semilinear group attached to the actual extension. -/
abbrev GroupModel := Eˣ ⋊[unitAction K E] Gal(E/K)

/-- Its genuine base-field-linear action, `x ↦ a * s(x)`. -/
def linearAction : GroupModel K E →* (E ≃ₗ[K] E) where
  toFun g := g.right.toLinearEquiv.trans (Units.mulLeftLinearEquiv K E g.left)
  map_one' := by ext x; simp
  map_mul' g h := by
    ext x
    change ((g.left : E) * g.right (h.left : E)) * g.right (h.right x) =
      (g.left : E) * g.right ((h.left : E) * h.right x)
    rw [map_mul, mul_assoc]

@[simp] theorem linearAction_apply (g : GroupModel K E) (x : E) :
    linearAction K E g x = (g.left : E) * g.right x := rfl

/-- Evaluation at one recovers the scalar; cancellation then recovers the
automorphism. Thus this is a faithful action, not an abstract group model. -/
theorem linearAction_injective : Function.Injective (linearAction K E) := by
  intro g h heq
  have hleft : g.left = h.left := by
    apply Units.ext
    have hone := DFunLike.congr_fun heq (1 : E)
    simpa only [linearAction_apply, map_one, mul_one] using hone
  have hright : g.right = h.right := by
    ext x
    have hx := DFunLike.congr_fun heq x
    simp only [linearAction_apply, hleft] at hx
    exact mul_left_cancel₀ (Units.ne_zero h.left) hx
  exact SemidirectProduct.ext hleft hright

/-- Forgetting the fixed base field preserves multiplication of automorphisms. -/
def forgetBase : Gal(E/K) →* (E ≃+* E) where
  toFun s := s.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

variable {H : Type*} [Group H]
variable (beta : H →* GroupModel K E)

def galoisPart : H →* Gal(E/K) := SemidirectProduct.rightHom.comp beta

def automorphismPart : H →* (E ≃+* E) := (forgetBase K E).comp (galoisPart K E beta)

def coefficient (g : H) : Eˣ := (beta g).left

theorem coefficient_mul (g h : H) :
    (coefficient K E beta (g * h) : E) =
      (coefficient K E beta g : E) *
        automorphismPart K E beta g (coefficient K E beta h : E) := by
  change ((beta (g * h)).left : E) = _
  rw [beta.map_mul]
  rfl

/-- The representation induced by a genuine homomorphism to the semilinear
group, rather than by a separately assumed transformation law. -/
def representation : Representation K H E :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ((linearAction K E).comp beta)

@[simp] theorem representation_apply (g : H) (x : E) :
    representation K E beta g x =
      (coefficient K E beta g : E) * automorphismPart K E beta g x := rfl

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Transport the actual field representation to a linearly identified
vector space. -/
def transportedRepresentation (e : E ≃ₗ[K] W) : Representation K H W :=
  e.conjRingEquiv.toMonoidHom.comp (representation K E beta)

@[simp] theorem transportedRepresentation_apply (e : E ≃ₗ[K] W) (g : H) (w : W) :
    transportedRepresentation K E beta e g w =
      e ((coefficient K E beta g : E) * automorphismPart K E beta g (e.symm w)) := rfl

end Huppert.SemilinearAction
end File36

/- Huppert.SemilinearFixedPoint -/
section File37
/-!
# Nonzero fixed vectors for semilinear actions

Dedekind's independence of field characters shows that the weighted trace of
a semilinear cocycle is nonzero when its automorphism part is faithful. Its
image is fixed by the entire semilinear action. In particular, an element of
prime order acting without nonzero fixed vectors must act as a scalar.

This gives the fixed-vector step in the semilinear case of the manuscript's
linear proposition, without assuming a norm or fixed-vector assertion.
-/

namespace Huppert.SemilinearFixedPoint

open Finset

variable {G E : Type*} [Group G] [Field E]

/-- Distinct field automorphisms are linearly independent as field-valued
functions. This is the precise form of Dedekind independence used below. -/
theorem linearIndependent_automorphisms (theta : G →* (E ≃+* E))
    (htheta : Function.Injective theta) :
    LinearIndependent E (fun g : G => (theta g : E → E)) := by
  apply (linearIndependent_monoidHom E E).comp
    (fun g : G => (theta g).toMonoidHom)
  intro g h hgh
  apply htheta
  ext x
  exact DFunLike.congr_fun hgh x

/-- A finite semilinear action with faithful field-automorphism part has a
common nonzero fixed vector. The coefficient equation is exactly the usual
multiplication law for actual semilinear maps. -/
theorem exists_nonzero_fixed_of_injective [Fintype G]
    (theta : G →* (E ≃+* E)) (a : G → Eˣ)
    (ha : ∀ g h, (a (g * h) : E) = (a g : E) * theta g (a h : E))
    (htheta : Function.Injective theta) :
    ∃ y : E, y ≠ 0 ∧ ∀ g, (a g : E) * theta g y = y := by
  classical
  have hex : ∃ x : E, (∑ g : G, (a g : E) * theta g x) ≠ 0 := by
    by_contra h
    have hz : ∀ x : E, (∑ g : G, (a g : E) * theta g x) = 0 := by
      simpa only [not_exists, not_not] using h
    have hlin : (∑ g : G, (a g : E) • (theta g : E → E)) = 0 := by
      ext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hz x
    have hzero := (Fintype.linearIndependent_iff.mp
      (linearIndependent_automorphisms theta htheta)) (fun g => (a g : E)) hlin
    exact Units.ne_zero (a 1) (hzero 1)
  obtain ⟨x, hx⟩ := hex
  refine ⟨∑ h : G, (a h : E) * theta h x, hx, ?_⟩
  intro g
  calc
    (a g : E) * theta g (∑ h : G, (a h : E) * theta h x) =
        ∑ h : G, (a (g * h) : E) * theta (g * h) x := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [map_mul, ha, theta.map_mul]
      exact (mul_assoc _ _ _).symm
    _ = ∑ h : G, (a h : E) * theta h x :=
      Fintype.sum_bijective (fun h : G => g * h) (Group.mulLeft_bijective g)
        _ _ (fun _ => rfl)

/-- For a finite simple group, any nontrivial field-automorphism part is
faithful, so the preceding fixed-vector result applies. -/
theorem exists_nonzero_fixed_of_simple [Finite G] [IsSimpleGroup G]
    (theta : G →* (E ≃+* E)) (a : G → Eˣ)
    (ha : ∀ g h, (a (g * h) : E) = (a g : E) * theta g (a h : E))
    (hnt : ∃ g, theta g ≠ 1) :
    ∃ y : E, y ≠ 0 ∧ ∀ g, (a g : E) * theta g y = y := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  apply exists_nonzero_fixed_of_injective theta a ha
  apply (MonoidHom.ker_eq_bot_iff theta).mp
  rcases (inferInstance : theta.ker.Normal).eq_bot_or_eq_top with h | h
  · exact h
  · obtain ⟨g, hg⟩ := hnt
    exact False.elim (hg (show g ∈ theta.ker from h ▸ Subgroup.mem_top g))

/-- A fixed-point-free element of prime order has trivial automorphism part,
and therefore acts by multiplication by its coefficient. -/
theorem automorphismPart_eq_one_of_prime_order [Finite G]
    (theta : G →* (E ≃+* E)) (a : G → Eˣ)
    (ha : ∀ g h, (a (g * h) : E) = (a g : E) * theta g (a h : E))
    (z : G) (hz : (orderOf z).Prime)
    (hfixed : ∀ y : E, (a z : E) * theta z y = y → y = 0) :
    theta z = 1 := by
  classical
  by_contra hne
  let C := Subgroup.zpowers z
  letI : Fact (orderOf z).Prime := ⟨hz⟩
  letI : IsSimpleGroup C := isSimpleGroup_of_prime_card (by
    exact Nat.card_zpowers z)
  let thetaC : C →* (E ≃+* E) := theta.comp C.subtype
  let aC : C → Eˣ := fun c => a c
  have hc : ∀ g h : C, (aC (g * h) : E) =
      (aC g : E) * thetaC g (aC h : E) := fun g h => ha g h
  have hnt : ∃ g : C, thetaC g ≠ 1 :=
    ⟨⟨z, Subgroup.mem_zpowers z⟩, hne⟩
  obtain ⟨y, hy, hall⟩ := exists_nonzero_fixed_of_simple thetaC aC hc hnt
  exact hy (hfixed y (hall ⟨z, Subgroup.mem_zpowers z⟩))

end Huppert.SemilinearFixedPoint
end File37

/- Huppert.SemilinearScalar -/
section File38
/-!
# Scalar consequences for a fixed-point-free central prime-order element

Once the field-automorphism part is trivial, the semilinear coefficient is
an actual scalar of the original prime order. Every element commuting with
the original element fixes this scalar under its field-automorphism part.
-/

namespace Huppert.SemilinearScalar

variable {G E : Type*} [Group G] [Field E]

variable (theta : G →* (E ≃+* E)) (a : G → Eˣ)
    (ha : ∀ g h, (a (g * h) : E) = (a g : E) * theta g (a h : E))

include ha

theorem coefficient_one : a 1 = 1 := by
  have h := ha (1 : G) 1
  simp only [one_mul, map_one] at h
  change (a 1 : E) = (a 1 : E) * (a 1 : E) at h
  apply Units.ext
  apply mul_left_cancel₀ (Units.ne_zero (a 1))
  simpa only [Units.val_one, mul_one] using h.symm

theorem coefficient_pow_of_automorphism_eq_one (z : G) (hz : theta z = 1)
    (n : ℕ) : (a (z ^ n) : E) = (a z : E) ^ n := by
  induction n with
  | zero => simp [coefficient_one theta a ha]
  | succ n ih =>
    rw [pow_succ, ha, map_pow, hz, one_pow]
    change (a (z ^ n) : E) * (a z : E) = (a z : E) ^ (n + 1)
    rw [ih, pow_succ]

theorem automorphism_fixes_coefficient (z g : G) (hz : theta z = 1)
    (hcomm : Commute g z) : theta g (a z : E) = (a z : E) := by
  have h := congrArg (fun t : G => (a t : E)) hcomm.eq
  rw [ha, ha, hz] at h
  change (a g : E) * theta g (a z : E) = (a z : E) * (a g : E) at h
  exact mul_left_cancel₀ (Units.ne_zero (a g)) (h.trans (mul_comm _ _))

/-- The scalar has exactly the original prime order, not merely a divisor
of that order. Nonzero fixed-point freeness excludes the identity scalar. -/
theorem scalar_order_eq [Finite G] (z : G) (hz : (orderOf z).Prime)
    (hfixed : ∀ y : E, (a z : E) * theta z y = y → y = 0) :
    orderOf (a z : E) = orderOf z := by
  letI : Fact (orderOf z).Prime := ⟨hz⟩
  have htheta := SemilinearFixedPoint.automorphismPart_eq_one_of_prime_order
    theta a ha z hz hfixed
  apply orderOf_eq_prime
  · rw [← coefficient_pow_of_automorphism_eq_one theta a ha z htheta,
      pow_orderOf_eq_one, coefficient_one theta a ha]
    rfl
  · intro hone
    have h := hfixed 1 (by rw [map_one, hone, one_mul])
    exact one_ne_zero h

/-- The complete scalar conclusion used when choosing colours in the
semilinear proof. -/
theorem scalar_and_central_automorphism_invariance [Finite G]
    (z : G) (hz : (orderOf z).Prime)
    (hfixed : ∀ y : E, (a z : E) * theta z y = y → y = 0)
    (hcentral : ∀ g : G, Commute g z) :
    theta z = 1 ∧ orderOf (a z : E) = orderOf z ∧
      ∀ g, theta g (a z : E) = (a z : E) := by
  have htheta := SemilinearFixedPoint.automorphismPart_eq_one_of_prime_order
    theta a ha z hz hfixed
  exact ⟨htheta, scalar_order_eq theta a ha z hz hfixed,
    fun g => automorphism_fixes_coefficient theta a ha z g htheta (hcentral g)⟩

end Huppert.SemilinearScalar
end File38

/- Huppert.FiniteFieldCoordinates -/
section File39
/-!
# Exponent residues on the nonzero elements of an actual finite field

A generator of the multiplicative group gives exponent coordinates. Reducing
them modulo any divisor of the multiplicative-group order is surjective.
The scalar-times-field-automorphism action has the stated affine coordinate
law whenever the automorphism is a power map, as for Frobenius powers.
-/

namespace Huppert.FiniteFieldCoordinates

variable {E : Type*} [Field E]

variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- Actual discrete exponent coordinates, as a group equivalence. No
discrete-log computation or finite-field enumeration is performed. -/
noncomputable def exponentEquiv :
    Eˣ ≃* Multiplicative (ZMod (Nat.card E - 1)) :=
  (zmodMulEquivOfGenerator hxi (Nat.card_units E)).symm

variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- Reduction of the actual exponent is a homomorphism to the additive
residue group, written multiplicatively here. -/
noncomputable def residueHom : Eˣ →* Multiplicative (ZMod m) :=
  ((ZMod.castHom hm (ZMod m)).toAddMonoidHom.toMultiplicative).comp
    (exponentEquiv xi hxi).toMonoidHom

noncomputable def residue (u : Eˣ) : ZMod m :=
  (residueHom xi hxi hm u).toAdd

theorem residue_mul (u v : Eˣ) :
    residue xi hxi hm (u * v) = residue xi hxi hm u + residue xi hxi hm v := by
  exact congrArg Multiplicative.toAdd ((residueHom xi hxi hm).map_mul u v)

theorem residue_pow (u : Eˣ) (k : ℕ) :
    residue xi hxi hm (u ^ k) = (k : ZMod m) * residue xi hxi hm u := by
  have h := congrArg Multiplicative.toAdd ((residueHom xi hxi hm).map_pow u k)
  simpa only [toAdd_pow, nsmul_eq_mul, residue] using h

theorem residue_surjective : Function.Surjective (residue xi hxi hm) := by
  intro x
  obtain ⟨t, ht⟩ := ZMod.castHom_surjective hm x
  refine ⟨(exponentEquiv xi hxi).symm (Multiplicative.ofAdd t), ?_⟩
  change (ZMod.castHom hm (ZMod m))
    (((exponentEquiv xi hxi) ((exponentEquiv xi hxi).symm
      (Multiplicative.ofAdd t))).toAdd) = x
  simpa only [MulEquiv.apply_symm_apply, toAdd_ofAdd] using ht

/-- The exact affine law on exponent residues for an actual scalar followed
by a field automorphism that is a power map. -/
theorem residue_semilinear (a u : Eˣ) (theta : E ≃+* E) (k : ℕ)
    (htheta : ∀ x : E, theta x = x ^ k) :
    residue xi hxi hm (a * Units.mapEquiv theta.toMulEquiv u) =
      (k : ZMod m) * residue xi hxi hm u + residue xi hxi hm a := by
  have heq : Units.mapEquiv theta.toMulEquiv u = u ^ k := by
    apply Units.ext
    exact htheta u
  rw [heq, residue_mul, residue_pow, add_comm]

/-- Nonzero vectors of the one-dimensional field model, rather than a
surrogate abstract coordinate set. -/
abbrev NonzeroField := {x : E // x ≠ 0}

noncomputable def fieldResidue (x : NonzeroField (E := E)) : ZMod m :=
  residue xi hxi hm (Units.mk0 x.val x.property)

theorem fieldResidue_surjective : Function.Surjective (fieldResidue xi hxi hm) := by
  intro x
  obtain ⟨u, hu⟩ := residue_surjective xi hxi hm x
  refine ⟨⟨u, Units.ne_zero u⟩, ?_⟩
  have heq : Units.mk0 (u : E) (Units.ne_zero u) = u := Units.ext rfl
  simpa only [fieldResidue, heq] using hu

def semilinearImage (a : Eˣ) (theta : E ≃+* E)
    (x : NonzeroField (E := E)) : NonzeroField (E := E) :=
  ⟨(a : E) * theta x.val,
    mul_ne_zero (Units.ne_zero a) ((map_ne_zero theta).mpr x.property)⟩

theorem fieldResidue_semilinear (a : Eˣ) (theta : E ≃+* E) (k : ℕ)
    (htheta : ∀ x : E, theta x = x ^ k) (x : NonzeroField (E := E)) :
    fieldResidue xi hxi hm (semilinearImage a theta x) =
      (k : ZMod m) * fieldResidue xi hxi hm x + residue xi hxi hm a := by
  have heq : Units.mk0 (semilinearImage a theta x).val
      (semilinearImage a theta x).property =
      a * Units.mapEquiv theta.toMulEquiv (Units.mk0 x.val x.property) := Units.ext rfl
  change residue xi hxi hm (Units.mk0 _ _) = _
  rw [heq]
  exact residue_semilinear xi hxi hm a _ theta k htheta

end Huppert.FiniteFieldCoordinates
end File39

/- Huppert.FiniteFieldGaloisCoordinates -/
section File40
/-!
# Affine exponent coordinates for actual finite-field automorphisms

The generic power-map formula is here applied to actual Frobenius powers.
Every automorphism of the finite field over its base field is such a power,
so the affine law no longer needs a separate power-map hypothesis.
-/

namespace Huppert.FiniteFieldGaloisCoordinates

open FiniteFieldCoordinates

variable (K E : Type*) [Field K] [Fintype K] [Field E]
    [Algebra K E] [Finite E]
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

theorem frobenius_pow_apply (k : ℕ) (x : E) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ k) x =
      x ^ (Fintype.card K ^ k) := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

theorem fieldResidue_frobenius_pow (a : Eˣ) (k : ℕ)
    (x : NonzeroField (E := E)) :
    fieldResidue xi hxi hm
        (semilinearImage a (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ k).toRingEquiv x) =
      (Fintype.card K : ZMod m) ^ k * fieldResidue xi hxi hm x +
        residue xi hxi hm a := by
  simpa only [Nat.cast_pow] using
    fieldResidue_semilinear xi hxi hm a
      (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ k).toRingEquiv
      (Fintype.card K ^ k) (frobenius_pow_apply K E k) x

/-- One actual field automorphism has a single exponent, valid for every
scalar and every nonzero vector. -/
theorem fieldResidue_galois (s : Gal(E/K)) :
    ∃ k : Fin (Module.finrank K E), ∀ a : Eˣ, ∀ x : NonzeroField (E := E),
      fieldResidue xi hxi hm (semilinearImage a s.toRingEquiv x) =
        (Fintype.card K : ZMod m) ^ (k : ℕ) * fieldResidue xi hxi hm x +
          residue xi hxi hm a := by
  obtain ⟨k, hk⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  refine ⟨k, ?_⟩
  intro a x
  rw [← hk]
  exact fieldResidue_frobenius_pow K E xi hxi hm a k x

theorem field_order_eq_prime_power {r : ℕ} [Fact r.Prime]
    (L : Type*) [Field L] [Finite L] [Algebra (ZMod r) L] :
    Nat.card L = r ^ Module.finrank (ZMod r) L := by
  classical
  letI : Fintype L := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod r), ZMod.card]

end Huppert.FiniteFieldGaloisCoordinates
end File40

/- Huppert.SemilinearActionModel -/
section File41
/-!
# A semilinear model of the current representation

The model includes an actual base-field-linear identification and an
intertwining identity with the current representation. This ensures that
the scalar and coordinate theorems concern that representation, rather
than an unrelated abstract embedding of its acting group.
-/

namespace Huppert.SemilinearAction

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
variable {H W : Type*} [Group H] [AddCommGroup W] [Module K W]

/-- The concrete content of the semilinear alternative for a representation.
Its existence is the alternative's condition; none of its consequences is
postulated as a new theorem. -/
structure Model (rho : Representation K H W) where
  coordinate : E ≃ₗ[K] W
  hom : H →* GroupModel K E
  intertwine : ∀ (g : H) (x : E),
    rho g (coordinate x) = coordinate (linearAction K E (hom g) x)

variable {rho : Representation K H W}
variable (model : Model K E rho)

theorem Model.coordinate_action (g : H) (w : W) :
    model.coordinate.symm (rho g w) =
      linearAction K E (model.hom g) (model.coordinate.symm w) := by
  apply model.coordinate.injective
  simpa only [LinearEquiv.apply_symm_apply] using
    model.intertwine g (model.coordinate.symm w)

theorem Model.representation_eq :
    rho = transportedRepresentation K E model.hom model.coordinate := by
  ext g w
  rw [transportedRepresentation_apply]
  change rho g w = model.coordinate
    (((model.hom g).left : E) * (model.hom g).right (model.coordinate.symm w))
  have h := model.intertwine g (model.coordinate.symm w)
  simpa only [LinearEquiv.apply_symm_apply, linearAction_apply] using h

/-- A fixed-vector condition on the actual representation transfers to the
semilinear field action. -/
theorem Model.fixedPointFree_transfer (z : H)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    ∀ y : E, (coefficient K E model.hom z : E) *
      automorphismPart K E model.hom z y = y → y = 0 := by
  intro y hy
  apply model.coordinate.injective
  rw [map_zero]
  apply hfixed
  rw [model.intertwine]
  exact congrArg model.coordinate hy

/-- The previously proved scalar theorem now applies directly to the
current representation, with no separately assumed cocycle equation. -/
theorem Model.central_prime_scalar [Finite H] (z : H) (hz : (orderOf z).Prime)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hcentral : ∀ g : H, Commute g z) :
    automorphismPart K E model.hom z = 1 ∧
      orderOf (coefficient K E model.hom z : E) = orderOf z ∧
      ∀ g, automorphismPart K E model.hom g
        (coefficient K E model.hom z : E) = (coefficient K E model.hom z : E) :=
  SemilinearScalar.scalar_and_central_automorphism_invariance
    (automorphismPart K E model.hom) (coefficient K E model.hom)
    (coefficient_mul K E model.hom) z hz
    (model.fixedPointFree_transfer K E z hfixed) hcentral

abbrev NonzeroVector (W : Type*) [Zero W] := {w : W // w ≠ 0}

/-- The actual nonzero-vector action, obtained from the given representation. -/
def nonzeroAction (rho : Representation K H W) (g : H)
    (w : NonzeroVector W) : NonzeroVector W :=
  ⟨rho g w.val, fun h => w.property ((rho.apply_bijective g).injective
    (h.trans (map_zero (rho g)).symm))⟩

/-- Nonzero vectors of the current representation are genuinely in bijection
with nonzero elements of the model field. -/
def Model.nonzeroCoordinate : NonzeroVector W ≃ FiniteFieldCoordinates.NonzeroField (E := E) where
  toFun w := ⟨model.coordinate.symm w.val, model.coordinate.symm.map_ne_zero_iff.mpr w.property⟩
  invFun x := ⟨model.coordinate x.val, model.coordinate.map_ne_zero_iff.mpr x.property⟩
  left_inv w := Subtype.ext (model.coordinate.apply_symm_apply w.val)
  right_inv x := Subtype.ext (model.coordinate.symm_apply_apply x.val)

theorem Model.nonzeroCoordinate_action (g : H) (w : NonzeroVector W) :
    model.nonzeroCoordinate K E (nonzeroAction K rho g w) =
      FiniteFieldCoordinates.semilinearImage (coefficient K E model.hom g)
        ((galoisPart K E model.hom) g).toRingEquiv (model.nonzeroCoordinate K E w) := by
  apply Subtype.ext
  exact model.coordinate_action K E g w.val

variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- Exponent residues, on nonzero vectors of the current representation. -/
noncomputable def Model.residue (w : NonzeroVector W) : ZMod m :=
  FiniteFieldCoordinates.fieldResidue xi hxi hm (model.nonzeroCoordinate K E w)

theorem Model.residue_surjective : Function.Surjective (model.residue K E xi hxi hm) :=
  (FiniteFieldCoordinates.fieldResidue_surjective xi hxi hm).comp
    (model.nonzeroCoordinate K E).surjective

/-- A single Frobenius exponent gives the affine transformation law for all
nonzero vectors under an element of the original acting group. -/
theorem Model.residue_action [Fintype K] [Finite E] (g : H) :
    ∃ k : Fin (Module.finrank K E), ∀ w : NonzeroVector W,
      model.residue K E xi hxi hm (nonzeroAction K rho g w) =
        (Fintype.card K : ZMod m) ^ (k : ℕ) * model.residue K E xi hxi hm w +
          FiniteFieldCoordinates.residue xi hxi hm (coefficient K E model.hom g) := by
  obtain ⟨k, hk⟩ := FiniteFieldGaloisCoordinates.fieldResidue_galois
    K E xi hxi hm ((galoisPart K E model.hom) g)
  refine ⟨k, ?_⟩
  intro w
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (model.nonzeroCoordinate K E (nonzeroAction K rho g w)) = _
  rw [model.nonzeroCoordinate_action]
  exact hk (coefficient K E model.hom g) (model.nonzeroCoordinate K E w)

end Huppert.SemilinearAction
end File41

/- Huppert.LiuYangInput -/
section File42
/-!
# Explicit Liu--Yang literature input

This is the nonsemilinear specialization of Liu--Yang, Theorem 2.4
(DOI 10.1007/s00605-021-01577-x), used in the proof of Proposition 3.1.
The classification is an explicit hypothesis. Its consequences for the
orbit of the chosen vector are proved in this project.

Semilinearity concerns the current representation through an actual
base-field-linear model. Quasi-primitivity includes both semisimplicity
and isotypy of every normal-subgroup restriction. The exceptional-group
exclusion and the full-support conclusion are not part of the input.
-/

namespace Huppert.LinearClassification

abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
abbrev GL23 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

variable {K M V : Type*} [Field K] [Group M] [AddCommGroup V] [Module K V]

/-- Every restriction to a normal subgroup is a direct sum of copies of
one simple module. Semisimplicity is stated explicitly. -/
def IsQuasiPrimitive (rho : Representation K M V) : Prop :=
  ∀ N : Subgroup M, N.Normal →
    IsSemisimpleModule (MonoidAlgebra K N)
      (Representation.asModule (rho.comp N.subtype : Representation K N V)) ∧
      IsIsotypic (MonoidAlgebra K N)
        (Representation.asModule (rho.comp N.subtype : Representation K N V))

/-- The vector is fixed by some nontrivial Sylow subgroup; the prime and
the subgroup may depend on the vector. -/
def FixedBySomeNontrivialSylow (rho : Representation K M V) (v : V) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p M,
    P.toSubgroup ≠ ⊥ ∧ ∀ g : M, g ∈ P → rho g v = v

variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) V]
variable (rho : Representation (ZMod r) M V)

/-- The canonical field has the same dimension as the current module;
the model includes the actual linear identification and intertwining law. -/
def IsSemilinear : Prop :=
  Nonempty (SemilinearAction.Model (ZMod r)
    (GaloisField r (Module.finrank (ZMod r) V)) rho)

/-- Literature input for the nonsemilinear case of Proposition 3.1.
No central element, Hall condition, orbit-existence conclusion, or
exceptional-group exclusion is included in this input. -/
def LiuYangQuotedInput : Prop :=
  Finite M → Finite V → IsSolvable M → Function.Injective rho →
    Representation.IsIrreducible rho → IsQuasiPrimitive rho →
    (∀ v : V, FixedBySomeNontrivialSylow rho v) → ¬ IsSemilinear r rho →
    Nonempty (M ≃* SL23) ∨ Nonempty (M ≃* GL23)

end Huppert.LinearClassification
end File42

/- Huppert.LiuYangExceptionalCenters -/
section File43
/-!
# Central prime orders in the two Liu--Yang exceptions

Only the needed conclusion is proved: every central element of either
exception has square one. For SL this follows from the scalar determinant;
for GL it follows from the order of the multiplicative group of F_3.
There is no enumeration of either matrix group.
-/

namespace Huppert.LinearClassification

theorem sl23_center_square (A : SL23) (hA : A ∈ Subgroup.center SL23) : A ^ 2 = 1 := by
  obtain ⟨a, ha, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have ha2 : a ^ 2 = 1 := by simpa only [Fintype.card_fin] using ha
  apply Subtype.ext
  change (A ^ 2 : SL23).val = (1 : SL23).val
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one,
    ← hscalar, ← map_pow, ha2, map_one]

theorem gl23_center_square (A : GL23) (hA : A ∈ Subgroup.center GL23) : A ^ 2 = 1 := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hA
  obtain ⟨a, rfl⟩ := hA
  have hcard : Nat.card (ZMod 3)ˣ = 2 := by
    rw [Nat.card_units, Nat.card_zmod]
  have ha : a ^ 2 = 1 := by
    simpa only [hcard] using (pow_card_eq_one' (x := a))
  rw [← map_pow, ha, map_one]

variable {M A : Type*} [Group M] [Group A]

theorem center_square_of_equiv (e : M ≃* A)
    (hA : ∀ a : A, a ∈ Subgroup.center A → a ^ 2 = 1)
    (z : M) (hz : z ∈ Subgroup.center M) : z ^ 2 = 1 := by
  have hcentral : e z ∈ Subgroup.center A := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    obtain ⟨g, rfl⟩ := e.surjective a
    simpa only [map_mul] using congrArg e (Subgroup.mem_center_iff.mp hz g)
  apply e.injective
  rw [map_pow, map_one]
  exact hA (e z) hcentral

theorem exceptional_central_order_dvd_two
    (hexception : Nonempty (M ≃* SL23) ∨ Nonempty (M ≃* GL23))
    (z : M) (hz : z ∈ Subgroup.center M) : orderOf z ∣ 2 := by
  apply orderOf_dvd_of_pow_eq_one
  rcases hexception with hSL | hGL
  · obtain ⟨e⟩ := hSL
    exact center_square_of_equiv e sl23_center_square z hz
  · obtain ⟨e⟩ := hGL
    exact center_square_of_equiv e gl23_center_square z hz

/-- The manuscript's central-prime reduction, proved after the external
classification has supplied one of the two exceptional isomorphisms. -/
theorem exceptional_central_prime_order_eq_two
    (hexception : Nonempty (M ≃* SL23) ∨ Nonempty (M ≃* GL23))
    (z : M) (hz : z ∈ Subgroup.center M) (hprime : (orderOf z).Prime) :
    orderOf z = 2 := by
  have hd := exceptional_central_order_dvd_two hexception z hz
  exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hprime.ne_one

end Huppert.LinearClassification
end File43

/- Huppert.QuaternionSymbolicHom -/
section File44
/-!
# A quaternion homomorphism from symbolic generator relations

The cyclic exponent map is descended from integer powers through ZMod 4.
The two normal forms of the quaternion group retain arbitrary exponents;
the construction does not enumerate its eight elements.
-/

namespace Huppert.QuaternionSymbolicHom

variable {G : Type*} [Group G] (a : G) (ha : a ^ 4 = 1)

private def integerPowers : ℤ →+ Additive G :=
  zmultiplesHom (Additive G) (Additive.ofMul a)

include ha in
private theorem integerPowers_four : integerPowers a 4 = 0 := by
  change a ^ (4 : ℤ) = 1
  simpa only [zpow_ofNat] using ha

def exponent (i : ZMod 4) : G :=
  (ZMod.lift 4 ⟨integerPowers a, integerPowers_four a ha⟩ i).toMul

@[simp] theorem exponent_zero : exponent a ha 0 = 1 := by
  exact congrArg Additive.toMul (map_zero (ZMod.lift 4
    ⟨integerPowers a, integerPowers_four a ha⟩))

theorem exponent_add (i j : ZMod 4) :
    exponent a ha (i + j) = exponent a ha i * exponent a ha j := by
  exact congrArg Additive.toMul (map_add (ZMod.lift 4
    ⟨integerPowers a, integerPowers_four a ha⟩) i j)

theorem exponent_neg (i : ZMod 4) : exponent a ha (-i) = (exponent a ha i)⁻¹ := by
  exact congrArg Additive.toMul (map_neg (ZMod.lift 4
    ⟨integerPowers a, integerPowers_four a ha⟩) i)

theorem exponent_intCast (i : ℤ) : exponent a ha (i : ZMod 4) = a ^ i := by
  unfold exponent
  rw [ZMod.lift_coe]
  rfl

@[simp] theorem exponent_one : exponent a ha 1 = a := by
  simpa only [Int.cast_one, zpow_one] using exponent_intCast a ha 1

theorem exponent_two : exponent a ha 2 = a ^ 2 := by
  simpa only [Int.cast_ofNat, zpow_ofNat] using exponent_intCast a ha 2

variable (b : G) (hrel : a * b = b * a⁻¹)

include hrel in
theorem exponent_mul_b (i : ZMod 4) :
    exponent a ha i * b = b * exponent a ha (-i) := by
  rw [exponent_neg]
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
  rw [exponent_intCast]
  have hsemi : SemiconjBy b a⁻¹ a := hrel.symm
  simpa only [inv_zpow] using (hsemi.zpow_right n).eq.symm

/-- The universal generator relations needed for Q8; injectivity is not
required to use its image as a two-subgroup. -/
def hom (hsquare : b ^ 2 = a ^ 2) : QuaternionGroup 2 →* G where
  toFun
    | .a i => exponent a ha i
    | .xa i => b * exponent a ha i
  map_one' := exponent_zero a ha
  map_mul' := by
    rintro (i | i) (j | j)
    · exact exponent_add a ha i j
    · change b * exponent a ha (j - i) =
        exponent a ha i * (b * exponent a ha j)
      symm
      calc
        exponent a ha i * (b * exponent a ha j) =
            (exponent a ha i * b) * exponent a ha j := (mul_assoc _ _ _).symm
        _ = (b * exponent a ha (-i)) * exponent a ha j := by
          rw [exponent_mul_b a ha b hrel]
        _ = b * exponent a ha (-i + j) := by rw [mul_assoc, ← exponent_add]
        _ = b * exponent a ha (j - i) := by rw [sub_eq_add_neg, add_comm j (-i)]
    · change b * exponent a ha (i + j) =
        (b * exponent a ha i) * exponent a ha j
      rw [exponent_add, mul_assoc]
    · change exponent a ha (2 + j - i) =
        (b * exponent a ha i) * (b * exponent a ha j)
      have hbb : b * b = exponent a ha 2 := by
        rw [← pow_two, hsquare, exponent_two]
      symm
      calc
        (b * exponent a ha i) * (b * exponent a ha j) =
            b * ((exponent a ha i * b) * exponent a ha j) := by simp only [mul_assoc]
        _ = b * ((b * exponent a ha (-i)) * exponent a ha j) := by
          rw [exponent_mul_b a ha b hrel]
        _ = (b * b) * (exponent a ha (-i) * exponent a ha j) := by
          simp only [mul_assoc]
        _ = exponent a ha (2 + (-i + j)) := by rw [hbb, ← exponent_add, ← exponent_add]
        _ = exponent a ha (2 + j - i) := by congr 1; ring

@[simp] theorem hom_a_one (hsquare : b ^ 2 = a ^ 2) :
    hom a ha b hrel hsquare (QuaternionGroup.a 1) = a := exponent_one a ha

@[simp] theorem hom_xa_zero (hsquare : b ^ 2 = a ^ 2) :
    hom a ha b hrel hsquare (QuaternionGroup.xa 0) = b := by
  change b * exponent a ha 0 = b
  rw [exponent_zero, mul_one]

end Huppert.QuaternionSymbolicHom
end File44

/- Huppert.LiuYangExceptionalTwo -/
section File45
/-!
# Noncommuting two-subgroups in the two exceptional matrix groups

Two explicitly specified matrices satisfy the quaternion relations. The
symbolic homomorphism from Q8 supplies a two-group image containing those
noncommuting matrices. No list of group elements or finite matrix search
is used, and injectivity of the quaternion homomorphism is not needed.
-/

namespace Huppert.LinearClassification

private theorem two_eq_neg_one : (2 : ZMod 3) = -1 := by
  have hthree : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  calc
    (2 : ZMod 3) = 3 - 1 := by ring
    _ = -1 := by rw [hthree, zero_sub]

private theorem one_ne_neg_one : (1 : ZMod 3) ≠ -1 := by
  intro h
  have htwo : (2 : ZMod 3) = 0 := by
    calc
      (2 : ZMod 3) = 1 + 1 := by ring
      _ = 1 + (-1) := congrArg (fun x : ZMod 3 => 1 + x) h
      _ = 0 := add_neg_cancel 1
  have hd : 3 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 3).mp htwo
  norm_num at hd

private def matrixA : SL23 :=
  ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two]⟩

private def matrixB : SL23 :=
  ⟨!![1, 1; 1, -1], by
    norm_num [Matrix.det_fin_two]
    simpa only [neg_neg] using congrArg (fun x : ZMod 3 => -x) two_eq_neg_one⟩

private def matrixMinus : SL23 :=
  ⟨!![-1, 0; 0, -1], by norm_num [Matrix.det_fin_two]⟩

private theorem matrixA_square : matrixA ^ 2 = matrixMinus := by
  apply Subtype.ext
  norm_num [matrixA, matrixMinus, pow_two,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_fin_two]

private theorem matrixB_square : matrixB ^ 2 = matrixA ^ 2 := by
  rw [matrixA_square]
  apply Subtype.ext
  norm_num [matrixB, matrixMinus, pow_two,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_fin_two]
  exact two_eq_neg_one

private theorem matrixMinus_square : matrixMinus ^ 2 = 1 := by
  apply Subtype.ext
  norm_num [matrixMinus, pow_two, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_fin_two]
  exact Matrix.one_fin_two.symm

private theorem matrixA_four : matrixA ^ 4 = 1 := by
  change matrixA ^ (2 * 2) = 1
  rw [pow_mul, matrixA_square, matrixMinus_square]

private theorem matrix_conjugation : matrixA * matrixB = matrixB * matrixA⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Subtype.ext
  norm_num [matrixA, matrixB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_fin_two]

private theorem matrices_do_not_commute : matrixA * matrixB ≠ matrixB * matrixA := by
  intro h
  have hentry := congrArg (fun A : SL23 => (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) h
  norm_num [matrixA, matrixB, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_fin_two] at hentry
  exact one_ne_neg_one hentry

private def quaternionHom : QuaternionGroup 2 →* SL23 :=
  QuaternionSymbolicHom.hom matrixA matrixA_four matrixB matrix_conjugation matrixB_square

variable (G : Type*) [Group G]

/-- The exact obstruction needed to rule out abelian Sylow two-subgroups. -/
def HasNoncommutingTwoSubgroup : Prop :=
  ∃ S : Subgroup G, IsPGroup 2 S ∧ ∃ a b : S, a * b ≠ b * a

variable {G} {H : Type*} [Group H]

theorem HasNoncommutingTwoSubgroup.of_injective
    (hG : HasNoncommutingTwoSubgroup G) (f : G →* H) (hf : Function.Injective f) :
    HasNoncommutingTwoSubgroup H := by
  obtain ⟨S, hS, a, b, hne⟩ := hG
  refine ⟨S.map f, hS.map f, ⟨f a, Subgroup.mem_map.mpr ⟨a, a.property, rfl⟩⟩,
    ⟨f b, Subgroup.mem_map.mpr ⟨b, b.property, rfl⟩⟩, ?_⟩
  intro heq
  apply hne
  apply Subtype.ext
  apply hf
  have hval := congrArg Subtype.val heq
  change f (a : G) * f (b : G) = f (b : G) * f (a : G) at hval
  change f ((a : G) * (b : G)) = f ((b : G) * (a : G))
  rw [map_mul, map_mul]
  exact hval

theorem sl23_has_noncommuting_two_subgroup : HasNoncommutingTwoSubgroup SL23 := by
  have hQ : IsPGroup 2 (QuaternionGroup 2) := by
    apply IsPGroup.of_card (n := 3)
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    norm_num
  have hA : matrixA ∈ quaternionHom.range :=
    ⟨QuaternionGroup.a 1, QuaternionSymbolicHom.hom_a_one _ _ _ _ _⟩
  have hB : matrixB ∈ quaternionHom.range :=
    ⟨QuaternionGroup.xa 0, QuaternionSymbolicHom.hom_xa_zero _ _ _ _ _⟩
  refine ⟨quaternionHom.range,
    hQ.of_surjective quaternionHom.rangeRestrict quaternionHom.rangeRestrict_surjective,
    ⟨matrixA, hA⟩, ⟨matrixB, hB⟩, ?_⟩
  intro h
  exact matrices_do_not_commute (congrArg Subtype.val h)

theorem gl23_has_noncommuting_two_subgroup : HasNoncommutingTwoSubgroup GL23 :=
  sl23_has_noncommuting_two_subgroup.of_injective
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective

theorem exceptional_has_noncommuting_two_subgroup
    (hexception : Nonempty (G ≃* SL23) ∨ Nonempty (G ≃* GL23)) :
    HasNoncommutingTwoSubgroup G := by
  rcases hexception with hSL | hGL
  · obtain ⟨e⟩ := hSL
    exact sl23_has_noncommuting_two_subgroup.of_injective e.symm.toMonoidHom e.symm.injective
  · obtain ⟨e⟩ := hGL
    exact gl23_has_noncommuting_two_subgroup.of_injective e.symm.toMonoidHom e.symm.injective

/-- A symbolic two-subgroup is contained in a Sylow subgroup; its two
noncommuting witnesses contradict commutativity of that Sylow subgroup. -/
theorem not_all_sylow_two_commute (hG : HasNoncommutingTwoSubgroup G) :
    ¬ ∀ P : Sylow 2 G, ∀ a : G, a ∈ P → ∀ b : G, b ∈ P → a * b = b * a := by
  obtain ⟨S, hS, a, b, hne⟩ := hG
  obtain ⟨P, hSP⟩ := hS.exists_le_sylow
  intro hcomm
  apply hne
  exact Subtype.ext (hcomm P a (hSP a.property) b (hSP b.property))

theorem not_exceptional_of_sylow_two_commute
    (hcomm : ∀ P : Sylow 2 G, ∀ a : G, a ∈ P → ∀ b : G, b ∈ P → a * b = b * a) :
    ¬ (Nonempty (G ≃* SL23) ∨ Nonempty (G ≃* GL23)) := by
  intro hexception
  exact not_all_sylow_two_commute (exceptional_has_noncommuting_two_subgroup hexception) hcomm

end Huppert.LinearClassification
end File45

/- Huppert.BlockStabilizer -/
section File46
/-!
# Irreducibility of the actual block-stabilizer representation

The sum of all translates of a nonzero invariant subspace is the whole
irreducible ambient representation. Independence of the blocks then forces
that subspace to equal its block. No irreducibility of a block is assumed.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- Setwise stabilizer of one actual subspace. -/
def stabilizer (U : Submodule k W) : Subgroup H where
  carrier := {g | translate rho g U = U}
  one_mem' := translate_one rho U
  mul_mem' := by
    intro g h hg hh
    change translate rho (g * h) U = U
    change translate rho g U = U at hg
    change translate rho h U = U at hh
    rw [translate_mul, hh, hg]
  inv_mem' := by
    intro g hg
    have heq := congrArg (translate rho g⁻¹) hg
    rw [← translate_mul, inv_mul_cancel, translate_one] at heq
    exact heq.symm

/-- Restricting the original linear maps to the stabilized block. -/
def blockRepresentation (U : Submodule k W) : Representation k (stabilizer rho U) U where
  toFun g := (rho (g : H)).restrict (fun w hw => by
    have h : rho (g : H) w ∈ translate rho g U := ⟨w, hw, rfl⟩
    rwa [g.property] at h)
  map_one' := by
    ext w
    change rho 1 (w : W) = (w : W)
    rw [map_one]
    rfl
  map_mul' g h := by
    ext w
    change rho ((g : H) * h) (w : W) = rho g (rho h (w : W))
    rw [map_mul]
    rfl

/-- The ambient subspace of a subrepresentation of the block stabilizer. -/
def ambient {U : Submodule k W} (T : Subrepresentation (blockRepresentation rho U)) :
    Submodule k W := T.toSubmodule.map U.subtype

theorem ambient_le {U : Submodule k W}
    (T : Subrepresentation (blockRepresentation rho U)) : ambient rho T ≤ U := by
  rintro x ⟨u, _, rfl⟩
  exact u.property

theorem translate_ambient_le {U : Submodule k W}
    (T : Subrepresentation (blockRepresentation rho U)) (g : stabilizer rho U) :
    translate rho g (ambient rho T) ≤ ambient rho T := by
  rintro x ⟨y, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨blockRepresentation rho U g u, T.apply_mem_toSubmodule g hu, rfl⟩

theorem translate_ambient_eq {U : Submodule k W}
    (T : Subrepresentation (blockRepresentation rho U)) (g : stabilizer rho U) :
    translate rho g (ambient rho T) = ambient rho T := by
  apply le_antisymm (translate_ambient_le rho T g)
  have hle := Submodule.map_mono (f := rho (g : H)) (translate_ambient_le rho T g⁻¹)
  change translate rho g (translate rho (g⁻¹ : stabilizer rho U) (ambient rho T)) ≤
    translate rho g (ambient rho T) at hle
  rw [← translate_mul] at hle
  simpa only [Subgroup.coe_inv, mul_inv_cancel, translate_one] using hle

/-- The sum of all translates is an actual invariant subspace. -/
def spanOrbit (U : Submodule k W) : Subrepresentation rho where
  toSubmodule := ⨆ g : H, translate rho g U
  apply_mem_toSubmodule g := by
    intro w hw
    have hmap : (⨆ h : H, translate rho h U).map (rho g) ≤
        ⨆ h : H, translate rho h U := by
      rw [Submodule.map_iSup]
      apply iSup_le
      intro h
      change translate rho g (translate rho h U) ≤ _
      rw [← translate_mul]
      exact le_iSup (fun a => translate rho a U) (g * h)
    exact hmap ⟨w, hw, rfl⟩

/-- Every nonzero block in a system of an irreducible representation is
irreducible for its actual setwise stabilizer. -/
theorem blockRepresentation_isIrreducible [Representation.IsIrreducible rho]
    (S : System rho) (U : S.blocks) :
    Representation.IsIrreducible (blockRepresentation rho (U : Submodule k W)) := by
  classical
  letI : Nontrivial (U : Submodule k W) :=
    Submodule.nontrivial_iff_ne_bot.mpr (S.nonzero U U.property)
  have hne : (⊥ : Subrepresentation (blockRepresentation rho (U : Submodule k W))) ≠ ⊤ := by
    intro heq
    have hmod := congrArg (fun T : Subrepresentation (blockRepresentation rho
      (U : Submodule k W)) => T.toSubmodule) heq
    exact bot_ne_top hmod
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := ?_ }
  intro T
  by_cases hT : T = ⊥
  · exact Or.inl hT
  right
  let A := ambient rho T
  let X := spanOrbit rho A
  have hXne : X ≠ ⊥ := by
    intro hx
    have hxb : X.toSubmodule = ⊥ := congrArg
      (fun B : Subrepresentation rho => B.toSubmodule) hx
    have hle : A ≤ X.toSubmodule := by
      change A ≤ ⨆ g : H, translate rho g A
      have h := le_iSup (fun g => translate rho g A) (1 : H)
      simpa only [translate_one] using h
    have hA : A = ⊥ := le_bot_iff.mp (hle.trans hxb.le)
    apply hT
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.map_injective_of_injective (U : Submodule k W).subtype_injective
    change A = (⊥ : Submodule k (U : Submodule k W)).map (U : Submodule k W).subtype
    rw [Submodule.map_bot]
    exact hA
  have hXtop : X.toSubmodule = ⊤ := congrArg
    (fun B : Subrepresentation rho => B.toSubmodule)
    ((eq_bot_or_eq_top X).resolve_left hXne)
  let O : Submodule k W := ⨆ (V : S.blocks) (_ : V ≠ U), (V : Submodule k W)
  have hdis : Disjoint (U : Submodule k W) O := S.independent.independent U
  have hXle : X.toSubmodule ≤ A ⊔ O := by
    apply iSup_le
    intro g
    by_cases hg : translate rho g (U : Submodule k W) = U
    · rw [show translate rho g A = A from translate_ambient_eq rho T ⟨g, hg⟩]
      exact le_sup_left
    · let V : S.blocks := ⟨translate rho g U, S.stable g U U.property⟩
      have hVU : V ≠ U := fun he => hg (congrArg Subtype.val he)
      have hVO : (V : Submodule k W) ≤ O :=
        le_iSup_of_le V (le_iSup_of_le hVU le_rfl)
      exact (Submodule.map_mono (ambient_le rho T)).trans (hVO.trans le_sup_right)
  have hjoin : A ⊔ O = ⊤ := by rw [hXtop] at hXle; exact top_unique hXle
  have hUA : (U : Submodule k W) = A := by
    calc
      (U : Submodule k W) = (A ⊔ O) ⊓ U := by rw [hjoin, top_inf_eq]
      _ = A ⊔ (O ⊓ U) := sup_inf_assoc_of_le O (ambient_le rho T)
      _ = A := by rw [hdis.symm.eq_bot, sup_bot_eq]
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective (U : Submodule k W).subtype_injective
  change A = (⊤ : Submodule k (U : Submodule k W)).map (U : Submodule k W).subtype
  rw [← hUA]
  ext w
  constructor
  · intro hw
    exact ⟨⟨w, hw⟩, trivial, rfl⟩
  · rintro ⟨u, _, rfl⟩
    exact u.property

end Huppert.RepresentationBlocks
end File46

/- Huppert.MinimalBlockSystem -/
section File47
/-!
# Symbolic selection of a smallest block system

The trivial system provides a candidate. The least cardinality of a block
is then selected by well-ordering. Transitivity ensures that every block
of the selected system has this same minimum cardinality. Nothing is
enumerated or executed on a concrete vector space.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

theorem translate_top (g : H) : translate rho g ⊤ = ⊤ :=
  (Submodule.orderIsoMapComap (linearEquiv rho g)).map_top

theorem card_translate (g : H) (U : Submodule k W) :
    Nat.card (translate rho g U) = Nat.card U :=
  (Nat.card_congr ((linearEquiv rho g).submoduleMap U).toEquiv).symm

/-- The system consisting of the whole nonzero representation. -/
noncomputable def trivialSystem [Nontrivial W] : System rho := by
  classical
  exact {
    blocks := {⊤}
    nonzero := by intro U hU; simpa using (Finset.mem_singleton.mp hU ▸ top_ne_bot)
    independent := Finset.supIndep_singleton ⊤ id
    spans := by simp
    stable := by
      intro g U hU
      rw [Finset.mem_singleton] at hU ⊢
      rw [hU, translate_top]
  }

namespace System

variable {rho} (S : System rho)

theorem blocks_nonempty [Nontrivial W] : S.blocks.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  have heq := S.spans
  rw [h, Finset.sup_empty] at heq
  exact bot_ne_top heq

/-- All blocks of an irreducible representation have the same cardinality. -/
theorem card_eq [Representation.IsIrreducible rho] (U V : S.blocks) :
    Nat.card (U : Submodule k W) = Nat.card (V : Submodule k W) := by
  letI := S.indexAction
  letI := S.isPretransitive
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H U V
  have heq : translate rho g U = (V : Submodule k W) := congrArg Subtype.val hg
  rw [← heq, card_translate]

/-- Minimality is compared against every actual block of every actual
block system for this representation. -/
def IsMinimal : Prop :=
  ∀ (T : System rho) (U : S.blocks) (V : T.blocks),
    Nat.card (U : Submodule k W) ≤ Nat.card (V : Submodule k W)

end System

/-- The least natural-number cardinality supplies a genuinely minimal
block system, with transitivity proving minimality of all its blocks. -/
theorem exists_minimal_system [Nontrivial W] [Representation.IsIrreducible rho] :
    ∃ S : System rho, S.IsMinimal := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ S : System rho, ∃ U : S.blocks, Nat.card (U : Submodule k W) = n
  have hex : ∃ n, P n := by
    let T := trivialSystem rho
    obtain ⟨U, hU⟩ := T.blocks_nonempty
    exact ⟨Nat.card U, T, ⟨U, hU⟩, rfl⟩
  obtain ⟨S, U, hcard⟩ := Nat.find_spec hex
  refine ⟨S, ?_⟩
  intro T V B
  rw [S.card_eq V U, hcard]
  exact Nat.find_min' hex ⟨T, B, rfl⟩

end Huppert.RepresentationBlocks
end File47

/- Huppert.BlockRefinement -/
section File48
/-!
# Refining actual representation blocks

A block system for a block stabilizer transports to every ambient block.
The union is another actual independent, spanning, invariant block system.
This is a symbolic construction; no finite space or group is enumerated.
-/

namespace Huppert.RepresentationBlocks

section LinearMap

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem finset_sup_map (s : Finset (Submodule k V)) (f : V →ₗ[k] W) :
    s.sup (fun B => B.map f) = (s.sup id).map f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert B s _ ih => simp [ih, Submodule.map_sup]

theorem supIndep_map (s : Finset (Submodule k V)) (hs : s.SupIndep id)
    (f : V →ₗ[k] W) (hf : Function.Injective f) :
    s.SupIndep (fun B => B.map f) := by
  intro t ht B hB hBt
  rw [finset_sup_map]
  apply disjoint_iff.mpr
  have hd : B ⊓ t.sup id = ⊥ := (hs ht hB hBt).eq_bot
  rw [← Submodule.map_inf f hf, hd, Submodule.map_bot]

end LinearMap

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

theorem translate_block_submodule (U : Submodule k W)
    (B : Submodule k U) (g : stabilizer rho U) :
    translate rho g (B.map U.subtype) =
      (translate (blockRepresentation rho U) g B).map U.subtype := by
  simp only [translate, ← Submodule.map_comp]
  congr 1

/-- The linear embedding of a block followed by an ambient group element. -/
def transportMap (U : Submodule k W) (g : H) : U →ₗ[k] W :=
  (rho g).comp U.subtype

theorem transportMap_injective (U : Submodule k W) (g : H) :
    Function.Injective (transportMap rho U g) :=
  (linearEquiv rho g).injective.comp U.subtype_injective

theorem map_transportMap (U : Submodule k W) (g : H) (B : Submodule k U) :
    B.map (transportMap rho U g) = translate rho g (B.map U.subtype) :=
  Submodule.map_comp _ _ _

theorem top_map_transportMap (U : Submodule k W) (g : H) :
    (⊤ : Submodule k U).map (transportMap rho U g) = translate rho g U := by
  rw [map_transportMap]
  congr 1
  ext w
  exact ⟨fun ⟨u, _, hu⟩ => hu ▸ u.property, fun hw => ⟨⟨w, hw⟩, trivial, rfl⟩⟩

section Refinement

variable {rho} (S : System rho) (U : S.blocks)
variable (T : System (blockRepresentation rho (U : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ V : S.blocks, translate rho (t V) (U : Submodule k W) = V)

/-- Local blocks transported by one chosen transporter. -/
noncomputable def transportedBlocks (V : S.blocks) : Finset (Submodule k W) :=
  T.blocks.image (fun B => B.map (transportMap rho U (t V)))

include ht in
theorem transportedBlocks_sup (V : S.blocks) :
    (transportedBlocks S U T t V).sup id = (V : Submodule k W) := by
  classical
  rw [transportedBlocks, Finset.sup_image]
  change T.blocks.sup (fun B => B.map (transportMap rho U (t V))) = _
  rw [finset_sup_map, T.spans, top_map_transportMap, ht]

theorem transportedBlocks_independent (V : S.blocks) :
    (transportedBlocks S U T t V).SupIndep id :=
  (supIndep_map T.blocks T.independent (transportMap rho U (t V))
    (transportMap_injective rho U (t V))).image

theorem transportedBlocks_nonzero (V : S.blocks) (B : Submodule k W)
    (hB : B ∈ transportedBlocks S U T t V) : B ≠ ⊥ := by
  classical
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
  intro heq
  apply T.nonzero A hA
  apply Submodule.map_injective_of_injective (transportMap_injective rho U (t V))
  simpa only [Submodule.map_bot] using heq

include ht in
/-- Transporting a local block system gives a global refinement. -/
noncomputable def refinement : System rho := by
  classical
  let B := transportedBlocks S U T t
  have hsup : ∀ V : S.blocks, (B V).sup id = (V : Submodule k W) :=
    transportedBlocks_sup S U T t ht
  refine {
    blocks := Finset.univ.biUnion B
    nonzero := ?_
    independent := ?_
    spans := ?_
    stable := ?_
  }
  · intro A hA
    obtain ⟨V, _, hV⟩ := Finset.mem_biUnion.mp hA
    exact transportedBlocks_nonzero S U T t V A hV
  · apply Finset.SupIndep.biUnion
    · simp_rw [hsup]
      exact S.independent.independent.sup_indep_univ
    · intro V _
      exact transportedBlocks_independent S U T t V
  · rw [Finset.sup_biUnion]
    simp_rw [hsup]
    simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos, iSup_subtype,
      id_eq] using S.spans
  · intro g A hA
    obtain ⟨V, _, hV⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hV
    let V' : S.blocks := ⟨translate rho g V, S.stable g V V.property⟩
    have hz : translate rho ((t V')⁻¹ * g * t V) (U : Submodule k W) = U := by
      rw [translate_mul, ht, translate_mul]
      change translate rho (t V')⁻¹ (V' : Submodule k W) = U
      rw [← ht V', ← translate_mul, inv_mul_cancel, translate_one]
    let z : stabilizer rho (U : Submodule k W) := ⟨(t V')⁻¹ * g * t V, hz⟩
    let C' := translate (blockRepresentation rho (U : Submodule k W)) z C
    have hC' : C' ∈ T.blocks := T.stable z C hC
    refine Finset.mem_biUnion.mpr ⟨V', Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨C', hC', ?_⟩
    rw [map_transportMap, map_transportMap]
    change translate rho (t V')
      ((translate (blockRepresentation rho (U : Submodule k W)) z C).map
        (U : Submodule k W).subtype) = _
    rw [← translate_block_submodule, ← translate_mul, ← translate_mul]
    congr 1
    change t V' * ((t V')⁻¹ * g * t V) = g * t V
    simp only [← mul_assoc, mul_inv_cancel, one_mul]

end Refinement
end Huppert.RepresentationBlocks
end File48

/- Huppert.PrimitiveBlocks -/
section File49
/-!
# Primitivity of minimal actual blocks

Any block system of a block stabilizer refines the ambient system. A
minimal-cardinality ambient block therefore has no proper local block.
Finiteness is used only to turn an injective map of equal-sized types into
a surjection; the proof does not enumerate subspaces or group elements.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- Every actual finite block system has only the whole space as a block. -/
def IsPrimitive : Prop :=
  ∀ (S : System rho) (U : S.blocks), (U : Submodule k W) = ⊤

theorem blockRepresentation_isPrimitive [Finite W] [Representation.IsIrreducible rho]
    (S : System rho) (hS : S.IsMinimal) (U : S.blocks) :
    IsPrimitive (blockRepresentation rho (U : Submodule k W)) := by
  classical
  letI := S.indexAction
  letI := S.isPretransitive
  choose t ht using fun V : S.blocks => MulAction.exists_smul_eq H U V
  have ht' : ∀ V : S.blocks, translate rho (t V) (U : Submodule k W) = V :=
    fun V => congrArg Subtype.val (ht V)
  intro T B
  let R := refinement S U T t ht'
  let C := (B : Submodule k (U : Submodule k W)).map (transportMap rho U (t U))
  have hC : C ∈ R.blocks := by
    apply Finset.mem_biUnion.mpr
    refine ⟨U, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨B, B.property, rfl⟩
  have hcard : Nat.card (U : Submodule k W) ≤
      Nat.card (B : Submodule k (U : Submodule k W)) := by
    have h := hS R U ⟨C, hC⟩
    have hc : Nat.card (B : Submodule k (U : Submodule k W)) = Nat.card C :=
      Nat.card_congr (Submodule.equivMapOfInjective (transportMap rho U (t U))
        (transportMap_injective rho U (t U)) B).toEquiv
    exact hc.symm ▸ h
  have hb := (B : Submodule k (U : Submodule k W)).subtype_injective
  have hsurj := (hb.bijective_of_nat_card_le hcard).2
  apply top_unique
  intro w _
  obtain ⟨v, hv⟩ := hsurj w
  exact hv ▸ v.property

/-- Minimal blocks are both irreducible and primitive for their actual
setwise stabilizers. -/
theorem minimal_block_irreducible_primitive [Finite W]
    [Representation.IsIrreducible rho] (S : System rho) (hS : S.IsMinimal)
    (U : S.blocks) :
    Representation.IsIrreducible (blockRepresentation rho (U : Submodule k W)) ∧
      IsPrimitive (blockRepresentation rho (U : Submodule k W)) :=
  ⟨blockRepresentation_isIrreducible rho S U, blockRepresentation_isPrimitive rho S hS U⟩

end Huppert.RepresentationBlocks
end File49

/- Huppert.CliffordInput -/
section File50
/-!
# Clifford's standard decomposition and the internal primitive bridge

`CliffordHomogeneousDecompositionInput` is the standard Clifford theorem
explicitly invoked by the manuscript: a normal-subgroup restriction of a
finite irreducible representation splits into homogeneous semisimple
components permuted by the acting group. The components are actual
subrepresentations of the restriction, and their underlying subspaces
form an actual block system of the original representation.

The deduction from primitivity to quasi-primitivity is proved below. It is
not included in the Liu--Yang literature input.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks

variable {K M V : Type*} [Field K] [Group M] [AddCommGroup V] [Module K V]
variable (rho : Representation K M V)

/-- Standard Clifford decomposition, kept separate from the classification
input and from the manuscript's use of primitivity. -/
def CliffordHomogeneousDecompositionInput : Prop :=
  Finite M → Finite V → Representation.IsIrreducible rho →
    ∀ N : Subgroup M, N.Normal → ∃ S : System rho,
      ∀ U : S.blocks, ∃ T : Subrepresentation (rho.comp N.subtype),
        T.toSubmodule = (U : Submodule K V) ∧
          IsSemisimpleModule (MonoidAlgebra K N) T.asSubmodule ∧
          IsIsotypic (MonoidAlgebra K N) T.asSubmodule

/-- Primitivity makes every actual Clifford component the whole module,
so each normal-subgroup restriction is semisimple and isotypic. -/
theorem quasiPrimitive_of_primitive [Finite M] [Finite V] [Nontrivial V]
    [Representation.IsIrreducible rho]
    (hClifford : CliffordHomogeneousDecompositionInput rho)
    (hprimitive : IsPrimitive rho) : IsQuasiPrimitive rho := by
  intro N hN
  obtain ⟨S, hS⟩ := hClifford inferInstance inferInstance inferInstance N hN
  have hnonempty : S.blocks.Nonempty := by
    by_contra h
    have hempty : S.blocks = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hspan := S.spans
    rw [hempty, Finset.sup_empty] at hspan
    exact bot_ne_top hspan
  obtain ⟨U, hU⟩ := hnonempty
  obtain ⟨T, hTU, hsemi, hiso⟩ := hS ⟨U, hU⟩
  have htop : T = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    exact hTU.trans (hprimitive S ⟨U, hU⟩)
  subst T
  have hmodule : (⊤ : Subrepresentation (rho.comp N.subtype)).asSubmodule = ⊤ :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.map_top
  rw [hmodule] at hsemi hiso
  let e : (⊤ : Submodule (MonoidAlgebra K N)
      (Representation.asModule (rho.comp N.subtype : Representation K N V))) ≃ₗ[
      MonoidAlgebra K N]
      (Representation.asModule (rho.comp N.subtype : Representation K N V)) := Submodule.topEquiv
  exact ⟨e.isSemisimpleModule_iff.mp hsemi, e.isIsotypic_iff.mp hiso⟩

end Huppert.LinearClassification
end File50

/- Huppert.LiuYangFullSupport -/
section File51
/-!
# The internal full-prime-support argument after Liu--Yang

The named literature input gives only the two exceptional isomorphisms.
The orbit-prime/Sylow conversion, central-prime reduction, exceptional
contradiction, and existence of a nonzero full-support vector are all
deduced here for the current representation.
-/

namespace Huppert.LinearClassification

variable {K M V : Type*} [Field K] [Group M] [AddCommGroup V] [Module K V]

/-- Stabilizer of a vector for the specified representation. -/
def vectorStabilizer (rho : Representation K M V) (v : V) : Subgroup M where
  carrier := {g | rho g v = v}
  one_mem' := by
    change rho 1 v = v
    rw [map_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    change rho (g * h) v = v
    rw [map_mul]
    change rho g (rho h v) = v
    rw [hh, hg]
  inv_mem' := by
    intro g hg
    change rho g⁻¹ v = v
    have h := congrArg (fun w => rho g⁻¹ w) hg
    have hi : rho g⁻¹ (rho g v) = v := by
      change (rho g⁻¹ * rho g) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    exact h.symm.trans hi

/-- Every prime divisor of the acting group divides the orbit length. -/
def FullPrimeSupport (rho : Representation K M V) (v : V) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ∣ (vectorStabilizer rho v).index

theorem prime_divisors_eq_of_full_support (rho : Representation K M V) (v : V)
    (hv : FullPrimeSupport rho v) {p : ℕ} (hp : p.Prime) :
    p ∣ (vectorStabilizer rho v).index ↔ p ∣ Nat.card M :=
  ⟨fun h => h.trans (vectorStabilizer rho v).index_dvd_card, hv p hp⟩

theorem sylow_ne_bot_of_prime_dvd_card [Finite M] {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card M) (P : Sylow p M) : P.toSubgroup ≠ ⊥ := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hbot
  have hindex := P.not_dvd_index
  change ¬ p ∣ P.toSubgroup.index at hindex
  rw [hbot, Subgroup.index_bot] at hindex
  exact hindex hd

theorem fixed_by_some_sylow_of_missing_prime [Finite M]
    (rho : Representation K M V) (v : V) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card M) (hnot : ¬ p ∣ (vectorStabilizer rho v).index) :
    FixedBySomeNontrivialSylow rho v := by
  classical
  letI : Fintype M := Fintype.ofFinite M
  obtain ⟨P, hP⟩ := (Huppert.not_dvd_index_iff_exists_sylow_le hp
    (vectorStabilizer rho v)).mp hnot
  exact ⟨p, hp, P, sylow_ne_bot_of_prime_dvd_card hp hd P, fun g hg => hP hg⟩

section Classification

variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) V]
variable (rho : Representation (ZMod r) M V)
variable [Finite M] [Finite V] [IsSolvable M] [Representation.IsIrreducible rho]

/-- The central element and abelian Sylow subgroups are manuscript data,
not part of the accepted classification result. -/
theorem exists_nonzero_full_support
    (hLiuYang : LiuYangQuotedInput r rho) (hfaithful : Function.Injective rho)
    (hquasi : IsQuasiPrimitive rho) (hnonsemi : ¬ IsSemilinear r rho)
    (z : M) (hz : z ∈ Subgroup.center M) (hzprime : (orderOf z).Prime)
    (hcomm : ∀ P : Sylow (orderOf z) M, ∀ a : M, a ∈ P →
      ∀ b : M, b ∈ P → a * b = b * a) :
    ∃ v : V, v ≠ 0 ∧ FullPrimeSupport rho v := by
  classical
  by_contra hnone
  have hcovered : ∀ v : V, FixedBySomeNontrivialSylow rho v := by
    intro v
    by_cases hv : v = 0
    · subst v
      letI : Fact (orderOf z).Prime := ⟨hzprime⟩
      let P : Sylow (orderOf z) M := Sylow.nonempty.some
      refine ⟨orderOf z, hzprime, P,
        sylow_ne_bot_of_prime_dvd_card hzprime (orderOf_dvd_natCard z) P, ?_⟩
      intro g _
      exact map_zero (rho g)
    · have hmissing : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card M ∧
          ¬ p ∣ (vectorStabilizer rho v).index := by
        by_contra h
        apply hnone
        refine ⟨v, hv, ?_⟩
        intro p hp hd
        by_contra hnot
        exact h ⟨p, hp, hd, hnot⟩
      obtain ⟨p, hp, hd, hnot⟩ := hmissing
      exact fixed_by_some_sylow_of_missing_prime rho v hp hd hnot
  have hexception := hLiuYang inferInstance inferInstance inferInstance hfaithful
    inferInstance hquasi hcovered hnonsemi
  have htwo := exceptional_central_prime_order_eq_two hexception z hz hzprime
  rw [htwo] at hcomm
  exact not_exceptional_of_sylow_two_commute hcomm hexception

/-- The primitive version still lists the separate standard Clifford
input, with the primitive-to-quasiprimitive deduction checked internally. -/
theorem exists_nonzero_full_support_of_primitive [Nontrivial V]
    (hLiuYang : LiuYangQuotedInput r rho)
    (hClifford : CliffordHomogeneousDecompositionInput rho)
    (hfaithful : Function.Injective rho)
    (hprimitive : RepresentationBlocks.IsPrimitive rho) (hnonsemi : ¬ IsSemilinear r rho)
    (z : M) (hz : z ∈ Subgroup.center M) (hzprime : (orderOf z).Prime)
    (hcomm : ∀ P : Sylow (orderOf z) M, ∀ a : M, a ∈ P →
      ∀ b : M, b ∈ P → a * b = b * a) :
    ∃ v : V, v ≠ 0 ∧ FullPrimeSupport rho v :=
  exists_nonzero_full_support r rho hLiuYang hfaithful
    (quasiPrimitive_of_primitive rho hClifford hprimitive) hnonsemi z hz hzprime hcomm

end Classification

end Huppert.LinearClassification
end File51

/- Huppert.ProductFrobeniusTranslations -/
section File52
/-!
# Translation vectors in the product of Frobenius factors

This file proves Lemma 4.1 (2). A nonidentity element of the
prime-order translation group has centralizer exactly that group. For a
product vector the centralizer is the kernel of the product projection
to the complements, giving the exact class size and both prime supports.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

section PrimeOrder

variable {N K : Type*} [CommGroup N] [Group K]

theorem aut_eq_one_of_fixed_prime_order (hprime : (Nat.card N).Prime)
    (n : N) (hn : n ≠ 1) (A : MulAut N) (hfix : A n = n) : A = 1 := by
  letI : Fact (Nat.card N).Prime := ⟨hprime⟩
  have hgen : Subgroup.zpowers n = ⊤ := zpowers_eq_top_of_prime_card rfl hn
  apply MulEquiv.ext
  intro x
  have hx : x ∈ Subgroup.zpowers n := by rw [hgen]; trivial
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  change A (n ^ z) = n ^ z
  rw [map_zpow, hfix]

/-- Every nonidentity translation has centralizer the translation kernel. -/
theorem centralizer_inl_eq_ker (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (n : N) (hn : n ≠ 1) :
    Subgroup.centralizer ({SemidirectProduct.inl n} : Set (N ⋊[phi] K)) =
      (SemidirectProduct.rightHom : (N ⋊[phi] K) →* K).ker := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, MonoidHom.mem_ker]
  change g * SemidirectProduct.inl n = SemidirectProduct.inl n * g ↔ g.right = 1
  constructor
  · intro h
    have heq : g.left * phi g.right n = n * g.left := by
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] using
        congrArg SemidirectProduct.left h
    have hfix : phi g.right n = n := mul_left_cancel (heq.trans (mul_comm n g.left))
    apply hfaithful
    simpa only [map_one] using aut_eq_one_of_fixed_prime_order hprime n hn (phi g.right) hfix
  · intro h
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, h, map_one, MulAut.one_apply]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, one_mul]

theorem centralizer_inl_eq_translations (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (n : N) (hn : n ≠ 1) :
    Subgroup.centralizer ({SemidirectProduct.inl n} : Set (N ⋊[phi] K)) =
      (SemidirectProduct.inl : N →* N ⋊[phi] K).range :=
  (centralizer_inl_eq_ker phi hfaithful hprime n hn).trans
    SemidirectProduct.range_inl_eq_ker_rightHom.symm

theorem classSize_inl (phi : K →* MulAut N) (hfaithful : Function.Injective phi)
    (hprime : (Nat.card N).Prime) (n : N) (hn : n ≠ 1) :
    classSize (SemidirectProduct.inl n : N ⋊[phi] K) = Nat.card K := by
  rw [classSize, centralizer_inl_eq_ker phi hfaithful hprime n hn, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr SemidirectProduct.rightHom_surjective, Subgroup.card_top]

theorem orderOf_of_prime_card (hprime : (Nat.card N).Prime) (n : N) (hn : n ≠ 1) :
    orderOf n = Nat.card N :=
  ((Nat.dvd_prime hprime).mp (orderOf_dvd_natCard n)).resolve_left
    (fun h => hn (orderOf_eq_one_iff.mp h))

theorem orderOf_inl_prime (phi : K →* MulAut N) (hprime : (Nat.card N).Prime)
    (n : N) (hn : n ≠ 1) :
    orderOf (SemidirectProduct.inl n : N ⋊[phi] K) = Nat.card N := by
  rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  exact orderOf_of_prime_card hprime n hn

end PrimeOrder

section Product

variable {ι : Type*} {N K : ι → Type*} [∀ i, CommGroup (N i)] [∀ i, Group (K i)]

def productRight (phi : ∀ i, K i →* MulAut (N i)) :
    (∀ i, N i ⋊[phi i] K i) →* (∀ i, K i) where
  toFun g i := (g i).right
  map_one' := rfl
  map_mul' _ _ := rfl

theorem productRight_surjective (phi : ∀ i, K i →* MulAut (N i)) :
    Function.Surjective (productRight phi) := by
  intro b
  exact ⟨fun i => SemidirectProduct.inr (b i), rfl⟩

def translationVector (phi : ∀ i, K i →* MulAut (N i)) (n : ∀ i, N i) :
    ∀ i, N i ⋊[phi i] K i := fun i => SemidirectProduct.inl (n i)

theorem translationVector_centralizer (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (n : ∀ i, N i) (hn : ∀ i, n i ≠ 1) :
    Subgroup.centralizer ({translationVector phi n} : Set (∀ i, N i ⋊[phi i] K i)) =
      (productRight phi).ker := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, MonoidHom.mem_ker]
  constructor
  · intro h
    funext i
    have hi : g i ∈ Subgroup.centralizer
        ({SemidirectProduct.inl (n i)} : Set (N i ⋊[phi i] K i)) :=
      Subgroup.mem_centralizer_singleton_iff.mpr (congrFun h i)
    rw [centralizer_inl_eq_ker (phi i) (hfaithful i) (hprime i) (n i) (hn i)] at hi
    exact hi
  · intro h
    funext i
    apply Subgroup.mem_centralizer_singleton_iff.mp
    change g i ∈ Subgroup.centralizer
      ({SemidirectProduct.inl (n i)} : Set (N i ⋊[phi i] K i))
    rw [centralizer_inl_eq_ker (phi i) (hfaithful i) (hprime i) (n i) (hn i)]
    exact congrFun h i

theorem translationVector_classSize [Fintype ι] (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (n : ∀ i, N i) (hn : ∀ i, n i ≠ 1) :
    classSize (translationVector phi n) = ∏ i, Nat.card (K i) := by
  rw [classSize, translationVector_centralizer phi hfaithful hprime n hn,
    Subgroup.index_ker, MonoidHom.range_eq_top.mpr (productRight_surjective phi),
    Subgroup.card_top, Nat.card_pi]

theorem translationVector_orderOf [Fintype ι] (phi : ∀ i, K i →* MulAut (N i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (n : ∀ i, N i) (hn : ∀ i, n i ≠ 1) :
    orderOf (translationVector phi n) = Finset.univ.lcm (fun i => Nat.card (N i)) := by
  rw [Pi.orderOf]
  apply Finset.lcm_congr rfl
  intro i _
  exact orderOf_inl_prime (phi i) (hprime i) (n i) (hn i)

end Product

section Arithmetic

variable {ι : Type*} [Fintype ι]

theorem primeFactors_product_prime_powers (q a : ι → ℕ)
    (hq : ∀ i, (q i).Prime) (ha : ∀ i, 0 < a i) :
    (∏ i, q i ^ a i).primeFactors = Finset.univ.image q := by
  classical
  have hzero : (∏ i, q i ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hq i).ne_zero)
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hzero]
  constructor
  · rintro ⟨hp, hdiv⟩
    obtain ⟨i, hi, hdi⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun i => q i ^ a i) |>.mp hdiv
    exact Finset.mem_image.mpr ⟨i, hi,
      ((Nat.prime_dvd_prime_iff_eq hp (hq i)).mp (hp.dvd_of_dvd_pow hdi)).symm⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hq i, (dvd_pow_self (q i) (ne_of_gt (ha i))).trans
      (Finset.dvd_prod_of_mem (fun j => q j ^ a j) hi)⟩

theorem primeFactors_lcm_primes (ell : ι → ℕ) (hell : ∀ i, (ell i).Prime) :
    (Finset.univ.lcm ell).primeFactors = Finset.univ.image ell := by
  classical
  have hzero : Finset.univ.lcm ell ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr (fun i _ => (hell i).ne_zero)
  have hdiv : Finset.univ.lcm ell ∣ ∏ i, ell i :=
    Finset.lcm_dvd (fun i hi => Finset.dvd_prod_of_mem ell hi)
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hzero]
  constructor
  · rintro ⟨hp, hpdiv⟩
    obtain ⟨i, hi, hdi⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff ell |>.mp (hpdiv.trans hdiv)
    exact Finset.mem_image.mpr ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hp (hell i)).mp hdi).symm⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hell i, Finset.dvd_lcm hi⟩

end Arithmetic

/-- Lemma 4.1 (2), in concrete translation coordinates. The
ell_i may repeat; no pairwise-coprimality assumption on them is used. -/
theorem translation_vector_formulas {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (n : ∀ i, Multiplicative (ZMod (ell i))) (hn : ∀ i, n i ≠ 1) :
    orderOf (translationVector phi n) = Finset.univ.lcm ell ∧
    classSize (translationVector phi n) = ∏ i, q i ^ a i ∧
    (orderOf (translationVector phi n)).primeFactors = Finset.univ.image ell ∧
    primeSupport (translationVector phi n) = Finset.univ.image q := by
  have hprime : ∀ i, (Nat.card (Multiplicative (ZMod (ell i)))).Prime := by
    intro i
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  have horder : orderOf (translationVector phi n) = Finset.univ.lcm ell := by
    rw [translationVector_orderOf phi hprime n hn]
    apply Finset.lcm_congr rfl
    intro i _
    exact Nat.card_zmod (ell i)
  have hclass : classSize (translationVector phi n) = ∏ i, q i ^ a i := by
    rw [translationVector_classSize phi hfaithful hprime n hn]
    apply Finset.prod_congr rfl
    intro i _
    exact Nat.card_zmod (q i ^ a i)
  refine ⟨horder, hclass, ?_, ?_⟩
  · rw [horder]
    exact primeFactors_lcm_primes ell hell
  · rw [primeSupport, hclass]
    exact primeFactors_product_prime_powers q a hq ha

end Huppert.ProductFrobenius
end File52

/- Huppert.ProductFrobeniusComplements -/
section File53
/-!
# Complement centralizers in the Frobenius factors

Every nonidentity element of the abelian complement has centralizer
exactly that complement. Applied coordinatewise this proves the class-size
formula for a generator of the canonical product complement, once its
coordinates are known to be nonidentity. The claim about arbitrary Hall
subgroups requires a separate Hall-conjugacy connection.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

section Factor

variable {N K : Type*} [CommGroup N] [CommGroup K]

theorem centralizer_inr_eq_complement (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (k : K) (hk : k ≠ 1) :
    Subgroup.centralizer ({SemidirectProduct.inr k} : Set (N ⋊[phi] K)) =
      (SemidirectProduct.inr : K →* N ⋊[phi] K).range := by
  ext g
  constructor
  · intro hg
    have heq := Subgroup.mem_centralizer_singleton_iff.mp hg
    have hfix : phi k g.left = g.left := by
      have hleft := congrArg SemidirectProduct.left heq
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, mul_one, one_mul] using hleft.symm
    have hleft : g.left = 1 := by
      by_contra hne
      apply hk
      apply hfaithful
      simpa only [map_one] using
        aut_eq_one_of_fixed_prime_order hprime g.left hne (phi k) hfix
    refine ⟨g.right, ?_⟩
    apply SemidirectProduct.ext
    · exact hleft.symm
    · rfl
  · rintro ⟨b, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [map_mul] using
      congrArg (SemidirectProduct.inr : K →* N ⋊[phi] K) (mul_comm b k)

theorem index_complement [Finite K] (phi : K →* MulAut N) :
    (SemidirectProduct.inr : K →* N ⋊[phi] K).range.index = Nat.card N := by
  let B := (SemidirectProduct.inr : K →* N ⋊[phi] K).range
  have hcard : Nat.card B = Nat.card K :=
    (Nat.card_congr (MonoidHom.ofInjective
      (SemidirectProduct.inr_injective (φ := phi))).toEquiv).symm
  have heq := B.card_mul_index
  rw [hcard, SemidirectProduct.card] at heq
  exact mul_left_cancel₀ (Nat.card_pos.ne') (heq.trans (mul_comm _ _))

theorem classSize_inr [Finite K] (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (k : K) (hk : k ≠ 1) :
    classSize (SemidirectProduct.inr k : N ⋊[phi] K) = Nat.card N := by
  rw [classSize, centralizer_inr_eq_complement phi hfaithful hprime k hk]
  exact index_complement phi

end Factor

section Product

variable {ι : Type*} {N K : ι → Type*} [∀ i, CommGroup (N i)] [∀ i, CommGroup (K i)]

def productInr (phi : ∀ i, K i →* MulAut (N i)) :
    (∀ i, K i) →* (∀ i, N i ⋊[phi i] K i) where
  toFun b i := SemidirectProduct.inr (b i)
  map_one' := rfl
  map_mul' b c := by
    funext i
    exact (SemidirectProduct.inr : K i →* N i ⋊[phi i] K i).map_mul (b i) (c i)

theorem productInr_injective (phi : ∀ i, K i →* MulAut (N i)) :
    Function.Injective (productInr phi) := by
  intro b c h
  exact congrArg (productRight phi) h

theorem productInr_centralizer (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (b : ∀ i, K i) (hb : ∀ i, b i ≠ 1) :
    Subgroup.centralizer ({productInr phi b} : Set (∀ i, N i ⋊[phi i] K i)) =
      (productInr phi).range := by
  ext g
  constructor
  · intro hg
    have heq := Subgroup.mem_centralizer_singleton_iff.mp hg
    have hmem (i : ι) : g i ∈ (SemidirectProduct.inr : K i →* N i ⋊[phi i] K i).range := by
      rw [← centralizer_inr_eq_complement (phi i) (hfaithful i) (hprime i) (b i) (hb i)]
      exact Subgroup.mem_centralizer_singleton_iff.mpr (congrFun heq i)
    refine ⟨fun i => (g i).right, ?_⟩
    funext i
    obtain ⟨c, hc⟩ := hmem i
    change SemidirectProduct.inr (g i).right = g i
    rw [← hc]
    rfl
  · rintro ⟨c, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [map_mul] using congrArg (productInr phi) (mul_comm c b)

theorem productInr_classSize [Fintype ι] [∀ i, Finite (K i)]
    (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime) (b : ∀ i, K i) (hb : ∀ i, b i ≠ 1) :
    classSize (productInr phi b) = ∏ i, Nat.card (N i) := by
  rw [classSize, productInr_centralizer phi hfaithful hprime b hb]
  let B := (productInr phi).range
  have hBcard : Nat.card B = Nat.card (∀ i, K i) :=
    (Nat.card_congr (MonoidHom.ofInjective (productInr_injective phi)).toEquiv).symm
  have hgroup : Nat.card (∀ i, N i ⋊[phi i] K i) =
      (∏ i, Nat.card (N i)) * Nat.card (∀ i, K i) := by
    simp only [Nat.card_pi, SemidirectProduct.card, Finset.prod_mul_distrib]
  have heq := B.card_mul_index
  rw [hBcard, hgroup] at heq
  exact mul_left_cancel₀ (Nat.card_pos.ne') (heq.trans (mul_comm _ _))

end Product

/-- The canonical complement version of the class-size assertion in
Lemma 4.1 (3). A generator has all coordinates nonidentity, a fact
handled separately from Hall conjugacy. -/
theorem complement_vector_classSize {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (b : ∀ i, Multiplicative (ZMod (q i ^ a i))) (hb : ∀ i, b i ≠ 1) :
    classSize (productInr phi b) = ∏ i, ell i ∧
      primeSupport (productInr phi b) = Finset.univ.image ell := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  have hprime : ∀ i, (Nat.card (Multiplicative (ZMod (ell i)))).Prime := by
    intro i
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  have hclass : classSize (productInr phi b) = ∏ i, ell i := by
    rw [productInr_classSize phi hfaithful hprime b hb]
    apply Finset.prod_congr rfl
    intro i _
    exact Nat.card_zmod (ell i)
  refine ⟨hclass, ?_⟩
  rw [primeSupport, hclass]
  simpa only [pow_one] using
    primeFactors_product_prime_powers ell (fun _ => 1) hell (fun _ => Nat.zero_lt_one)

end Huppert.ProductFrobenius
end File53

/- Huppert.ProductFrobeniusCyclic -/
section File54
/-!
# Cyclicity of the canonical product complement

The tuple of additive ones has order the least common multiple of the
prime-power factor orders. Pairwise distinct primes make this the product,
equal to the group order. Thus it generates the whole complement, including
the empty-product case.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

def canonicalComplementGenerator {ι : Type*} (q a : ι → ℕ) :
    ∀ i, Multiplicative (ZMod (q i ^ a i)) :=
  fun _ => Multiplicative.ofAdd 1

theorem canonicalComplementGenerator_order {ι : Type*} [Fintype ι]
    (q a : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqin : Function.Injective q) :
    orderOf (canonicalComplementGenerator q a) = ∏ i, q i ^ a i := by
  classical
  rw [Pi.orderOf]
  have hcoord (i : ι) : orderOf (canonicalComplementGenerator q a i) = q i ^ a i := by
    change orderOf (Multiplicative.ofAdd (1 : ZMod (q i ^ a i))) = q i ^ a i
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  calc
    Finset.univ.lcm (fun i => orderOf (canonicalComplementGenerator q a i)) =
        Finset.univ.lcm (fun i => q i ^ a i) :=
      Finset.lcm_congr rfl (fun i _ => hcoord i)
    _ = ∏ i, q i ^ a i := by
      apply Finset.lcm_eq_prod
      intro i _ j _ hij
      exact ((Nat.coprime_primes (hq i) (hq j)).mpr
        (fun heq => hij (hqin heq))).pow (a i) (a j)

theorem canonicalComplementGenerator_generates {ι : Type*} [Fintype ι]
    (q a : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqin : Function.Injective q) :
    Subgroup.zpowers (canonicalComplementGenerator q a) = ⊤ := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, canonicalComplementGenerator_order q a hq hqin, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact (Nat.card_zmod (q i ^ a i)).symm

theorem complement_isCyclic {ι : Type*} [Fintype ι]
    (q a : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqin : Function.Injective q) :
    IsCyclic (∀ i, Multiplicative (ZMod (q i ^ a i))) := by
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨canonicalComplementGenerator q a, canonicalComplementGenerator_generates q a hq hqin⟩

/-- A generator of a product of nontrivial groups has nonidentity entries.
This uses generation itself, without choosing any residue representatives. -/
theorem generator_coordinate_ne_one {ι : Type*} {K : ι → Type*}
    [∀ i, Group (K i)] [∀ i, Nontrivial (K i)]
    (b : ∀ i, K i) (hb : Subgroup.zpowers b = ⊤) (i : ι) : b i ≠ 1 := by
  classical
  intro hbi
  obtain ⟨k, hk⟩ := exists_ne (1 : K i)
  have hx : Pi.mulSingle i k ∈ Subgroup.zpowers b := by rw [hb]; trivial
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
  have heq := congrFun hz i
  have hone : (1 : K i) = k := by simpa [hbi] using heq
  exact hk hone.symm

/-- Any generator of the canonical complement has the manuscript's
class-size formula. Cyclicity above guarantees such generators exist. -/
theorem canonical_generator_classSize {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (b : ∀ i, Multiplicative (ZMod (q i ^ a i)))
    (hb : Subgroup.zpowers b = ⊤) :
    classSize (productInr phi b) = ∏ i, ell i := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  letI : ∀ i, Nontrivial (Multiplicative (ZMod (q i ^ a i))) := fun i =>
    Finite.one_lt_card_iff_nontrivial.mp (by
      change 1 < Nat.card (ZMod (q i ^ a i))
      rw [Nat.card_zmod]
      exact one_lt_pow₀ (hq i).one_lt (ne_of_gt (ha i)))
  exact (complement_vector_classSize ell q a hell hq phi hfaithful b
    (generator_coordinate_ne_one b hb)).1

end Huppert.ProductFrobenius
end File54

/- Huppert.ProductFrobeniusNormalClosure -/
section File55
/-!
# Normal closure of a projected complement generator

An element whose projection generates the product complement normally
generates the whole Frobenius product. Commuting with a single-coordinate
translation produces a nonidentity element of that prime-order factor in
the normal closure. This proves the result without Hall conjugacy.
-/

namespace Huppert.ProductFrobenius

open scoped commutatorElement

theorem normalClosure_eq_top_of_projection_generator
    {ι : Type*} [Finite ι] {N K : ι → Type*}
    [∀ i, CommGroup (N i)] [∀ i, Group (K i)] [∀ i, Nontrivial (K i)]
    (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime)
    (c : ∀ i, N i ⋊[phi i] K i)
    (hgen : Subgroup.zpowers (productRight phi c) = ⊤) :
    Subgroup.normalClosure ({c} : Set (∀ i, N i ⋊[phi i] K i)) = ⊤ := by
  classical
  let G := ∀ i, N i ⋊[phi i] K i
  let C : Subgroup G := Subgroup.normalClosure ({c} : Set G)
  have hc : c ∈ C := Subgroup.subset_normalClosure (Set.mem_singleton c)
  let f := productRight phi
  have hcright (i : ι) : (c i).right ≠ 1 :=
    generator_coordinate_ne_one (productRight phi c) hgen i
  have htranslations (i : ι) :
      (SemidirectProduct.inl : N i →* N i ⋊[phi i] K i).range ≤
        C.comap (MonoidHom.mulSingle (fun j => N j ⋊[phi j] K j) i) := by
    let U := (SemidirectProduct.inl : N i →* N i ⋊[phi i] K i).range
    let S := C.comap (MonoidHom.mulSingle (fun j => N j ⋊[phi j] K j) i)
    have hUcard : Nat.card U = Nat.card (N i) :=
      (Nat.card_congr (MonoidHom.ofInjective
        (SemidirectProduct.inl_injective (φ := phi i))).toEquiv).symm
    letI : Finite (N i) := Nat.finite_of_card_ne_zero (hprime i).ne_zero
    letI : Nontrivial (N i) := Finite.one_lt_card_iff_nontrivial.mp (hprime i).one_lt
    obtain ⟨n, hn⟩ := exists_ne (1 : N i)
    let d : N i ⋊[phi i] K i :=
      ⁅(SemidirectProduct.inl n : N i ⋊[phi i] K i), c i⁆
    have hdU : d ∈ U := by
      change d ∈ (SemidirectProduct.inl : N i →* N i ⋊[phi i] K i).range
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      change (SemidirectProduct.rightHom : (N i ⋊[phi i] K i) →* K i)
        ⁅(SemidirectProduct.inl n : N i ⋊[phi i] K i), c i⁆ = 1
      rw [map_commutatorElement]
      simp
    have hdne : d ≠ 1 := by
      intro hdone
      have heq : SemidirectProduct.inl n * c i = c i * SemidirectProduct.inl n :=
        commutatorElement_eq_one_iff_mul_comm.mp hdone
      have hcent : c i ∈ Subgroup.centralizer
          ({SemidirectProduct.inl n} : Set (N i ⋊[phi i] K i)) :=
        Subgroup.mem_centralizer_singleton_iff.mpr heq.symm
      rw [centralizer_inl_eq_ker (phi i) (hfaithful i) (hprime i) n hn] at hcent
      exact hcright i hcent
    have hdS : d ∈ S := by
      change Pi.mulSingle i d ∈ C
      have heq : (Pi.mulSingle i d : G) =
          ⁅(Pi.mulSingle i (SemidirectProduct.inl n : N i ⋊[phi i] K i) : G), c⁆ := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [d, commutatorElement_def]
        · simp [commutatorElement_def, Pi.mulSingle, hji]
      rw [heq]
      exact (Subgroup.commutator_le_right (⊤ : Subgroup G) C)
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hc)
    have hne : U ⊓ S ≠ ⊥ := by
      intro hbot
      have hmem : d ∈ U ⊓ S := ⟨hdU, hdS⟩
      rw [hbot] at hmem
      exact hdne (Subgroup.mem_bot.mp hmem)
    have heq : U ⊓ S = U := ProductSurjectivity.eq_of_le_prime_card U (U ⊓ S)
      (hUcard.symm ▸ hprime i) inf_le_left hne
    exact heq.symm.trans_le inf_le_right
  have hker : f.ker ≤ C := by
    intro x hx
    apply Subgroup.pi_mem_of_mulSingle_mem x
    intro i
    apply htranslations i
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact congrFun hx i
  have hmap : C.map f = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact Subgroup.zpowers_le.mpr (Subgroup.mem_map.mpr ⟨c, hc, rfl⟩)
  have heq := congrArg (Subgroup.comap f) hmap
  rw [Subgroup.comap_map_eq, Subgroup.comap_top, sup_eq_left.mpr hker] at heq
  exact heq

/-- In particular a generator of the canonical complement normally
generates the whole product. -/
theorem canonical_generator_normalClosure {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (b : ∀ i, Multiplicative (ZMod (q i ^ a i))) (hb : Subgroup.zpowers b = ⊤) :
    Subgroup.normalClosure ({productInr phi b} :
      Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  letI : ∀ i, Nontrivial (Multiplicative (ZMod (q i ^ a i))) := fun i =>
    Finite.one_lt_card_iff_nontrivial.mp (by
      change 1 < Nat.card (ZMod (q i ^ a i))
      rw [Nat.card_zmod]
      exact one_lt_pow₀ (hq i).one_lt (ne_of_gt (ha i)))
  apply normalClosure_eq_top_of_projection_generator phi hfaithful
  · intro i
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  · exact hb

end Huppert.ProductFrobenius
end File55

/- Huppert.ProductFrobeniusConjugacy -/
section File56
/-!
# Translation conjugacy for nontrivial complement projections

A nonidentity automorphism of a prime-order group has no nonidentity
fixed points. Therefore n ↦ n * A(n)⁻¹ is a bijection, which explicitly
conjugates any element with nontrivial complement projection into the
canonical complement. This replaces the Hall-conjugacy step for the
class-size calculation.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

section Factor

variable {N K : Type*} [CommGroup N] [CommGroup K]

def displacementHom (A : MulAut N) : N →* N where
  toFun n := n * (A n)⁻¹
  map_one' := by simp
  map_mul' n m := by
    simp only [map_mul, mul_inv_rev]
    ac_rfl

theorem displacementHom_surjective (hprime : (Nat.card N).Prime)
    (A : MulAut N) (hA : A ≠ 1) : Function.Surjective (displacementHom A) := by
  letI : Finite N := Nat.finite_of_card_ne_zero hprime.ne_zero
  apply Finite.surjective_of_injective
  apply (MonoidHom.ker_eq_bot_iff (displacementHom A)).mp
  apply bot_unique
  intro n hn
  apply Subgroup.mem_bot.mpr
  by_contra hne
  have hfix : A n = n := by
    have heq : n * (A n)⁻¹ = 1 := hn
    exact (mul_inv_eq_one.mp heq).symm
  exact hA (aut_eq_one_of_fixed_prime_order hprime n hne A hfix)

/-- The conjugating element is an actual translation. -/
theorem exists_translation_conjugacy (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime)
    (g : N ⋊[phi] K) (hg : g.right ≠ 1) :
    ∃ n : N, MulAut.conj (SemidirectProduct.inl n : N ⋊[phi] K)
      (SemidirectProduct.inr g.right) = g := by
  have hphi : phi g.right ≠ 1 := by
    intro h
    apply hg
    apply hfaithful
    simpa only [map_one] using h
  obtain ⟨n, hn⟩ := displacementHom_surjective hprime (phi g.right) hphi g.left
  change n * (phi g.right n)⁻¹ = g.left at hn
  refine ⟨n, ?_⟩
  apply SemidirectProduct.ext
  · simpa only [MulAut.conj_apply, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, map_inv, MulAut.one_apply, mul_one, one_mul, inv_one] using hn
  · simp only [MulAut.conj_apply, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, mul_one, one_mul, inv_one]

end Factor

theorem classSize_aut {G : Type*} [Group G] (e : MulAut G) (g : G) :
    classSize (e g) = classSize g := by
  apply Nat.dvd_antisymm
  · exact classSize_map_dvd e.toMonoidHom e.surjective g
  · simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      classSize_map_dvd e.symm.toMonoidHom e.symm.surjective (e g)

section Product

variable {ι : Type*} {N K : ι → Type*} [∀ i, CommGroup (N i)] [∀ i, CommGroup (K i)]

theorem product_translation_conjugacy (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime)
    (c : ∀ i, N i ⋊[phi i] K i) (hc : ∀ i, (c i).right ≠ 1) :
    ∃ n : ∀ i, N i, MulAut.conj (translationVector phi n)
      (productInr phi (productRight phi c)) = c := by
  let n (i : ι) := Classical.choose
    (exists_translation_conjugacy (phi i) (hfaithful i) (hprime i) (c i) (hc i))
  refine ⟨n, ?_⟩
  funext i
  exact Classical.choose_spec
    (exists_translation_conjugacy (phi i) (hfaithful i) (hprime i) (c i) (hc i))

/-- The exact class-size formula holds for every element with all
complement projections nontrivial, not just elements in the chosen
canonical complement. -/
theorem classSize_of_nontrivial_projections [Fintype ι] [∀ i, Finite (K i)]
    (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime)
    (c : ∀ i, N i ⋊[phi i] K i) (hc : ∀ i, (c i).right ≠ 1) :
    classSize c = ∏ i, Nat.card (N i) := by
  obtain ⟨n, hn⟩ := product_translation_conjugacy phi hfaithful hprime c hc
  calc
    classSize c = classSize (MulAut.conj (translationVector phi n)
        (productInr phi (productRight phi c))) := congrArg classSize hn.symm
    _ = classSize (productInr phi (productRight phi c)) := classSize_aut _ _
    _ = ∏ i, Nat.card (N i) :=
      productInr_classSize phi hfaithful hprime (productRight phi c) hc

/-- Both conclusions needed for a generator of any subgroup whose
projection is the full complement. No Hall conjugacy is assumed. -/
theorem projection_generator_conclusions [Fintype ι] [∀ i, Finite (K i)]
    [∀ i, Nontrivial (K i)] (phi : ∀ i, K i →* MulAut (N i))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (hprime : ∀ i, (Nat.card (N i)).Prime)
    (c : ∀ i, N i ⋊[phi i] K i)
    (hc : Subgroup.zpowers (productRight phi c) = ⊤) :
    Subgroup.normalClosure ({c} : Set (∀ i, N i ⋊[phi i] K i)) = ⊤ ∧
      classSize c = ∏ i, Nat.card (N i) := by
  refine ⟨normalClosure_eq_top_of_projection_generator phi hfaithful hprime c hc, ?_⟩
  exact classSize_of_nontrivial_projections phi hfaithful hprime c
    (generator_coordinate_ne_one (productRight phi c) hc)

end Product

end Huppert.ProductFrobenius
end File56

/- Huppert.QuotientBridge -/
section File57
/-!
# Cardinality and derived-prime bridges to quotients

A quotient by a nontrivial subgroup has smaller cardinality.  Under a
surjective homomorphism the image of the derived subgroup is exactly the
derived subgroup, so its cardinality divides that of the source derived
subgroup.  This proves the actual prime-avoidance conditions needed when
passing to an epimorphic image.
-/

namespace Huppert

variable {G H : Type*} [Group G] [Group H]

/-- Quotienting a finite group by a nontrivial subgroup strictly lowers the
cardinality. Normality is unnecessary for this statement about cosets. -/
theorem quotient_card_lt_of_ne_bot [Finite G] (D : Subgroup G) (hD : D ≠ ⊥) :
    Nat.card (G ⧸ D) < Nat.card G := by
  have hcard : 1 < Nat.card D := D.one_lt_card_iff_ne_bot.mpr hD
  have hindex : 0 < D.index := Nat.pos_of_ne_zero D.index_ne_zero_of_finite
  calc
    Nat.card (G ⧸ D) = D.index := D.index_eq_card.symm
    _ = 1 * D.index := (one_mul D.index).symm
    _ < Nat.card D * D.index := Nat.mul_lt_mul_of_pos_right hcard hindex
    _ = Nat.card G := D.card_mul_index

/-- An epimorphism maps the source derived subgroup onto the target derived
subgroup. -/
theorem commutator_map_eq_of_surjective (φ : G →* H) (hφ : Function.Surjective φ) :
    (commutator G).map φ = commutator H := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hφ]
  rfl

/-- Derived-subgroup cardinality in an epimorphic image divides the source
derived-subgroup cardinality. -/
theorem derived_card_dvd_of_surjective (φ : G →* H) (hφ : Function.Surjective φ) :
    Nat.card (commutator H) ∣ Nat.card (commutator G) := by
  rw [← commutator_map_eq_of_surjective φ hφ]
  exact (commutator G).card_map_dvd φ

/-- A surjective image of a finite group acquires no new derived primes. -/
theorem derivedPrimes_surjective_subset [Finite G]
    (φ : G →* H) (hφ : Function.Surjective φ) :
    derivedPrimes H ⊆ derivedPrimes G := by
  exact Nat.primeFactors_mono (derived_card_dvd_of_surjective φ hφ)
    (Nat.card_pos (α := commutator G)).ne'

/-- Avoidance of a specified prime by the derived subgroup passes through
a surjective homomorphism. -/
theorem not_mem_derivedPrimes_of_surjective [Finite G]
    (φ : G →* H) (hφ : Function.Surjective φ) {p : ℕ}
    (hp : p ∉ derivedPrimes G) : p ∉ derivedPrimes H :=
  fun h => hp (derivedPrimes_surjective_subset φ hφ h)

/-- Finite sets of primes disjoint from the source derived primes remain
disjoint from the derived primes of an epimorphic image. -/
theorem disjoint_derivedPrimes_of_surjective [Finite G]
    (φ : G →* H) (hφ : Function.Surjective φ) (τ : Finset ℕ)
    (hτ : Disjoint τ (derivedPrimes G)) : Disjoint τ (derivedPrimes H) :=
  hτ.mono_right (derivedPrimes_surjective_subset φ hφ)

/-- Set version of the prime-disjointness bridge. -/
theorem disjoint_derivedPrimes_set_of_surjective [Finite G]
    (φ : G →* H) (hφ : Function.Surjective φ) (τ : Set ℕ)
    (hτ : Disjoint τ (↑(derivedPrimes G) : Set ℕ)) :
    Disjoint τ (↑(derivedPrimes H) : Set ℕ) := by
  apply hτ.mono_right
  intro p hp
  exact derivedPrimes_surjective_subset φ hφ hp

/-- The derived-prime inclusion for an actual normal quotient. -/
theorem derivedPrimes_quotient_subset [Finite G] (D : Subgroup G) [D.Normal] :
    derivedPrimes (G ⧸ D) ⊆ derivedPrimes G :=
  derivedPrimes_surjective_subset (QuotientGroup.mk' D) (QuotientGroup.mk'_surjective D)

/-- Prime-disjointness for an actual normal quotient. -/
theorem disjoint_derivedPrimes_quotient [Finite G] (D : Subgroup G) [D.Normal]
    (τ : Finset ℕ) (hτ : Disjoint τ (derivedPrimes G)) :
    Disjoint τ (derivedPrimes (G ⧸ D)) :=
  disjoint_derivedPrimes_of_surjective (QuotientGroup.mk' D)
    (QuotientGroup.mk'_surjective D) τ hτ

end Huppert
end File57

/- Huppert.ProductFrobeniusDerived -/
section File58
/-!
# Derived subgroups and prime supports of the Frobenius products

The derived subgroup of each faithful prime-order cyclic-by-cyclic
factor is exactly its translation subgroup. Its complement order divides
ell - 1. All cardinality and prime-support calculations are symbolic.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators commutatorElement

section General

variable {N K : Type*} [CommGroup N] [CommGroup K] [Nontrivial K]

theorem commutator_eq_translations (phi : K →* MulAut N)
    (hfaithful : Function.Injective phi) (hprime : (Nat.card N).Prime) :
    commutator (N ⋊[phi] K) =
      (SemidirectProduct.inl : N →* N ⋊[phi] K).range := by
  apply le_antisymm
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Abelianization.commutator_subset_ker SemidirectProduct.rightHom
  · obtain ⟨k, hk⟩ := exists_ne (1 : K)
    have hphi : phi k ≠ 1 := by
      intro h
      apply hk
      apply hfaithful
      simpa only [map_one] using h
    rintro g ⟨n, rfl⟩
    obtain ⟨d, hd⟩ := displacementHom_surjective hprime (phi k) hphi n
    change d * (phi k d)⁻¹ = n at hd
    have heq : ⁅(SemidirectProduct.inl d : N ⋊[phi] K),
        (SemidirectProduct.inr k : N ⋊[phi] K)⁆ = SemidirectProduct.inl n := by
      apply SemidirectProduct.ext
      · simpa only [commutatorElement_def, SemidirectProduct.mul_left,
          SemidirectProduct.mul_right, SemidirectProduct.inv_left,
          SemidirectProduct.inv_right, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, SemidirectProduct.left_inr,
          SemidirectProduct.right_inr, map_one, map_inv, MulAut.one_apply,
          mul_one, one_mul, inv_one] using hd
      · simp only [commutatorElement_def, SemidirectProduct.mul_right,
          SemidirectProduct.inv_right, SemidirectProduct.right_inl,
          SemidirectProduct.right_inr, mul_one, one_mul, inv_one, mul_inv_cancel]
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end General

theorem factor_commutator_eq_translations {ell q a : ℕ}
    (hell : ell.Prime) (hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) :
    commutator (Factor ell q a phi) =
      (SemidirectProduct.inl : Multiplicative (ZMod ell) →* Factor ell q a phi).range := by
  letI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod (q ^ a))) = q ^ a := Nat.card_zmod _
  letI : Nontrivial (Multiplicative (ZMod (q ^ a))) :=
    Finite.one_lt_card_iff_nontrivial.mp
      (hcard.symm ▸ one_lt_pow₀ hq.one_lt (ne_of_gt ha))
  apply commutator_eq_translations phi hfaithful
  change (Nat.card (ZMod ell)).Prime
  simpa only [Nat.card_zmod] using hell

theorem factor_commutator_card {ell q a : ℕ}
    (hell : ell.Prime) (hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) :
    Nat.card (commutator (Factor ell q a phi)) = ell := by
  rw [factor_commutator_eq_translations hell hq ha phi hfaithful]
  exact (Nat.card_congr (MonoidHom.ofInjective
    (SemidirectProduct.inl_injective (φ := phi))).toEquiv).symm.trans (Nat.card_zmod ell)

/-- The prime of the translation subgroup is a derived prime in every
finite group mapping onto the factor. -/
theorem translation_prime_dvd_source_commutator
    {G : Type*} [Group G] {ell q a : ℕ}
    (hell : ell.Prime) (hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi)
    (psi : G →* Factor ell q a phi) (hpsi : Function.Surjective psi) :
    ell ∣ Nat.card (commutator G) := by
  rw [← factor_commutator_card hell hq ha phi hfaithful]
  exact derived_card_dvd_of_surjective psi hpsi

theorem complement_card_dvd_pred {ell q a : ℕ} (hell : ell.Prime)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) : q ^ a ∣ ell - 1 := by
  letI : Fact ell.Prime := ⟨hell⟩
  have h := Subgroup.card_dvd_of_injective phi hfaithful
  rw [IsCyclic.card_mulAut] at h
  change Nat.card (ZMod (q ^ a)) ∣ (Nat.card (ZMod ell)).totient at h
  simpa only [Nat.card_zmod, Nat.totient_prime hell] using h

theorem complement_prime_lt_translation_prime {ell q a : ℕ}
    (hell : ell.Prime) (_hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) : q < ell := by
  have hdiv : q ∣ ell - 1 :=
    (dvd_pow_self q (ne_of_gt ha)).trans (complement_card_dvd_pred hell phi hfaithful)
  have hellgt : 1 < ell := hell.one_lt
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hellgt) hdiv
  omega

theorem product_card {ι : Type*} [Fintype ι] (ell q a : ι → ℕ)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i)))) :
    Nat.card (∀ i, Factor (ell i) (q i) (a i) (phi i)) =
      (∏ i, ell i) * ∏ i, q i ^ a i := by
  rw [Nat.card_pi]
  simp only [factor_card, Finset.prod_mul_distrib]

theorem product_card_primeFactors {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i)))) :
    (Nat.card (∀ i, Factor (ell i) (q i) (a i) (phi i))).primeFactors =
      Finset.univ.image ell ∪ Finset.univ.image q := by
  classical
  rw [product_card, Nat.primeFactors_mul
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (hell i).ne_zero))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hq i).ne_zero)),
    primeFactors_product_prime_powers q a hq ha]
  have he := primeFactors_product_prime_powers ell (fun _ => 1) hell (fun _ => by omega)
  simpa only [pow_one] using congrArg (fun s => s ∪ Finset.univ.image q) he

end Huppert.ProductFrobenius
end File58

/- Huppert.LinearInput -/
section File59
/-!
# The conclusion of Proposition 3.1

`LinearInput` states the result used in the construction of the
partition. We express the Frobenius quotients by surjective maps
to the standard cyclic model. The theorem `linearInput_of_four_literature`
in `ClosedMainTheorems` proves this statement.
-/

namespace Huppert.LinearClassification

universe u v

/-- All concrete data in the exceptional Frobenius quotient conclusion
of the manuscript's linear proposition. -/
structure FrobeniusData (H : Type u) [Group H] (q : ℕ) where
  ell : ℕ
  a : ℕ
  ell_prime : ell.Prime
  a_pos : 0 < a
  q_odd : Odd q
  phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))
  phi_injective : Function.Injective phi
  psi : H →* ProductFrobenius.Factor ell q a phi
  psi_surjective : Function.Surjective psi

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]

/-- The precise conclusion for one selected vector; its orbit is that
of the actual representation supplied to the proposition. -/
def LinearConclusion (rho : Representation k H W) (tau : Set ℕ) (w : W) : Prop :=
  w ≠ 0 ∧ ∀ q ∈ tau, ∀ Q : Sylow q H,
    (∃ h ∈ Q, ∃ v : W, rho h v ≠ v) →
    ¬ q ∣ (vectorStabilizer rho w).index →
    ∃ F : FrobeniusData H q, F.ell ∣ (vectorStabilizer rho w).index

/-- The form of Proposition 3.1 used in the partition argument.
`linearInput_of_four_literature` in `ClosedMainTheorems.lean` supplies its proof.
The Hall hypotheses state
that the order of Y avoids tau and every prime of its index belongs to tau.
The set tau is arbitrary, and the individual module action need not be faithful. -/
def LinearInput : Prop :=
  ∀ (H : Type u) [Group H] [Fintype H] [IsSolvable H]
    (W : Type v) [AddCommGroup W] [Finite W] [Nontrivial W]
    (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
    (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]
    (tau : Set ℕ),
    (∀ p ∈ tau, p.Prime) → r ∉ tau →
    ∀ (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)],
    (∀ p ∈ tau, ¬ p ∣ Nat.card Y) →
    (∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ tau) →
    ∀ (z : H) (b : ℕ), b.Prime → b ∈ tau → orderOf z = b →
    z ∈ Subgroup.center H →
    (∀ w : W, rho z w = w → w = 0) →
    ∃ w : W, LinearConclusion rho tau w

end Huppert.LinearClassification
end File59

/- Huppert.AffineSelectedTarget -/
section File60
/-!
# Choosing the statistic for an odd prime

The actual affine image gives a single residue target. Every vector
realizing that target either has q in its orbit index or supplies the
required whole-group Frobenius quotient. This is an internal deduction
from the proved affine dichotomy, with no new external input.
-/

namespace Huppert.AffineOrbitAlternative

open AffineDichotomy LinearClassification

variable {H D : Type*} [Group H]

/-- A target can be prescribed even in the Frobenius branch. The same
target interface therefore applies uniformly to a finite CRT family. -/
theorem exists_statistic_target {ell q a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (hodd : Odd q) (ha : 0 < a)
    (phi : H →* affineGroup (ZMod ell))
    (horder : Nat.card (multiplierOn phi.range).range = q ^ a)
    (s : D → ZMod ell) (I : D → ℕ)
    (hdiv : ∀ w, (MulAction.stabilizer phi.range (s w)).index ∣ I w) :
    ∃ y : ZMod ell, ∀ w, s w = y → ¬ q ∣ I w →
      ∃ F : FrobeniusData H q, F.ell = ell ∧ F.ell ∣ I w := by
  letI : Fact ell.Prime := ⟨hell⟩
  rcases quotient_or_forbidden_value hell hq ha phi horder with hforbid | hquot
  · obtain ⟨y₀, hy₀⟩ := hforbid
    refine ⟨y₀ + 1, fun w hw hmissing => False.elim (hmissing ?_)⟩
    apply (hy₀ (s w) ?_).trans (hdiv w)
    rw [hw]
    exact fun h => one_ne_zero (add_left_cancel (show y₀ + 1 = y₀ + 0 by rw [add_zero]; exact h))
  · obtain ⟨action, hfaithful, psi, hsurj, hindex⟩ := hquot
    let F : FrobeniusData H q :=
      ⟨ell, a, hell, ha, hodd, action, hfaithful, psi, hsurj⟩
    exact ⟨0, fun w _ _ => ⟨F, rfl, (hindex (s w)).trans (hdiv w)⟩⟩

end Huppert.AffineOrbitAlternative
end File60

/- Huppert.Arithmetic -/
section File61
/-!
# Arithmetic consequences of the Huppert class-size argument

These are abstract natural-number lemmas.  Their hypotheses record the
cardinality estimates in the manuscript; they do not assert the group-theoretic
construction of the partition or the probability estimates.

The additive forms `rho + 1 ≤ 3 * sigma` and `rho + 2 ≤ 3 * sigma`
avoid ambiguities from truncated subtraction on natural numbers.
-/

namespace Huppert.Arithmetic

/-- Integrality turns the strict coefficient-three bound into its additive form. -/
theorem first_bound_of_strict {rho sigma : Nat}
    (h : rho < 3 * sigma) :
    rho + 1 ≤ 3 * sigma := by
  omega

/-- The usual subtraction form follows from the additive first bound. -/
theorem first_bound_sub {rho sigma : Nat}
    (h : rho + 1 ≤ 3 * sigma) :
    rho ≤ 3 * sigma - 1 := by
  omega

/-- The usual subtraction form follows from the additive sharper bound. -/
theorem sharp_bound_sub {rho sigma : Nat}
    (h : rho + 2 ≤ 3 * sigma) :
    rho ≤ 3 * sigma - 2 := by
  omega

/-- Excluding the boundary case improves the first bound by one. -/
theorem sharp_bound_of_no_boundary {rho sigma : Nat}
    (hfirst : rho + 1 ≤ 3 * sigma)
    (hboundary : rho + 1 ≠ 3 * sigma) :
    rho + 2 ≤ 3 * sigma := by
  omega

/-- The weak coset estimate and the single-class estimate give
`rho + |beta| ≤ 3 * sigma`. -/
theorem partition_weak_bound {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hcoset : 2 * b + c ≤ 2 * sigma) :
    rho + b ≤ 3 * sigma := by
  omega

/-- The strict coset estimate contributes one more unit by integrality. -/
theorem partition_strict_bound {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hcoset : 2 * b + c + 1 ≤ 2 * sigma) :
    rho + b + 1 ≤ 3 * sigma := by
  omega

/-- If gamma is empty, the two remaining classes of primes already give
the sharper bound whenever sigma is at least two. -/
theorem gamma_empty_sharp_bound {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hbeta : b ≤ sigma)
    (hgamma : c = 0)
    (hsigma : 2 ≤ sigma) :
    rho + 2 ≤ 3 * sigma := by
  omega

/-- In the boundary case rho = 3 * sigma - 1, gamma cannot be empty. -/
theorem gamma_pos_of_boundary {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hbeta : b ≤ sigma)
    (hsigma : 2 ≤ sigma)
    (hboundary : rho + 1 = 3 * sigma) :
    0 < c := by
  omega

/-- In the boundary case the strict coset estimate forces beta to be empty. -/
theorem beta_empty_of_boundary {a b c rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (halpha : a ≤ sigma)
    (hcoset : 2 * b + c + 1 ≤ 2 * sigma)
    (hboundary : rho + 1 = 3 * sigma) :
    b = 0 := by
  omega

/-- With beta empty, coverage of tau by alpha and beta bounds tau by sigma. -/
theorem tau_bound_of_beta_empty {a b t sigma : Nat}
    (halpha : a ≤ sigma)
    (hcoverage : t ≤ a + b)
    (hbeta : b = 0) :
    t ≤ sigma := by
  omega

/-- The full equality analysis in the main proof.  Here `a`, `b`, and `c`
are the sizes of alpha, beta, and gamma; `d` and `t` are the sizes of delta
and tau.  The hypothesis `hstrict` comes from the strict coset estimate
only when gamma is nonempty. -/
theorem partition_boundary_analysis {a b c d t rho sigma : Nat}
    (hpartition : a + b + c = rho)
    (hdeltatau : d + t = rho)
    (halpha : a ≤ sigma)
    (hbeta : b ≤ sigma)
    (hdelta : d + 1 ≤ 2 * sigma)
    (hcoverage : t ≤ a + b)
    (hstrict : 0 < c → 2 * b + c + 1 ≤ 2 * sigma)
    (hsigma : 2 ≤ sigma)
    (hboundary : rho + 1 = 3 * sigma) :
    b = 0 ∧ a = sigma ∧ t = sigma ∧ d + 1 = 2 * sigma ∧ 0 < c := by
  have hc : 0 < c :=
    gamma_pos_of_boundary hpartition halpha hbeta hsigma hboundary
  have hcoset : 2 * b + c + 1 ≤ 2 * sigma := hstrict hc
  have hb : b = 0 :=
    beta_empty_of_boundary hpartition halpha hcoset hboundary
  omega

/-- The cardinalities used by the subsequent bipartite graph argument. -/
theorem boundary_cardinalities {d t rho sigma : Nat}
    (hdeltatau : d + t = rho)
    (hdelta : d + 1 ≤ 2 * sigma)
    (htau : t ≤ sigma)
    (hboundary : rho + 1 = 3 * sigma) :
    t = sigma ∧ d = 2 * sigma - 1 := by
  omega

/-- At equality, twice the number of left vertices exceeds the number
of right vertices in the graph of the main proof. -/
theorem boundary_edge_cardinality {d t sigma : Nat}
    (htau : t = sigma)
    (hdelta : d + 1 = 2 * sigma) :
    d < 2 * t := by
  omega

end Huppert.Arithmetic
end File61

/- Huppert.Bipartite -/
section File62
/-!
# Symbolic counting in a finite bipartite graph

This module formalizes the graph-counting step used in the proof of
Theorem 1.1, after the boundary cardinalities have been determined. The finite types and adjacency relation are arbitrary.
The group-theoretic construction of the graph and its degree hypotheses
are not asserted here. No concrete graph or finite group is enumerated.
-/

namespace Huppert.Bipartite

open Finset

variable {L R : Type*} [Fintype L] [Fintype R]

noncomputable def leftDegree (adj : L → R → Prop) (l : L) : ℕ := by
  classical
  exact (Finset.univ.filter (adj l)).card

noncomputable def rightDegree (adj : L → R → Prop) (r : R) : ℕ := by
  classical
  exact (Finset.univ.filter (fun l => adj l r)).card

/-- Double-count the edge set, once from each part. -/
theorem sum_leftDegree_eq_sum_rightDegree (adj : L → R → Prop) :
    (∑ l, leftDegree adj l) = ∑ r, rightDegree adj r := by
  classical
  simp only [leftDegree, rightDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- If every left vertex has at least two neighbours, there are at least
twice as many edges as left vertices. -/
theorem twice_card_left_le_sum_degree (adj : L → R → Prop)
    (hleft : ∀ l, 2 ≤ leftDegree adj l) :
    2 * Fintype.card L ≤ ∑ l, leftDegree adj l := by
  calc
    2 * Fintype.card L = ∑ _l : L, 2 := by simp [mul_comm]
    _ ≤ ∑ l, leftDegree adj l :=
      Finset.sum_le_sum (fun l _ => hleft l)

/-- If the right part has fewer than twice as many vertices as the left
part and all left degrees are at least two, a right degree is at least two. -/
theorem exists_right_degree_ge_two (adj : L → R → Prop)
    (hleft : ∀ l, 2 ≤ leftDegree adj l)
    (hcard : Fintype.card R < 2 * Fintype.card L) :
    ∃ r, 2 ≤ rightDegree adj r := by
  by_contra hn
  have hsmall (r : R) : rightDegree adj r ≤ 1 := by
    have hnot : ¬ 2 ≤ rightDegree adj r := fun hr => hn ⟨r, hr⟩
    omega
  have hupper : (∑ r, rightDegree adj r) ≤ Fintype.card R := by
    calc
      (∑ r, rightDegree adj r) ≤ ∑ _r : R, 1 :=
        Finset.sum_le_sum (fun r _ => hsmall r)
      _ = Fintype.card R := by simp
  have hlower := twice_card_left_le_sum_degree adj hleft
  rw [sum_leftDegree_eq_sum_rightDegree] at hlower
  exact (not_le_of_gt hcard) (hlower.trans hupper)

omit [Fintype R] in
/-- A right degree of at least two yields two distinct left neighbours. -/
theorem exists_two_left_neighbors_of_degree (adj : L → R → Prop) (r : R)
    (hdegree : 2 ≤ rightDegree adj r) :
    ∃ l₁ l₂, l₁ ≠ l₂ ∧ adj l₁ r ∧ adj l₂ r := by
  classical
  have hc : 1 < (Finset.univ.filter (fun l => adj l r)).card := by
    change 1 < rightDegree adj r
    omega
  obtain ⟨l₁, h₁, l₂, h₂, hne⟩ := Finset.one_lt_card.mp hc
  exact ⟨l₁, l₂, hne, (Finset.mem_filter.mp h₁).2,
    (Finset.mem_filter.mp h₂).2⟩

/-- The collision supplied by the edge count, stated directly as two
different left vertices adjacent to the same right vertex. -/
theorem exists_right_with_two_left_neighbors (adj : L → R → Prop)
    (hleft : ∀ l, 2 ≤ leftDegree adj l)
    (hcard : Fintype.card R < 2 * Fintype.card L) :
    ∃ r l₁ l₂, l₁ ≠ l₂ ∧ adj l₁ r ∧ adj l₂ r := by
  obtain ⟨r, hr⟩ := exists_right_degree_ge_two adj hleft hcard
  obtain ⟨l₁, l₂, hne, h₁, h₂⟩ := exists_two_left_neighbors_of_degree adj r hr
  exact ⟨r, l₁, l₂, hne, h₁, h₂⟩

omit [Fintype L] in
/-- A left degree of at least two supplies a neighbour different from any
prescribed right vertex. This is the subsequent choice of `p₂ ≠ p₁`. -/
theorem exists_other_right_neighbor (adj : L → R → Prop) (l : L) (r : R)
    (hdegree : 2 ≤ leftDegree adj l) :
    ∃ r', adj l r' ∧ r' ≠ r := by
  classical
  have hc : 1 < (Finset.univ.filter (adj l)).card := by
    change 1 < leftDegree adj l
    omega
  obtain ⟨r', hr', hne⟩ := Finset.exists_mem_ne hc r
  exact ⟨r', (Finset.mem_filter.mp hr').2, hne⟩

end Huppert.Bipartite
end File62

/- Huppert.OrbitLabelTransport -/
section File63
/-!
# Transporting labels along actual group actions

A group acts on an index set and on an ambient set, permuting specified
fibres. Stabilizer-invariant labels on a fixed source fibre can be
transported to any fibre in its orbit independently of the transporter.
No finiteness or orbit enumeration is used.
-/

namespace Huppert.OrbitLabels

variable {J Ω X L : Type*} [Group J] [MulAction J Ω] [MulAction J X]
variable (S : Ω → Set X)
variable (hS : ∀ (g : J) (j : Ω) (x : X), x ∈ S j → g • x ∈ S (g • j))

/-- An actual action element gives an equivalence between the fibres
over its source and target. -/
def move (g : J) (i j : Ω) (hg : g • i = j) : S i ≃ S j where
  toFun u := ⟨g • u.val, by simpa only [hg] using hS g i u.val u.property⟩
  invFun u := ⟨g⁻¹ • u.val, by
    have hgi : g⁻¹ • j = i := by rw [← hg, inv_smul_smul]
    simpa only [hgi] using hS g⁻¹ j u.val u.property⟩
  left_inv u := Subtype.ext (inv_smul_smul g u.val)
  right_inv u := Subtype.ext (smul_inv_smul g u.val)

@[simp] theorem move_val (g : J) (i j : Ω) (hg : g • i = j) (u : S i) :
    (move S hS g i j hg u : X) = g • (u : X) := rfl

@[simp] theorem move_symm_val (g : J) (i j : Ω) (hg : g • i = j) (u : S j) :
    ((move S hS g i j hg).symm u : X) = g⁻¹ • (u : X) := rfl

/-- The exact local hypothesis: elements fixing an index preserve the
label on that fibre under their actual action. -/
def StabilizerInvariant (f : ∀ j, S j → L) : Prop :=
  ∀ (j : Ω) (g : J) (hg : g • j = j) (u : S j),
    f j (move S hS g j j hg u) = f j u

/-- Pull a target vector back to a labelled source fibre. -/
def labelAlong (f : ∀ j, S j → L) (i j : Ω) (g : J) (hg : g • i = j)
    (u : S j) : L := f i ((move S hS g i j hg).symm u)

/-- Stabilizer invariance removes all dependence on the transporter,
once the source fibre and its label have been fixed. -/
theorem labelAlong_independent (f : ∀ j, S j → L)
    (hf : StabilizerInvariant S hS f) (i j : Ω)
    (s t : J) (hs : s • i = j) (ht : t • i = j) (u : S j) :
    labelAlong S hS f i j s hs u = labelAlong S hS f i j t ht u := by
  let v : S i := (move S hS t i j ht).symm u
  have hfix : (s⁻¹ * t) • i = i := by
    rw [mul_smul, ht, ← hs, inv_smul_smul]
  have heq : move S hS (s⁻¹ * t) i i hfix v = (move S hS s i j hs).symm u := by
    apply Subtype.ext
    change (s⁻¹ * t) • (t⁻¹ • u.val) = s⁻¹ • u.val
    simp only [mul_smul, smul_inv_smul]
  exact (congrArg (f i) heq).symm.trans (hf i (s⁻¹ * t) hfix v)

/-- The label pulled along a composite transporter agrees with first
moving the target vector by the new group element. -/
theorem labelAlong_composite (f : ∀ j, S j → L)
    (i j : Ω) (t g : J) (ht : t • i = j) (u : S j) :
    labelAlong S hS f i (g • j) (g * t) (by rw [mul_smul, ht])
      (move S hS g j (g • j) rfl u) = labelAlong S hS f i j t ht u := by
  apply congrArg (f i)
  apply Subtype.ext
  change (g * t)⁻¹ • (g • u.val) = t⁻¹ • u.val
  simp only [mul_inv_rev, mul_smul, inv_smul_smul]

/-- Transported labels agree across an action step even when source
indices are presented by equal, separately chosen representatives. -/
theorem labelAlong_smul_of_source_eq (f : ∀ j, S j → L)
    (hf : StabilizerInvariant S hS f)
    (i₁ i₂ j : Ω) (hi : i₂ = i₁) (s t g : J)
    (hs : s • i₂ = g • j) (ht : t • i₁ = j) (u : S j) :
    labelAlong S hS f i₂ (g • j) s hs (move S hS g j (g • j) rfl u) =
      labelAlong S hS f i₁ j t ht u := by
  subst i₂
  calc
    labelAlong S hS f i₁ (g • j) s hs (move S hS g j (g • j) rfl u) =
        labelAlong S hS f i₁ (g • j) (g * t) (by rw [mul_smul, ht])
          (move S hS g j (g • j) rfl u) :=
      labelAlong_independent S hS f hf i₁ (g • j) s (g * t) hs
        (by rw [mul_smul, ht]) _
    _ = labelAlong S hS f i₁ j t ht u := labelAlong_composite S hS f i₁ j t g ht u

/-- Surjectivity is preserved by transport along a fibre equivalence. -/
theorem labelAlong_surjective (f : ∀ j, S j → L) (i j : Ω)
    (g : J) (hg : g • i = j) (hf : Function.Surjective (f i)) :
    Function.Surjective (labelAlong S hS f i j g hg) :=
  hf.comp (move S hS g i j hg).symm.surjective

end Huppert.OrbitLabels
end File63

/- Huppert.OrbitInvariantLabels -/
section File64
/-!
# Orbitwise construction of surjective invariant fibre labels

One representative of each orbit is selected through the orbit quotient.
Its stabilizer-invariant label is transported to every fibre in that orbit.
The result is independent of transporters for these fixed representatives.
No invariance under replacing representatives with incompatibly labelled
ones is claimed or needed.
-/

namespace Huppert.OrbitLabels

section Representatives

variable (J : Type*) {Ω : Type*} [Group J] [MulAction J Ω]

/-- A representative chosen from the orbit quotient, without listing orbits. -/
noncomputable def representative (j : Ω) : Ω :=
  (Quotient.mk (MulAction.orbitRel J Ω) j).out

/-- The selected representative is constant on each actual group orbit. -/
theorem representative_smul (g : J) (j : Ω) :
    representative J (g • j) = representative J j := by
  unfold representative
  apply congrArg Quotient.out
  exact Quotient.sound (show MulAction.orbitRel J Ω (g • j) j from ⟨g, rfl⟩)

/-- Each point has an actual transporter from the selected representative. -/
theorem exists_transporter (j : Ω) : ∃ g : J, g • representative J j = j := by
  have hq : Quotient.mk (MulAction.orbitRel J Ω) (representative J j) =
      Quotient.mk (MulAction.orbitRel J Ω) j := Quotient.out_eq _
  have hrel : MulAction.orbitRel J Ω j (representative J j) := Quotient.exact hq.symm
  exact hrel

/-- A symbolic choice of one transporter per point. -/
noncomputable def transporter (j : Ω) : J := Classical.choose (exists_transporter J j)

theorem transporter_spec (j : Ω) : transporter J j • representative J j = j :=
  Classical.choose_spec (exists_transporter J j)

end Representatives

variable {J Ω X L : Type*} [Group J] [MulAction J Ω] [MulAction J X]
variable (S : Ω → Set X)
variable (hS : ∀ (g : J) (j : Ω) (x : X), x ∈ S j → g • x ∈ S (g • j))

/-- The new fibre label obtained from the selected orbit representative. -/
noncomputable def invariantLabel (f : ∀ j, S j → L) (j : Ω) (u : S j) : L :=
  labelAlong S hS f (representative J j) j (transporter J j) (transporter_spec J j) u

/-- Any transporter from the fixed representative computes the same label. -/
theorem invariantLabel_eq_labelAlong (f : ∀ j, S j → L)
    (hf : StabilizerInvariant S hS f) (j : Ω) (t : J)
    (ht : t • representative J j = j) (u : S j) :
    invariantLabel S hS f j u = labelAlong S hS f (representative J j) j t ht u :=
  labelAlong_independent S hS f hf _ _ (transporter J j) t (transporter_spec J j) ht u

/-- Surjectivity of the source labels gives surjectivity on every fibre. -/
theorem invariantLabel_surjective (f : ∀ j, S j → L)
    (hf : ∀ j, Function.Surjective (f j)) (j : Ω) :
    Function.Surjective (invariantLabel S hS f j) :=
  labelAlong_surjective S hS f _ _ _ (transporter_spec J j) (hf _)

/-- The orbitwise labels satisfy the full equivariance conclusion,
derived solely from invariance under the original fibre stabilizers. -/
theorem invariantLabel_smul (f : ∀ j, S j → L)
    (hf : StabilizerInvariant S hS f) (g : J) (j : Ω) (u : S j) :
    invariantLabel S hS f (g • j) (move S hS g j (g • j) rfl u) =
      invariantLabel S hS f j u :=
  labelAlong_smul_of_source_eq S hS f hf (representative J j) (representative J (g • j)) j
    (representative_smul J g j) (transporter J (g • j)) (transporter J j) g
    (transporter_spec J (g • j)) (transporter_spec J j) u

/-- Existence of surjective equivariant labels on the actual fibres. -/
theorem exists_surjective_invariant_labels (f : ∀ j, S j → L)
    (hsurj : ∀ j, Function.Surjective (f j)) (hstab : StabilizerInvariant S hS f) :
    ∃ F : ∀ j, S j → L, (∀ j, Function.Surjective (F j)) ∧
      ∀ (g : J) (j : Ω) (u : S j),
        F (g • j) (move S hS g j (g • j) rfl u) = F j u :=
  ⟨invariantLabel S hS f, invariantLabel_surjective S hS f hsurj,
    invariantLabel_smul S hS f hstab⟩

/-- Surjective labels realize any prescribed coloring through an encoding
into the common label type. This is a pointwise symbolic choice. -/
theorem exists_section_with_encoded_colors {C : Type*}
    (F : ∀ j, S j → L) (hF : ∀ j, Function.Surjective (F j))
    (encode : C → L) (color : Ω → C) :
    ∃ u : ∀ j, S j, ∀ j, F j (u j) = encode (color j) := by
  classical
  choose u hu using fun j => hF j (encode (color j))
  exact ⟨u, hu⟩

/-- An action element fixing a section of equivariant fibres preserves
its encoded colors whenever the encoding is injective. -/
theorem fixed_section_preserves_color {C : Type*}
    (F : ∀ j, S j → L)
    (hF : ∀ (g : J) (j : Ω) (u : S j),
      F (g • j) (move S hS g j (g • j) rfl u) = F j u)
    (encode : C → L) (hencode : Function.Injective encode)
    (color : Ω → C) (u : ∀ j, S j)
    (hu : ∀ j, F j (u j) = encode (color j)) (g : J)
    (hfix : ∀ j, (u (g • j) : X) = g • (u j : X)) :
    ∀ j, color (g • j) = color j := by
  intro j
  apply hencode
  rw [← hu (g • j), ← hu j]
  have heq : u (g • j) = move S hS g j (g • j) rfl (u j) := Subtype.ext (hfix j)
  rw [heq]
  exact hF g j (u j)

end Huppert.OrbitLabels
end File64

/- Huppert.OrbitColorRepresentatives -/
section File65
/-!
# Transporting orbit-separated color representatives

Unlike invariant labels, representatives need not be fixed by local
stabilizers. Only different colors must lie in different stabilizer
orbits. Transport from the selected orbit representatives preserves this
separation across every actual action step.
-/

namespace Huppert.OrbitLabels

variable {J Ω X C : Type*} [Group J] [MulAction J Ω] [MulAction J X]
variable (S : Ω → Set X)
variable (hS : ∀ (g : J) (j : Ω) (x : X), x ∈ S j → g • x ∈ S (g • j))

/-- Local representatives of different colors have disjoint stabilizer orbits. -/
def StabilizerSeparated (u : ∀ j, C → S j) : Prop :=
  ∀ (j : Ω) (g : J) (hg : g • j = j) (c d : C),
    move S hS g j j hg (u j c) = u j d → c = d

/-- Representatives on a fibre are transported from its selected orbit source. -/
noncomputable def colorRepresentative (u : ∀ j, C → S j) (j : Ω) (c : C) : S j :=
  move S hS (transporter J j) (representative J j) j (transporter_spec J j)
    (u (representative J j) c)

/-- The transition transporter lies in the source stabilizer; hence any
action equality between transported representatives identifies their colors. -/
theorem color_eq_of_transport_eq (u : ∀ j, C → S j)
    (hsep : StabilizerSeparated S hS u)
    (i₁ i₂ j : Ω) (hi : i₂ = i₁) (s t g : J)
    (hs : s • i₂ = g • j) (ht : t • i₁ = j) (c d : C)
    (heq : move S hS g j (g • j) rfl (move S hS t i₁ j ht (u i₁ c)) =
      move S hS s i₂ (g • j) hs (u i₂ d)) : c = d := by
  subst i₂
  have hfix : (s⁻¹ * g * t) • i₁ = i₁ := by
    rw [mul_smul, mul_smul, ht, ← hs, inv_smul_smul]
  apply hsep i₁ (s⁻¹ * g * t) hfix c d
  apply Subtype.ext
  have hval : g • (t • (u i₁ c : X)) = s • (u i₁ d : X) :=
    congrArg Subtype.val heq
  have h := congrArg (fun x : X => s⁻¹ • x) hval
  simpa only [move_val, mul_smul, inv_smul_smul] using h

/-- The transported representatives distinguish colors across any J-action step. -/
theorem colorRepresentative_separated (u : ∀ j, C → S j)
    (hsep : StabilizerSeparated S hS u) (g : J) (j : Ω) (c d : C)
    (heq : move S hS g j (g • j) rfl (colorRepresentative S hS u j c) =
      colorRepresentative S hS u (g • j) d) : c = d :=
  color_eq_of_transport_eq S hS u hsep (representative J j) (representative J (g • j)) j
    (representative_smul J g j) (transporter J (g • j)) (transporter J j) g
    (transporter_spec J (g • j)) (transporter_spec J j) c d heq

/-- Any property preserved by actual transport passes from the chosen
local representatives to the transported ones. -/
theorem colorRepresentative_property (u : ∀ j, C → S j)
    (P : ∀ j, S j → Prop)
    (hP : ∀ (g : J) (i j : Ω) (hg : g • i = j) (v : S i),
      P i v → P j (move S hS g i j hg v))
    (c : C) (hu : ∀ i, P i (u i c)) (j : Ω) :
    P j (colorRepresentative S hS u j c) :=
  hP (transporter J j) (representative J j) j (transporter_spec J j) _ (hu _)

/-- A fixed section made from the transported representatives preserves
the colors, even though individual representatives need not be invariant. -/
theorem fixed_representative_section_preserves_color (u : ∀ j, C → S j)
    (hsep : StabilizerSeparated S hS u) (color : Ω → C) (g : J)
    (hfix : ∀ j, g • (colorRepresentative S hS u j (color j) : X) =
      (colorRepresentative S hS u (g • j) (color (g • j)) : X)) :
    ∀ j, color (g • j) = color j := by
  intro j
  exact (colorRepresentative_separated S hS u hsep g j (color j) (color (g • j))
    (Subtype.ext (hfix j))).symm

end Huppert.OrbitLabels
end File65

/- Huppert.BlockColorRepresentatives -/
section File66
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
end File66

/- Huppert.PrimeOrderBlocks -/
section File67
/-!
# A fixed-point-free prime-order element preserves every block

If a prime-order element moved a block, its orbit sum of a nonzero vector
would be fixed and nonzero, by independence of the blocks. The proof is
uniform in the prime and the representation.
-/

namespace Huppert.RepresentationBlocks

open Finset

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- The sum over a full finite power orbit is fixed. -/
theorem power_sum_fixed (z : H) (b : ℕ) (hz : z ^ b = 1) (u : W) :
    rho z (∑ i ∈ range b, rho (z ^ i) u) = ∑ i ∈ range b, rho (z ^ i) u := by
  rw [map_sum]
  have hshift : (∑ i ∈ range b, rho z (rho (z ^ i) u)) =
      ∑ i ∈ range b, rho (z ^ (i + 1)) u := by
    apply sum_congr rfl
    intro i _
    rw [pow_succ', map_mul]
    rfl
  rw [hshift]
  apply add_right_cancel (b := u)
  have h := sum_range_succ' (fun i => rho (z ^ i) u) b
  rw [sum_range_succ] at h
  simpa only [hz, pow_zero, map_one, Module.End.one_apply] using h.symm

/-- A fixed-point-free prime-order group element stabilizes each member
of every actual block system. Centrality is not required for this step. -/
theorem prime_order_stabilizes_blocks (S : System rho) (z : H) (b : ℕ)
    (hb : b.Prime) (hz : orderOf z = b)
    (hfixed : ∀ w : W, rho z w = w → w = 0) (U : S.blocks) :
    translate rho z (U : Submodule k W) = U := by
  classical
  letI := S.indexAction
  by_contra hmove
  have hmove' : z • U ≠ U := fun he => hmove (congrArg Subtype.val he)
  have hperiod : MulAction.period z U = b := by
    have hd : MulAction.period z U ∣ b := hz ▸ MulAction.period_dvd_orderOf z U
    rcases (Nat.dvd_prime hb).mp hd with h | h
    · exact False.elim (hmove' (MulAction.period_eq_one_iff.mp h))
    · exact h
  letI : Nontrivial (U : Submodule k W) :=
    Submodule.nontrivial_iff_ne_bot.mpr (S.nonzero U U.property)
  obtain ⟨u, hu⟩ := exists_ne (0 : (U : Submodule k W))
  let O : Submodule k W := ⨆ (V : S.blocks) (_ : V ≠ U), (V : Submodule k W)
  have hdis : Disjoint (U : Submodule k W) O := S.independent.independent U
  have hother : (∑ i ∈ (range b).erase 0, rho (z ^ i) (u : W)) ∈ O := by
    apply Submodule.sum_mem
    intro i hi
    obtain ⟨hi0, hib⟩ := mem_erase.mp hi
    have hne : (z ^ i) • U ≠ U :=
      MulAction.pow_smul_ne_of_lt_period (Nat.pos_of_ne_zero hi0)
        (hperiod ▸ mem_range.mp hib)
    have hle : (((z ^ i) • U : S.blocks) : Submodule k W) ≤ O :=
      le_iSup_of_le ((z ^ i) • U) (le_iSup_of_le hne le_rfl)
    exact hle ⟨u, u.property, rfl⟩
  have hzero : (∑ i ∈ range b, rho (z ^ i) (u : W)) = 0 :=
    hfixed _ (power_sum_fixed rho z b (hz ▸ pow_orderOf_eq_one z) u)
  have hsplit : (u : W) + (∑ i ∈ (range b).erase 0, rho (z ^ i) (u : W)) = 0 := by
    have h := add_sum_erase (range b) (fun i => rho (z ^ i) (u : W))
      (mem_range.mpr hb.pos)
    simpa only [pow_zero, map_one, Module.End.one_apply, hzero] using h
  have huO : (u : W) ∈ O := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    exact O.neg_mem hother
  have hu0 : (u : W) = 0 := by
    have hm : (u : W) ∈ (U : Submodule k W) ⊓ O := ⟨u.property, huO⟩
    rw [hdis.eq_bot] at hm
    exact hm
  exact hu (Subtype.ext hu0)

/-- A fixed-point-free prime-order element keeps its order in the actual
endomorphism representation. -/
theorem prime_order_representation_image [Nontrivial W] (z : H) (b : ℕ)
    (hb : b.Prime) (hz : orderOf z = b)
    (hfixed : ∀ w : W, rho z w = w → w = 0) : orderOf (rho z) = b := by
  letI : Fact b.Prime := ⟨hb⟩
  apply orderOf_eq_prime
  · rw [← map_pow, show z ^ b = 1 from hz ▸ pow_orderOf_eq_one z, map_one]
  · intro heq
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    apply hw (hfixed w ?_)
    rw [heq]
    rfl

/-- Restriction to a preserved block retains the fixed-point-free property. -/
theorem block_fixedPointFree (U : Submodule k W) (z : H)
    (hz : translate rho z U = U)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    ∀ w : U, blockRepresentation rho U ⟨z, hz⟩ w = w → w = 0 := by
  intro w hw
  apply Subtype.ext
  exact hfixed w (congrArg Subtype.val hw)

/-- The prime-order element has exactly the same prime order on each block. -/
theorem block_prime_order_image (S : System rho) (U : S.blocks) (z : H) (b : ℕ)
    (hb : b.Prime) (hz : orderOf z = b)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    orderOf (blockRepresentation rho (U : Submodule k W)
      ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed U⟩) = b := by
  letI : Nontrivial (U : Submodule k W) :=
    Submodule.nontrivial_iff_ne_bot.mpr (S.nonzero U U.property)
  let zU : stabilizer rho (U : Submodule k W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed U⟩
  have hzU : orderOf zU = b := by
    rw [← orderOf_injective (stabilizer rho (U : Submodule k W)).subtype
      Subtype.val_injective zU]
    exact hz
  exact prime_order_representation_image (blockRepresentation rho (U : Submodule k W))
    zU b hb hzU (block_fixedPointFree rho U z zU.property hfixed)

end Huppert.RepresentationBlocks
end File67

/- Huppert.RepresentationImage -/
section File68
/-!
# The faithful image of the current representation

The image group acts on the original vector space using the same linear
maps. Subrepresentation lattices are isomorphic, and actual block systems
pull back along the surjection. Irreducibility and primitivity therefore
pass to this faithful image without an extra classification assumption.
-/

namespace Huppert.RepresentationImage

open RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

abbrev Image := rho.asGroupHom.range

def toImage : H →* Image rho := rho.asGroupHom.rangeRestrict

theorem toImage_surjective : Function.Surjective (toImage rho) :=
  rho.asGroupHom.rangeRestrict_surjective

instance finiteImage [Finite H] : Finite (Image rho) :=
  Finite.of_surjective (toImage rho) (toImage_surjective rho)

/-- The faithful action uses the original linear endomorphisms. -/
def representation : Representation k (Image rho) W where
  toFun g := ((g : Units (Module.End k W)) : Module.End k W)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem representation_toImage (g : H) :
    representation rho (toImage rho g) = rho g := rfl

theorem faithful : Function.Injective (representation rho) := by
  intro a b h
  apply Subtype.ext
  exact Units.ext h

/-- Passing to the image does not change the lattice of invariant subspaces. -/
def subrepresentationOrderIso : Subrepresentation (representation rho) ≃o
    Subrepresentation rho where
  toFun T := {
    toSubmodule := T.toSubmodule
    apply_mem_toSubmodule := fun g w hw => T.apply_mem_toSubmodule (toImage rho g) hw
  }
  invFun T := {
    toSubmodule := T.toSubmodule
    apply_mem_toSubmodule := by
      intro g w hw
      obtain ⟨h, rfl⟩ := toImage_surjective rho g
      exact T.apply_mem_toSubmodule h hw
  }
  left_inv T := by apply Subrepresentation.toSubmodule_injective; rfl
  right_inv T := by apply Subrepresentation.toSubmodule_injective; rfl
  map_rel_iff' := Iff.rfl

theorem isIrreducible [Representation.IsIrreducible rho] :
    Representation.IsIrreducible (representation rho) :=
  (OrderIso.isSimpleOrder_iff (subrepresentationOrderIso rho)).mpr inferInstance

/-- An actual block system of the image is a block system of the source. -/
def pullbackSystem (S : System (representation rho)) : System rho where
  blocks := S.blocks
  nonzero := S.nonzero
  independent := S.independent
  spans := S.spans
  stable g U hU := S.stable (toImage rho g) U hU

theorem isPrimitive (hprimitive : IsPrimitive rho) :
    IsPrimitive (representation rho) := by
  intro S U
  exact hprimitive (pullbackSystem rho S) U

theorem central_toImage (z : H) (hz : z ∈ Subgroup.center H) :
    toImage rho z ∈ Subgroup.center (Image rho) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨h, rfl⟩ := toImage_surjective rho g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz h]

theorem fixedPointFree_toImage (z : H)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    ∀ w : W, representation rho (toImage rho z) w = w → w = 0 := hfixed

/-- A prime-order fixed-point-free element keeps its exact order in the
faithful image, since the vector space is nonzero. -/
theorem prime_order_toImage [Nontrivial W] (z : H) (p : ℕ)
    (hp : p.Prime) (hz : orderOf z = p)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    orderOf (toImage rho z) = p := by
  rw [← orderOf_injective (representation rho) (faithful rho), representation_toImage]
  exact prime_order_representation_image rho z p hp hz hfixed

end Huppert.RepresentationImage
end File68

/- Huppert.SemilinearModelTransport -/
section File69
/-!
# Transporting the semilinear model of the actual representation

Pullback, faithful-image descent, and linear conjugacy preserve the actual
intertwining identity. Thus a model for the image of a block acts on that
block itself; no unrelated semilinear embedding is substituted.
-/

namespace Huppert.SemilinearAction

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
variable {H G W V : Type*} [Group H] [Group G]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
variable {rho : Representation K H W} (model : Model K E rho)

/-- Pull back the actual model along a group homomorphism. -/
def Model.pullback (f : G →* H) : Model K E (rho.comp f) where
  coordinate := model.coordinate
  hom := model.hom.comp f
  intertwine g x := model.intertwine (f g) x

/-- Transport across a linear identification intertwining the two actions. -/
def Model.transport (rho' : Representation K G V) (f : G →* H)
    (e : W ≃ₗ[K] V)
    (he : ∀ g w, rho' g (e w) = e (rho (f g) w)) : Model K E rho' where
  coordinate := model.coordinate.trans e
  hom := model.hom.comp f
  intertwine g x := by
    change rho' g (e (model.coordinate x)) =
      e (model.coordinate (linearAction K E (model.hom (f g)) x))
    rw [he, model.intertwine]

/-- Equal original actions give equal semilinear elements. -/
theorem Model.hom_eq_of_representation_eq (g h : H) (heq : rho g = rho h) :
    model.hom g = model.hom h := by
  apply linearAction_injective K E
  ext x
  apply model.coordinate.injective
  rw [← model.intertwine, ← model.intertwine, heq]

/-- The original action kernel is also the kernel of the semilinear model. -/
theorem Model.image_kernel_le :
    (RepresentationImage.toImage rho).ker ≤ model.hom.ker := by
  intro g hg
  have hrep : rho g = rho 1 := by
    have heq := congrArg (RepresentationImage.representation rho)
      (MonoidHom.mem_ker.mp hg)
    simpa only [RepresentationImage.representation_toImage, map_one] using heq
  change model.hom g = 1
  rw [model.hom_eq_of_representation_eq K E g 1 hrep, map_one]

/-- Descend the semilinear model to the faithful image, on the same vectors. -/
noncomputable def Model.toImage :
    Model K E (RepresentationImage.representation rho) := by
  let f := RepresentationImage.toImage rho
  let hf := RepresentationImage.toImage_surjective rho
  let data : {beta : H →* GroupModel K E // f.ker ≤ beta.ker} :=
    ⟨model.hom, model.image_kernel_le K E⟩
  let beta := f.liftOfSurjective hf data
  refine ⟨model.coordinate, beta, ?_⟩
  intro g x
  obtain ⟨h, rfl⟩ := hf g
  have hb : beta (f h) = model.hom h :=
    f.liftOfRightInverse_comp_apply (Function.surjInv hf)
      (Function.rightInverse_surjInv hf) data h
  change rho h (model.coordinate x) = model.coordinate (linearAction K E (beta (f h)) x)
  rw [hb]
  exact model.intertwine h x

/-- The faithful image model pulls back to the original representation. -/
def Model.ofImage (m : Model K E (RepresentationImage.representation rho)) :
    Model K E rho where
  coordinate := m.coordinate
  hom := m.hom.comp (RepresentationImage.toImage rho)
  intertwine g x := m.intertwine (RepresentationImage.toImage rho g) x

end Huppert.SemilinearAction

namespace Huppert.LinearClassification

variable {H W : Type*} [Group H] [AddCommGroup W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W)

/-- Semilinearity is unchanged on passing to the actual faithful image. -/
theorem isSemilinear_image_iff :
    IsSemilinear r (RepresentationImage.representation rho) ↔ IsSemilinear r rho := by
  constructor
  · rintro ⟨m⟩
    exact ⟨m.ofImage _ _⟩
  · rintro ⟨m⟩
    exact ⟨m.toImage _ _⟩

end Huppert.LinearClassification
end File69

/- Huppert.BlockModelTransport -/
section File70
/-!
# Linear conjugacy of actual block representations

The transporter is an element of the original acting group. Its linear
map identifies the actual subspaces, and conjugation identifies their
stabilizer actions. Semilinearity therefore propagates between blocks.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W) (U V : Submodule k W) (t : H)
variable (ht : translate rho t U = V)

include ht in
theorem inverse_translates_block : translate rho t⁻¹ V = U := by
  have h := congrArg (translate rho t⁻¹) ht
  rw [← translate_mul, inv_mul_cancel, translate_one] at h
  exact h.symm

/-- The ambient action identifies the actual source and target subspaces. -/
def blockLinearEquiv : U ≃ₗ[k] V where
  toFun u := ⟨rho t u, by
    rw [← ht]
    exact ⟨u, u.property, rfl⟩⟩
  invFun v := ⟨rho t⁻¹ v, by
    rw [← inverse_translates_block rho U V t ht]
    exact ⟨v, v.property, rfl⟩⟩
  left_inv u := Subtype.ext ((linearEquiv rho t).left_inv (u : W))
  right_inv v := Subtype.ext ((linearEquiv rho t).right_inv (v : W))
  map_add' u v := Subtype.ext ((rho t).map_add (u : W) (v : W))
  map_smul' a u := Subtype.ext ((rho t).map_smul a (u : W))

/-- Pull a target block stabilizer back by the actual transporter. -/
def conjugateBlockStabilizer : stabilizer rho V →* stabilizer rho U where
  toFun h := ⟨t⁻¹ * (h : H) * t, by
    change translate rho (t⁻¹ * (h : H) * t) U = U
    rw [translate_mul, translate_mul, ht, h.property]
    exact inverse_translates_block rho U V t ht⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' h g := by apply Subtype.ext; simp [mul_assoc]

/-- The transporter intertwines the two concrete block representations. -/
theorem blockLinearEquiv_intertwines (h : stabilizer rho V) (u : U) :
    blockRepresentation rho V h (blockLinearEquiv rho U V t ht u) =
      blockLinearEquiv rho U V t ht
        (blockRepresentation rho U (conjugateBlockStabilizer rho U V t ht h) u) := by
  apply Subtype.ext
  change (rho (h : H) * rho t) (u : W) =
    (rho t * rho (t⁻¹ * (h : H) * t)) (u : W)
  rw [← map_mul, ← map_mul]
  simp [mul_assoc]

/-- A semilinear model on one block transports with its exact field. -/
def blockSemilinearModel {E : Type*} [Field E] [Algebra k E]
    (m : SemilinearAction.Model k E (blockRepresentation rho U)) :
    SemilinearAction.Model k E (blockRepresentation rho V) :=
  m.transport k E (blockRepresentation rho V)
    (conjugateBlockStabilizer rho U V t ht) (blockLinearEquiv rho U V t ht)
    (blockLinearEquiv_intertwines rho U V t ht)

end Huppert.RepresentationBlocks

namespace Huppert.LinearClassification

open RepresentationBlocks

variable {H W : Type*} [Group H] [AddCommGroup W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W)

/-- Semilinearity with the canonical field is preserved by actual block transport. -/
theorem isSemilinear_block_transport (U V : Submodule (ZMod r) W) (t : H)
    (ht : translate rho t U = V)
    (hsemi : IsSemilinear r (blockRepresentation rho U)) :
    IsSemilinear r (blockRepresentation rho V) := by
  obtain ⟨m⟩ := hsemi
  have hdim := (blockLinearEquiv rho U V t ht).finrank_eq
  change Nonempty (SemilinearAction.Model (ZMod r)
    (GaloisField r (Module.finrank (ZMod r) V)) (blockRepresentation rho V))
  rw [← hdim]
  exact ⟨blockSemilinearModel rho U V t ht m⟩

/-- Passing to faithful block images and transporting the block do not
alter the semilinear alternative. -/
theorem isSemilinear_block_image_iff (U V : Submodule (ZMod r) W) (t : H)
    (ht : translate rho t U = V) :
    IsSemilinear r (RepresentationImage.representation (blockRepresentation rho U)) ↔
      IsSemilinear r (RepresentationImage.representation (blockRepresentation rho V)) := by
  rw [isSemilinear_image_iff, isSemilinear_image_iff]
  constructor
  · exact isSemilinear_block_transport r rho U V t ht
  · exact isSemilinear_block_transport r rho V U t⁻¹
      (inverse_translates_block rho U V t ht)

end Huppert.LinearClassification
end File70

/- Huppert.BlockOrbitLabels -/
section File71
/-!
# Orbitwise labels and colors on actual nonzero block coordinates

This instantiates the generic orbit construction on the punctured
subspaces of an actual block system. It constructs full-support vectors
whose stabilizers inside J preserve any encoded block coloring. The
coordinate transformation law comes from the internal direct-sum map.
-/

namespace Huppert.BlockCoordinates

variable {k W Ω H L : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Group H] [MulAction H Ω] [DistribMulAction H W]
variable (V : Ω → Submodule k W)
variable (hperm : ∀ (g : H) (j : Ω) (v : W), v ∈ V j → g • v ∈ V (g • j))

/-- Labels fixed by each J-part of the actual block stabilizer can be
replaced by surjective labels equivariant under the entire subgroup J. -/
theorem exists_orbit_invariant_nonzeroBlock_labels (J : Subgroup H)
    (f : ∀ j, NonzeroBlock V j → L) (hsurj : ∀ j, Function.Surjective (f j))
    (hstab : ∀ j (g : MulAction.stabilizer H j), (g : H) ∈ J →
      ∀ u : NonzeroBlock V j, f j (stabilizerAct V hperm j g u) = f j u) :
    ∃ F : ∀ j, NonzeroBlock V j → L, (∀ j, Function.Surjective (F j)) ∧
      ∀ (g : H), g ∈ J → ∀ (j : Ω) (u : NonzeroBlock V j),
        F (g • j) (transport V hperm g j u) = F j u := by
  let S : Ω → Set W := fun j => {w | w ∈ V j ∧ w ≠ 0}
  have hS : ∀ (g : J) (j : Ω) (w : W), w ∈ S j → g • w ∈ S (g • j) := by
    intro g j w hw
    exact ⟨hperm (g : H) j w hw.1, (smul_ne_zero_iff_ne (g : H)).mpr hw.2⟩
  have hlocal : OrbitLabels.StabilizerInvariant S hS f := by
    intro j g hg u
    let s : MulAction.stabilizer H j :=
      ⟨(g : H), MulAction.mem_stabilizer_iff.mpr hg⟩
    have heq : OrbitLabels.move S hS g j j hg u = stabilizerAct V hperm j s u :=
      Subtype.ext rfl
    exact (congrArg (f j) heq).trans (hstab j s g.property u)
  obtain ⟨F, hF, hFinv⟩ := OrbitLabels.exists_surjective_invariant_labels S hS f hsurj hlocal
  refine ⟨F, hF, ?_⟩
  intro g hg j u
  exact hFinv (⟨g, hg⟩ : J) j u

section FullSupport

variable [Fintype Ω] [DecidableEq Ω]
variable (hV : Function.Bijective (assemble V))

/-- An actual punctured-block coordinate of a full-support vector. -/
noncomputable def nonzeroCoordinate (w : fullSupport V hV hperm) (j : Ω) : NonzeroBlock V j :=
  ⟨(coordinates V hV w.val j : W), (coordinates V hV w.val j).property, w.property j⟩

omit [DecidableEq Ω] in
/-- If an action element fixes the ambient vector, it transports every
nonzero block coordinate to the coordinate over the moved block. -/
theorem transport_nonzeroCoordinate_of_fixed (g : H) (w : fullSupport V hV hperm)
    (hfix : g • w.val = w.val) (j : Ω) :
    transport V hperm g j (nonzeroCoordinate V hperm hV w j) =
      nonzeroCoordinate V hperm hV w (g • j) := by
  apply Subtype.ext
  change g • (coordinates V hV w.val j : W) = (coordinates V hV w.val (g • j) : W)
  have h := coordinates_smul V hV hperm g w.val j
  rw [hfix] at h
  exact h.symm

omit [DecidableEq Ω] in
/-- Independently prescribed fibre labels are realized by an actual
full-support vector through the direct-sum assembly equivalence. -/
theorem exists_fullSupport_with_encoded_labels {C : Type*}
    (F : ∀ j, NonzeroBlock V j → L) (hF : ∀ j, Function.Surjective (F j))
    (encode : C → L) (color : Ω → C) :
    ∃ w : fullSupport V hV hperm,
      ∀ j, F j (nonzeroCoordinate V hperm hV w j) = encode (color j) := by
  classical
  choose u hu using fun j => hF j (encode (color j))
  let a : ∀ j, V j := fun j => ⟨(u j).val, (u j).property.1⟩
  let w : fullSupport V hV hperm := ⟨assemble V a, by
    intro j
    rw [coordinates_assemble]
    exact (u j).property.2⟩
  have hc : ∀ j, nonzeroCoordinate V hperm hV w j = u j := by
    intro j
    apply Subtype.ext
    change (coordinates V hV (assemble V a) j : W) = (u j).val
    rw [coordinates_assemble]
  refine ⟨w, ?_⟩
  intro j
  rw [hc]
  exact hu j

omit [DecidableEq Ω] in
/-- Equivariant coordinate labels with an injective color encoding force
every vector stabilizer element inside J to preserve the block coloring. -/
theorem fixed_fullSupport_preserves_color {C : Type*}
    (J : Subgroup H) (F : ∀ j, NonzeroBlock V j → L)
    (hF : ∀ (g : H), g ∈ J → ∀ (j : Ω) (u : NonzeroBlock V j),
      F (g • j) (transport V hperm g j u) = F j u)
    (encode : C → L) (hencode : Function.Injective encode) (color : Ω → C)
    (w : fullSupport V hV hperm)
    (hlabels : ∀ j, F j (nonzeroCoordinate V hperm hV w j) = encode (color j))
    (g : H) (hg : g ∈ J) (hfix : g • w.val = w.val) :
    ∀ j, color (g • j) = color j := by
  intro j
  apply hencode
  rw [← hlabels (g • j), ← hlabels j,
    ← transport_nonzeroCoordinate_of_fixed V hperm hV g w hfix j]
  exact hF g hg j (nonzeroCoordinate V hperm hV w j)

omit [DecidableEq Ω] in
/-- The complete construction from local stabilizer-invariant surjections
to an actual vector whose J-stabilizer preserves a prescribed coloring. -/
theorem exists_fullSupport_with_stabilizer_preserving_color {C : Type*}
    (J : Subgroup H) (f : ∀ j, NonzeroBlock V j → L)
    (hsurj : ∀ j, Function.Surjective (f j))
    (hstab : ∀ j (g : MulAction.stabilizer H j), (g : H) ∈ J →
      ∀ u : NonzeroBlock V j, f j (stabilizerAct V hperm j g u) = f j u)
    (encode : C → L) (hencode : Function.Injective encode) (color : Ω → C) :
    ∃ w : fullSupport V hV hperm,
      ∀ (g : H), g ∈ J → g • w.val = w.val → ∀ j, color (g • j) = color j := by
  obtain ⟨F, hF, hFinv⟩ := exists_orbit_invariant_nonzeroBlock_labels V hperm J f hsurj hstab
  obtain ⟨w, hw⟩ := exists_fullSupport_with_encoded_labels V hperm hV F hF encode color
  exact ⟨w, fun g hg hfix =>
    fixed_fullSupport_preserves_color V hperm hV J F hFinv encode hencode color w hw g hg hfix⟩

end FullSupport

end Huppert.BlockCoordinates
end File71

/- Huppert.BlockSylow -/
section File72
/-!
# Sylow subgroups in actual block stabilizers

The kernel of the actual permutation action is normal. If one Sylow
subgroup fixes all blocks, every Sylow subgroup for the same prime does.
On a fixed block, triviality of one such Sylow subgroup then implies
triviality of every Sylow subgroup, through the normal representation kernel.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W}

/-- The genuine permutation homomorphism on the chosen finite block system. -/
def System.permutationHom (S : System rho) : H →* Equiv.Perm S.blocks := by
  letI := S.indexAction
  exact MulAction.toPermHom H S.blocks

theorem System.mem_permutation_kernel (S : System rho) (g : H) :
    g ∈ S.permutationHom.ker ↔
      ∀ U : S.blocks, translate rho g (U : Submodule k W) = U := by
  change S.permutationHom g = 1 ↔ _
  constructor
  · intro h U
    exact congrArg (fun e : Equiv.Perm S.blocks => ((e U : S.blocks) : Submodule k W)) h
  · intro h
    apply Equiv.ext
    intro U
    exact Subtype.ext (h U)

section FiniteGroup

variable [Fintype H] {p : ℕ}

/-- Fixing every block is shared by all Sylow subgroups for the prime. -/
theorem System.sylow_fixes_blocks_of_one (S : System rho) (hp : p.Prime)
    (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (P : Sylow p H) (g : H) (hg : g ∈ P) (U : S.blocks) :
    translate rho g (U : Submodule k W) = U := by
  have hQle : (Q : Subgroup H) ≤ S.permutationHom.ker := by
    intro x hx
    exact (S.mem_permutation_kernel x).mpr (hQ x hx)
  have hindex : ¬ p ∣ S.permutationHom.ker.index :=
    (not_dvd_index_iff_exists_sylow_le hp S.permutationHom.ker).mpr ⟨Q, hQle⟩
  have hle := sylow_le_normal_of_not_dvd_index hp S.permutationHom.ker hindex P
  exact (S.mem_permutation_kernel g).mp (hle hg) U

/-- Every ambient Sylow subgroup lies in every block stabilizer in this case. -/
theorem System.sylow_le_stabilizer (S : System rho) (hp : p.Prime)
    (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (P : Sylow p H) (U : S.blocks) :
    (P : Subgroup H) ≤ stabilizer rho (U : Submodule k W) :=
  fun g hg => S.sylow_fixes_blocks_of_one hp Q hQ P g hg U

end FiniteGroup

/-- Membership in the group-valued representation kernel means that every
vector of the actual block is fixed. -/
theorem mem_block_kernel_iff (U : Submodule k W) (g : stabilizer rho U) :
    g ∈ (blockRepresentation rho U).asGroupHom.ker ↔
      ∀ u : U, rho (g : H) (u : W) = u := by
  change (blockRepresentation rho U).asGroupHom g = 1 ↔ _
  constructor
  · intro h u
    have he := congrArg (fun v : Units (Module.End k U) => ((v : Module.End k U) u : W)) h
    exact he
  · intro h
    apply Units.ext
    ext u
    exact h u

section FiniteGroup

variable [Fintype H] {p : ℕ}

/-- If one ambient Sylow acts trivially on a block, every ambient Sylow
does, provided the Sylow subgroups fix the block system. -/
theorem System.sylow_trivial_on_block_of_one (S : System rho) (hp : p.Prime)
    (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (U : S.blocks)
    (htriv : ∀ g ∈ Q, ∀ u : (U : Submodule k W), rho g (u : W) = u)
    (P : Sylow p H) (g : H) (hg : g ∈ P) (u : (U : Submodule k W)) :
    rho g (u : W) = u := by
  classical
  let K := (blockRepresentation rho (U : Submodule k W)).asGroupHom.ker
  have hQle := S.sylow_le_stabilizer hp Q hQ Q U
  have hPle := S.sylow_le_stabilizer hp Q hQ P U
  have hlocalQ : (Q.subtype hQle : Subgroup (stabilizer rho (U : Submodule k W))) ≤ K := by
    intro x hx
    have hxQ : (x : H) ∈ Q := hx
    exact (mem_block_kernel_iff (rho := rho) (U : Submodule k W) x).mpr
      (htriv (x : H) hxQ)
  have hindex : ¬ p ∣ K.index :=
    (not_dvd_index_iff_exists_sylow_le hp K).mpr ⟨Q.subtype hQle, hlocalQ⟩
  have hlocalP := sylow_le_normal_of_not_dvd_index hp K hindex (P.subtype hPle)
  have hmem : (⟨g, hPle hg⟩ : stabilizer rho (U : Submodule k W)) ∈ K :=
    hlocalP (show (⟨g, hPle hg⟩ : stabilizer rho (U : Submodule k W)) ∈
      P.subtype hPle from hg)
  exact (mem_block_kernel_iff (rho := rho) (U : Submodule k W) ⟨g, hPle hg⟩).mp hmem u

end FiniteGroup
end Huppert.RepresentationBlocks
end File72

/- Huppert.BlockSylowNontrivial -/
section File73
/-!
# Nontrivial Sylow action on every block

An ambient Sylow subgroup fixing the block system cannot act trivially on
one block but nontrivially on the whole irreducible representation. Local
Sylow conjugacy is used through the already proved normal-kernel argument.
-/

namespace Huppert.RepresentationBlocks

open scoped Pointwise

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} [Fintype H] {p : ℕ}

theorem System.sylow_trivial_of_trivial_block [Representation.IsIrreducible rho]
    (S : System rho) (hp : p.Prime) (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (U : S.blocks)
    (htriv : ∀ g ∈ Q, ∀ u : (U : Submodule k W), rho g (u : W) = u)
    (x : H) (hx : x ∈ Q) (w : W) : rho x w = w := by
  classical
  letI := S.indexAction
  letI := S.isPretransitive
  have hblocks : ∀ V : S.blocks, ∀ v ∈ (V : Submodule k W), rho x v = v := by
    intro V v hv
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H U V
    have htrans : translate rho g (U : Submodule k W) = V := congrArg Subtype.val hg
    have hmem : v ∈ translate rho g (U : Submodule k W) := htrans.symm ▸ hv
    obtain ⟨u, hu, rfl⟩ := hmem
    have hconj : g⁻¹ * x * g ∈ g⁻¹ • Q := by
      change g⁻¹ * x * g ∈ (MulAut.conj g⁻¹ • Q.toSubgroup)
      have h := Subgroup.smul_mem_pointwise_smul x (MulAut.conj g⁻¹) Q.toSubgroup hx
      simpa only [MulAut.smul_def, MulAut.conj_apply, inv_inv] using h
    have hfix := S.sylow_trivial_on_block_of_one hp Q hQ U htriv
      (g⁻¹ • Q) (g⁻¹ * x * g) hconj (⟨u, hu⟩ : (U : Submodule k W))
    have hgroup : g * (g⁻¹ * x * g) = x * g := by simp only [← mul_assoc, mul_inv_cancel, one_mul]
    calc
      rho x (rho g u) = rho (x * g) u := by rw [map_mul]; rfl
      _ = rho (g * (g⁻¹ * x * g)) u := by rw [hgroup]
      _ = rho g (rho (g⁻¹ * x * g) u) := by rw [map_mul]; rfl
      _ = rho g u := congrArg (rho g) hfix
  have hle : S.blocks.sup id ≤ LinearMap.ker (rho x - 1) := by
    apply Finset.sup_le
    intro V hV v hv
    change rho x v - v = 0
    exact sub_eq_zero.mpr (hblocks ⟨V, hV⟩ v hv)
  rw [S.spans] at hle
  have h := hle (show w ∈ (⊤ : Submodule k W) from trivial)
  change rho x w - w = 0 at h
  exact sub_eq_zero.mp h

/-- Every actual block detects nontriviality of an ambient Sylow subgroup
which fixes the block system. -/
theorem System.sylow_nontrivial_on_every_block [Representation.IsIrreducible rho]
    (S : System rho) (hp : p.Prime) (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) (U : S.blocks) :
    ∃ g ∈ Q, ∃ u : (U : Submodule k W), rho g (u : W) ≠ u := by
  classical
  by_contra h
  push Not at h
  obtain ⟨g, hg, w, hw⟩ := hnontrivial
  exact hw (S.sylow_trivial_of_trivial_block hp Q hQ U h g hg w)

/-- The actual image Sylow subgroup inside the faithful block image. -/
noncomputable def System.blockImageSylow (S : System rho) (hp : p.Prime)
    (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (U : S.blocks) :
    Sylow p (blockRepresentation rho (U : Submodule k W)).asGroupHom.range := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (Q.subtype (S.sylow_le_stabilizer hp Q hQ Q U)).mapSurjective
    (blockRepresentation rho (U : Submodule k W)).asGroupHom.rangeRestrict_surjective

theorem System.blockImageSylow_ne_bot [Representation.IsIrreducible rho]
    (S : System rho) (hp : p.Prime) (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) (U : S.blocks) :
    (S.blockImageSylow hp Q hQ U).toSubgroup ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨g, hg, u, hu⟩ := S.sylow_nontrivial_on_every_block hp Q hQ hnontrivial U
  let gU : stabilizer rho (U : Submodule k W) := ⟨g, hQ g hg U⟩
  let f := (blockRepresentation rho (U : Submodule k W)).asGroupHom
  have hmem : f.rangeRestrict gU ∈ (S.blockImageSylow hp Q hQ U).toSubgroup :=
    Subgroup.mem_map_of_mem f.rangeRestrict
      (show gU ∈ Q.subtype (S.sylow_le_stabilizer hp Q hQ Q U) from hg)
  rw [hbot] at hmem
  have he : f gU = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
  have hker : gU ∈ f.ker := he
  exact hu ((mem_block_kernel_iff (U : Submodule k W) gU).mp hker u)

end Huppert.RepresentationBlocks
end File73

/- Huppert.CenterFrattini -/
section File74
/-!
# The central part of the derived subgroup lies in the Frattini subgroup

For each maximal subgroup M, either it contains the center or M together
with the center generates the group. In the latter case M is normal and
the quotient is abelian. Both cases put the central derived elements in M.
This proof applies to arbitrary groups and uses no enumeration.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- A subgroup which generates the group together with its center is normal. -/
theorem normal_of_sup_center_eq_top (M : Subgroup G)
    (hM : M ⊔ Subgroup.center G = ⊤) : M.Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hM]
  exact sup_le Subgroup.le_normalizer (Subgroup.center_le_normalizer _)

/-- Such a subgroup contains the whole derived subgroup. -/
theorem commutator_le_of_sup_center_eq_top (M : Subgroup G)
    (hM : M ⊔ Subgroup.center G = ⊤) : commutator G ≤ M := by
  letI : M.Normal := normal_of_sup_center_eq_top M hM
  exact Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hM inferInstance

/-- Central derived elements belong to every maximal subgroup. -/
theorem center_inf_commutator_le_frattini :
    Subgroup.center G ⊓ commutator G ≤ frattini G := by
  unfold frattini Order.radical
  apply le_iInf
  intro M
  apply le_iInf
  intro hM
  by_cases hz : Subgroup.center G ≤ M
  · exact inf_le_left.trans hz
  · have hsup : M ⊔ Subgroup.center G = ⊤ :=
      codisjoint_iff.mp (hM.not_le_iff_codisjoint.mp hz)
    exact inf_le_right.trans (commutator_le_of_sup_center_eq_top M hsup)

/-- In a Frattini-free group the center and the derived subgroup intersect trivially. -/
theorem center_inf_commutator_eq_bot_of_frattini_eq_bot (h : frattini G = ⊥) :
    Subgroup.center G ⊓ commutator G = ⊥ := by
  apply le_bot_iff.mp
  rw [← h]
  exact center_inf_commutator_le_frattini

end Huppert
end File74

/- Huppert.CommutingProductSupport -/
section File75
/-!
# Class-prime support of commuting products of coprime order

CRT produces a positive power recovering either commuting factor. Class
size divisibility for powers and epimorphisms then transfers the prime
support to the product and to every lift of that product.
-/

namespace Huppert

variable {G : Type*} [Group G]

theorem exists_pos_pow_mul_eq_left [Finite G] (w a : G)
    (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a)) :
    ∃ e : ℕ, 0 < e ∧ (w * a) ^ e = w := by
  obtain ⟨e, he, hew, hea⟩ := exists_coset_power_exponent
    (orderOf w) (orderOf a) (orderOf_pos w) (orderOf_pos a) hcop
  refine ⟨e, he, ?_⟩
  have hw : w ^ e = w := by
    simpa only [pow_one] using (pow_eq_pow_iff_modEq.mpr hew : w ^ e = w ^ 1)
  have ha : a ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp hea
  rw [hcomm.mul_pow, hw, ha, mul_one]

theorem classSize_left_dvd_mul_of_commute_of_coprime [Finite G] (w a : G)
    (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a)) :
    classSize w ∣ classSize (w * a) := by
  obtain ⟨e, _, he⟩ := exists_pos_pow_mul_eq_left w a hcomm hcop
  have hd := classSize_pow_dvd (w * a) e
  rw [he] at hd
  exact hd

theorem primeSupport_left_subset_mul_of_commute_of_coprime [Fintype G] (w a : G)
    (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a)) :
    primeSupport w ⊆ primeSupport (w * a) :=
  Nat.primeFactors_mono (classSize_left_dvd_mul_of_commute_of_coprime w a hcomm hcop)
    (classSize_ne_zero (w * a))

theorem primeSupport_right_subset_mul_of_commute_of_coprime [Fintype G] (w a : G)
    (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a)) :
    primeSupport a ⊆ primeSupport (w * a) := by
  have h := primeSupport_left_subset_mul_of_commute_of_coprime a w hcomm.symm hcop.symm
  rwa [← hcomm.eq] at h

/-- Any lift of the commuting product detects every prime detected by
the first factor. This is the wa-to-g0 step of Proposition 4.2. -/
theorem primeSupport_left_subset_lift_of_commute_of_coprime
    {X : Type*} [Group X] [Fintype G] [Fintype X]
    (theta : G →* X) (htheta : Function.Surjective theta)
    (w a : X) (hcomm : Commute w a) (hcop : (orderOf w).Coprime (orderOf a))
    (g : G) (hg : theta g = w * a) : primeSupport w ⊆ primeSupport g := by
  have hmap := primeSupport_map_subset theta htheta g
  rw [hg] at hmap
  exact (primeSupport_left_subset_mul_of_commute_of_coprime w a hcomm hcop).trans hmap

end Huppert
end File75

/- Huppert.CentralOrbitSeparation -/
section File76
/-!
# Separating the two nonzero colour representatives

Commuting elements of coprime orders cannot have the same nontrivial
effect on a point. Applied to a central fixed-point-free prime-order
element, this separates u from z u under every prime-to-b subgroup.
-/

namespace Huppert

variable {H Ω : Type*} [Group H] [Finite H] [MulAction H Ω]

theorem fixed_of_commute_coprime_same_action (z g : H) (hcomm : Commute z g)
    (hcop : (orderOf z).Coprime (orderOf g)) (u : Ω) (h : g • u = z • u) :
    z • u = u := by
  obtain ⟨n, _, hn⟩ := exists_pos_pow_mul_eq_left z⁻¹ g hcomm.inv_left
    (by simpa only [orderOf_inv] using hcop)
  have hfix : (z⁻¹ * g) • u = u := by rw [mul_smul, h, inv_smul_smul]
  have hpow : ∀ m : ℕ, (z⁻¹ * g) ^ m • u = u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, hfix, ih]
  have hi := hpow n
  rw [hn] at hi
  have hz := congrArg (fun v : Ω => z • v) hi
  simpa only [smul_inv_smul] using hz.symm

namespace RepresentationBlocks

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- The action on vectors provided by the actual representation. -/
abbrev vectorAction : MulAction H W where
  smul g w := rho g w
  one_smul w := by change rho 1 w = w; rw [map_one]; rfl
  mul_smul g h w := by change rho (g * h) w = rho g (rho h w); rw [map_mul]; rfl

/-- The two nonzero representatives lie in different prime-to-b orbits. -/
theorem central_prime_orbit_separation (z : H) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) (u : W) (hu : u ≠ 0)
    (g : J) : rho (g : H) u ≠ rho z u := by
  letI := vectorAction rho
  intro heq
  have horder : orderOf (g : H) ∣ Nat.card J := by
    have hd := orderOf_dvd_natCard g
    rwa [← orderOf_injective J.subtype Subtype.val_injective g] at hd
  have hcop : (orderOf z).Coprime (orderOf (g : H)) := by
    rw [hz]
    exact hb.coprime_iff_not_dvd.mpr (fun h => hJ (h.trans horder))
  have hcomm : Commute z (g : H) :=
    (commute_iff_eq z (g : H)).mpr (Subgroup.mem_center_iff.mp hcentral g).symm
  exact hu (hfixed u (fixed_of_commute_coprime_same_action z g hcomm hcop u heq))

end RepresentationBlocks
end Huppert
end File76

/- Huppert.CentralThreeRepresentatives -/
section File77
/-!
# Zero and two separated nonzero color representatives

The three colors are the same Option Bool type used by the coloring
lemma. Structural cases on these three constructors express the proof;
no group, subgroup, or orbit is enumerated.
-/

namespace Huppert

section GeneralAction

variable {H W : Type*} [Group H] [MulAction H W]

/-- A central prime-order fixed-point-free element separates u from zu
under a subgroup whose order avoids that prime. -/
theorem central_prime_action_orbit_separation [Finite H] [Zero W]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, z • w = w → w = 0)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) (u : W) (hu : u ≠ 0) (g : J) :
    (g : H) • u ≠ z • u := by
  intro heq
  have horder : orderOf (g : H) ∣ Nat.card J := by
    have hd := orderOf_dvd_natCard g
    rwa [← orderOf_injective J.subtype Subtype.val_injective g] at hd
  have hcop : (orderOf z).Coprime (orderOf (g : H)) := by
    rw [hz]
    exact hb.coprime_iff_not_dvd.mpr (fun h => hJ (h.trans horder))
  have hcomm : Commute z (g : H) := (Subgroup.mem_center_iff.mp hcentral g).symm
  exact hu (hfixed u (fixed_of_commute_coprime_same_action z g hcomm hcop u heq))

/-- Central translation preserves the exact set of elements fixing a point. -/
theorem central_translate_fixed_iff (z g : H) (hz : z ∈ Subgroup.center H) (u : W) :
    g • (z • u) = z • u ↔ g • u = u := by
  have hcomm : g * z = z * g := Subgroup.mem_center_iff.mp hz g
  have hsmul : g • (z • u) = z • (g • u) := by
    rw [← mul_smul, hcomm, mul_smul]
  rw [hsmul]
  exact (MulAction.toPerm z).injective.eq_iff

/-- Actual movement is preserved when both the point and acting element
are transported by the same group element. -/
theorem conjugate_moves_smul_iff (t g : H) (u : W) :
    (t * g * t⁻¹) • (t • u) ≠ t • u ↔ g • u ≠ u := by
  simp only [mul_smul, inv_smul_smul]
  exact not_congr (MulAction.toPerm t).injective.eq_iff

end GeneralAction

section Representatives

variable {W : Type*} [Zero W]

/-- The representatives of none, some false, and some true are 0, u, and v. -/
def threeRepresentative (u v : W) : Option Bool → W
  | none => 0
  | some false => u
  | some true => v

end Representatives

section ThreeColorAction

variable {H W : Type*} [Group H] [AddCommGroup W] [DistribMulAction H W]

/-- Two nonzero points in distinct J-orbits, together with zero, represent
three distinct colors under the actual J-action. -/
theorem threeRepresentative_orbit_separated (J : Subgroup H) (u v : W)
    (hu : u ≠ 0) (hv : v ≠ 0) (hsep : ∀ g : J, (g : H) • u ≠ v)
    (g : J) (c d : Option Bool)
    (heq : (g : H) • threeRepresentative u v c = threeRepresentative u v d) : c = d := by
  cases c with
  | none =>
    cases d with
    | none => rfl
    | some d =>
      cases d
      · change (g : H) • (0 : W) = u at heq
        exact False.elim (hu (by simpa only [smul_zero] using heq.symm))
      · change (g : H) • (0 : W) = v at heq
        exact False.elim (hv (by simpa only [smul_zero] using heq.symm))
  | some c =>
    cases d with
    | none =>
      cases c
      · change (g : H) • u = 0 at heq
        exact False.elim ((smul_ne_zero_iff_ne (g : H)).mpr hu heq)
      · change (g : H) • v = 0 at heq
        exact False.elim ((smul_ne_zero_iff_ne (g : H)).mpr hv heq)
    | some d =>
      cases c <;> cases d
      · rfl
      · exact False.elim (hsep g heq)
      · have h := congrArg (fun w : W => (g : H)⁻¹ • w) heq
        apply False.elim
        apply hsep g⁻¹
        simpa only [Subgroup.coe_inv, threeRepresentative, inv_smul_smul] using h.symm
      · rfl

end ThreeColorAction

section RepresentativeProperty

variable {W : Type*} [Zero W]

/-- The two nonzero color representatives retain any property shared by u and v. -/
theorem threeRepresentative_property (u v : W) (P : W → Prop) (hu : P u) (hv : P v)
    (c : Option Bool) (hc : c ≠ none) : P (threeRepresentative u v c) := by
  cases c with
  | none => exact False.elim (hc rfl)
  | some b => cases b <;> assumption

end RepresentativeProperty

section CentralThreeColors

variable {H W : Type*} [Group H] [AddCommGroup W] [DistribMulAction H W]

/-- The special representatives 0, u, zu have distinct J-orbits under
the actual central-prime hypotheses. -/
theorem central_threeRepresentative_separated [Finite H]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H) (hfixed : ∀ w : W, z • w = w → w = 0)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) (u : W) (hu : u ≠ 0)
    (g : J) (c d : Option Bool)
    (heq : (g : H) • threeRepresentative u (z • u) c = threeRepresentative u (z • u) d) :
    c = d :=
  threeRepresentative_orbit_separated J u (z • u) hu ((smul_ne_zero_iff_ne z).mpr hu)
    (central_prime_action_orbit_separation z b hb hz hcentral hfixed J hJ u hu) g c d heq

end CentralThreeColors

/-- A permutation of the three colors can ensure a nonzero color occurs.
Injectivity of this re-encoding preserves every color-stabilizer conclusion. -/
theorem exists_threeColor_reencoding {Ω : Type*} [Nonempty Ω] (color : Ω → Option Bool) :
    ∃ e : Equiv.Perm (Option Bool), ∃ j, e (color j) ≠ none := by
  classical
  let j := Classical.choice (inferInstance : Nonempty Ω)
  by_cases hj : color j = none
  · refine ⟨Equiv.swap none (some false), j, ?_⟩
    simp [hj]
  · exact ⟨Equiv.refl _, j, hj⟩

end Huppert
end File77

/- Huppert.CentralBlockColorVector -/
section File78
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
end File78

/- Huppert.CentralPrimeOrbit -/
section File79
/-!
# A central prime-order element divides every nonzero orbit

The cyclic subgroup of a central element is normal. Its prime-power order
places it in every Sylow subgroup for that prime. Hence a vector moved by
the central element cannot have a stabilizer containing such a Sylow.
This proves the orbit-prime conclusion from fixed-point-freeness.
-/

namespace Huppert

variable {H : Type*} [Group H]

/-- A central element of order b lies in every b-Sylow subgroup. -/
theorem central_mem_sylow_of_order_eq (z : H) (b : ℕ) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H) (Q : Sylow b H) : z ∈ Q := by
  let C := Subgroup.zpowers z
  have hle : C ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hcentral
  letI : C.Normal := by
    constructor
    intro x hx g
    have hc : g * x = x * g := Subgroup.mem_center_iff.mp (hle hx) g
    have he : g * x * g⁻¹ = x := by rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    rw [he]
    exact hx
  have hC : IsPGroup b C := IsPGroup.of_card (n := 1) (by
    change Nat.card (Subgroup.zpowers z) = b ^ 1
    rw [Nat.card_zpowers, hz, pow_one])
  exact hC.le_sylow_of_normal Q (Subgroup.mem_zpowers z)

section Action

variable [Fintype H] {Ω : Type*} [MulAction H Ω]

/-- A point moved by the central prime-order element has orbit index
divisible by that prime. -/
theorem central_prime_dvd_stabilizer_index (z : H) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (w : Ω) (hw : z • w ≠ w) : b ∣ (MulAction.stabilizer H w).index := by
  classical
  by_contra hnot
  obtain ⟨Q, hQ⟩ := (not_dvd_index_iff_exists_sylow_le hb
    (MulAction.stabilizer H w)).mp hnot
  exact hw (hQ (central_mem_sylow_of_order_eq z b hz hcentral Q))

theorem central_prime_dvd_orbit_ncard (z : H) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (w : Ω) (hw : z • w ≠ w) : b ∣ (MulAction.orbit H w).ncard := by
  rw [← MulAction.index_stabilizer H w]
  exact central_prime_dvd_stabilizer_index z b hb hz hcentral w hw

/-- Fixed-point-freeness gives the central prime in every nonzero orbit. -/
theorem central_prime_dvd_nonzero_orbit [Zero Ω]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : Ω, z • w = w → w = 0) (w : Ω) (hw : w ≠ 0) :
    b ∣ (MulAction.orbit H w).ncard :=
  central_prime_dvd_orbit_ncard z b hb hz hcentral w (fun hf => hw (hfixed w hf))

end Action

namespace LinearClassification

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [Fintype H]

/-- The same divisibility with the actual representation stabilizer used
throughout the local linear theorem. -/
theorem central_prime_dvd_vectorStabilizer_index
    (rho : Representation k H W) (z : H) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0) (w : W) (hw : w ≠ 0) :
    b ∣ (vectorStabilizer rho w).index := by
  classical
  by_contra hnot
  obtain ⟨Q, hQ⟩ := (not_dvd_index_iff_exists_sylow_le hb
    (vectorStabilizer rho w)).mp hnot
  exact hw (hfixed w (hQ (central_mem_sylow_of_order_eq z b hz hcentral Q)))

end LinearClassification

end Huppert
end File79

/- Huppert.CentralSylow -/
section File80
namespace Huppert
variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

noncomputable def sylowCentralizerCell (P : Sylow p G) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => g ∈ Subgroup.centralizer (P : Set G))

@[simp] theorem mem_sylowCentralizerCell (P : Sylow p G) (g : G) :
    g ∈ sylowCentralizerCell P ↔ g ∈ Subgroup.centralizer (P : Set G) := by
  classical
  simp [sylowCentralizerCell]

theorem sylowCentralizerCell_card (P : Sylow p G) :
    (sylowCentralizerCell P).card = Nat.card ↥(Subgroup.centralizer (P : Set G)) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun g => g ∈ Subgroup.centralizer (P : Set G))).symm

/-- If no class size detects p, the Sylow p-subgroup is central. The proof
uses equality in a union count, including the identity common to all cells. -/
theorem sylow_le_center_of_no_class_divisibility (hp : p.Prime) (P : Sylow p G)
    (hnot : ∀ g : G, ¬ p ∣ classSize g) :
    (P : Subgroup G) ≤ Subgroup.center G := by
  classical
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  let n := normalizerCentralizerIndex P
  let c := Nat.card ↥(Subgroup.centralizer (P : Set G))
  have hvolume : Fintype.card G = n * (Fintype.card (Sylow p G) * c) := by
    have h := sylow_centralizer_volume hp P
    rw [Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := Sylow p G)] at h
    simpa only [mul_comm n] using h.symm
  have hbad (g : G) : ¬ p ∣ classSize g ↔ ∃ Q : Sylow p G, g ∈ sylowCentralizerCell Q := by
    simp only [mem_sylowCentralizerCell]
    exact not_dvd_classSize_iff_exists_sylow_centralized hp g
  have hcell (Q : Sylow p G) : (sylowCentralizerCell Q).card ≤ c := by
    rw [sylowCentralizerCell_card]
    exact (sylow_centralizer_card_eq hp Q P).le
  have hzero : (Distribution.uniform : Distribution G).event (fun g => p ∣ classSize g) = 0 := by
    simp [Distribution.event, hnot]
  have hlower := Distribution.uniform_event_ge_of_finite_cover
    sylowCentralizerCell (fun g : G => p ∣ classSize g) c n
    (normalizerCentralizerIndex_pos P) hbad hcell hvolume
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (normalizerCentralizerIndex_pos P)
  have hone : n = 1 := by
    have hrecip : (1 : ℝ) ≤ 1 / (n : ℝ) := by rw [hzero] at hlower; linarith
    have hleR : (n : ℝ) ≤ 1 := by
      simpa only [one_mul] using (le_div_iff₀ hnR).mp hrecip
    have hle : n ≤ 1 := by exact_mod_cast hleR
    have hn := normalizerCentralizerIndex_pos P
    omega
  have heq : (Distribution.uniform : Distribution G).event (fun g => p ∣ classSize g) =
      1 - 1 / (n : ℝ) := by rw [hzero, hone]; norm_num
  obtain ⟨_, hdisj⟩ := Distribution.equality_of_uniform_finite_cover
    sylowCentralizerCell (fun g : G => p ∣ classSize g) c n
    (normalizerCentralizerIndex_pos P) hbad hcell hvolume heq
  have hC (g : G) : g ∈ Subgroup.centralizer (P : Set G) := by
    obtain ⟨Q, hQ⟩ := (not_dvd_classSize_iff_exists_sylow_centralized hp g).mp (hnot g)
    have hQP : Q = P := by
      by_contra hne
      have h1Q : (1 : G) ∈ sylowCentralizerCell Q := by simp
      have h1P : (1 : G) ∈ sylowCentralizerCell P := by simp
      exact Finset.disjoint_left.mp (hdisj hne) h1Q h1P
    simpa only [hQP] using hQ
  intro z hz
  apply Subgroup.mem_center_iff.mpr
  intro g
  exact (Subgroup.mem_centralizer_iff.mp (hC g) z hz).symm

/-- A class-size prime is exactly a prime dividing the index of the center. -/
theorem mem_classPrimes_iff_dvd_center_index (hp : p.Prime) :
    p ∈ classPrimes G ↔ p ∣ (Subgroup.center G).index := by
  classical
  constructor
  · intro hclass
    by_contra hnot
    obtain ⟨P, hP⟩ := (not_dvd_index_iff_exists_sylow_le hp (Subgroup.center G)).mp hnot
    obtain ⟨g, hg⟩ := mem_classPrimes.mp hclass
    have hcentral : g ∈ Subgroup.centralizer (P : Set G) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      exact (Subgroup.mem_center_iff.mp (hP hz) g).symm
    exact ((not_dvd_classSize_iff_exists_sylow_centralized hp g).mpr ⟨P, hcentral⟩)
      (mem_primeSupport.mp hg).2
  · intro hdiv
    by_contra hnot
    have hnone (g : G) : ¬ p ∣ classSize g := by
      intro hg
      exact hnot (mem_classPrimes.mpr ⟨g, mem_primeSupport.mpr ⟨hp, hg⟩⟩)
    have hP := sylow_le_center_of_no_class_divisibility hp (chosenSylow p G) hnone
    exact ((not_dvd_index_iff_exists_sylow_le hp (Subgroup.center G)).mpr
      ⟨chosenSylow p G, hP⟩) hdiv

/-- The exact prime-set identity used to bound all local normalizer indices. -/
theorem classPrimes_eq_center_index_primeFactors :
    classPrimes G = (Subgroup.center G).index.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (Subgroup.center G).index_ne_zero_of_finite]
  constructor
  · intro hp
    have hpprime := prime_of_mem_classPrimes hp
    exact ⟨hpprime, (mem_classPrimes_iff_dvd_center_index hpprime).mp hp⟩
  · rintro ⟨hpprime, hp⟩
    exact (mem_classPrimes_iff_dvd_center_index hpprime).mpr hp

end Huppert
end File80

/- Huppert.FiniteFieldMultiplier -/
section File81
/-!
# Multipliers from the actual finite-field Galois group

The Frobenius automorphism generates the Galois group of finite fields.
Sending it to any element whose order divides the extension degree gives
a homomorphism with explicitly computed range and kernel. In the
prime-power case this homomorphism is injective on every subgroup of that
prime-power order and kills every subgroup of coprime order.
-/

namespace Huppert.FiniteFieldMultiplier

variable (K E : Type*) [Field K] [Fintype K] [Field E]
    [Algebra K E] [Finite E]

theorem mem_zpowers_frobenius (s : Gal(E/K)) :
    s ∈ Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic K E) := by
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  rw [← hn]
  exact Subgroup.npow_mem_zpowers _ _

variable {M : Type*} [Group M]

/-- The actual cyclic Galois homomorphism, specified on Frobenius. -/
noncomputable def multiplier (u : M) (hu : orderOf u ∣ Module.finrank K E) :
    Gal(E/K) →* M :=
  monoidHomOfForallMemZpowers (mem_zpowers_frobenius K E)
    (by simpa only [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using hu)

@[simp]
theorem multiplier_frobenius (u : M) (hu : orderOf u ∣ Module.finrank K E) :
    multiplier K E u hu (FiniteField.frobeniusAlgEquivOfAlgebraic K E) = u :=
  monoidHomOfForallMemZpowers_apply_gen _ _

theorem multiplier_range (u : M) (hu : orderOf u ∣ Module.finrank K E) :
    (multiplier K E u hu).range = Subgroup.zpowers u := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_frobenius K E s)
    rw [← hn, map_zpow, multiplier_frobenius]
    exact Subgroup.zpow_mem_zpowers u n
  · intro hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact ⟨FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ n, by
      rw [map_zpow, multiplier_frobenius]⟩

theorem multiplier_range_card (u : M) (hu : orderOf u ∣ Module.finrank K E) :
    Nat.card (multiplier K E u hu).range = orderOf u := by
  rw [multiplier_range, Nat.card_zpowers]

theorem galois_card : Nat.card Gal(E/K) = Module.finrank K E :=
  (orderOf_eq_card_of_forall_mem_zpowers (mem_zpowers_frobenius K E)).symm.trans
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K E)

theorem multiplier_kernel_card (u : M) (hu : orderOf u ∣ Module.finrank K E)
    {q v n0 : ℕ} (hq : q.Prime) (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf u = q ^ v) :
    Nat.card (multiplier K E u hu).ker = n0 := by
  have h := (multiplier K E u hu).ker.index_mul_card
  rw [Subgroup.index_ker, multiplier_range_card, horder, galois_card,
    hdegree] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos v) h

/-- Every subgroup of q-power order embeds in the multiplier image when
the discarded part of the Galois group has order prime to q. -/
theorem multiplier_injective_on_pgroup (u : M)
    (hu : orderOf u ∣ Module.finrank K E)
    {q v n0 : ℕ} (hq : q.Prime) (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf u = q ^ v) (hcop : q.Coprime n0)
    (P : Subgroup Gal(E/K)) (hP : IsPGroup q P) :
    Function.Injective ((multiplier K E u hu).comp P.subtype) := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hdis : Disjoint P (multiplier K E u hu).ker := by
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hk, multiplier_kernel_card K E u hu hq hdegree horder]
    exact hcop.pow_left k
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  have hmem : (x : Gal(E/K)) ∈ P ⊓ (multiplier K E u hu).ker :=
    ⟨x.property, hx⟩
  rw [hdis.eq_bot, Subgroup.mem_bot] at hmem
  exact hmem

theorem multiplier_image_card_on_pgroup (u : M)
    (hu : orderOf u ∣ Module.finrank K E)
    {q v n0 : ℕ} (hq : q.Prime) (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf u = q ^ v) (hcop : q.Coprime n0)
    (P : Subgroup Gal(E/K)) (hP : IsPGroup q P) :
    Nat.card (P.map (multiplier K E u hu)) = Nat.card P := by
  have he := MonoidHom.ofInjective
    (multiplier_injective_on_pgroup K E u hu hq hdegree horder hcop P hP)
  have hc := (Nat.card_congr he.toEquiv).symm
  simpa only [MonoidHom.range_comp, Subgroup.range_subtype] using hc

/-- Every subgroup of order coprime to q is killed by a multiplier whose
image has q-power order. -/
theorem coprime_subgroup_le_multiplier_kernel (u : M)
    (hu : orderOf u ∣ Module.finrank K E)
    {q v : ℕ} (horder : orderOf u = q ^ v)
    (J : Subgroup Gal(E/K)) (hcop : (Nat.card J).Coprime q) :
    J ≤ (multiplier K E u hu).ker := by
  apply (Subgroup.map_eq_bot_iff J).mp
  apply Subgroup.card_eq_one.mp
  apply Nat.eq_one_of_dvd_coprimes (hcop.pow_right v)
  · exact Subgroup.card_map_dvd J _
  · have hd := Subgroup.card_dvd_of_le (J.map_le_range (multiplier K E u hu))
    rwa [multiplier_range_card, horder] at hd

end Huppert.FiniteFieldMultiplier
end File81

/- Huppert.SemilinearActionResidue -/
section File82
/-!
# Actual affine residue homomorphisms of semilinear actions

For every divisor of the multiplicative-group order of a finite field,
Frobenius gives a unit multiplier. The genuine semilinear coefficient
cocycle gives an additive residue cocycle. They construct an actual affine
homomorphism, equivariant with the residue map on nonzero vectors of the
current representation.
-/

namespace Huppert.SemilinearActionResidue

open SemilinearAction

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

include hm

theorem base_pow_degree_eq_one :
    (Fintype.card K : ZMod m) ^ Module.finrank K E = 1 := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  have hcard : Nat.card E = Fintype.card K ^ Module.finrank K E := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]
  have hle : 1 ≤ Nat.card E := Nat.card_pos
  have hzero := (ZMod.natCast_eq_zero_iff (Nat.card E - 1) m).mpr hm
  rw [Nat.cast_sub hle, Nat.cast_one, sub_eq_zero] at hzero
  rwa [hcard, Nat.cast_pow] at hzero

theorem base_isUnit : IsUnit (Fintype.card K : ZMod m) :=
  IsUnit.of_pow_eq_one (base_pow_degree_eq_one K E hm) Module.finrank_pos.ne'

noncomputable def baseUnit : (ZMod m)ˣ := (base_isUnit K E hm).unit

@[simp] theorem baseUnit_val : (baseUnit K E hm : ZMod m) = Fintype.card K :=
  IsUnit.unit_spec _

theorem baseUnit_order_dvd : orderOf (baseUnit K E hm) ∣ Module.finrank K E := by
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, baseUnit_val] using
    base_pow_degree_eq_one K E hm

noncomputable def galoisMultiplier : Gal(E/K) →* (ZMod m)ˣ :=
  FiniteFieldMultiplier.multiplier K E (baseUnit K E hm) (baseUnit_order_dvd K E hm)

@[simp] theorem galoisMultiplier_frobenius_pow (k : ℕ) :
    (galoisMultiplier K E hm (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ k) : ZMod m) =
      (Fintype.card K : ZMod m) ^ k := by
  rw [map_pow]
  change ((FiniteFieldMultiplier.multiplier K E (baseUnit K E hm)
    (baseUnit_order_dvd K E hm) (FiniteField.frobeniusAlgEquivOfAlgebraic K E)) ^ k : ZMod m) = _
  rw [FiniteFieldMultiplier.multiplier_frobenius]
  simp only [baseUnit_val]

variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

omit [Fintype K] [Algebra K E] [Finite E] in
theorem residue_one : FiniteFieldCoordinates.residue xi hxi hm (1 : Eˣ) = 0 := by
  change ((FiniteFieldCoordinates.residueHom xi hxi hm) 1).toAdd = 0
  rw [map_one]
  rfl

theorem residue_galois (s : Gal(E/K)) (u : Eˣ) :
    FiniteFieldCoordinates.residue xi hxi hm (Units.mapEquiv s.toRingEquiv.toMulEquiv u) =
      (galoisMultiplier K E hm s : ZMod m) * FiniteFieldCoordinates.residue xi hxi hm u := by
  obtain ⟨k, rfl⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  have heq : Units.mapEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ (k : ℕ)).toRingEquiv.toMulEquiv u =
      u ^ (Fintype.card K ^ (k : ℕ)) := by
    apply Units.ext
    exact FiniteFieldGaloisCoordinates.frobenius_pow_apply K E k u
  rw [heq, FiniteFieldCoordinates.residue_pow, galoisMultiplier_frobenius_pow, Nat.cast_pow]

theorem fieldResidue_galois (s : Gal(E/K)) (a : Eˣ)
    (x : FiniteFieldCoordinates.NonzeroField (E := E)) :
    FiniteFieldCoordinates.fieldResidue xi hxi hm (FiniteFieldCoordinates.semilinearImage a s.toRingEquiv x) =
      (galoisMultiplier K E hm s : ZMod m) * FiniteFieldCoordinates.fieldResidue xi hxi hm x +
        FiniteFieldCoordinates.residue xi hxi hm a := by
  obtain ⟨k, rfl⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  rw [galoisMultiplier_frobenius_pow]
  exact FiniteFieldGaloisCoordinates.fieldResidue_frobenius_pow K E xi hxi hm a k x

variable {H : Type*} [Group H] (beta : H →* GroupModel K E)

noncomputable def multiplier : H →* (ZMod m)ˣ :=
  (galoisMultiplier K E hm).comp (galoisPart K E beta)

noncomputable def translation (g : H) : ZMod m :=
  FiniteFieldCoordinates.residue xi hxi hm (coefficient K E beta g)

theorem translation_mul (g h : H) :
    translation K E hm xi hxi beta (g * h) =
      (multiplier K E hm beta g : ZMod m) * translation K E hm xi hxi beta h +
        translation K E hm xi hxi beta g := by
  have hcoef : coefficient K E beta (g * h) = coefficient K E beta g *
      Units.mapEquiv ((galoisPart K E beta) g).toRingEquiv.toMulEquiv (coefficient K E beta h) := by
    apply Units.ext
    exact coefficient_mul K E beta g h
  unfold translation
  rw [hcoef, FiniteFieldCoordinates.residue_mul, residue_galois]
  exact add_comm _ _

private abbrev singletonAction : MulAction H Unit where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

noncomputable def permHom : H →* Equiv.Perm (ZMod m) := by
  letI : MulAction H Unit := singletonAction
  exact AffineSum.permHom (multiplier K E hm beta)
    (fun g (_ : Unit) => translation K E hm xi hxi beta g)
    (fun g h _ => translation_mul K E hm xi hxi beta g h)

theorem permHom_apply (g : H) (y : ZMod m) :
    permHom K E hm xi hxi beta g y =
      (multiplier K E hm beta g : ZMod m) * y + translation K E hm xi hxi beta g := by
  change (multiplier K E hm beta g : ZMod m) * y +
    (∑ _ : Unit, translation K E hm xi hxi beta g) = _
  simp

noncomputable def affineHom : H →* affineGroup (ZMod m) :=
  affineCodRestrict (ZMod m) (permHom K E hm xi hxi beta)
    (fun g => ⟨multiplier K E hm beta g, translation K E hm xi hxi beta g,
      permHom_apply K E hm xi hxi beta g⟩)

theorem affineHom_apply (g : H) (y : ZMod m) :
    (affineHom K E hm xi hxi beta g : Equiv.Perm (ZMod m)) y =
      (multiplier K E hm beta g : ZMod m) * y + translation K E hm xi hxi beta g :=
  permHom_apply K E hm xi hxi beta g y

theorem affineHom_multiplier (g : H) :
    AffineDichotomy.multiplier (affineHom K E hm xi hxi beta g) = multiplier K E hm beta g := by
  apply Units.ext
  rw [show (AffineDichotomy.multiplier (affineHom K E hm xi hxi beta g) : ZMod m) =
      AffineDichotomy.multiplierUnit (affineHom K E hm xi hxi beta g) from rfl,
    AffineDichotomy.multiplierUnit_val, affineHom_apply, affineHom_apply]
  simp

variable {W : Type*} [AddCommGroup W] [Module K W] {rho : Representation K H W}

theorem model_equivariance (model : Model K E rho) (g : H) (w : NonzeroVector W) :
    model.residue K E xi hxi hm (nonzeroAction K rho g w) =
      (affineHom K E hm xi hxi model.hom g : Equiv.Perm (ZMod m))
        (model.residue K E xi hxi hm w) := by
  rw [affineHom_apply]
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (model.nonzeroCoordinate K E (nonzeroAction K rho g w)) = _
  rw [model.nonzeroCoordinate_action]
  exact fieldResidue_galois K E hm xi hxi ((galoisPart K E model.hom) g)
    (coefficient K E model.hom g) (model.nonzeroCoordinate K E w)

end Huppert.SemilinearActionResidue
end File82

/- Huppert.SemilinearBlockCoordinates -/
section File83
/-!
# Actual semilinear block residues in the whole-group affine lemma

The two block stabilizers are explicitly identified. Nonzero vectors of
the block and nonzero ambient vectors lying in that block are explicitly
identified as well. The residue law for the current block model therefore
supplies the local data in the checked whole-group affine construction.
-/

namespace Huppert.BlockCoordinates

variable {k W Ω : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- The two usual presentations of the punctured subspace are equivalent. -/
def nonzeroVectorEquiv (V : Ω → Submodule k W) (j : Ω) :
    SemilinearAction.NonzeroVector (V j) ≃ NonzeroBlock V j where
  toFun u := ⟨u.val.val, u.val.property, fun h => u.property (Subtype.ext h)⟩
  invFun u := ⟨⟨u.val, u.property.1⟩, fun h => u.property.2 (congrArg Subtype.val h)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

end Huppert.BlockCoordinates

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- The additive action supplied by the actual representation. -/
abbrev vectorDistribAction : DistribMulAction H W where
  smul g w := rho g w
  one_smul w := by
    change rho 1 w = w
    rw [map_one]
    rfl
  mul_smul g h w := by
    change rho (g * h) w = rho g (rho h w)
    rw [map_mul]
    rfl
  smul_zero g := map_zero (rho g)
  smul_add g u v := map_add (rho g) u v

variable {rho} (S : System rho)

/-- The stabilizer of the block index is the actual setwise stabilizer
of its underlying subspace. -/
def System.indexStabilizerEquiv (U : S.blocks) :
    letI := S.indexAction
    MulAction.stabilizer H U ≃* stabilizer rho (U : Submodule k W) := by
  letI := S.indexAction
  exact
    { toFun := fun g => ⟨g.val, congrArg Subtype.val
        (MulAction.mem_stabilizer_iff.mp g.property)⟩
      invFun := fun g => ⟨g.val, MulAction.mem_stabilizer_iff.mpr (Subtype.ext g.property)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }

@[simp] theorem System.indexStabilizerEquiv_coe (U : S.blocks) :
    letI := S.indexAction
    ∀ g : MulAction.stabilizer H U, ((S.indexStabilizerEquiv U g :
      stabilizer rho (U : Submodule k W)) : H) = (g : H) := by
  intro g
  rfl

/-- The actual stabilizer action commutes with the punctured-block
identification. Both sides have the same ambient vector. -/
theorem System.nonzeroVectorEquiv_stabilizerAct (U : S.blocks) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : MulAction.stabilizer H U)
      (u : NonzeroBlock (fun V : S.blocks => (V : Submodule k W)) U),
      (nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm
        (stabilizerAct (fun V : S.blocks => (V : Submodule k W)) S.permutes U g u) =
      nonzeroAction k (blockRepresentation rho (U : Submodule k W))
        (S.indexStabilizerEquiv U g)
        ((nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm u) := by
  intro g u
  apply Subtype.ext
  apply Subtype.ext
  rfl

variable (E : Type*) [Field E] [Algebra k E]
variable (U : S.blocks) (model : Model k E (blockRepresentation rho (U : Submodule k W)))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- The actual model residue, now on ambient vectors in the chosen block. -/
noncomputable def System.blockResidue :
    NonzeroBlock (fun V : S.blocks => (V : Submodule k W)) U → ZMod m :=
  fun u => model.residue k E xi hxi hm
    ((nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm u)

theorem System.blockResidue_surjective :
    Function.Surjective (S.blockResidue E U model xi hxi hm) :=
  (model.residue_surjective k E xi hxi hm).comp
    (nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm.surjective

variable [Fintype k] [Finite E]

/-- Frobenius's actual multiplier and the semilinear coefficient cocycle
give the local affine law in the block-coordinate convention. -/
theorem System.blockResidue_stabilizerAct :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : MulAction.stabilizer H U)
      (u : NonzeroBlock (fun V : S.blocks => (V : Submodule k W)) U),
      S.blockResidue E U model xi hxi hm
        (stabilizerAct (fun V : S.blocks => (V : Submodule k W)) S.permutes U g u) =
      (multiplier k E hm model.hom (S.indexStabilizerEquiv U g) : ZMod m) *
        S.blockResidue E U model xi hxi hm u +
        translation k E hm xi hxi model.hom (S.indexStabilizerEquiv U g) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro g u
  unfold System.blockResidue
  rw [S.nonzeroVectorEquiv_stabilizerAct U g u]
  have h := model_equivariance k E hm xi hxi model
    (S.indexStabilizerEquiv U g)
    ((nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm u)
  rw [affineHom_apply] at h
  exact h

/-- The local model supplies all affine input except the group-theoretic
normal-transitivity and multiplier-kernel conditions. The resulting map
acts on the whole original group and its statistic is on actual vectors. -/
theorem System.affine_block_of_model :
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
  obtain ⟨chi, phi, hext, hJ, _, heq, hsurj, hdiv⟩ :=
    affine_block_lemma_of_internal V S.permutes U t ht S.internal J htJ
      lambda hkill' c hc f (S.blockResidue_surjective E U model xi hxi hm) hf
  refine ⟨chi, phi, ?_, hJ, heq, hsurj, hdiv⟩
  intro s
  have h := hext (e.symm s)
  change chi (s : H) = multiplier k E hm model.hom (e (e.symm s)) at h
  simpa only [e.apply_symm_apply] using h

end Huppert.RepresentationBlocks
end File83

/- Huppert.SemilinearAffineExtension -/
section File84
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
end File84

/- Huppert.SemilinearScalarKernel -/
section File85
/-!
# The scalar-kernel alternative for an actual semilinear model

A nonidentity element in the Galois kernel is a nonidentity scalar in a
faithful model, and therefore moves every nonzero vector. If one Sylow
subgroup meets this kernel nontrivially, conjugacy gives the same conclusion
for every Sylow subgroup. A subgroup with trivial intersection embeds in
the actual Galois group, preserving its exact prime-power order.
-/

namespace Huppert.SemilinearScalarKernel

open SemilinearAction
open scoped Pointwise

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
variable {H W : Type*} [Group H] [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} (model : Model K E rho)

theorem model_hom_injective (hfaithful : Function.Injective rho) :
    Function.Injective model.hom := by
  intro g h heq
  apply hfaithful
  ext w
  obtain ⟨x, rfl⟩ := model.coordinate.surjective w
  rw [model.intertwine, model.intertwine, heq]

/-- A genuine nonidentity scalar in the faithful current representation
cannot fix a nonzero vector. -/
theorem scalar_kernel_moves_nonzero (hfaithful : Function.Injective rho)
    (g : H) (hg : g ∈ (galoisPart K E model.hom).ker) (hne : g ≠ 1)
    (w : W) (hw : w ≠ 0) : rho g w ≠ w := by
  intro hfixed
  have hx : model.coordinate.symm w ≠ 0 := model.coordinate.symm.map_ne_zero_iff.mpr hw
  have hright : (model.hom g).right = 1 := hg
  have hcoord := model.coordinate_action K E g w
  rw [hfixed, linearAction_apply, hright] at hcoord
  change model.coordinate.symm w =
    ((model.hom g).left : E) * model.coordinate.symm w at hcoord
  have hleft : (model.hom g).left = 1 := by
    apply Units.ext
    exact mul_right_cancel₀ hx (hcoord.symm.trans (one_mul (model.coordinate.symm w)).symm)
  have hmodel : model.hom g = 1 := SemidirectProduct.ext hleft hright
  apply hne
  apply model_hom_injective K E model hfaithful
  exact hmodel.trans model.hom.map_one.symm

theorem inf_scalar_kernel_moves_nonzero (hfaithful : Function.Injective rho)
    (P : Subgroup H) (hP : P ⊓ (galoisPart K E model.hom).ker ≠ ⊥)
    (w : W) (hw : w ≠ 0) : ∃ g : H, g ∈ P ∧ rho g w ≠ w := by
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hP
  have hgne : (g : H) ≠ 1 := fun h => hg (Subtype.ext h)
  exact ⟨g, g.property.1,
    scalar_kernel_moves_nonzero K E model hfaithful g g.property.2 hgne w hw⟩

/-- The scalar kernel is normal, so the obstruction is shared by all
Sylow subgroups of the same prime. -/
theorem all_sylows_move_of_scalar_intersection [Finite H]
    (hfaithful : Function.Injective rho) {q : ℕ} (hq : q.Prime)
    (P : Sylow q H) (hP : P.toSubgroup ⊓ (galoisPart K E model.hom).ker ≠ ⊥)
    (Q : Sylow q H) (w : W) (hw : w ≠ 0) :
    ∃ g : H, g ∈ Q ∧ rho g w ≠ w := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨s, hs⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hP
  have hsne : (s : H) ≠ 1 := fun h => hs (Subtype.ext h)
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq H P Q
  have hmem : t * (s : H) * t⁻¹ ∈ t • P := by
    change t * (s : H) * t⁻¹ ∈ MulAut.conj t • P.toSubgroup
    exact Subgroup.smul_mem_pointwise_smul (s : H) (MulAut.conj t) P.toSubgroup s.property.1
  rw [ht] at hmem
  have hker : t * (s : H) * t⁻¹ ∈ (galoisPart K E model.hom).ker := by
    change galoisPart K E model.hom (t * (s : H) * t⁻¹) = 1
    have hsone : galoisPart K E model.hom (s : H) = 1 := s.property.2
    rw [map_mul, map_mul, map_inv, hsone, mul_one, mul_inv_cancel]
  have hne : t * (s : H) * t⁻¹ ≠ 1 := by
    intro heq
    apply hsne
    have h := congrArg (fun x : H => t⁻¹ * x * t) heq
    simpa [mul_assoc] using h
  exact ⟨_, hmem, scalar_kernel_moves_nonzero K E model hfaithful _ hker hne w hw⟩

variable (beta : H →* GroupModel K E)

theorem galois_injective_on_of_inf_kernel_bot (P : Subgroup H)
    (hP : P ⊓ (galoisPart K E beta).ker = ⊥) :
    Function.Injective ((galoisPart K E beta).comp P.subtype) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  have hmem : (x : H) ∈ P ⊓ (galoisPart K E beta).ker := ⟨x.property, hx⟩
  rw [hP, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (Subtype.ext hmem)

theorem galois_image_card_of_inf_kernel_bot (P : Subgroup H)
    (hP : P ⊓ (galoisPart K E beta).ker = ⊥) :
    Nat.card (P.map (galoisPart K E beta)) = Nat.card P := by
  have e := MonoidHom.ofInjective (galois_injective_on_of_inf_kernel_bot K E beta P hP)
  have hc := (Nat.card_congr e.toEquiv).symm
  simpa only [MonoidHom.range_comp, Subgroup.range_subtype] using hc

/-- The nontrivial q-subgroup and its Galois image have exactly the same
positive q-power order. In particular q divides the extension degree. -/
theorem galois_image_positive_prime_power [Finite H] [Fintype K] [Finite E]
    {q : ℕ} (hq : q.Prime) (P : Subgroup H) (hP : IsPGroup q P) (hne : P ≠ ⊥)
    (hker : P ⊓ (galoisPart K E beta).ker = ⊥) :
    ∃ a : ℕ, 0 < a ∧ Nat.card P = q ^ a ∧
      Nat.card (P.map (galoisPart K E beta)) = q ^ a ∧ q ∣ Module.finrank K E := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := hP.exists_card_eq
  have hapos : 0 < a := by
    by_contra h
    have hazero : a = 0 := by omega
    apply hne
    apply Subgroup.card_eq_one.mp
    simpa only [hazero, pow_zero] using ha
  have himage := (galois_image_card_of_inf_kernel_bot K E beta P hker).trans ha
  refine ⟨a, hapos, ha, himage, ?_⟩
  rw [← FiniteFieldMultiplier.galois_card K E]
  apply dvd_trans _ (P.map (galoisPart K E beta)).card_subgroup_dvd_card
  rw [himage]
  exact dvd_pow_self q hapos.ne'

end Huppert.SemilinearScalarKernel
end File85

/- Huppert.PrimeFactor -/
section File86
/-!
# Elementary prime extraction for the prime-selection argument

These lemmas concern arbitrary natural numbers.  They require no enumeration
and make no assumptions about the desired multiplicative order.
-/

namespace Huppert

/-- A number larger than a prime and not divisible by its square has a different
prime divisor. -/
theorem exists_prime_ne_of_lt_of_not_sq_dvd {q d : ℕ}
    (hq : q.Prime) (hqd : q < d) (hsq : ¬ q ^ 2 ∣ d) :
    ∃ ell, ell.Prime ∧ ell ≠ q ∧ ell ∣ d := by
  by_cases hqdiv : q ∣ d
  · obtain ⟨k, hk⟩ := hqdiv
    have hk1 : k ≠ 1 := by
      intro heq
      subst k
      simp only [Nat.mul_one] at hk
      omega
    obtain ⟨ell, hell, hlk⟩ := Nat.exists_prime_and_dvd hk1
    have hkd : k ∣ d := ⟨q, by simpa [Nat.mul_comm] using hk⟩
    refine ⟨ell, hell, ?_, dvd_trans hlk hkd⟩
    intro heq
    subst ell
    apply hsq
    obtain ⟨a, ha⟩ := hlk
    refine ⟨a, ?_⟩
    calc
      d = q * k := hk
      _ = q * (q * a) := by rw [ha]
      _ = q ^ 2 * a := by simp [pow_two, Nat.mul_assoc]
  · have hd1 : d ≠ 1 := by
      have hq2 := hq.two_le
      omega
    obtain ⟨ell, hell, hld⟩ := Nat.exists_prime_and_dvd hd1
    refine ⟨ell, hell, ?_, hld⟩
    intro heq
    apply hqdiv
    simpa [heq] using hld

/-- A geometric sum with base greater than one and at least two terms strictly
exceeds its number of terms. -/
theorem lt_geometricSum {a q : ℕ} (ha : 1 < a) (hq : 1 < q) :
    q < ∑ i ∈ Finset.range q, a ^ i := by
  calc
    q = ∑ _ ∈ Finset.range q, (1 : ℕ) := by simp
    _ < ∑ i ∈ Finset.range q, a ^ i := by
      refine Finset.sum_lt_sum (fun i _ => one_le_pow₀ (Nat.le_of_lt ha)) ?_
      exact ⟨1, Finset.mem_range.mpr hq, by simpa using ha⟩

end Huppert
end File86

/- Huppert.PrimeSelection -/
section File87
/-!
# The prime-selection lemma

This file proves the arithmetic prime-selection lemma from the manuscript.
The argument uses a geometric sum and its congruence modulo the square of an
odd prime.  All witnesses are obtained symbolically; no primes are enumerated.
-/

namespace Huppert.PrimeSelection

open Finset

/-- An odd prime square never divides the corresponding geometric sum.
Fermat first forces the base to be one modulo the prime; the geometric-sum
congruence then makes its valuation exactly one. -/
theorem prime_sq_not_dvd_geometricSum {a q : ℕ} (hq : q.Prime)
    (hodd : Odd q) : ¬q ^ 2 ∣ ∑ i ∈ range q, a ^ i := by
  letI : Fact q.Prime := ⟨hq⟩
  intro hsq
  have hqd : q ∣ ∑ i ∈ range q, a ^ i :=
    dvd_trans (by simp [pow_two]) hsq
  have hsum : (∑ i ∈ range q, (a : ZMod q) ^ i) = 0 := by
    have hcast := (ZMod.natCast_eq_zero_iff (∑ i ∈ range q, a ^ i) q).2 hqd
    simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
  have haone : (a : ZMod q) = 1 := by
    have hgeom := geom_sum_mul (a : ZMod q) q
    rw [hsum, zero_mul, ZMod.pow_card] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hsub : (q : ℤ) ∣ (a : ℤ) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - 1) q).mp
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, haone, sub_self]
  obtain ⟨k, hk⟩ := hsub
  have ha : (a : ℤ) = 1 + (q : ℤ) * k := by omega
  have hcongr := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) k hodd
  rw [← ha] at hcongr
  have hdiff : (q : ℤ) ^ 2 ∣ (∑ i ∈ range q, (a : ℤ) ^ i) - q := by
    simpa only [one_pow, mul_one] using hcongr
  have hdiv : (q : ℤ) ^ 2 ∣ ∑ i ∈ range q, (a : ℤ) ^ i := by
    exact_mod_cast hsq
  have hqdiv : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    simpa only [sub_sub_cancel] using dvd_sub hdiv hdiff
  have hqdiv_nat : q ^ 2 ∣ q := by exact_mod_cast hqdiv
  have hle := Nat.le_of_dvd hq.pos hqdiv_nat
  have htwo := hq.two_le
  nlinarith

/-- A prime different from the exponent prime divides the geometric sum. -/
theorem exists_prime_ne_dvd_geometricSum {a q : ℕ} (ha : 1 < a)
    (hq : q.Prime) (hodd : Odd q) :
    ∃ ell, ell.Prime ∧ ell ≠ q ∧ ell ∣ ∑ i ∈ range q, a ^ i := by
  exact Huppert.exists_prime_ne_of_lt_of_not_sq_dvd hq
    (Huppert.lt_geometricSum ha hq.one_lt)
    (prime_sq_not_dvd_geometricSum hq hodd)

/-- The prime-selection conclusion for a positive exponent written as a successor.
The base need only exceed one; its primality is not needed. -/
theorem exists_odd_prime_orderOf_prime_pow_succ {r q n : ℕ}
    (hr : 1 < r) (hq : q.Prime) (hodd : Odd q) :
    ∃ ell, ell.Prime ∧ Odd ell ∧ orderOf (r : ZMod ell) = q ^ (n + 1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have ha : 1 < r ^ (q ^ n) := one_lt_pow' hr (pow_ne_zero _ hq.ne_zero)
  obtain ⟨ell, hell, hellne, helld⟩ := exists_prime_ne_dvd_geometricSum ha hq hodd
  letI : Fact ell.Prime := ⟨hell⟩
  have hsum : (∑ i ∈ range q, ((r ^ (q ^ n) : ℕ) : ZMod ell) ^ i) = 0 := by
    have hcast := (ZMod.natCast_eq_zero_iff
      (∑ i ∈ range q, (r ^ (q ^ n)) ^ i) ell).2 helld
    simpa only [Nat.cast_sum, Nat.cast_pow] using hcast
  have hne : ((r ^ (q ^ n) : ℕ) : ZMod ell) ≠ 1 := by
    intro h
    have hqzero : (q : ZMod ell) = 0 := by simpa only [h, one_pow,
      sum_const, card_range, nsmul_eq_mul, mul_one] using hsum
    have helldq : ell ∣ q := (ZMod.natCast_eq_zero_iff q ell).mp hqzero
    exact hellne ((hq.dvd_iff_eq hell.ne_one).mp helldq).symm
  have hpow : ((r ^ (q ^ n) : ℕ) : ZMod ell) ^ q = 1 := by
    have hgeom := geom_sum_mul ((r ^ (q ^ n) : ℕ) : ZMod ell) q
    rw [hsum, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hlow : (r : ZMod ell) ^ (q ^ n) ≠ 1 := by
    simpa only [Nat.cast_pow] using hne
  have hhigh : (r : ZMod ell) ^ (q ^ (n + 1)) = 1 := by
    rw [pow_succ, pow_mul]
    simpa only [Nat.cast_pow] using hpow
  have horder : orderOf (r : ZMod ell) = q ^ (n + 1) :=
    orderOf_eq_prime_pow hlow hhigh
  have hnzero : (r : ZMod ell) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ hq.ne_zero)] at hhigh
    exact zero_ne_one hhigh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hnzero
  rw [horder] at hdiv
  have helltwo : ell ≠ 2 := by
    intro ht
    have hone : q ^ (n + 1) = 1 := Nat.dvd_one.mp (by simpa [ht] using hdiv)
    have hlarge : 1 < q ^ (n + 1) := one_lt_pow' hq.one_lt (by omega)
    omega
  exact ⟨ell, hell, hell.odd_of_ne_two helltwo, horder⟩

/-- The manuscript's prime-selection lemma, in fact for every base greater than one. -/
theorem exists_odd_prime_orderOf_prime_pow {r q v : ℕ}
    (hr : 1 < r) (hq : q.Prime) (hodd : Odd q) (hv : 0 < v) :
    ∃ ell, ell.Prime ∧ Odd ell ∧ orderOf (r : ZMod ell) = q ^ v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  exact exists_odd_prime_orderOf_prime_pow_succ hr hq hodd

/-- Lemma 3.2 for a prime base. -/
theorem manuscript_prime_selection {r q v : ℕ}
    (hr : r.Prime) (hq : q.Prime) (hodd : Odd q) (hv : 0 < v) :
    ∃ ell, ell.Prime ∧ Odd ell ∧ orderOf (r : ZMod ell) = q ^ v :=
  exists_odd_prime_orderOf_prime_pow hr.one_lt hq hodd hv

end Huppert.PrimeSelection
end File87

/- Huppert.PrimeModuli -/
section File88
/-!
# Arithmetic of the moduli used in the linear-group argument

The multiplicative-order equation supplied by `PrimeSelection` forces the
modulus to exceed the order prime, detects its unique prime divisor, and gives
the required divisibility of the finite-field multiplicative-group order.
Different order primes give different, hence coprime, prime moduli.
-/

namespace Huppert.PrimeModuli

/-- An element of nonzero prime-power order is nonzero in the residue field. -/
theorem base_ne_zero {r q ell v : ℕ} (hq : q.Prime) (hell : ell.Prime)
    (horder : orderOf (r : ZMod ell) = q ^ v) : (r : ZMod ell) ≠ 0 := by
  letI : Fact ell.Prime := ⟨hell⟩
  have hpow : (r : ZMod ell) ^ (q ^ v) = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one _
  intro hz
  rw [hz, zero_pow (pow_ne_zero _ hq.ne_zero)] at hpow
  exact zero_ne_one hpow

/-- The base is relatively prime to the selected prime modulus. -/
theorem base_coprime_modulus {r q ell v : ℕ} (hq : q.Prime) (hell : ell.Prime)
    (horder : orderOf (r : ZMod ell) = q ^ v) : r.Coprime ell := by
  apply Nat.Coprime.symm
  apply hell.coprime_iff_not_dvd.mpr
  intro hd
  exact base_ne_zero hq hell horder ((ZMod.natCast_eq_zero_iff r ell).mpr hd)

/-- Lagrange's theorem in the residue field bounds the full prime-power order. -/
theorem prime_pow_dvd_modulus_sub_one {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime)
    (horder : orderOf (r : ZMod ell) = q ^ v) : q ^ v ∣ ell - 1 := by
  letI : Fact ell.Prime := ⟨hell⟩
  simpa only [horder] using
    ZMod.orderOf_dvd_card_sub_one (base_ne_zero hq hell horder)

/-- In particular, the order prime divides one less than the selected modulus. -/
theorem prime_dvd_modulus_sub_one {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) : q ∣ ell - 1 :=
  dvd_trans (dvd_pow_self q (Nat.ne_of_gt hv))
    (prime_pow_dvd_modulus_sub_one hq hell horder)

/-- The selected modulus strictly exceeds the order prime. -/
theorem prime_lt_modulus {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) : q < ell := by
  have helltwo := hell.two_le
  have hle := Nat.le_of_dvd (show 0 < ell - 1 by omega)
    (prime_dvd_modulus_sub_one hq hell hv horder)
  omega

/-- The order prime cannot equal its selected modulus. -/
theorem modulus_ne_prime {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) : ell ≠ q :=
  ne_of_gt (prime_lt_modulus hq hell hv horder)

/-- Positive prime-power order forces the selected prime modulus to be odd,
even when the order prime itself is two. -/
theorem modulus_odd {r q ell v : ℕ}
    (hq : q.Prime) (hell : ell.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) : Odd ell := by
  apply hell.odd_of_ne_two
  have hlt := prime_lt_modulus hq hell hv horder
  have hq2 := hq.two_le
  omega

/-- The order equation detects exactly which powers of the base are one. -/
theorem pow_eq_one_iff {r q ell v n : ℕ}
    (horder : orderOf (r : ZMod ell) = q ^ v) :
    (r : ZMod ell) ^ n = 1 ↔ q ^ v ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, horder]

/-- The selected modulus divides the integer finite-field multiplicative order
whenever the degree is divisible by the prescribed prime power. -/
theorem modulus_dvd_int_pow_sub_one {r q ell v n : ℕ}
    (horder : orderOf (r : ZMod ell) = q ^ v) (hn : q ^ v ∣ n) :
    (ell : ℤ) ∣ (r : ℤ) ^ n - 1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((r : ℤ) ^ n - 1) ell).mp
  have hp := (pow_eq_one_iff horder).mpr hn
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, hp,
    sub_self]

/-- The same divisibility with natural-number subtraction. -/
theorem modulus_dvd_pow_sub_one {r q ell v n : ℕ}
    (hq : q.Prime) (hell : ell.Prime)
    (horder : orderOf (r : ZMod ell) = q ^ v) (hn : q ^ v ∣ n) :
    ell ∣ r ^ n - 1 := by
  have hr : 1 ≤ r := by
    have hz := base_ne_zero hq hell horder
    by_contra h
    have hrzero : r = 0 := by omega
    exact hz (by simp [hrzero])
  apply (ZMod.natCast_eq_zero_iff (r ^ n - 1) ell).mp
  have hp := (pow_eq_one_iff horder).mpr hn
  rw [Nat.cast_sub (one_le_pow₀ hr), Nat.cast_pow, Nat.cast_one, hp, sub_self]

/-- The order prime is the unique prime divisor of the multiplicative order. -/
theorem prime_dvd_order_iff {r q ell v p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hv : 0 < v)
    (horder : orderOf (r : ZMod ell) = q ^ v) :
    p ∣ orderOf (r : ZMod ell) ↔ p = q := by
  rw [horder]
  constructor
  · exact Nat.prime_eq_prime_of_dvd_pow hp hq
  · intro h
    subst p
    exact dvd_pow_self q (Nat.ne_of_gt hv)

/-- Distinct primes occurring as the sole prime divisors of the two orders
force the residue moduli to be different. -/
theorem moduli_ne_of_primes_ne {r q s ell ell' v w : ℕ}
    (hq : q.Prime) (hs : s.Prime) (hv : 0 < v) (hqs : q ≠ s)
    (horder : orderOf (r : ZMod ell) = q ^ v)
    (horder' : orderOf (r : ZMod ell') = s ^ w) : ell ≠ ell' := by
  intro heq
  subst ell'
  have hpow : q ^ v = s ^ w := horder.symm.trans horder'
  have hdiv : q ∣ s ^ w := by
    rw [← hpow]
    exact dvd_pow_self q (Nat.ne_of_gt hv)
  exact hqs (Nat.prime_eq_prime_of_dvd_pow hq hs hdiv)

/-- Distinct order primes give coprime prime moduli. -/
theorem coprime_moduli {r q s ell ell' v w : ℕ}
    (hq : q.Prime) (hs : s.Prime) (hell : ell.Prime) (hell' : ell'.Prime)
    (hv : 0 < v) (hqs : q ≠ s)
    (horder : orderOf (r : ZMod ell) = q ^ v)
    (horder' : orderOf (r : ZMod ell') = s ^ w) : ell.Coprime ell' :=
  (Nat.coprime_primes hell hell').mpr
    (moduli_ne_of_primes_ne hq hs hv hqs horder horder')

/-- An indexed family of selected prime moduli is pairwise coprime whenever
the indexing primes are distinct.  No finite enumeration is used. -/
theorem pairwise_coprime_moduli {ι : Type*} {r : ℕ} {q ell v : ι → ℕ}
    (hq : ∀ i, (q i).Prime) (hell : ∀ i, (ell i).Prime)
    (hv : ∀ i, 0 < v i) (hinj : Function.Injective q)
    (horder : ∀ i, orderOf (r : ZMod (ell i)) = q i ^ v i) :
    Pairwise fun i j => (ell i).Coprime (ell j) := by
  intro i j hij
  exact coprime_moduli (hq i) (hq j) (hell i) (hell j) (hv i)
    (fun h => hij (hinj h)) (horder i) (horder j)

/-- The prime-selection theorem with its useful divisibility and size consequences. -/
theorem exists_prime_modulus {r q v n : ℕ}
    (hr : 1 < r) (hq : q.Prime) (hodd : Odd q) (hv : 0 < v)
    (hn : q ^ v ∣ n) :
    ∃ ell, ell.Prime ∧ Odd ell ∧ q < ell ∧ r.Coprime ell ∧
      orderOf (r : ZMod ell) = q ^ v ∧ ell ∣ r ^ n - 1 := by
  obtain ⟨ell, hell, hello, horder⟩ :=
    Huppert.PrimeSelection.exists_odd_prime_orderOf_prime_pow hr hq hodd hv
  exact ⟨ell, hell, hello, prime_lt_modulus hq hell hv horder,
    base_coprime_modulus hq hell horder, horder,
    modulus_dvd_pow_sub_one hq hell horder hn⟩

end Huppert.PrimeModuli
end File88

/- Huppert.SemilinearOddMultiplier -/
section File89
/-!
# Exact orders of the actual odd-prime residue multipliers

The multiplier here is the one constructed from Frobenius and the actual
semilinear model. On a q-subgroup disjoint from the scalar kernel, its image
has exactly the original subgroup order. It kills every subgroup of order
coprime to q. The final theorem chooses the required prime modulus from the
extension degree, without any finite-group enumeration.
-/

namespace Huppert.SemilinearOddMultiplier

open SemilinearAction SemilinearActionResidue

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {ell : ℕ} (hm : ell ∣ Nat.card E - 1)

theorem baseUnit_order {q v : ℕ}
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v) :
    orderOf (baseUnit K E hm) = q ^ v := by
  rw [← orderOf_units, baseUnit_val]
  exact horder

theorem galoisMultiplier_range_card {q v : ℕ}
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v) :
    Nat.card (galoisMultiplier K E hm).range = q ^ v := by
  exact (FiniteFieldMultiplier.multiplier_range_card K E
    (baseUnit K E hm) (baseUnit_order_dvd K E hm)).trans
      (baseUnit_order K E hm horder)

theorem galoisMultiplier_kernel_card {q v n0 : ℕ} (hq : q.Prime)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v) :
    Nat.card (galoisMultiplier K E hm).ker = n0 :=
  FiniteFieldMultiplier.multiplier_kernel_card K E
    (baseUnit K E hm) (baseUnit_order_dvd K E hm) hq hdegree
      (baseUnit_order K E hm horder)

variable {H : Type*} [Group H] (beta : H →* GroupModel K E)

/-- This is the image of the actual residue multiplier, not an unrelated
homomorphism with the same target. -/
theorem multiplier_image_card_eq_galois_image {q v n0 : ℕ} (hq : q.Prime)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (hcop : q.Coprime n0) (P : Subgroup H) (hP : IsPGroup q P) :
    Nat.card (P.map (multiplier K E hm beta)) =
      Nat.card (P.map (galoisPart K E beta)) := by
  have h := FiniteFieldMultiplier.multiplier_image_card_on_pgroup K E
    (baseUnit K E hm) (baseUnit_order_dvd K E hm) hq hdegree
      (baseUnit_order K E hm horder) hcop (P.map (galoisPart K E beta))
      (hP.map (galoisPart K E beta))
  change Nat.card ((P.map (galoisPart K E beta)).map
    (galoisMultiplier K E hm)) = _ at h
  simpa only [Subgroup.map_map, multiplier] using h

theorem multiplier_image_card_of_scalar_free {q v n0 : ℕ} (hq : q.Prime)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (hcop : q.Coprime n0) (P : Subgroup H) (hP : IsPGroup q P)
    (hker : P ⊓ (galoisPart K E beta).ker = ⊥) :
    Nat.card (P.map (multiplier K E hm beta)) = Nat.card P :=
  (multiplier_image_card_eq_galois_image K E hm beta hq hdegree horder hcop P hP).trans
    (SemilinearScalarKernel.galois_image_card_of_inf_kernel_bot K E beta P hker)

/-- Prime-to-q subgroups are killed by the actual local multiplier. -/
theorem coprime_subgroup_le_multiplier_kernel {q v : ℕ}
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v)
    (J : Subgroup H) (hcop : (Nat.card J).Coprime q) :
    J ≤ (multiplier K E hm beta).ker := by
  have hcopImage : (Nat.card (J.map (galoisPart K E beta))).Coprime q :=
    hcop.coprime_dvd_left (Subgroup.card_map_dvd J (galoisPart K E beta))
  have hkill := FiniteFieldMultiplier.coprime_subgroup_le_multiplier_kernel K E
    (baseUnit K E hm) (baseUnit_order_dvd K E hm)
      (baseUnit_order K E hm horder) (J.map (galoisPart K E beta)) hcopImage
  intro g hg
  exact hkill (Subgroup.mem_map.mpr ⟨g, hg, rfl⟩)

/-- Separate the full q-part of the true extension degree and select a
prime modulus that realizes exactly that multiplicative order. -/
theorem exists_modulus_of_odd_prime_dvd_degree {q : ℕ} (hq : q.Prime)
    (hodd : Odd q) (hqdegree : q ∣ Module.finrank K E) :
    ∃ v n0 ell : ℕ, 0 < v ∧ Module.finrank K E = q ^ v * n0 ∧
      q.Coprime n0 ∧ ell.Prime ∧ Odd ell ∧ q < ell ∧
      orderOf (Fintype.card K : ZMod ell) = q ^ v ∧ ell ∣ Nat.card E - 1 := by
  obtain ⟨v, n0, hnot, hdegree⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 0 < Module.finrank K E from Module.finrank_pos).ne' q hq.ne_one
  have hv : 0 < v := by
    by_contra h
    have hz : v = 0 := by omega
    have heq : Module.finrank K E = n0 := by simpa only [hz, pow_zero, one_mul] using hdegree
    exact hnot (heq ▸ hqdegree)
  have hdiv : q ^ v ∣ Module.finrank K E := ⟨n0, hdegree⟩
  have hbase : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨ell, hell, hello, hqlt, _, horder, hellDiv⟩ :=
    PrimeModuli.exists_prime_modulus hbase hq hodd hv hdiv
  have hcard : Nat.card E = Fintype.card K ^ Module.finrank K E := by
    classical
    letI : Fintype E := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]
  refine ⟨v, n0, ell, hv, hdegree, hq.coprime_iff_not_dvd.mpr hnot,
    hell, hello, hqlt, horder, ?_⟩
  rwa [hcard]

/-- A nontrivial scalar-free q-subgroup has a residue multiplier image of
exact positive q-power order, while every prime-to-q subgroup is killed. -/
theorem exists_multiplier_of_odd_scalar_free [Finite H] {q : ℕ}
    (hq : q.Prime) (hodd : Odd q) (P : Subgroup H) (hP : IsPGroup q P)
    (hne : P ≠ ⊥) (hker : P ⊓ (galoisPart K E beta).ker = ⊥) :
    ∃ ell : ℕ, ell.Prime ∧ Odd ell ∧ q < ell ∧
      ∃ hm : ell ∣ Nat.card E - 1, ∃ a : ℕ, 0 < a ∧ Nat.card P = q ^ a ∧
        Nat.card (P.map (multiplier K E hm beta)) = q ^ a ∧
        ∀ J : Subgroup H, (Nat.card J).Coprime q → J ≤ (multiplier K E hm beta).ker := by
  obtain ⟨a, ha, hcard, _, hqdegree⟩ :=
    SemilinearScalarKernel.galois_image_positive_prime_power K E beta hq P hP hne hker
  obtain ⟨v, n0, ell, _, hdegree, hcop, hell, hello, hqlt, horder, hm⟩ :=
    exists_modulus_of_odd_prime_dvd_degree K E hq hodd hqdegree
  refine ⟨ell, hell, hello, hqlt, hm, a, ha, hcard, ?_, ?_⟩
  · exact (multiplier_image_card_of_scalar_free K E hm beta hq hdegree horder
      hcop P hP hker).trans hcard
  · intro J hJ
    exact coprime_subgroup_le_multiplier_kernel K E hm beta horder J hJ

end Huppert.SemilinearOddMultiplier
end File89

/- Huppert.SemilinearImageMultiplier -/
section File90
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
end File90

/- Huppert.SemilinearBlockSylow -/
section File91
/-!
# The scalar/Galois alternative on the actual faithful block image

The subgroup is the actual image of an ambient Sylow subgroup on a block.
Its nontriviality is obtained from the checked global-to-block theorem.
The semilinear model is attached to the current faithful block image.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction

variable {K H W : Type*} [Field K] [Fintype K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} [Representation.IsIrreducible rho]
variable (E : Type*) [Field E] [Algebra K E] [Finite E]

/-- Either every local image Sylow moves every nonzero block vector, or
the selected nontrivial image Sylow embeds in the true Galois group with
its exact positive prime-power order. -/
theorem System.blockImageSylow_semilinear_dichotomy
    (S : System rho) {q : ℕ} (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule K W) = U)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) (U : S.blocks)
    (model : Model K E (RepresentationImage.representation
      (blockRepresentation rho (U : Submodule K W)))) :
    (∀ R : Sylow q (RepresentationImage.Image (blockRepresentation rho (U : Submodule K W))),
      ∀ u : (U : Submodule K W), u ≠ 0 → ∃ g : RepresentationImage.Image
        (blockRepresentation rho (U : Submodule K W)), g ∈ R ∧
          RepresentationImage.representation (blockRepresentation rho (U : Submodule K W)) g u ≠ u) ∨
    (∃ a : ℕ, 0 < a ∧
      Function.Injective ((galoisPart K E model.hom).comp
        (S.blockImageSylow hq Q hQ U).toSubgroup.subtype) ∧
      Nat.card (S.blockImageSylow hq Q hQ U).toSubgroup = q ^ a ∧
      Nat.card ((S.blockImageSylow hq Q hQ U).toSubgroup.map
        (galoisPart K E model.hom)) = q ^ a ∧ q ∣ Module.finrank K E) := by
  classical
  let R := S.blockImageSylow hq Q hQ U
  have hR : R.toSubgroup ≠ ⊥ := S.blockImageSylow_ne_bot hq Q hQ hnontrivial U
  by_cases hscalar : R.toSubgroup ⊓ (galoisPart K E model.hom).ker = ⊥
  · right
    obtain ⟨a, ha, hcard, himage, hdegree⟩ :=
      SemilinearScalarKernel.galois_image_positive_prime_power K E model.hom
        hq R.toSubgroup R.isPGroup' hR hscalar
    exact ⟨a, ha, SemilinearScalarKernel.galois_injective_on_of_inf_kernel_bot
      K E model.hom R.toSubgroup hscalar, hcard, himage, hdegree⟩
  · left
    intro R' u hu
    exact SemilinearScalarKernel.all_sylows_move_of_scalar_intersection K E model
      (RepresentationImage.faithful (blockRepresentation rho (U : Submodule K W)))
      hq R hscalar R' u hu

end Huppert.RepresentationBlocks
end File91

/- Huppert.SemilinearOddAffine -/
section File92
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
end File92

/- Huppert.SemilinearOddTarget -/
section File93
/-!
# Actual odd-prime statistic targets

The local scalar-free witness supplies the whole-group affine action.
The internal affine dichotomy then chooses one statistic target and proves
the exact Frobenius alternative for every actual vector realizing it.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates RepresentationImage
open LinearClassification

variable {K H W : Type*} [Field K] [Fintype K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} [Representation.IsIrreducible rho]
variable (S : System rho) (E : Type*) [Field E] [Algebra K E] [Finite E]
variable (U : S.blocks)
variable (model : Model K E (RepresentationImage.representation
  (blockRepresentation rho (U : Submodule K W))))
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- All the affine-image alternatives are internal; the only prescribed
data retained for the global vector construction are actual transporters
and one residue target. -/
theorem System.exists_odd_statistic_target {q v n0 ell : ℕ} (hq : q.Prime)
    (hodd : Odd q) (hell : ell.Prime) (hm : ell ∣ Nat.card E - 1)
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
    ∃ t : S.blocks → H, ∃ ht : ∀ B, t B • U = B,
      ∃ y : ZMod ell, ∀ w : fullSupport V hV S.permutes,
        blockStatistic V hV S.permutes U t ht f w = y →
        ¬ q ∣ (vectorStabilizer rho w.val).index →
        ∃ F : FrobeniusData H q, F.ell = ell ∧
          F.ell ∣ (vectorStabilizer rho w.val).index := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  let V := fun B : S.blocks => (B : Submodule K W)
  let hV := assemble_bijective V S.internal
  let f := S.blockResidue E U (model.ofImage K E) xi hxi hm
  obtain ⟨a, ha, t, ht, _htmem, _chi, phi, _hext, _hkill, _hmult,
    himage, _hequiv, _hsurj, hdiv⟩ :=
    S.exists_odd_affine_data E U model xi hxi hq hm hdegree horder hcop
      Y hY Q hQ hnontrivial hscalar
  obtain ⟨y, hy⟩ := AffineOrbitAlternative.exists_statistic_target hell hq hodd ha phi
    himage (blockStatistic V hV S.permutes U t ht f)
    (fun w => (vectorStabilizer rho w.val).index) hdiv
  exact ⟨t, ht, y, hy⟩

end Huppert.RepresentationBlocks
end File93

/- Huppert.SemilinearPrimePowerAffine -/
section File94
/-!
# Prime-power affine groups used in the semilinear colouring step

The units congruent to one modulo p inside ZMod (p^(k+1)) form a group of
order p^k. An actual affine subgroup with all multipliers in that group is
a p-group. In particular every affine subgroup over ZMod (2^(k+1)) is a
2-group. These are symbolic cardinality proofs, not enumerations.
-/

namespace Huppert.SemilinearPrimePowerAffine

open AffineDichotomy AffineSemidirect

variable (p k : ℕ) [Fact p.Prime]

/-- Reduction of units from the prime-power ring to its residue field. -/
def reduction : (ZMod (p ^ (k + 1)))ˣ →* (ZMod p)ˣ :=
  ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero k))

theorem reduction_surjective : Function.Surjective (reduction p k) := by
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.unitsMap_surjective _

/-- The principal-unit subgroup has precisely p^k elements. -/
theorem principalUnits_card : Nat.card (reduction p k).ker = p ^ k := by
  classical
  have hp : p.Prime := Fact.out
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hrange : (reduction p k).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (reduction_surjective p k)
  have hsource : Nat.card (ZMod (p ^ (k + 1)))ˣ = p ^ k * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  have htarget : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have h := (reduction p k).ker.index_mul_card
  rw [Subgroup.index_ker, hrange, Subgroup.card_top, htarget, hsource,
    mul_comm (p ^ k) (p - 1)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) h

theorem principalUnits_isPGroup : IsPGroup p (reduction p k).ker :=
  IsPGroup.of_card (principalUnits_card p k)

/-- The concrete affine permutations whose multipliers are one modulo p. -/
noncomputable def congruenceSubgroup : Subgroup (affineGroup (ZMod (p ^ (k + 1)))) :=
  (reduction p k).ker.comap (multiplier (R := ZMod (p ^ (k + 1))))

/-- The result applies to every actual affine subgroup, with its multiplier
condition expressed directly on its elements. -/
theorem isPGroup_of_multiplier_congruent_one
    (L : Subgroup (affineGroup (ZMod (p ^ (k + 1)))))
    (hL : ∀ a : L, reduction p k (multiplier (a : affineGroup (ZMod (p ^ (k + 1))))) = 1) :
    IsPGroup p L := by
  classical
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hle : (multiplierOn L).range ≤ (reduction p k).ker := by
    rintro d ⟨a, rfl⟩
    exact hL a
  have hmult : IsPGroup p (multiplierOn L).range :=
    (principalUnits_isPGroup p k).to_le hle
  obtain ⟨n, hn⟩ := hmult.exists_card_eq
  have hadd : Nat.card (Multiplicative (ZMod (p ^ (k + 1)))) = p ^ (k + 1) := by
    change Nat.card (ZMod (p ^ (k + 1))) = p ^ (k + 1)
    exact Nat.card_zmod _
  have hcard : Nat.card (AffineProduct L) = p ^ (k + 1 + n) := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hadd, hn]
    exact (pow_add p (k + 1) n).symm
  exact (IsPGroup.of_card hcard).of_injective (coordinates L) (coordinates_injective L)

theorem congruenceSubgroup_isPGroup : IsPGroup p (congruenceSubgroup p k) :=
  isPGroup_of_multiplier_congruent_one p k (congruenceSubgroup p k) fun a => a.property

/-- Every unit modulo 2 reduces to the identity, so no multiplier restriction
is needed for affine groups over a power of two. -/
theorem affine_two_power_isPGroup (k : ℕ)
    (L : Subgroup (affineGroup (ZMod (2 ^ (k + 1))))) : IsPGroup 2 L := by
  apply isPGroup_of_multiplier_congruent_one 2 k L
  intro a
  exact Subsingleton.elim _ _

end Huppert.SemilinearPrimePowerAffine
end File94

/- Huppert.SemilinearTwoArithmetic -/
section File95
/-!
# The maximal two-power factor detects the half-degree Frobenius

The argument is symbolic. If the maximal two-power dividing `r^(2*t)-1`
already divided `r^t-1`, the even factor `r^t+1` would supply one more
factor of two. No fields, groups, or residue classes are enumerated.
-/

namespace Huppert.SemilinearTwoArithmetic

/-- A nonzero even natural number has an actual maximal two-power
divisor, with positive exponent. -/
theorem exists_maximal_two_power (N : ℕ) (hN : N ≠ 0) (heven : 2 ∣ N) :
    ∃ k : ℕ, 2 ^ (k + 1) ∣ N ∧ ¬ 2 ^ (k + 2) ∣ N := by
  have hv : 1 ≤ padicValNat 2 N := one_le_padicValNat_of_dvd hN heven
  have hv1 : padicValNat 2 N - 1 + 1 = padicValNat 2 N :=
    Nat.sub_add_cancel hv
  have hv2 : padicValNat 2 N - 1 + 2 = padicValNat 2 N + 1 := by omega
  refine ⟨padicValNat 2 N - 1, ?_, ?_⟩
  · rw [hv1]
    exact (padicValNat_dvd_iff_le hN).mpr le_rfl
  · rw [hv2]
    exact pow_succ_padicValNat_not_dvd hN

/-- The half-power is not one modulo the full two-part. The maximality
hypothesis is the only arithmetic property of that two-part needed here. -/
theorem half_power_ne_one_of_maximal {r t k : ℕ} (hr : 1 ≤ r) (hodd : Odd r)
    (hmax : ¬ 2 ^ (k + 1) ∣ r ^ (2 * t) - 1) :
    (r : ZMod (2 ^ k)) ^ t ≠ 1 := by
  intro hcongr
  have hpos : 0 < r ^ t := pow_pos (by omega) t
  have hle : 1 ≤ r ^ t := by omega
  have hdiv : 2 ^ k ∣ r ^ t - 1 := by
    apply (ZMod.natCast_eq_zero_iff (r ^ t - 1) (2 ^ k)).mp
    rw [Nat.cast_sub hle, Nat.cast_one, Nat.cast_pow, hcongr, sub_self]
  have heven : 2 ∣ r ^ t + 1 := ((hodd.pow : Odd (r ^ t)).add_one).two_dvd
  have hsquare : (r ^ t - 1) * (r ^ t + 1) = r ^ (2 * t) - 1 := by
    rw [Nat.mul_comm 2 t, pow_mul, pow_two]
    have hsub := Nat.sub_add_cancel hle
    have hsq : 1 ≤ r ^ t * r ^ t := by nlinarith
    have hsubsq := Nat.sub_add_cancel hsq
    nlinarith
  apply hmax
  have hprod := Nat.mul_dvd_mul hdiv heven
  rwa [← pow_succ, hsquare] at hprod

end Huppert.SemilinearTwoArithmetic
end File95

/- Huppert.SemilinearTwoGalois -/
section File96
/-!
# The unique involution in the actual finite-field Galois group

Frobenius has order equal to the extension degree. The unique possible
element of order two is its half-degree power, and every subgroup of even
order contains that actual automorphism.
-/

namespace Huppert.SemilinearTwoGalois

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]

theorem half_frobenius_order (heven : 2 ∣ Module.finrank K E) :
    orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
      (Module.finrank K E / 2)) = 2 := by
  have hpos : orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K E) ≠ 0 := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact Module.finrank_pos.ne'
  have hdiv : 2 ∣ orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic K E) := by
    rwa [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  simpa only [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using
    orderOf_pow_orderOf_div hpos hdiv

/-- Uniqueness proved using the bounded exponent of an actual Frobenius
power; it does not assume a classification or enumerate automorphisms. -/
theorem eq_half_frobenius_of_order_two (s : Gal(E/K)) (hs : orderOf s = 2) :
    s = FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
      (Module.finrank K E / 2) := by
  obtain ⟨k, hk⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  change FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ (k : ℕ) = s at hk
  have hkpos : 0 < (k : ℕ) := by
    by_contra h
    have hkzero : (k : ℕ) = 0 := by omega
    rw [hkzero, pow_zero] at hk
    have hone : orderOf s = 1 := orderOf_eq_one_iff.mpr hk.symm
    omega
  have hsquare : s ^ 2 = 1 := by
    rw [← hs]
    exact pow_orderOf_eq_one s
  have hdiv : Module.finrank K E ∣ 2 * (k : ℕ) := by
    have hpow : FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
        (2 * (k : ℕ)) = 1 := by
      rw [Nat.mul_comm 2 (k : ℕ), pow_mul, hk]
      exact hsquare
    simpa only [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using
      orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨d, hd⟩ := hdiv
  have hdlt : d < 2 := by
    have hmul : Module.finrank K E * d < Module.finrank K E * 2 := by
      calc
        Module.finrank K E * d = 2 * (k : ℕ) := hd.symm
        _ < Module.finrank K E * 2 := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdne : d ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hd
    omega
  have hdone : d = 1 := by omega
  have hkhalf : (k : ℕ) = Module.finrank K E / 2 := by
    rw [hdone, mul_one] at hd
    omega
  rw [← hk, hkhalf]

theorem two_dvd_degree_of_even_subgroup (P : Subgroup Gal(E/K))
    (hP : 2 ∣ Nat.card P) : 2 ∣ Module.finrank K E := by
  rw [← FiniteFieldMultiplier.galois_card K E]
  exact dvd_trans hP P.card_subgroup_dvd_card

/-- Every even-order Galois subgroup contains the same concrete
half-degree Frobenius automorphism. -/
theorem half_frobenius_mem_of_even_subgroup (P : Subgroup Gal(E/K))
    (hP : 2 ∣ Nat.card P) :
    FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
      (Module.finrank K E / 2) ∈ P := by
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 hP
  have hs' : orderOf (s : Gal(E/K)) = 2 := (Subgroup.orderOf_coe s).trans hs
  rw [← eq_half_frobenius_of_order_two K E (s : Gal(E/K)) hs']
  exact s.property

end Huppert.SemilinearTwoGalois
end File96

/- Huppert.SemilinearTwoAction -/
section File97
/-!
# The two-primary residue action of an actual semilinear representation

An even-order Galois image contains the half-degree Frobenius. For an odd
base-field order that automorphism has nontrivial multiplier modulo the
maximal two-part of `|E|-1`. The actual affine image is a two-group, so every
Sylow two-subgroup maps onto that same image. A single residue is therefore
moved by every Sylow two-subgroup.
-/

namespace Huppert.SemilinearTwoAction

open SemilinearAction SemilinearActionResidue

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]

theorem field_card_eq_base_pow_degree :
    Nat.card E = Fintype.card K ^ Module.finrank K E := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]

theorem two_dvd_field_card_sub_one (hodd : Odd (Fintype.card K)) :
    2 ∣ Nat.card E - 1 := by
  have hfield : Odd (Nat.card E) := by
    rw [field_card_eq_base_pow_degree K E]
    exact hodd.pow
  obtain ⟨d, hd⟩ := hfield.exists_bit1
  rw [hd, Nat.add_sub_cancel]
  exact dvd_mul_right 2 d

theorem exists_maximal_residue_modulus (hodd : Odd (Fintype.card K)) :
    ∃ k : ℕ, 2 ^ (k + 1) ∣ Nat.card E - 1 ∧
      ¬ 2 ^ (k + 2) ∣ Nat.card E - 1 :=
  SemilinearTwoArithmetic.exists_maximal_two_power (Nat.card E - 1)
    (Nat.sub_pos_of_lt (Finite.one_lt_card (α := E))).ne'
    (two_dvd_field_card_sub_one K E hodd)

theorem half_frobenius_multiplier_ne_one (hodd : Odd (Fintype.card K))
    (heven : 2 ∣ Module.finrank K E) {k : ℕ}
    (hm : 2 ^ (k + 1) ∣ Nat.card E - 1)
    (hmax : ¬ 2 ^ (k + 2) ∣ Nat.card E - 1) :
    galoisMultiplier K E hm (FiniteField.frobeniusAlgEquivOfAlgebraic K E ^
      (Module.finrank K E / 2)) ≠ 1 := by
  intro h
  have hval := congrArg (fun u : (ZMod (2 ^ (k + 1)))ˣ =>
    (u : ZMod (2 ^ (k + 1)))) h
  rw [galoisMultiplier_frobenius_pow, Units.val_one] at hval
  obtain ⟨t, ht⟩ := heven
  have hhalf : Module.finrank K E / 2 = t := by omega
  rw [hhalf] at hval
  rw [field_card_eq_base_pow_degree K E, ht] at hmax
  exact SemilinearTwoArithmetic.half_power_ne_one_of_maximal
    (le_of_lt (Fintype.one_lt_card (α := K))) hodd hmax hval

variable {H : Type*} [Group H] (beta : H →* GroupModel K E)
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- The even Galois image supplies an actual group element with nontrivial
multiplier at the chosen maximal two-power modulus. -/
theorem exists_nontrivial_multiplier_on (hodd : Odd (Fintype.card K))
    {k : ℕ} (hm : 2 ^ (k + 1) ∣ Nat.card E - 1)
    (hmax : ¬ 2 ^ (k + 2) ∣ Nat.card E - 1)
    (P : Subgroup H) (hP : 2 ∣ Nat.card (P.map (galoisPart K E beta))) :
    ∃ g : H, g ∈ P ∧ multiplier K E hm beta g ≠ 1 := by
  have hmem := SemilinearTwoGalois.half_frobenius_mem_of_even_subgroup K E
    (P.map (galoisPart K E beta)) hP
  obtain ⟨g, hg, hgalois⟩ := Subgroup.mem_map.mp hmem
  refine ⟨g, hg, ?_⟩
  change galoisMultiplier K E hm ((galoisPart K E beta) g) ≠ 1
  rw [hgalois]
  exact half_frobenius_multiplier_ne_one K E hodd
    (SemilinearTwoGalois.two_dvd_degree_of_even_subgroup K E
      (P.map (galoisPart K E beta)) hP) hm hmax

theorem exists_moved_residue (hodd : Odd (Fintype.card K))
    {k : ℕ} (hm : 2 ^ (k + 1) ∣ Nat.card E - 1)
    (hmax : ¬ 2 ^ (k + 2) ∣ Nat.card E - 1)
    (P : Subgroup H) (hP : 2 ∣ Nat.card (P.map (galoisPart K E beta))) :
    ∃ y : ZMod (2 ^ (k + 1)), ∃ g : H, g ∈ P ∧
      (affineHom K E hm xi hxi beta g : Equiv.Perm _) y ≠ y := by
  classical
  obtain ⟨g, hg, hmult⟩ := exists_nontrivial_multiplier_on K E beta hodd hm hmax P hP
  have hne : affineHom K E hm xi hxi beta g ≠ 1 := by
    intro heq
    apply hmult
    rw [← affineHom_multiplier K E hm xi hxi beta g, heq, map_one]
  have hn : ¬ ∀ y : ZMod (2 ^ (k + 1)),
      (affineHom K E hm xi hxi beta g : Equiv.Perm _) y = y := by
    intro hall
    apply hne
    apply Subtype.ext
    apply Equiv.ext
    exact hall
  obtain ⟨y, hy⟩ := not_forall.mp hn
  exact ⟨y, g, hg, hy⟩

section Sylow

variable [Finite H]

/-- Every Sylow two-subgroup maps onto the complete actual two-group
image, even though the codomain of the homomorphism may be larger. -/
theorem sylow_map_eq_range_of_two_group {A : Type*} [Group A]
    (f : H →* A) (himage : IsPGroup 2 f.range) (P : Sylow 2 H) :
    P.toSubgroup.map f = f.range := by
  let Q : Sylow 2 f.range := P.mapSurjective f.rangeRestrict_surjective
  have htop : Q.toSubgroup = ⊤ :=
    (Q.is_maximal' (himage.to_subgroup ⊤) le_top).symm
  have hmap := congrArg (Subgroup.map f.range.subtype) htop
  change (P.toSubgroup.map f.rangeRestrict).map f.range.subtype =
    (⊤ : Subgroup f.range).map f.range.subtype at hmap
  simpa only [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype] using hmap

theorem exists_residue_moved_by_every_sylow (hodd : Odd (Fintype.card K))
    {k : ℕ} (hm : 2 ^ (k + 1) ∣ Nat.card E - 1)
    (hmax : ¬ 2 ^ (k + 2) ∣ Nat.card E - 1)
    (P : Subgroup H) (hP : 2 ∣ Nat.card (P.map (galoisPart K E beta))) :
    ∃ y : ZMod (2 ^ (k + 1)), ∀ Q : Sylow 2 H,
      ∃ g : H, g ∈ Q ∧ (affineHom K E hm xi hxi beta g : Equiv.Perm _) y ≠ y := by
  obtain ⟨y, g, _, hmove⟩ := exists_moved_residue K E beta xi hxi hodd hm hmax P hP
  refine ⟨y, ?_⟩
  intro Q
  let f := affineHom K E hm xi hxi beta
  have himage : IsPGroup 2 f.range :=
    SemilinearPrimePowerAffine.affine_two_power_isPGroup k f.range
  have hmem : f g ∈ Q.toSubgroup.map f := by
    rw [sylow_map_eq_range_of_two_group f himage Q]
    exact ⟨g, rfl⟩
  obtain ⟨gQ, hgQ, heq⟩ := Subgroup.mem_map.mp hmem
  refine ⟨gQ, hgQ, ?_⟩
  change (f gQ : Equiv.Perm _) y ≠ y
  rw [heq]
  exact hmove

variable {W : Type*} [AddCommGroup W] [Module K W] {rho : Representation K H W}

/-- A residue constraint on the current representation excludes every
Sylow two-subgroup from its vector stabilizer. The modulus and the residue
are produced by the proof, rather than supplied as a new assumption. -/
theorem exists_model_residue_excluding_every_sylow (model : Model K E rho)
    (hodd : Odd (Fintype.card K)) (P : Subgroup H)
    (hP : 2 ∣ Nat.card (P.map (galoisPart K E model.hom))) :
    ∃ k : ℕ, ∃ hm : 2 ^ (k + 1) ∣ Nat.card E - 1,
      ∃ y : ZMod (2 ^ (k + 1)), ∀ w : NonzeroVector W,
        model.residue K E xi hxi hm w = y → ∀ Q : Sylow 2 H,
          ∃ g : H, g ∈ Q ∧ rho g (w : W) ≠ (w : W) := by
  obtain ⟨k, hm, hmax⟩ := exists_maximal_residue_modulus K E hodd
  obtain ⟨y, hy⟩ := exists_residue_moved_by_every_sylow
    K E model.hom xi hxi hodd hm hmax P hP
  refine ⟨k, hm, y, ?_⟩
  intro w hw Q
  obtain ⟨g, hg, hmove⟩ := hy Q
  refine ⟨g, hg, ?_⟩
  intro hfixed
  have hvector : nonzeroAction K rho g w = w := Subtype.ext hfixed
  have heq := model_equivariance K E hm xi hxi model g w
  rw [hvector, hw] at heq
  exact hmove heq.symm

end Sylow

end Huppert.SemilinearTwoAction
end File97

/- Huppert.SemilinearTwoBlock -/
section File98
/-!
# A common two-primary residue on the actual base block

The semilinear model belongs to the faithful image of the actual block
representation. A nontrivial scalar-free image Sylow has even Galois
image. The proved two-primary residue theorem then supplies one residue
which excludes every image Sylow. Image elements are lifted back into
the original ambient Sylow subgroup, acting on the original block.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}

/-- A mover in the actual block image Sylow lifts to a mover in the
original ambient Sylow subgroup, on the same original block vector. -/
theorem System.exists_ambient_mover_of_blockImageSylow_mover
    (S : System rho) {q : ℕ} (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule K W) = U)
    (U : S.blocks) (u : (U : Submodule K W))
    (hmove : ∃ a : Image (blockRepresentation rho (U : Submodule K W)),
      a ∈ S.blockImageSylow hq Q hQ U ∧
        representation (blockRepresentation rho (U : Submodule K W)) a u ≠ u) :
    ∃ g ∈ Q, rho g (u : W) ≠ (u : W) := by
  obtain ⟨a, ha, hmove⟩ := hmove
  let B := blockRepresentation rho (U : Submodule K W)
  have hmap : a ∈ (Q.subtype (S.sylow_le_stabilizer hq Q hQ Q U)).toSubgroup.map
      (toImage B) := ha
  obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.mp hmap
  refine ⟨(g : H), hg, ?_⟩
  intro hfixed
  apply hmove
  rw [← hga]
  change B g u = u
  exact Subtype.ext hfixed

variable [Fintype K] (E : Type*) [Field E] [Algebra K E] [Finite E]

/-- One scalar-free nontrivial Sylow in the actual faithful block image
produces one residue excluding every ambient Sylow two-subgroup which
fixes all blocks. The final clause expresses the same result directly
on nonzero model-field coordinates of that original block. -/
theorem System.exists_two_block_residue_of_scalar_free_image
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
    (hodd : Odd (Fintype.card K))
    (P : Sylow 2 (Image (blockRepresentation rho (U : Submodule K W))))
    (hPne : P.toSubgroup ≠ ⊥)
    (hscalar : P.toSubgroup ⊓ (galoisPart K E model.hom).ker = ⊥) :
    ∃ k : ℕ, ∃ hm : 2 ^ (k + 1) ∣ Nat.card E - 1,
      ∃ y : ZMod (2 ^ (k + 1)),
        (∀ u : NonzeroVector (U : Submodule K W),
          model.residue K E xi hxi hm u = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
            ∃ g ∈ Q, rho g (u.val : W) ≠ (u.val : W)) ∧
        (∀ x : FiniteFieldCoordinates.NonzeroField (E := E),
          FiniteFieldCoordinates.fieldResidue xi hxi hm x = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
            ∃ g ∈ Q, rho g (model.coordinate x.val : W) ≠ (model.coordinate x.val : W)) := by
  obtain ⟨a, ha, _hcard, hGalois, _hdegree⟩ :=
    SemilinearScalarKernel.galois_image_positive_prime_power K E model.hom
      Nat.prime_two P.toSubgroup P.isPGroup' hPne hscalar
  have heven : 2 ∣ Nat.card (P.toSubgroup.map (galoisPart K E model.hom)) := by
    rw [hGalois]
    exact dvd_pow_self 2 ha.ne'
  obtain ⟨k, hm, y, hy⟩ := SemilinearTwoAction.exists_model_residue_excluding_every_sylow
    K E xi hxi model hodd P.toSubgroup heven
  have hactual : ∀ u : NonzeroVector (U : Submodule K W),
      model.residue K E xi hxi hm u = y → ∀ Q : Sylow 2 H,
        (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
        ∃ g ∈ Q, rho g (u.val : W) ≠ (u.val : W) := by
    intro u hu Q hQ
    exact S.exists_ambient_mover_of_blockImageSylow_mover Nat.prime_two Q hQ U u.val
      (hy u hu (S.blockImageSylow Nat.prime_two Q hQ U))
  refine ⟨k, hm, y, hactual, ?_⟩
  intro x hx Q hQ
  let u := (model.nonzeroCoordinate K E).symm x
  have hu : model.residue K E xi hxi hm u = y := by
    change FiniteFieldCoordinates.fieldResidue xi hxi hm
      ((model.nonzeroCoordinate K E) ((model.nonzeroCoordinate K E).symm x)) = y
    rw [Equiv.apply_symm_apply]
    exact hx
  exact hactual u hu Q hQ

variable [Representation.IsIrreducible rho]

/-- The preceding common residue is obtained from a scalar-free image
of an actual ambient Sylow with nontrivial action. Nontriviality of the
image is derived from irreducibility and the actual fixed block system. -/
theorem System.exists_two_block_residue_of_ambient_scalar_free
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
    (hodd : Odd (Fintype.card K)) (Q₀ : Sylow 2 H)
    (hQ₀ : ∀ g ∈ Q₀, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (hnontrivial : ∃ g ∈ Q₀, ∃ w : W, rho g w ≠ w)
    (hscalar : (S.blockImageSylow Nat.prime_two Q₀ hQ₀ U).toSubgroup ⊓
      (galoisPart K E model.hom).ker = ⊥) :
    ∃ k : ℕ, ∃ hm : 2 ^ (k + 1) ∣ Nat.card E - 1,
      ∃ y : ZMod (2 ^ (k + 1)),
        (∀ u : NonzeroVector (U : Submodule K W),
          model.residue K E xi hxi hm u = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
            ∃ g ∈ Q, rho g (u.val : W) ≠ (u.val : W)) ∧
        (∀ x : FiniteFieldCoordinates.NonzeroField (E := E),
          FiniteFieldCoordinates.fieldResidue xi hxi hm x = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V) →
            ∃ g ∈ Q, rho g (model.coordinate x.val : W) ≠ (model.coordinate x.val : W)) :=
  S.exists_two_block_residue_of_scalar_free_image E U model xi hxi hodd
    (S.blockImageSylow Nat.prime_two Q₀ hQ₀ U)
    (S.blockImageSylow_ne_bot Nat.prime_two Q₀ hQ₀ hnontrivial U) hscalar

end Huppert.RepresentationBlocks
end File98

/- Huppert.SemilinearScalarBlock -/
section File99
/-!
# Scalar intersection excludes every ambient Sylow

For any prime q, a nontrivial scalar intersection in one actual faithful
block-image Sylow makes every image Sylow move every nonzero block vector.
The actual block-image lifting theorem returns the mover to the original
ambient Sylow subgroup. This branch requires no residue constraint.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}
variable (E : Type*) [Field E] [Algebra K E]

/-- A scalar intersection in one image Sylow excludes every ambient
Sylow fixing the blocks from the stabilizer of every nonzero base vector. -/
theorem System.ambient_sylows_move_nonzero_of_image_scalar_intersection
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : q.Prime)
    (P : Sylow q (Image (blockRepresentation rho (U : Submodule K W))))
    (hscalar : P.toSubgroup ⊓ (galoisPart K E model.hom).ker ≠ ⊥)
    (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (u : (U : Submodule K W)) (hu : u ≠ 0) :
    ∃ g ∈ Q, rho g (u : W) ≠ (u : W) := by
  have hmove := SemilinearScalarKernel.all_sylows_move_of_scalar_intersection K E model
    (faithful (blockRepresentation rho (U : Submodule K W))) hq P hscalar
    (S.blockImageSylow hq Q hQ U) u hu
  exact S.exists_ambient_mover_of_blockImageSylow_mover hq Q hQ U u hmove

/-- The same unconditional movement conclusion on the actual field
coordinate chosen by the base-block semilinear model. -/
theorem System.ambient_sylows_move_coordinate_of_image_scalar_intersection
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : q.Prime)
    (P : Sylow q (Image (blockRepresentation rho (U : Submodule K W))))
    (hscalar : P.toSubgroup ⊓ (galoisPart K E model.hom).ker ≠ ⊥)
    (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (x : FiniteFieldCoordinates.NonzeroField (E := E)) :
    ∃ g ∈ Q, rho g (model.coordinate x.val : W) ≠ (model.coordinate x.val : W) :=
  S.ambient_sylows_move_nonzero_of_image_scalar_intersection E U model hq P hscalar Q hQ
    (model.coordinate x.val) (model.coordinate.map_ne_zero_iff.mpr x.property)

/-- An actual ambient source Sylow can be used for the scalar-intersection
test. The target may be any ambient Sylow fixing all the blocks. -/
theorem System.ambient_sylows_move_nonzero_of_ambient_scalar_intersection
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : q.Prime) (P : Sylow q H)
    (hP : ∀ g ∈ P, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (hscalar : (S.blockImageSylow hq P hP U).toSubgroup ⊓
      (galoisPart K E model.hom).ker ≠ ⊥)
    (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (u : (U : Submodule K W)) (hu : u ≠ 0) :
    ∃ g ∈ Q, rho g (u : W) ≠ (u : W) :=
  S.ambient_sylows_move_nonzero_of_image_scalar_intersection E U model hq
    (S.blockImageSylow hq P hP U) hscalar Q hQ u hu

end Huppert.RepresentationBlocks
end File99

/- Huppert.SemilinearRelevantPrimes -/
section File100
/-!
# Finite relevant primes for an arbitrary prescribed set

Only prime divisors of the finite ambient group order can have nontrivial
Sylow action. Filtering that symbolic finite set by tau and by existence
of an actual scalar-free Sylow witness supplies the finite family used
for simultaneous residue constraints. No group, subgroup, or orbit is
enumerated or evaluated.
-/

namespace Huppert.LinearClassification

/-- The relevant part of any set tau is bounded by the ambient order. -/
noncomputable def relevantPrimes (H : Type*) (tau : Set ℕ) : Finset ℕ := by
  classical
  exact (Nat.card H).primeFactors.filter (fun q => q ∈ tau)

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]

theorem mem_relevantPrimes (tau : Set ℕ) (q : ℕ) :
    q ∈ relevantPrimes H tau ↔ q ∈ tau ∧ q.Prime ∧ q ∣ Nat.card H := by
  classical
  rw [relevantPrimes, Finset.mem_filter,
    Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := H)).ne']
  tauto

omit [Fintype H] in
/-- Any nontrivial actual Sylow action forces the prime into the order
of the original acting group, independently of faithfulness. -/
theorem prime_dvd_card_of_nontrivial_sylow_action
    (rho : Representation K H W) {q : ℕ} (hq : q.Prime) (Q : Sylow q H)
    (hact : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) : q ∣ Nat.card H := by
  letI : Fact q.Prime := ⟨hq⟩
  have hQne : Q.toSubgroup ≠ ⊥ := by
    intro hbot
    obtain ⟨g, hg, w, hw⟩ := hact
    have hgone : g = 1 := Subgroup.mem_bot.mp (hbot ▸ hg)
    subst g
    apply hw
    rw [map_one]
    rfl
  have hd : q ∣ Nat.card Q := Q.isPGroup'.card_eq_or_dvd.resolve_left
    (fun h => hQne (Subgroup.card_eq_one.mp h))
  exact hd.trans Q.toSubgroup.card_subgroup_dvd_card

theorem mem_relevantPrimes_of_nontrivial_sylow_action
    (rho : Representation K H W) (tau : Set ℕ) {q : ℕ} (hqtau : q ∈ tau)
    (hq : q.Prime) (Q : Sylow q H)
    (hact : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) : q ∈ relevantPrimes H tau :=
  (mem_relevantPrimes tau q).mpr
    ⟨hqtau, hq, prime_dvd_card_of_nontrivial_sylow_action rho hq Q hact⟩

end Huppert.LinearClassification

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage LinearClassification

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}
variable (E : Type*) [Field E] [Algebra K E]

/-- A relevant scalar-free prime has an actual ambient Sylow witness;
the fixed-block and nontrivial-action conditions are recorded explicitly. -/
def System.ScalarFreeAmbientPrime (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (q : ℕ) : Prop :=
  ∃ hq : q.Prime, ∃ Q : Sylow q H,
    ∃ hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V,
      (∃ g ∈ Q, ∃ w : W, rho g w ≠ w) ∧
      (S.blockImageSylow hq Q hQ U).toSubgroup ⊓ (galoisPart K E model.hom).ker = ⊥

/-- A finite family of exactly the scalar-free relevant primes in tau. -/
noncomputable def System.scalarFreePrimes (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) : Finset ℕ := by
  classical
  exact (relevantPrimes H tau).filter (S.ScalarFreeAmbientPrime E U model)

theorem System.mem_scalarFreePrimes (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (q : ℕ) :
    q ∈ S.scalarFreePrimes E U model tau ↔
      q ∈ tau ∧ S.ScalarFreeAmbientPrime E U model q := by
  classical
  rw [System.scalarFreePrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hscalar⟩
    exact ⟨((mem_relevantPrimes tau q).mp hq).1, hscalar⟩
  · rintro ⟨hqtau, hscalar⟩
    obtain ⟨hq, Q, hQ, hact, hker⟩ := hscalar
    exact ⟨mem_relevantPrimes_of_nontrivial_sylow_action rho tau hqtau hq Q hact,
      hq, Q, hQ, hact, hker⟩

/-- A nontrivial Sylow fixing a nonzero base coordinate must be in the
scalar-free branch; the scalar-intersection branch was proved impossible. -/
theorem System.scalarFreeAmbientPrime_of_fixed_nonzero_coordinate
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (hact : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w)
    (u : (U : Submodule K W)) (hu : u ≠ 0)
    (hfixed : ∀ g ∈ Q, rho g (u : W) = (u : W)) :
    S.ScalarFreeAmbientPrime E U model q := by
  refine ⟨hq, Q, hQ, hact, ?_⟩
  by_contra hscalar
  obtain ⟨g, hg, hmove⟩ :=
    S.ambient_sylows_move_nonzero_of_ambient_scalar_intersection E U model hq Q hQ
      hscalar Q hQ u hu
  exact hmove (hfixed g hg)

/-- The odd-prime CRT family additionally removes the central prime b
and the separately handled prime two. -/
noncomputable def System.oddScalarFreePrimes (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) : Finset ℕ :=
  ((S.scalarFreePrimes E U model tau).erase b).erase 2

theorem System.mem_oddScalarFreePrimes (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b q : ℕ) :
    q ∈ S.oddScalarFreePrimes E U model tau b ↔
      q ≠ 2 ∧ q ≠ b ∧ q ∈ tau ∧ S.ScalarFreeAmbientPrime E U model q := by
  simp only [System.oddScalarFreePrimes, Finset.mem_erase,
    System.mem_scalarFreePrimes]

end Huppert.RepresentationBlocks
end File100

/- Huppert.SemilinearOptionalTwo -/
section File101
/-!
# The optional two-primary constraint from the actual hypotheses

If the prime two can occur in the scalar-free missing-prime case, the
original characteristic exclusion makes the base field odd and the
proved two-primary theorem gives a common excluding residue. Otherwise
modulus one gives a harmless constraint in the uniform CRT interface.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue RepresentationImage

variable {H W : Type*} [Group H] [Fintype H]
  [AddCommGroup W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable {rho : Representation (ZMod r) H W} [Representation.IsIrreducible rho]
variable (S : System rho) (E : Type*) [Field E] [Algebra (ZMod r) E] [Finite E]
variable (U : S.blocks)
variable (model : Model (ZMod r) E (RepresentationImage.representation
  (blockRepresentation rho (U : Submodule (ZMod r) W))))
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- The only inputs are the original characteristic exclusion and an
actual block model. No two-primary arithmetic condition is postulated. -/
theorem System.exists_optional_two_constraint (tau : Set ℕ) (hr : r ∉ tau) (b : ℕ) :
    ∃ k : ℕ, ∃ hm : 2 ^ k ∣ Nat.card E - 1, ∃ y : ZMod (2 ^ k),
      (k = 0 ∨ b ≠ 2) ∧
      (2 ∈ tau → b ≠ 2 → S.ScalarFreeAmbientPrime E U model 2 →
        ∀ u : NonzeroVector (U : Submodule (ZMod r) W),
          model.residue (ZMod r) E xi hxi hm u = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks,
              translate rho g (V : Submodule (ZMod r) W) = V) →
            ∃ g ∈ Q, rho g (u.val : W) ≠ (u.val : W)) := by
  classical
  by_cases hneed : 2 ∈ tau ∧ b ≠ 2 ∧ S.ScalarFreeAmbientPrime E U model 2
  · have hr2 : r ≠ 2 := fun h => hr (h ▸ hneed.1)
    have hodd : Odd (Fintype.card (ZMod r)) := by
      rw [ZMod.card]
      exact (Fact.out : r.Prime).odd_of_ne_two hr2
    obtain ⟨_hq, Q, hQ, hact, hscalar⟩ := hneed.2.2
    obtain ⟨k, hm, y, hy, _hyfield⟩ :=
      S.exists_two_block_residue_of_ambient_scalar_free E U model xi hxi hodd
        Q hQ hact hscalar
    exact ⟨k + 1, hm, y, Or.inr hneed.2.1, fun _ _ _ => hy⟩
  · refine ⟨0, by simp, 0, Or.inl rfl, ?_⟩
    intro h2 hb2 hscalar
    exact False.elim (hneed ⟨h2, hb2, hscalar⟩)

end Huppert.RepresentationBlocks
end File101

/- Huppert.SimultaneousResidues -/
section File102
/-!
# Simultaneous affine residue selection

The finite Chinese remainder theorem supplies one natural number realizing
all coordinates for pairwise coprime nonzero moduli.  Inverting each unit
multiplier gives the corresponding simultaneous assertion after independent
affine changes of coordinates.  The construction uses the general Chinese
remainder theorem and does not enumerate natural numbers or residue classes.
-/

namespace Huppert.SimultaneousResidues

variable {ι : Type*} [Fintype ι]

/-- A finite collection of residues has a simultaneous natural representative
smaller than the product of the pairwise coprime nonzero moduli. -/
theorem exists_nat_cast_eq_lt (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (target : (i : ι) → ZMod (m i)) :
    ∃ n : ℕ, n < ∏ i, m i ∧ ∀ i, (n : ZMod (m i)) = target i := by
  classical
  let a : ι → ℕ := fun i => (target i).val
  have hm' : ∀ i ∈ (Finset.univ : Finset ι), m i ≠ 0 := fun i _ => hm i
  have hc' : Set.Pairwise (↑(Finset.univ : Finset ι) : Set ι)
      (fun i j => Nat.Coprime (m i) (m j)) := by
    intro i _ j _ hij
    exact hc hij
  let n := Nat.chineseRemainderOfFinset a m Finset.univ hm' hc'
  refine ⟨(n : ℕ), ?_, ?_⟩
  · exact Nat.chineseRemainderOfFinset_lt_prod a m hm' hc'
  · intro i
    letI : NeZero (m i) := ⟨hm i⟩
    have hn := n.property i (Finset.mem_univ i)
    have heq : ((n : ℕ) : ZMod (m i)) = ((target i).val : ZMod (m i)) :=
      (ZMod.natCast_eq_natCast_iff (n : ℕ) (a i) (m i)).mpr hn
    exact heq.trans (ZMod.natCast_zmod_val (target i))

/-- Unbounded form of simultaneous residue selection. -/
theorem exists_nat_cast_eq (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (target : (i : ι) → ZMod (m i)) :
    ∃ n : ℕ, ∀ i, (n : ZMod (m i)) = target i := by
  obtain ⟨n, _, hn⟩ := exists_nat_cast_eq_lt m hm hc target
  exact ⟨n, hn⟩

/-- Unit affine coordinate changes preserve simultaneous selection, with the
same product bound for a chosen natural representative. -/
theorem exists_nat_affine_eq_lt (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ n : ℕ, n < ∏ i, m i ∧
      ∀ i, (a i : ZMod (m i)) * (n : ZMod (m i)) + b i = target i := by
  obtain ⟨n, hnlt, hn⟩ := exists_nat_cast_eq_lt m hm hc
    (fun i => (a i).inv * (target i - b i))
  refine ⟨n, hnlt, ?_⟩
  intro i
  rw [hn i, ← mul_assoc, (a i).val_inv, one_mul, sub_add_cancel]

/-- One natural number satisfies every prescribed unit affine residue
condition for pairwise coprime nonzero moduli. -/
theorem exists_nat_affine_eq (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ n : ℕ, ∀ i, (a i : ZMod (m i)) * (n : ZMod (m i)) + b i = target i := by
  obtain ⟨n, _, hn⟩ := exists_nat_affine_eq_lt m hm hc a b target
  exact ⟨n, hn⟩

/-- Integer form of simultaneous affine residue selection. -/
theorem exists_int_affine_eq (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ n : ℤ, ∀ i, (a i : ZMod (m i)) * (n : ZMod (m i)) + b i = target i := by
  obtain ⟨n, hn⟩ := exists_nat_affine_eq m hm hc a b target
  refine ⟨(n : ℤ), ?_⟩
  intro i
  simpa only [Int.cast_natCast] using hn i

end Huppert.SimultaneousResidues
end File102

/- Huppert.SemilinearModulusFamily -/
section File103
/-!
# One compatible family of the semilinear residue moduli

Each odd indexing prime divides the actual extension degree. The existing
arithmetic selection theorem supplies a modulus realizing its complete
prime-power part, and multiplicative orders prove that distinct indexing
primes give distinct coprime moduli. The color modulus may be any power of
the central prime. A two-power modulus is added only when its exponent is
zero or the central prime differs from two, exactly as in the manuscript.

The index type may be arbitrary for the selection; only the final CRT
assertion requires a Fintype. No finiteness assumption on tau is introduced.
-/

namespace Huppert.SemilinearModulusFamily

open scoped BigOperators

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
  {ι : Type*} (q : ι → ℕ)

/-- The actual selected moduli retain the full extension-degree and
multiplicative-order data required by the local residue multipliers. -/
structure SelectedModuli where
  v : ι → ℕ
  n0 : ι → ℕ
  ell : ι → ℕ
  v_pos : ∀ i, 0 < v i
  degree_eq : ∀ i, Module.finrank K E = q i ^ v i * n0 i
  cofactor_coprime : ∀ i, (q i).Coprime (n0 i)
  ell_prime : ∀ i, (ell i).Prime
  ell_odd : ∀ i, Odd (ell i)
  q_lt_ell : ∀ i, q i < ell i
  order_eq : ∀ i, orderOf (Fintype.card K : ZMod (ell i)) = q i ^ v i
  ell_dvd_card_sub_one : ∀ i, ell i ∣ Nat.card E - 1
  ell_injective : Function.Injective ell
  pairwise_coprime : Pairwise fun i j => (ell i).Coprime (ell j)

/-- Select all moduli from the proved theorem for the actual finite fields.
No search through residue fields, groups or field elements is performed. -/
noncomputable def selectModuli (hq : ∀ i, (q i).Prime) (hodd : ∀ i, Odd (q i))
    (hinj : Function.Injective q) (hdegree : ∀ i, q i ∣ Module.finrank K E) :
    SelectedModuli K E q := by
  classical
  choose v n0 ell hv hdeg hcop hell hello hqlt horder hdiv using
    (fun i => SemilinearOddMultiplier.exists_modulus_of_odd_prime_dvd_degree K E
      (hq i) (hodd i) (hdegree i))
  refine ⟨v, n0, ell, hv, hdeg, hcop, hell, hello, hqlt, horder, hdiv, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    exact PrimeModuli.moduli_ne_of_primes_ne (hq i) (hq j) (hv i)
      (fun he => hne (hinj he)) (horder i) (horder j) hij
  · exact PrimeModuli.pairwise_coprime_moduli hq hell hv hinj horder

section Combining

variable {K E q}
omit [Finite E]

/-- Add one distinguished modulus to an indexed family. -/
def prependModulus (d : ℕ) (m : ι → ℕ) : Option ι → ℕ
  | none => d
  | some i => m i

theorem prepend_pairwise_coprime (d : ℕ) (m : ι → ℕ)
    (hpair : Pairwise fun i j => (m i).Coprime (m j))
    (hd : ∀ i, d.Coprime (m i)) :
    Pairwise fun i j => (prependModulus d m i).Coprime (prependModulus d m j) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some j => exact hd j
  | some i =>
    cases j with
    | none => exact (hd i).symm
    | some j => exact hpair (fun he => hij (congrArg some he))

namespace SelectedModuli

/-- The color modulus is the full b-primary modulus b^c; c = 1 is allowed. -/
def colorModuli (S : SelectedModuli K E q) (b c : ℕ) : Option ι → ℕ :=
  prependModulus (b ^ c) S.ell

/-- The optional two-power is represented by modulus 1 when k = 0. -/
def colorTwoModuli (S : SelectedModuli K E q) (b c k : ℕ) : Option (Option ι) → ℕ :=
  prependModulus (2 ^ k) (S.colorModuli b c)

theorem colorModuli_pairwise_coprime (S : SelectedModuli K E q)
    (b c : ℕ) (hb : b.Prime) (hne : ∀ i, S.ell i ≠ b) :
    Pairwise fun i j => (S.colorModuli b c i).Coprime (S.colorModuli b c j) := by
  apply prepend_pairwise_coprime _ _ S.pairwise_coprime
  intro i
  have hc : b.Coprime (S.ell i) :=
    (Nat.coprime_primes hb (S.ell_prime i)).mpr (Ne.symm (hne i))
  simpa only [pow_one] using hc.pow c 1

theorem colorTwoModuli_pairwise_coprime (S : SelectedModuli K E q)
    (b c k : ℕ) (hb : b.Prime) (hne : ∀ i, S.ell i ≠ b)
    (hallowed : k = 0 ∨ b ≠ 2) :
    Pairwise fun i j => (S.colorTwoModuli b c k i).Coprime (S.colorTwoModuli b c k j) := by
  apply prepend_pairwise_coprime _ _ (S.colorModuli_pairwise_coprime b c hb hne)
  intro i
  cases i with
  | none =>
    rcases hallowed with hk | hb2
    · simp only [colorModuli, prependModulus, hk, pow_zero]
      exact Nat.coprime_one_left _
    · exact ((Nat.coprime_primes Nat.prime_two hb).mpr (Ne.symm hb2)).pow k c
  | some i =>
    simpa only [colorModuli, prependModulus, pow_one] using
      (S.ell_odd i).coprime_two_left.pow k 1

theorem colorModuli_nonzero (S : SelectedModuli K E q)
    (b c : ℕ) (hb : b.Prime) : ∀ i, S.colorModuli b c i ≠ 0 := by
  intro i
  cases i with
  | none => exact pow_ne_zero _ hb.ne_zero
  | some i => exact (S.ell_prime i).ne_zero

theorem colorModuli_dvd (S : SelectedModuli K E q) (b c : ℕ)
    (hbdiv : b ^ c ∣ Nat.card E - 1) : ∀ i, S.colorModuli b c i ∣ Nat.card E - 1 := by
  intro i
  cases i with
  | none => exact hbdiv
  | some i => exact S.ell_dvd_card_sub_one i

theorem colorTwoModuli_nonzero (S : SelectedModuli K E q)
    (b c k : ℕ) (hb : b.Prime) : ∀ i, S.colorTwoModuli b c k i ≠ 0 := by
  intro i
  cases i with
  | none => exact pow_ne_zero _ (by decide)
  | some i => exact S.colorModuli_nonzero b c hb i

theorem colorTwoModuli_dvd (S : SelectedModuli K E q) (b c k : ℕ)
    (hbdiv : b ^ c ∣ Nat.card E - 1) (h2div : 2 ^ k ∣ Nat.card E - 1) :
    ∀ i, S.colorTwoModuli b c k i ∣ Nat.card E - 1 := by
  intro i
  cases i with
  | none => exact h2div
  | some i => exact S.colorModuli_dvd b c hbdiv i

/-- These are exactly the three arithmetic premises of the already
proved CRT on actual transported block coordinates. -/
theorem colorTwoModuli_properties (S : SelectedModuli K E q)
    (b c k : ℕ) (hb : b.Prime) (hne : ∀ i, S.ell i ≠ b)
    (hallowed : k = 0 ∨ b ≠ 2)
    (hbdiv : b ^ c ∣ Nat.card E - 1) (h2div : 2 ^ k ∣ Nat.card E - 1) :
    (∀ i, S.colorTwoModuli b c k i ≠ 0) ∧
    (∀ i, S.colorTwoModuli b c k i ∣ Nat.card E - 1) ∧
    Pairwise (fun i j => (S.colorTwoModuli b c k i).Coprime (S.colorTwoModuli b c k j)) :=
  ⟨S.colorTwoModuli_nonzero b c k hb, S.colorTwoModuli_dvd b c k hbdiv h2div,
    S.colorTwoModuli_pairwise_coprime b c k hb hne hallowed⟩

/-- A direct CRT consequence for any finite chosen index type. The
upstream set tau need not be finite. -/
theorem exists_simultaneous_color_two_residues [Fintype ι]
    (S : SelectedModuli K E q) (b c k : ℕ) (hb : b.Prime)
    (hne : ∀ i, S.ell i ≠ b) (hallowed : k = 0 ∨ b ≠ 2)
    (target : (i : Option (Option ι)) → ZMod (S.colorTwoModuli b c k i)) :
    ∃ n : ℕ, n < ∏ i, S.colorTwoModuli b c k i ∧
      ∀ i, (n : ZMod (S.colorTwoModuli b c k i)) = target i :=
  SimultaneousResidues.exists_nat_cast_eq_lt (S.colorTwoModuli b c k)
    (S.colorTwoModuli_nonzero b c k hb)
    (S.colorTwoModuli_pairwise_coprime b c k hb hne hallowed) target

end SelectedModuli

end Combining

end Huppert.SemilinearModulusFamily
end File103

/- Huppert.SemilinearSelectedPrimes -/
section File104
/-!
# The actual odd-prime family and its selected moduli

All degree, primality, and oddness inputs to arithmetic selection are
derived from the actual scalar-free ambient Sylow witnesses. The index
type is a subtype of the proved finite relevant-prime set.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage SemilinearModulusFamily

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}
variable (E : Type*) [Field E] [Algebra K E]

theorem System.scalarFreeAmbientPrime_prime (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : S.ScalarFreeAmbientPrime E U model q) : q.Prime := by
  obtain ⟨hq, _⟩ := hq
  exact hq

theorem System.oddScalarFreePrime_prime (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) (i : S.oddScalarFreePrimes E U model tau b) : (i : ℕ).Prime :=
  S.scalarFreeAmbientPrime_prime E U model
    ((S.mem_oddScalarFreePrimes E U model tau b i).mp i.property).2.2.2

instance System.oddScalarFreePrime_fact (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) (i : S.oddScalarFreePrimes E U model tau b) :
    Fact (i : ℕ).Prime :=
  ⟨S.oddScalarFreePrime_prime E U model tau b i⟩

theorem System.oddScalarFreePrime_odd (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) (i : S.oddScalarFreePrimes E U model tau b) : Odd (i : ℕ) :=
  (S.oddScalarFreePrime_prime E U model tau b i).odd_of_ne_two
    ((S.mem_oddScalarFreePrimes E U model tau b i).mp i.property).1

variable [Fintype K] [Finite E] [Representation.IsIrreducible rho]

/-- The actual scalar-free image has positive q-power Galois order,
so its prime divides the degree of the actual model field. -/
theorem System.scalarFreeAmbientPrime_dvd_degree (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : S.ScalarFreeAmbientPrime E U model q) : q ∣ Module.finrank K E := by
  obtain ⟨hq, Q, hQ, hact, hscalar⟩ := hq
  obtain ⟨_, _, _, _, hdegree⟩ :=
    SemilinearScalarKernel.galois_image_positive_prime_power K E model.hom hq
      (S.blockImageSylow hq Q hQ U).toSubgroup (S.blockImageSylow hq Q hQ U).isPGroup'
      (S.blockImageSylow_ne_bot hq Q hQ hact U) hscalar
  exact hdegree

theorem System.oddScalarFreePrime_dvd_degree (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) (i : S.oddScalarFreePrimes E U model tau b) :
    (i : ℕ) ∣ Module.finrank K E :=
  S.scalarFreeAmbientPrime_dvd_degree E U model
    ((S.mem_oddScalarFreePrimes E U model tau b i).mp i.property).2.2.2

/-- One-line arithmetic selection for the complete actual odd-prime
family, with every input proved from its membership witnesses. -/
noncomputable def System.selectedOddModuli (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) :
    SelectedModuli K E (fun i : S.oddScalarFreePrimes E U model tau b => (i : ℕ)) :=
  selectModuli K E (fun i : S.oddScalarFreePrimes E U model tau b => (i : ℕ))
    (S.oddScalarFreePrime_prime E U model tau b)
    (S.oddScalarFreePrime_odd E U model tau b) Subtype.val_injective
    (S.oddScalarFreePrime_dvd_degree E U model tau b)

end Huppert.RepresentationBlocks
end File104

/- Huppert.SemilinearColorMultipliers -/
section File105
/-!
# Central prime-order scalars force trivial reduced multipliers

Reduction of a Galois multiplier is compatible with reduction of its
modulus. In a semilinear model of the current representation, a central
fixed-point-free element of prime order therefore forces every multiplier
to be one modulo that prime.
-/

namespace Huppert.SemilinearColorMultipliers

open SemilinearAction SemilinearActionResidue

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]

theorem galoisMultiplier_frobenius {m : ℕ} (hm : m ∣ Nat.card E - 1) :
    galoisMultiplier K E hm (FiniteField.frobeniusAlgEquivOfAlgebraic K E) =
      baseUnit K E hm :=
  FiniteFieldMultiplier.multiplier_frobenius K E _ _

theorem galoisMultiplier_reduction {d m : ℕ} (hd : d ∣ m)
    (hm : m ∣ Nat.card E - 1) :
    (ZMod.unitsMap hd).comp (galoisMultiplier K E hm) =
      galoisMultiplier K E (dvd_trans hd hm) := by
  apply (MonoidHom.eq_iff_eq_on_generator
    (FiniteFieldMultiplier.mem_zpowers_frobenius K E) _ _).mpr
  change ZMod.unitsMap hd (galoisMultiplier K E hm
    (FiniteField.frobeniusAlgEquivOfAlgebraic K E)) = _
  rw [galoisMultiplier_frobenius, galoisMultiplier_frobenius]
  apply Units.ext
  change (ZMod.castHom hd (ZMod d)) (baseUnit K E hm : ZMod m) = _
  rw [baseUnit_val, map_natCast, baseUnit_val]

variable {H W : Type*} [Group H] [Finite H] [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} (model : Model K E rho)
variable (z : H) (hz : (orderOf z).Prime)
variable (hfixed : ∀ w : W, rho z w = w → w = 0)
variable (hcentral : ∀ g : H, Commute g z)

include model hz hfixed hcentral

omit [Fintype K] [Finite E] in
theorem central_order_dvd_field_card_sub_one : orderOf z ∣ Nat.card E - 1 := by
  have hscalar := (model.central_prime_scalar K E z hz hfixed hcentral).2.1
  have horder : orderOf (coefficient K E model.hom z) = orderOf z := by
    rw [← orderOf_units]
    exact hscalar
  rw [← Nat.card_units E, ← horder]
  exact orderOf_dvd_natCard _

/-- The full Galois multiplier reduces to one modulo the central scalar's
prime order. The result is on the actual acting group of the model. -/
theorem multiplier_mod_central_order (hdiv : orderOf z ∣ Nat.card E - 1) (g : H) :
    multiplier K E hdiv model.hom g = 1 := by
  obtain ⟨_, hscalar, hinvariant⟩ := model.central_prime_scalar K E z hz hfixed hcentral
  let a := coefficient K E model.hom z
  have horder : orderOf a = orderOf z := by
    rw [← orderOf_units]
    exact hscalar
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective
    ((galoisPart K E model.hom) g)
  change FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ (k : ℕ) =
    (galoisPart K E model.hom) g at hk
  have hpow : a ^ (Fintype.card K ^ (k : ℕ)) = a ^ (1 : ℕ) := by
    apply Units.ext
    change (a : E) ^ (Fintype.card K ^ (k : ℕ)) = (a : E) ^ (1 : ℕ)
    rw [pow_one, ← FiniteFieldGaloisCoordinates.frobenius_pow_apply K E,
      hk]
    exact hinvariant g
  have hcongr : Fintype.card K ^ (k : ℕ) ≡ 1 [MOD orderOf z] := by
    rw [← horder]
    exact (pow_eq_pow_iff_modEq).mp hpow
  have hcast := (ZMod.natCast_eq_natCast_iff
    (Fintype.card K ^ (k : ℕ)) 1 (orderOf z)).mpr hcongr
  apply Units.ext
  change (galoisMultiplier K E hdiv ((galoisPart K E model.hom) g) : ZMod (orderOf z)) = 1
  rw [← hk, galoisMultiplier_frobenius_pow]
  simpa only [Nat.cast_pow, Nat.cast_one] using hcast

/-- The same constraint for a larger modulus divisible by the prime. -/
theorem reduced_multiplier_eq_one {m : ℕ} (hm : m ∣ Nat.card E - 1)
    (hb : orderOf z ∣ m) (g : H) :
    ZMod.unitsMap hb (multiplier K E hm model.hom g) = 1 := by
  have h := congrArg (fun f : Gal(E/K) →* (ZMod (orderOf z))ˣ =>
    f ((galoisPart K E model.hom) g)) (galoisMultiplier_reduction K E hb hm)
  change ZMod.unitsMap hb (multiplier K E hm model.hom g) =
    multiplier K E (dvd_trans hb hm) model.hom g at h
  exact h.trans (multiplier_mod_central_order K E model z hz hfixed hcentral _ g)

end Huppert.SemilinearColorMultipliers
end File105

/- Huppert.SemilinearSelectedPrimeSeparation -/
section File106
/-!
# Selected odd moduli differ from the actual central prime

The residue multiplier has positive q-power image on the selected
scalar-free subgroup. At the order of the actual central fixed-point-free
element every multiplier is one. These two proved facts exclude equality
of the selected modulus with that central prime.
-/

namespace Huppert.SemilinearAction

open SemilinearActionResidue RepresentationImage

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {H W : Type*} [Group H] [Finite H] [AddCommGroup W] [Module K W]

/-- Positive multiplier image and the central scalar constraint exclude
the central order as the chosen modulus for the actual source action. -/
theorem image_modulus_ne_central_order
    (rho : Representation K H W)
    (model : Model K E (RepresentationImage.representation rho))
    (z : H) (hz : (orderOf z).Prime)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hcentral : ∀ g : H, Commute g z)
    {q v n0 ell : ℕ} (hq : q.Prime) (hm : ell ∣ Nat.card E - 1)
    (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf (Fintype.card K : ZMod ell) = q ^ v) (hcop : q.Coprime n0)
    (P : Subgroup H) (hP : IsPGroup q P) (hne : P.map (toImage rho) ≠ ⊥)
    (hscalar : P.map (toImage rho) ⊓ (galoisPart K E model.hom).ker = ⊥) :
    ell ≠ orderOf z := by
  intro hell
  subst ell
  obtain ⟨a, ha, _himage, hmult⟩ := image_model_multiplier_positive_order K E rho model
    hq hm hdegree horder hcop P hP hne hscalar
  have hbot : P.map (multiplier K E hm (model.ofImage K E).hom) = ⊥ := by
    apply le_bot_iff.mp
    rintro g ⟨x, _hx, rfl⟩
    exact Subgroup.mem_bot.mpr
      (SemilinearColorMultipliers.multiplier_mod_central_order K E (model.ofImage K E)
        z hz hfixed hcentral hm x)
  rw [hbot, Subgroup.card_bot] at hmult
  have hd : q ∣ q ^ a := dvd_pow_self q ha.ne'
  rw [← hmult] at hd
  exact hq.not_dvd_one hd

end Huppert.SemilinearAction

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage SemilinearModulusFamily

variable {K H W : Type*} [Field K] [Fintype K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} [Representation.IsIrreducible rho]
variable (E : Type*) [Field E] [Algebra K E] [Finite E]

/-- Every member of the selected actual odd-prime family has modulus
different from the prime order of the original central element. -/
theorem System.selectedOddModuli_ne_central_prime
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (i : S.oddScalarFreePrimes E U model tau b) :
    (S.selectedOddModuli E U model tau b).ell i ≠ b := by
  let M := S.selectedOddModuli E U model tau b
  have hselected := ((S.mem_oddScalarFreePrimes E U model tau b i).mp i.property).2.2.2
  obtain ⟨hq, Q, hQ, hact, hscalar⟩ := hselected
  let B := blockRepresentation rho (U : Submodule K W)
  let P := Q.subtype (S.sylow_le_stabilizer hq Q hQ Q U)
  have hPne : P.toSubgroup.map (toImage B) ≠ ⊥ :=
    S.blockImageSylow_ne_bot hq Q hQ hact U
  let zB : stabilizer rho (U : Submodule K W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed U⟩
  have hzB : orderOf zB = b := by
    rw [← orderOf_injective (stabilizer rho (U : Submodule K W)).subtype
      Subtype.val_injective zB]
    exact hz
  have hcentralB : ∀ g : stabilizer rho (U : Submodule K W), Commute g zB := by
    intro g
    change g * zB = zB * g
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hcentral g
  have hfixedB : ∀ u : (U : Submodule K W), B zB u = u → u = 0 :=
    block_fixedPointFree rho U z zB.property hfixed
  have hne := image_modulus_ne_central_order K E B model zB (hzB.symm ▸ hb)
    hfixedB hcentralB hq (M.ell_dvd_card_sub_one i) (M.degree_eq i) (M.order_eq i)
    (M.cofactor_coprime i) P.toSubgroup P.isPGroup' hPne hscalar
  rw [hzB] at hne
  exact hne

end Huppert.RepresentationBlocks
end File106

/- Huppert.SemilinearSimultaneousChoice -/
section File107
/-!
# Simultaneous residues realized by actual field and block vectors

The finite CRT is used once per block. The chosen exponents are turned
into actual nonzero field elements through the multiplicative generator
equivalence and then into actual vectors by linear coordinates. This is
a symbolic construction, without computing a discrete logarithm or
enumerating residues.
-/

namespace Huppert.FiniteFieldCoordinates

variable {E : Type*} [Field E]
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- An actual field unit with the prescribed natural exponent coordinate. -/
noncomputable def unitWithExponent (n : ℕ) : Eˣ :=
  (exponentEquiv xi hxi).symm (Multiplicative.ofAdd (n : ZMod (Nat.card E - 1)))

theorem residue_unitWithExponent {m : ℕ} (hm : m ∣ Nat.card E - 1) (n : ℕ) :
    residue xi hxi hm (unitWithExponent xi hxi n) = (n : ZMod m) := by
  change (ZMod.castHom hm (ZMod m))
    (((exponentEquiv xi hxi) ((exponentEquiv xi hxi).symm
      (Multiplicative.ofAdd (n : ZMod (Nat.card E - 1))))).toAdd) = _
  rw [MulEquiv.apply_symm_apply]
  exact map_natCast (ZMod.castHom hm (ZMod m)) n

/-- One nonzero field element realizes every prescribed affine residue. -/
theorem exists_field_with_affine_residues {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hdiv : ∀ i, m i ∣ Nat.card E - 1)
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ x : NonzeroField (E := E), ∀ i,
      (a i : ZMod (m i)) * fieldResidue xi hxi (hdiv i) x + b i = target i := by
  obtain ⟨n, hn⟩ := SimultaneousResidues.exists_nat_affine_eq m hm hcop a b target
  let u := unitWithExponent xi hxi n
  refine ⟨⟨(u : E), Units.ne_zero u⟩, ?_⟩
  intro i
  have hu : Units.mk0 (u : E) (Units.ne_zero u) = u := Units.ext rfl
  change (a i : ZMod (m i)) * residue xi hxi (hdiv i)
    (Units.mk0 (u : E) (Units.ne_zero u)) + b i = target i
  rw [hu, residue_unitWithExponent]
  exact hn i

end Huppert.FiniteFieldCoordinates

namespace Huppert.SemilinearAction

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
variable {H W : Type*} [Group H] [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} (model : Model K E rho)
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- All finite pairwise-coprime prescriptions hold on one actual vector
of the current representation, after independent affine coordinate changes. -/
theorem Model.exists_vector_with_affine_residues {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hdiv : ∀ i, m i ∣ Nat.card E - 1)
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ w : NonzeroVector W, ∀ i,
      (a i : ZMod (m i)) * model.residue K E xi hxi (hdiv i) w + b i = target i := by
  obtain ⟨x, hx⟩ := FiniteFieldCoordinates.exists_field_with_affine_residues
    xi hxi m hm hdiv hcop a b target
  refine ⟨(model.nonzeroCoordinate K E).symm x, ?_⟩
  intro i
  simpa only [Model.residue, Equiv.apply_symm_apply] using hx i

end Huppert.SemilinearAction

namespace Huppert.BlockCoordinates

open SemilinearAction

variable {K E H W Ω : Type*} [Field K] [Field E] [Algebra K E]
  [Group H] [AddCommGroup W] [Module K W] [Fintype Ω] [DecidableEq Ω]
  [MulAction H Ω] [DistribMulAction H W]
variable (V : Ω → Submodule K W) (hV : Function.Bijective (assemble V))
variable (hperm : ∀ (g : H) (j : Ω) (w : W), w ∈ V j → g • w ∈ V (g • j))
variable (e : ∀ j, E ≃ₗ[K] V j)
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- The field residue of a nonzero coordinate in its actual block. -/
noncomputable def blockFieldResidue {m : ℕ} (hm : m ∣ Nat.card E - 1)
    (j : Ω) (u : NonzeroBlock V j) : ZMod m :=
  FiniteFieldCoordinates.fieldResidue xi hxi hm
    ⟨(e j).symm ⟨u.val, u.property.1⟩, by
      apply (e j).symm.map_ne_zero_iff.mpr
      intro h
      exact u.property.2 (congrArg Subtype.val h)⟩

omit [DecidableEq Ω] in
/-- The same ambient vector satisfies all affine residue prescriptions
on all blocks. The result lies in the actual internal direct sum. -/
theorem exists_fullSupport_with_affine_residues {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hdiv : ∀ i, m i ∣ Nat.card E - 1)
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → Ω → (ZMod (m i))ˣ)
    (b target : (i : ι) → Ω → ZMod (m i)) :
    ∃ w : fullSupport V hV hperm, ∀ i j,
      (a i j : ZMod (m i)) * blockFieldResidue V e xi hxi (hdiv i) j
        (nonzeroCoordinate V hperm hV w j) + b i j = target i j := by
  classical
  have hex (j : Ω) := FiniteFieldCoordinates.exists_field_with_affine_residues
    xi hxi m hm hdiv hcop (fun i => a i j) (fun i => b i j) (fun i => target i j)
  choose x hx using hex
  let u : ∀ j, V j := fun j => e j (x j).val
  let w : fullSupport V hV hperm := ⟨assemble V u, by
    intro j
    rw [coordinates_assemble]
    intro hz
    have hu : e j (x j).val = 0 := Subtype.ext hz
    exact (x j).property ((e j).map_eq_zero_iff.mp hu)⟩
  refine ⟨w, ?_⟩
  intro i j
  have hcoord : (nonzeroCoordinate V hperm hV w j).val = (e j (x j).val : W) := by
    change (coordinates V hV (assemble V u) j : W) = _
    rw [coordinates_assemble]
  have hr : blockFieldResidue V e xi hxi (hdiv i) j
      (nonzeroCoordinate V hperm hV w j) =
      FiniteFieldCoordinates.fieldResidue xi hxi (hdiv i) (x j) := by
    unfold blockFieldResidue
    congr 1
    apply Subtype.ext
    have heq : (⟨(nonzeroCoordinate V hperm hV w j).val,
        (nonzeroCoordinate V hperm hV w j).property.1⟩ : V j) = e j (x j).val :=
      Subtype.ext hcoord
    exact (congrArg (e j).symm heq).trans ((e j).symm_apply_apply (x j).val)
  rw [hr]
  exact hx j i

end Huppert.BlockCoordinates
end File107

/- Huppert.SemilinearBlockTransitions -/
section File108
/-!
# Semilinear transitions between actual transported block coordinates

Every coordinate map is the fixed base model followed by the action of
an actual group transporter. A group element between two blocks therefore
acts in these coordinates through the actual base stabilizer element
`e⁻¹ * g * d`. The residue change is the corresponding unit affine map.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)
variable (U0 U V : Submodule k W) (d e g : H)
variable (hd : translate rho d U0 = U) (he : translate rho e U0 = V)
variable (hg : translate rho g U = V)

/-- The actual base-stabilizer element associated to two transporters
and a group element mapping their target blocks. -/
def modelTransition : stabilizer rho U0 :=
  ⟨e⁻¹ * g * d, by
    change translate rho (e⁻¹ * g * d) U0 = U0
    rw [translate_mul, translate_mul, hd, hg]
    exact inverse_translates_block rho U0 V e he⟩

@[simp] theorem modelTransition_val :
    (modelTransition rho U0 U V d e g hd he hg : H) = e⁻¹ * g * d := rfl

variable (E : Type*) [Field E] [Algebra k E]
variable (model : Model k E (blockRepresentation rho U0))

/-- Coordinates on the target block are obtained from the fixed base
model using the original representation's actual transporter. -/
def transportedFieldCoordinate : E ≃ₗ[k] U :=
  model.coordinate.trans (blockLinearEquiv rho U0 U d hd)

/-- The original group action intertwines the two transported field
coordinates with the model image of the actual transition element. -/
theorem transportedFieldCoordinate_intertwines (x : E) :
    blockLinearEquiv rho U V g hg
      (transportedFieldCoordinate rho U0 U d hd E model x) =
    transportedFieldCoordinate rho U0 V e he E model
      (linearAction k E (model.hom (modelTransition rho U0 U V d e g hd he hg)) x) := by
  have hbase := congrArg (fun u : U0 => (u : W))
    (model.intertwine (modelTransition rho U0 U V d e g hd he hg) x)
  change rho (e⁻¹ * g * d) (model.coordinate x : W) =
    (model.coordinate (linearAction k E
      (model.hom (modelTransition rho U0 U V d e g hd he hg)) x) : W) at hbase
  apply Subtype.ext
  change rho g (rho d (model.coordinate x : W)) =
    rho e (model.coordinate (linearAction k E
      (model.hom (modelTransition rho U0 U V d e g hd he hg)) x) : W)
  rw [← hbase]
  change (rho g * rho d) (model.coordinate x : W) =
    (rho e * rho (e⁻¹ * g * d)) (model.coordinate x : W)
  rw [← map_mul, ← map_mul]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The coordinate of an arbitrary actual block vector transforms by
the same semilinear element. -/
theorem transportedFieldCoordinate_action (u : U) :
    (transportedFieldCoordinate rho U0 V e he E model).symm
      (blockLinearEquiv rho U V g hg u) =
    linearAction k E (model.hom (modelTransition rho U0 U V d e g hd he hg))
      ((transportedFieldCoordinate rho U0 U d hd E model).symm u) := by
  have h := transportedFieldCoordinate_intertwines rho U0 U V d e g hd he hg E model
    ((transportedFieldCoordinate rho U0 U d hd E model).symm u)
  rw [LinearEquiv.apply_symm_apply] at h
  exact (congrArg (transportedFieldCoordinate rho U0 V e he E model).symm h).trans
    ((transportedFieldCoordinate rho U0 V e he E model).symm_apply_apply _)

variable {rho} (S : System rho) (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))

/-- A coherent family of actual field coordinates from one fixed model. -/
def System.fieldCoordinates (B : S.blocks) : E ≃ₗ[k] (B : Submodule k W) :=
  transportedFieldCoordinate rho (B0 : Submodule k W) (B : Submodule k W)
    (t B) (ht B) E base

/-- The transition is evaluated in the original base-block stabilizer. -/
def System.semilinearTransition (g : H) (B : S.blocks) : stabilizer rho (B0 : Submodule k W) := by
  letI := S.indexAction
  exact modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
    ((g • B : S.blocks) : Submodule k W) (t B) (t (g • B)) g (ht B) (ht (g • B)) rfl

theorem System.semilinearTransition_val :
    letI := S.indexAction
    ∀ (g : H) (B : S.blocks),
      (S.semilinearTransition B0 t ht g B : H) = (t (g • B))⁻¹ * g * t B := by
  intro g B
  rfl

/-- The nonzero field element corresponding to an actual nonzero block vector. -/
def System.fieldVector (B : S.blocks)
    (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B) :
    FiniteFieldCoordinates.NonzeroField (E := E) :=
  ⟨(S.fieldCoordinates E B0 base t ht B).symm ⟨u.val, u.property.1⟩, by
    apply (S.fieldCoordinates E B0 base t ht B).symm.map_ne_zero_iff.mpr
    intro h
    exact u.property.2 (congrArg Subtype.val h)⟩

/-- Cross-block transport becomes the actual semilinear transition on
the field coordinates; the equality includes the nonzero domains. -/
theorem System.fieldVector_transport :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : H) (B : S.blocks)
      (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B),
    S.fieldVector E B0 base t ht (g • B)
      (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u) =
    FiniteFieldCoordinates.semilinearImage
      (coefficient k E base.hom (S.semilinearTransition B0 t ht g B))
      ((galoisPart k E base.hom) (S.semilinearTransition B0 t ht g B)).toRingEquiv
      (S.fieldVector E B0 base t ht B u) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro g B u
  apply Subtype.ext
  change (S.fieldCoordinates E B0 base t ht (g • B)).symm
    (blockLinearEquiv rho (B : Submodule k W) ((g • B : S.blocks) : Submodule k W) g rfl
      ⟨u.val, u.property.1⟩) =
    linearAction k E (base.hom (S.semilinearTransition B0 t ht g B))
      ((S.fieldCoordinates E B0 base t ht B).symm ⟨u.val, u.property.1⟩)
  exact transportedFieldCoordinate_action rho (B0 : Submodule k W)
    (B : Submodule k W) ((g • B : S.blocks) : Submodule k W)
    (t B) (t (g • B)) g (ht B) (ht (g • B)) rfl E base ⟨u.val, u.property.1⟩

variable [Fintype k] [Finite E]
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- The cross-block affine law uses the actual unit multiplier and
coefficient translation, in the coordinates consumed by the checked CRT. -/
theorem System.blockFieldResidue_transport :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : H) (B : S.blocks)
      (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B),
    blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm (g • B)
      (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u) =
    (multiplier k E hm base.hom (S.semilinearTransition B0 t ht g B) : ZMod m) *
      blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B u +
      translation k E hm xi hxi base.hom (S.semilinearTransition B0 t ht g B) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro g B u
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (S.fieldVector E B0 base t ht (g • B)
      (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u)) = _
  rw [S.fieldVector_transport E B0 base t ht g B u]
  exact fieldResidue_galois k E hm xi hxi
    ((galoisPart k E base.hom) (S.semilinearTransition B0 t ht g B))
    (coefficient k E base.hom (S.semilinearTransition B0 t ht g B))
    (S.fieldVector E B0 base t ht B u)

end Huppert.RepresentationBlocks
end File108

/- Huppert.SemilinearBlockPullback -/
section File109
/-!
# Actual block pullbacks and changes of transporter coordinates

The affine parameters below are evaluations of the fixed base model on
explicit elements of its actual stabilizer. In particular, changing a
transporter never introduces a freely chosen affine map.
-/

namespace Huppert.SemilinearAction

variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

def nonzeroLinearEquiv (e : U ≃ₗ[k] V) : NonzeroVector U ≃ NonzeroVector V where
  toFun u := ⟨e u.val, e.map_ne_zero_iff.mpr u.property⟩
  invFun v := ⟨e.symm v.val, e.symm.map_ne_zero_iff.mpr v.property⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)

end Huppert.SemilinearAction

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)

/-- The actual punctured-block equivalence from a specified transporter,
with both source and target fixed explicitly. -/
def System.nonzeroMove (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W)) :
    NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B ≃
      NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) C :=
  (nonzeroVectorEquiv (fun D : S.blocks => (D : Submodule k W)) B).symm.trans
    ((nonzeroLinearEquiv (blockLinearEquiv rho (B : Submodule k W)
      (C : Submodule k W) g hg)).trans
        (nonzeroVectorEquiv (fun D : S.blocks => (D : Submodule k W)) C))

@[simp] theorem System.nonzeroMove_val (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    (S.nonzeroMove B C g hg u).val = rho g u.val := rfl

@[simp] theorem System.nonzeroMove_symm_val (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) C) :
    ((S.nonzeroMove B C g hg).symm u).val = rho g⁻¹ u.val := rfl

theorem System.nonzeroMove_symm_apply (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) C) :
    (S.nonzeroMove B C g hg).symm u =
      S.nonzeroMove C B g⁻¹
        (inverse_translates_block rho (B : Submodule k W) (C : Submodule k W) g hg) u :=
  Subtype.ext rfl

variable (E : Type*) [Field E] [Algebra k E] (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))

/-- The same transition law when the target block is named independently,
which is convenient for orbit representatives and pullbacks. -/
theorem System.fieldVector_nonzeroMove (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    S.fieldVector E B0 base t ht C (S.nonzeroMove B C g hg u) =
      FiniteFieldCoordinates.semilinearImage
        (coefficient k E base.hom
          (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
            (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg))
        ((galoisPart k E base.hom)
          (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
            (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg)).toRingEquiv
        (S.fieldVector E B0 base t ht B u) := by
  apply Subtype.ext
  change (S.fieldCoordinates E B0 base t ht C).symm
      (blockLinearEquiv rho (B : Submodule k W) (C : Submodule k W) g hg
        ⟨u.val, u.property.1⟩) =
    linearAction k E (base.hom
      (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
        (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg))
      ((S.fieldCoordinates E B0 base t ht B).symm ⟨u.val, u.property.1⟩)
  exact transportedFieldCoordinate_action rho (B0 : Submodule k W)
    (B : Submodule k W) (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg E base
      ⟨u.val, u.property.1⟩

variable (t' : S.blocks → H)
variable (ht' : ∀ B, translate rho (t' B) (B0 : Submodule k W) = (B : Submodule k W))

/-- The actual base-stabilizer element changing the old coordinate to
the new coordinate on one fixed target block. -/
def System.coordinateChange (B : S.blocks) : stabilizer rho (B0 : Submodule k W) :=
  modelTransition rho (B0 : Submodule k W) (B : Submodule k W) (B : Submodule k W)
    (t B) (t' B) 1 (ht B) (ht' B) (translate_one rho (B : Submodule k W))

theorem System.coordinateChange_val (B : S.blocks) :
    (S.coordinateChange B0 t ht t' ht' B : H) = (t' B)⁻¹ * t B := by
  change (t' B)⁻¹ * 1 * t B = _
  rw [mul_one]

/-- Two actual transporter families differ by the fixed model's
semilinear action of their actual coordinate-change element. -/
theorem System.fieldVector_coordinateChange (B : S.blocks)
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    S.fieldVector E B0 base t' ht' B u =
      FiniteFieldCoordinates.semilinearImage
        (coefficient k E base.hom (S.coordinateChange B0 t ht t' ht' B))
        ((galoisPart k E base.hom) (S.coordinateChange B0 t ht t' ht' B)).toRingEquiv
        (S.fieldVector E B0 base t ht B u) := by
  apply Subtype.ext
  have h := transportedFieldCoordinate_action rho (B0 : Submodule k W)
    (B : Submodule k W) (B : Submodule k W) (t B) (t' B) 1
      (ht B) (ht' B) (translate_one rho (B : Submodule k W)) E base
      (⟨u.val, u.property.1⟩ : (B : Submodule k W))
  have hone : blockLinearEquiv rho (B : Submodule k W) (B : Submodule k W) 1
      (translate_one rho (B : Submodule k W)) ⟨u.val, u.property.1⟩ =
        (⟨u.val, u.property.1⟩ : (B : Submodule k W)) := by
    apply Subtype.ext
    change rho 1 u.val = u.val
    rw [map_one]
    rfl
  rw [hone] at h
  exact h

variable [Fintype k] [Finite E]
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

theorem System.blockFieldResidue_nonzeroMove (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm C (S.nonzeroMove B C g hg u) =
    (multiplier k E hm base.hom
      (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
        (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg) : ZMod m) *
      blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B u +
      translation k E hm xi hxi base.hom
        (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
          (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg) := by
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (S.fieldVector E B0 base t ht C (S.nonzeroMove B C g hg u)) = _
  rw [S.fieldVector_nonzeroMove E B0 base t ht B C g hg u]
  exact fieldResidue_galois k E hm xi hxi _ _ _

/-- Coordinate changes give actual units and actual translations in
the finite residue ring, ready for simultaneous CRT prescriptions. -/
theorem System.blockFieldResidue_coordinateChange (B : S.blocks)
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
      (S.fieldCoordinates E B0 base t' ht') xi hxi hm B u =
    (multiplier k E hm base.hom (S.coordinateChange B0 t ht t' ht' B) : ZMod m) *
      blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B u +
      translation k E hm xi hxi base.hom (S.coordinateChange B0 t ht t' ht' B) := by
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (S.fieldVector E B0 base t' ht' B u) = _
  rw [S.fieldVector_coordinateChange E B0 base t ht t' ht' B u]
  exact fieldResidue_galois k E hm xi hxi _ _ _

end Huppert.RepresentationBlocks
end File109

/- Huppert.SemilinearTransportedResidues -/
section File110
/-!
# Simultaneous residues for actual transporter families

All affine parameters in the CRT are calculated from actual transporter
changes of one fixed semilinear model. This realizes on one actual vector
the local residue conditions coming from different subgroup transports.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Fintype k] [Group H]
  [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)
variable (E : Type*) [Field E] [Algebra k E] [Finite E] (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)

include t ht

/-- Prescriptions in any finite family of actual transported field
coordinates hold simultaneously on one full-support ambient vector. -/
theorem System.exists_fullSupport_for_transporter_residues
    {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hdiv : ∀ i, m i ∣ Nat.card E - 1)
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (s : ι → S.blocks → H)
    (hs : ∀ i B, translate rho (s i B) (B0 : Submodule k W) = (B : Submodule k W))
    (target : (i : ι) → S.blocks → ZMod (m i)) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule k W)
    let hV := assemble_bijective V S.internal
    ∃ w : fullSupport V hV S.permutes, ∀ i B,
      blockFieldResidue V (S.fieldCoordinates E B0 base (s i) (hs i))
        xi hxi (hdiv i) B (nonzeroCoordinate V S.permutes hV w B) = target i B := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  let V := fun B : S.blocks => (B : Submodule k W)
  let hV := assemble_bijective V S.internal
  let a : (i : ι) → S.blocks → (ZMod (m i))ˣ := fun i B =>
    multiplier k E (hdiv i) base.hom (S.coordinateChange B0 t ht (s i) (hs i) B)
  let b : (i : ι) → S.blocks → ZMod (m i) := fun i B =>
    translation k E (hdiv i) xi hxi base.hom (S.coordinateChange B0 t ht (s i) (hs i) B)
  obtain ⟨w, hw⟩ := exists_fullSupport_with_affine_residues V hV S.permutes
    (S.fieldCoordinates E B0 base t ht) xi hxi m hm hdiv hcop a b target
  refine ⟨w, ?_⟩
  intro i B
  rw [S.blockFieldResidue_coordinateChange E B0 base t ht (s i) (hs i) xi hxi (hdiv i)
    B (nonzeroCoordinate V S.permutes hV w B)]
  exact hw i B

end Huppert.RepresentationBlocks
end File110

/- Huppert.SemilinearOrbitResidues -/
section File111
/-!
# Orbit labels and statistics in one coherent residue-coordinate family

An orbit label pulled back by a real subgroup transporter is exactly the
residue for the composite transporter from the fixed base block. Thus the
orbit labels used for coloring, and the local residues summed in the
whole-group affine statistic, enter the same actual-transporter CRT.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho) (B0 : S.blocks)
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))

/-- Compose the original base transporter with a real transporter from
a possibly varying source block to its target block. -/
def System.viaTransporters (r : S.blocks → S.blocks) (a : S.blocks → H) : S.blocks → H :=
  fun B => a B * t (r B)

include ht in
theorem System.viaTransporters_spec (r : S.blocks → S.blocks) (a : S.blocks → H)
    (ha : ∀ B, translate rho (a B) (r B : Submodule k W) = (B : Submodule k W)) (B : S.blocks) :
    translate rho (S.viaTransporters t r a B) (B0 : Submodule k W) = (B : Submodule k W) := by
  change translate rho (a B * t (r B)) (B0 : Submodule k W) = (B : Submodule k W)
  rw [translate_mul, ht, ha]

variable (E : Type*) [Field E] [Algebra k E]
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- Pulling back the vector and then taking its source residue agrees
with taking the residue in the composite actual-transporter coordinate. -/
theorem System.pullbackResidue_eq_via (r : S.blocks → S.blocks) (a : S.blocks → H)
    (ha : ∀ B, translate rho (a B) (r B : Submodule k W) = (B : Submodule k W))
    (B : S.blocks) (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B) :
    blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm (r B)
      ((S.nonzeroMove (r B) B (a B) (ha B)).symm u) =
    blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base (S.viaTransporters t r a)
        (S.viaTransporters_spec B0 t ht r a ha)) xi hxi hm B u := by
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
      (S.fieldVector E B0 base t ht (r B) ((S.nonzeroMove (r B) B (a B) (ha B)).symm u)) =
    FiniteFieldCoordinates.fieldResidue xi hxi hm
      (S.fieldVector E B0 base (S.viaTransporters t r a)
        (S.viaTransporters_spec B0 t ht r a ha) B u)
  apply congrArg (FiniteFieldCoordinates.fieldResidue xi hxi hm)
  apply Subtype.ext
  change base.coordinate.symm _ = base.coordinate.symm _
  apply congrArg base.coordinate.symm
  apply Subtype.ext
  change rho (t (r B))⁻¹ (rho (a B)⁻¹ u.val) = rho ((a B * t (r B))⁻¹) u.val
  rw [mul_inv_rev, map_mul]
  rfl

/-- The punctured fibres as sets, for the existing orbit-label machinery. -/
def System.puncturedFibres : S.blocks → Set W :=
  fun B => {w | w ∈ (B : Submodule k W) ∧ w ≠ 0}

theorem System.puncturedFibres_perm :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : H) (B : S.blocks) (w : W), w ∈ S.puncturedFibres B →
      g • w ∈ S.puncturedFibres (g • B) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro g B w hw
  exact ⟨S.permutes g B w hw.1, (smul_ne_zero_iff_ne g).mpr hw.2⟩

/-- The actual composite transporter underlying the orbit label. -/
noncomputable def System.orbitTransporters (J : Subgroup H) : S.blocks → H := by
  letI := S.indexAction
  exact S.viaTransporters t (OrbitLabels.representative J)
    (fun B => (OrbitLabels.transporter J B : H))

include ht in
theorem System.orbitTransporters_spec (J : Subgroup H) (B : S.blocks) :
    translate rho (S.orbitTransporters t J B) (B0 : Submodule k W) = (B : Submodule k W) := by
  letI := S.indexAction
  apply S.viaTransporters_spec B0 t ht
  intro C
  exact congrArg Subtype.val (OrbitLabels.transporter_spec J C)

/-- This is the previously proved invariant-label construction applied
to the actual residues in the coherently transported block models. -/
noncomputable def System.orbitResidue (J : Subgroup H) (B : S.blocks)
    (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B) : ZMod m := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  exact OrbitLabels.invariantLabel S.puncturedFibres
    (fun (g : J) C w hw => S.puncturedFibres_perm (g : H) C w hw)
    (fun C => blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm C) B u

/-- Every transported orbit label is exactly a residue in an actual
transporter family, and therefore is a valid input to the common CRT. -/
theorem System.orbitResidue_eq_fieldResidue (J : Subgroup H) (B : S.blocks)
    (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B) :
    S.orbitResidue B0 t ht E base xi hxi hm J B u =
    blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base (S.orbitTransporters t J)
        (S.orbitTransporters_spec B0 t ht J)) xi hxi hm B u := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  let r : S.blocks → S.blocks := OrbitLabels.representative J
  let a : S.blocks → H := fun C => (OrbitLabels.transporter J C : H)
  have ha : ∀ C, translate rho (a C) (r C : Submodule k W) = (C : Submodule k W) :=
    fun C => congrArg Subtype.val (OrbitLabels.transporter_spec J C)
  have heq : S.orbitResidue B0 t ht E base xi hxi hm J B u =
      blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm (r B)
        ((S.nonzeroMove (r B) B (a B) (ha B)).symm u) := by
    apply congrArg (blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm (r B))
    exact Subtype.ext rfl
  rw [heq]
  exact S.pullbackResidue_eq_via B0 t ht E base xi hxi hm r a ha B u

theorem System.blockFieldResidue_surjective (B : S.blocks) :
    Function.Surjective (blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm B) := by
  exact S.blockResidue_surjective E B
    (blockSemilinearModel rho (B0 : Submodule k W) (B : Submodule k W) (t B) (ht B) base)
    xi hxi hm

theorem System.orbitResidue_surjective (J : Subgroup H) (B : S.blocks) :
    Function.Surjective (S.orbitResidue B0 t ht E base xi hxi hm J B) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  exact OrbitLabels.invariantLabel_surjective S.puncturedFibres
    (fun (g : J) C w hw => S.puncturedFibres_perm (g : H) C w hw)
    (fun C => blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm C)
    (S.blockFieldResidue_surjective B0 t ht E base xi hxi hm) B

/-- Local stabilizer invariance gives the actual orbit-label invariance
used to force a vector stabilizer to preserve the block coloring. -/
theorem System.orbitResidue_transport (J : Subgroup H) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (_hstab : ∀ (B : S.blocks) (s : MulAction.stabilizer H B), (s : H) ∈ J →
      ∀ u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B,
        blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
          (S.fieldCoordinates E B0 base t ht) xi hxi hm B
          (stabilizerAct (fun C : S.blocks => (C : Submodule k W)) S.permutes B s u) =
        blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
          (S.fieldCoordinates E B0 base t ht) xi hxi hm B u),
    ∀ (g : H), g ∈ J → ∀ (B : S.blocks)
      (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B),
      S.orbitResidue B0 t ht E base xi hxi hm J (g • B)
        (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u) =
      S.orbitResidue B0 t ht E base xi hxi hm J B u := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro hstab g hg B u
  let hS := fun (a : J) C w hw => S.puncturedFibres_perm (a : H) C w hw
  let f := fun C => blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
    (S.fieldCoordinates E B0 base t ht) xi hxi hm C
  have hlocal : OrbitLabels.StabilizerInvariant S.puncturedFibres hS f := by
    intro C a ha v
    let s : MulAction.stabilizer H C := ⟨(a : H), MulAction.mem_stabilizer_iff.mpr ha⟩
    exact hstab C s a.property v
  exact OrbitLabels.invariantLabel_smul S.puncturedFibres hS f hlocal (⟨g, hg⟩ : J) B u

/-- The original whole-group statistic is the sum of residues in its
actual transporter coordinates. This connects its target value to CRT. -/
theorem System.blockStatistic_eq_sum_fieldResidues :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule k W)
    let hV := assemble_bijective V S.internal
    let htIndex : ∀ B, t B • B0 = B := fun B => Subtype.ext (ht B)
    ∀ w : fullSupport V hV S.permutes,
      blockStatistic V hV S.permutes B0 t htIndex
        (S.blockResidue E B0 base xi hxi hm) w =
      ∑ B, blockFieldResidue V (S.fieldCoordinates E B0 base t ht) xi hxi hm B
        (nonzeroCoordinate V S.permutes hV w B) := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  dsimp only
  intro w
  apply Finset.sum_congr rfl
  intro B _
  rfl

end Huppert.RepresentationBlocks
end File111

/- Huppert.SemilinearColorKernel -/
section File112
/-!
# The prime-to-b block-stabilizer action on colour residues is trivial

The central prime-order scalar forces the actual affine residue image to
be a b-group. Every subgroup of order prime to b therefore fixes every
residue. This supplies the stabilizer-triviality step before transporting
colour coordinates between blocks.
-/

namespace Huppert.SemilinearColorKernel

open SemilinearAction SemilinearActionResidue

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
variable {H W : Type*} [Group H] [Finite H] [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} (model : Model K E rho)
variable (z : H) (hz : (orderOf z).Prime)
variable (hfixed : ∀ w : W, rho z w = w → w = 0)
variable (hcentral : ∀ g : H, Commute g z)
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)
variable (k : ℕ) (hm : orderOf z ^ (k + 1) ∣ Nat.card E - 1)

include hz hfixed hcentral

theorem affine_image_isPGroup :
    IsPGroup (orderOf z) (affineHom K E hm xi hxi model.hom).range := by
  letI : Fact (orderOf z).Prime := ⟨hz⟩
  apply SemilinearPrimePowerAffine.isPGroup_of_multiplier_congruent_one
    (orderOf z) k (affineHom K E hm xi hxi model.hom).range
  intro a
  obtain ⟨g, hg⟩ := a.property
  rw [← hg, affineHom_multiplier]
  exact SemilinearColorMultipliers.reduced_multiplier_eq_one
    K E model z hz hfixed hcentral hm (dvd_pow_self _ (Nat.succ_ne_zero k)) g

/-- A subgroup whose order is coprime to the central prime has trivial
image in the actual affine group on colour residues. -/
theorem coprime_subgroup_le_affine_kernel (J : Subgroup H)
    (hJ : (Nat.card J).Coprime (orderOf z)) :
    J ≤ (affineHom K E hm xi hxi model.hom).ker := by
  letI : Fact (orderOf z).Prime := ⟨hz⟩
  let f := affineHom K E hm xi hxi model.hom
  have himage : IsPGroup (orderOf z) (J.map f) :=
    (affine_image_isPGroup K E model z hz hfixed hcentral xi hxi k hm).to_le
      (J.map_le_range f)
  have hnotdvd : ¬ orderOf z ∣ Nat.card J := hz.coprime_iff_not_dvd.mp hJ.symm
  have hcard : Nat.card (J.map f) = 1 := by
    rcases himage.card_eq_or_dvd with h | h
    · exact h
    · exact False.elim (hnotdvd (dvd_trans h (Subgroup.card_map_dvd J f)))
  exact (Subgroup.map_eq_bot_iff J).mp (Subgroup.card_eq_one.mp hcard)

/-- Directly on the original representation: the chosen prime-power
residue of every nonzero vector is unchanged by a prime-to-b subgroup. -/
theorem coprime_subgroup_fixes_residue (J : Subgroup H)
    (hJ : (Nat.card J).Coprime (orderOf z)) (g : H) (hg : g ∈ J)
    (w : NonzeroVector W) :
    model.residue K E xi hxi hm (nonzeroAction K rho g w) =
      model.residue K E xi hxi hm w := by
  have hk := coprime_subgroup_le_affine_kernel
    K E model z hz hfixed hcentral xi hxi k hm J hJ hg
  rw [model_equivariance K E hm xi hxi model g w]
  change (affineHom K E hm xi hxi model.hom g : Equiv.Perm _)
    (model.residue K E xi hxi hm w) = _
  rw [show affineHom K E hm xi hxi model.hom g = 1 from hk]
  rfl

end Huppert.SemilinearColorKernel
end File112

/- Huppert.SemilinearActualColor -/
section File113
/-!
# Actual prime-residue color labels from a central prime-order element

The modulus is the central prime itself. Every block carries the genuine
transported model. The local prime-to-b stabilizer fixes its residue by
the checked affine b-group argument, so no local invariance hypothesis
is added when constructing the orbit labels used for coloring.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Fintype k] [Group H] [Finite H]
  [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)
variable (E : Type*) [Field E] [Algebra k E] [Finite E] (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))

omit [Fintype k] [Finite E] in
include base in
/-- The actual central scalar supplies the prime modulus in the true
model field. Prime-order block preservation is proved internally. -/
theorem System.central_prime_dvd_model_field
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0) : b ∣ Nat.card E - 1 := by
  let zB : stabilizer rho (B0 : Submodule k W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed B0⟩
  have hzB : orderOf zB = b := by
    rw [← orderOf_injective (stabilizer rho (B0 : Submodule k W)).subtype
      Subtype.val_injective zB]
    exact hz
  have hfixedB := block_fixedPointFree rho (B0 : Submodule k W) z zB.property hfixed
  have hcentralB : ∀ g : stabilizer rho (B0 : Submodule k W), Commute g zB := by
    intro g
    exact Subtype.ext (Subgroup.mem_center_iff.mp hcentral (g : H))
  have h := SemilinearColorMultipliers.central_order_dvd_field_card_sub_one k E base zB
    (hzB.symm ▸ hb) hfixedB hcentralB
  simpa only [hzB] using h

variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)

/-- The local invariance needed for the color orbit labels follows from
the actual central prime element and the order of J, on every block. -/
theorem System.prime_residue_stabilizer_invariant
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hm : b ∣ Nat.card E - 1) (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (B : S.blocks) (g : MulAction.stabilizer H B), (g : H) ∈ J →
      ∀ u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B,
      blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B
        (stabilizerAct (fun C : S.blocks => (C : Submodule k W)) S.permutes B g u) =
      blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B u := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro B g hg u
  let model := blockSemilinearModel rho (B0 : Submodule k W)
    (B : Submodule k W) (t B) (ht B) base
  let zB : stabilizer rho (B : Submodule k W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed B⟩
  have hzB : orderOf zB = b := by
    rw [← orderOf_injective (stabilizer rho (B : Submodule k W)).subtype
      Subtype.val_injective zB]
    exact hz
  have hfixedB := block_fixedPointFree rho (B : Submodule k W) z zB.property hfixed
  have hcentralB : ∀ s : stabilizer rho (B : Submodule k W), Commute s zB := by
    intro s
    exact Subtype.ext (Subgroup.mem_center_iff.mp hcentral (s : H))
  let Jloc := J.comap (stabilizer rho (B : Submodule k W)).subtype
  have hcop : (Nat.card Jloc).Coprime (orderOf zB) := by
    rw [hzB]
    exact (hb.coprime_iff_not_dvd.mpr (fun hd => hJ
      (hd.trans (Subgroup.card_comap_dvd_of_injective J
        (stabilizer rho (B : Submodule k W)).subtype Subtype.val_injective)))).symm
  have hm0 : orderOf zB ^ (0 + 1) ∣ Nat.card E - 1 := by
    simpa only [hzB, Nat.zero_add, pow_one] using hm
  have hres := SemilinearColorKernel.coprime_subgroup_fixes_residue k E model zB
    (hzB.symm ▸ hb) hfixedB hcentralB xi hxi 0 hm0 Jloc hcop
    (S.indexStabilizerEquiv B g) hg
    ((nonzeroVectorEquiv (fun C : S.blocks => (C : Submodule k W)) B).symm u)
  change S.blockResidue E B model xi hxi hm
      (stabilizerAct (fun C : S.blocks => (C : Submodule k W)) S.permutes B g u) =
    S.blockResidue E B model xi hxi hm u
  unfold System.blockResidue
  rw [S.nonzeroVectorEquiv_stabilizerAct B g u]
  let P : ℕ → Prop := fun n => ∀ hn : n ∣ Nat.card E - 1,
    model.residue k E xi hxi hn
      (nonzeroAction k (blockRepresentation rho (B : Submodule k W))
        (S.indexStabilizerEquiv B g)
        ((nonzeroVectorEquiv (fun C : S.blocks => (C : Submodule k W)) B).symm u)) =
    model.residue k E xi hxi hn
      ((nonzeroVectorEquiv (fun C : S.blocks => (C : Submodule k W)) B).symm u)
  have hP : P (orderOf zB ^ (0 + 1)) := fun _ => hres
  have hmod : orderOf zB ^ (0 + 1) = b := by
    simp only [hzB, Nat.zero_add, pow_one]
  have hPb : P b := hmod ▸ hP
  exact hPb hm

/-- The actual orbit labels are J-equivariant, with all local invariance
derived from the given central prime element. -/
theorem System.prime_orbitResidue_transport
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hm : b ∣ Nat.card E - 1) (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : H), g ∈ J → ∀ (B : S.blocks)
      (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B),
      S.orbitResidue B0 t ht E base xi hxi hm J (g • B)
        (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u) =
      S.orbitResidue B0 t ht E base xi hxi hm J B u := by
  exact S.orbitResidue_transport B0 t ht E base xi hxi hm J
    (S.prime_residue_stabilizer_invariant E B0 base t ht xi hxi
      z b hb hz hcentral hfixed hm J hJ)

end Huppert.RepresentationBlocks
end File113

/- Huppert.DerivedPrimes -/
section File114
/-!
# Derived-subgroup primes and normalizer-centralizer indices

The preliminary equivalence in the manuscript is proved using mathlib's
Burnside normal p-complement theorem. No external theorem parameter or
new axiom is introduced. The transfer kernel has order prime to p, and
the derived subgroup lies in that kernel when N(P) centralizes P.
-/

namespace Huppert

variable {G : Type*} [Group G] {p : ℕ}

/-- Relative index one is exactly containment of the normalizer in the
centralizer. -/
theorem normalizerCentralizerIndex_eq_one_iff (P : Sylow p G) :
    normalizerCentralizerIndex P = 1 ↔
      Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) :=
  Subgroup.relIndex_eq_one

section FiniteGroup

variable [Finite G]

open scoped IsMulCommutative in
/-- Burnside's transfer kernel contains G' and has order prime to p when
the Sylow normalizer centralizes the Sylow subgroup. -/
theorem not_dvd_card_commutator_of_normalizer_le_centralizer
    (hp : p.Prime) (P : Sylow p G)
    (hNC : Subgroup.normalizer (P : Set G) ≤
      Subgroup.centralizer (P : Set G)) :
    ¬ p ∣ Nat.card (commutator G) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsMulCommutative P :=
    ⟨⟨fun a b => Subtype.ext (hNC (Subgroup.le_normalizer b.2) a a.2)⟩⟩
  have hderived : commutator G ≤ (MonoidHom.transferSylow P hNC).ker :=
    Abelianization.commutator_subset_ker (MonoidHom.transferSylow P hNC)
  intro hdiv
  exact MonoidHom.not_dvd_card_ker_transferSylow P hNC
    (hdiv.trans (Subgroup.card_dvd_of_le hderived))

/-- A prime dividing the order of G' gives an index strictly greater than
one, for every Sylow subgroup for that prime. -/
theorem one_lt_normalizerCentralizerIndex_of_dvd_commutator
    (hp : p.Prime) (P : Sylow p G) (hdiv : p ∣ Nat.card (commutator G)) :
    1 < normalizerCentralizerIndex P := by
  have hne : normalizerCentralizerIndex P ≠ 1 := by
    intro heq
    exact not_dvd_card_commutator_of_normalizer_le_centralizer hp P
      ((normalizerCentralizerIndex_eq_one_iff P).mp heq) hdiv
  have hpos := normalizerCentralizerIndex_pos P
  omega

/-- The integer lower bound needed for the r=2 coset estimate. -/
theorem two_le_normalizerCentralizerIndex_of_dvd_commutator
    (hp : p.Prime) (P : Sylow p G) (hdiv : p ∣ Nat.card (commutator G)) :
    2 ≤ normalizerCentralizerIndex P :=
  one_lt_normalizerCentralizerIndex_of_dvd_commutator hp P hdiv

omit [Finite G] in
/-- Conversely, if p does not divide |G'| then [N(P),P] is contained in
P intersect G', which is trivial, so N(P) centralizes P. -/
theorem normalizer_le_centralizer_of_not_dvd_commutator
    (hp : p.Prime) (P : Sylow p G) (hnot : ¬ p ∣ Nat.card (commutator G)) :
    Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpinf : IsPGroup p ↥(P.toSubgroup ⊓ commutator G) :=
    P.isPGroup'.to_le inf_le_left
  have hcard : Nat.card ↥(P.toSubgroup ⊓ commutator G) = 1 :=
    hpinf.card_eq_or_dvd.resolve_right (fun h =>
      hnot (h.trans (Subgroup.card_dvd_of_le inf_le_right)))
  have hbot : P.toSubgroup ⊓ commutator G = ⊥ := Subgroup.card_eq_one.mp hcard
  have hcommP : ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤ P.toSubgroup :=
    Subgroup.le_normalizer_iff_commutator_le_right.mp le_rfl
  have hcommD : ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤ commutator G :=
    Subgroup.commutator_mono le_top le_top
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  apply le_bot_iff.mp
  calc
    ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤
        P.toSubgroup ⊓ commutator G := le_inf hcommP hcommD
    _ = ⊥ := hbot

/-- The equivalence used in the preliminary lemmas of the manuscript. -/
theorem dvd_card_commutator_iff_one_lt_normalizerCentralizerIndex
    (hp : p.Prime) (P : Sylow p G) :
    p ∣ Nat.card (commutator G) ↔ 1 < normalizerCentralizerIndex P := by
  constructor
  · exact one_lt_normalizerCentralizerIndex_of_dvd_commutator hp P
  · intro hindex
    by_contra hnot
    have heq : normalizerCentralizerIndex P = 1 :=
      (normalizerCentralizerIndex_eq_one_iff P).mpr
        (normalizer_le_centralizer_of_not_dvd_commutator hp P hnot)
    exact (ne_of_gt hindex) heq

end FiniteGroup
end Huppert
end File114

/- Huppert.Coloring -/
section File115
/-!
# Coloring stabilizers and the internal argument of Lemma 2.4

`GluckRegularSubsetInput` and `SabatiniThreeColourInput` are explicit named
literature-input propositions. They are parameters, never axioms. Gluck's
odd-order condition is written as `2 ∤ Nat.card H`. Sabatini's elementary
abelian 2-group conclusion is expressed by commutativity and exponent two.

All other results in this file are deductions about actual group actions,
colorings, subgroup quotients, and Sylow images. `Bool` supplies two colors;
`Option Bool` supplies three. No concrete group or coloring is enumerated.
-/

namespace Huppert.Coloring

variable {H Ω C : Type*} [Group H] [MulAction H Ω]

/-- The subgroup preserving every color class. -/
def colorStabilizer (c : Ω → C) : Subgroup H where
  carrier := {g | ∀ ω, c (g • ω) = c ω}
  one_mem' := by intro ω; simp
  mul_mem' := by
    intro a b ha hb ω
    rw [mul_smul, ha, hb]
  inv_mem' := by
    intro a ha ω
    simpa only [smul_inv_smul] using (ha (a⁻¹ • ω)).symm

@[simp] theorem mem_colorStabilizer (c : Ω → C) (g : H) :
    g ∈ colorStabilizer (H := H) c ↔ ∀ ω, c (g • ω) = c ω := Iff.rfl

/-- A concrete definition of the elementary abelian 2-group property. -/
def ElementaryAbelianTwo (S : Subgroup H) : Prop :=
  IsMulCommutative S ∧ ∀ s : S, s ^ 2 = 1

theorem ElementaryAbelianTwo.isPGroup {S : Subgroup H}
    (hS : ElementaryAbelianTwo S) : IsPGroup 2 S := by
  intro s
  exact ⟨1, by simpa using hS.2 s⟩

/-- Literature input: Gluck, Corollary 1, in its regular-subset form for a
finite solvable faithful permutation action of odd order. -/
def GluckRegularSubsetInput (H Ω : Type*) [Group H] [MulAction H Ω] : Prop :=
  Finite H → Finite Ω → IsSolvable H → FaithfulSMul H Ω →
    (¬ 2 ∣ Nat.card H) →
    ∃ A : Set Ω, ∀ g : H, (∀ ω, g • ω ∈ A ↔ ω ∈ A) → g = 1

/-- Literature input: Sabatini, Corollary 2.14, in exactly the
three-color elementary-abelian-stabilizer form used by the manuscript. -/
def SabatiniThreeColourInput (H Ω : Type*) [Group H] [MulAction H Ω] : Prop :=
  Finite H → Finite Ω → IsSolvable H → FaithfulSMul H Ω →
    ∃ c : Ω → Option Bool, ElementaryAbelianTwo (colorStabilizer (H := H) c)

noncomputable def binaryColor (A : Set Ω) (ω : Ω) : Bool := by
  classical
  exact if ω ∈ A then true else false

theorem binaryColor_eq_iff (A : Set Ω) (ω ω' : Ω) :
    binaryColor A ω = binaryColor A ω' ↔ (ω ∈ A ↔ ω' ∈ A) := by
  classical
  by_cases h : ω ∈ A <;> by_cases h' : ω' ∈ A <;> simp [binaryColor, h, h']

/-- Conversion of the accepted Gluck result into a binary coloring. -/
theorem binary_coloring_of_gluck [Finite H] [Finite Ω] [IsSolvable H]
    [FaithfulSMul H Ω] (hGluck : GluckRegularSubsetInput H Ω)
    (hodd : ¬ 2 ∣ Nat.card H) :
    ∃ c : Ω → Bool, colorStabilizer (H := H) c = ⊥ := by
  obtain ⟨A, hA⟩ := hGluck inferInstance inferInstance inferInstance inferInstance hodd
  refine ⟨binaryColor A, bot_unique ?_⟩
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply hA g
  intro ω
  exact (binaryColor_eq_iff A (g • ω) ω).mp (hg ω)

/-- Giving one point a new color turns the stabilizer into the intersection
of the old color stabilizer with the point stabilizer. -/
noncomputable def singletonRefinement (c : Ω → C) (ω₀ ω : Ω) : Option C := by
  classical
  exact if ω = ω₀ then none else some (c ω)

theorem singletonRefinement_stabilizer (c : Ω → C) (ω₀ : Ω) :
    colorStabilizer (H := H) (singletonRefinement c ω₀) =
      colorStabilizer (H := H) c ⊓ MulAction.stabilizer H ω₀ := by
  classical
  apply Subgroup.ext
  intro g
  constructor
  · intro hg
    have hfix : g • ω₀ = ω₀ := by
      have h := hg ω₀
      by_contra hn
      simp [singletonRefinement, hn] at h
    refine ⟨?_, hfix⟩
    intro ω
    by_cases hω : ω = ω₀
    · subst ω
      rw [hfix]
    · have hgω : g • ω ≠ ω₀ := by
        intro heq
        exact hω (MulAction.injective g (heq.trans hfix.symm))
      have h := hg ω
      simpa [singletonRefinement, hω, hgω] using h
  · rintro ⟨hc, hfix⟩
    change g • ω₀ = ω₀ at hfix
    intro ω
    by_cases hω : ω = ω₀
    · subst ω
      simp [singletonRefinement, hfix]
    · have hgω : g • ω ≠ ω₀ := by
        intro heq
        exact hω (MulAction.injective g (heq.trans hfix.symm))
      simp [singletonRefinement, hω, hgω, hc ω]

theorem singletonRefinement_stabilizer_lt (c : Ω → C) (ω₀ : Ω)
    (g : H) (hg : g ∈ colorStabilizer (H := H) c) (hmove : g • ω₀ ≠ ω₀) :
    colorStabilizer (H := H) (singletonRefinement c ω₀) <
      colorStabilizer (H := H) c := by
  rw [singletonRefinement_stabilizer]
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  have hmem : g ∈ colorStabilizer (H := H) c ⊓ MulAction.stabilizer H ω₀ := by
    rw [heq]
    exact hg
  exact hmove hmem.2

/-- Re-encoding all old colors by `some` changes no stabilizer. -/
theorem some_color_stabilizer (c : Ω → C) :
    colorStabilizer (H := H) (fun ω => some (c ω)) = colorStabilizer (H := H) c := by
  ext g
  simp only [mem_colorStabilizer, Option.some.injEq]

theorem exists_moved_point [FaithfulSMul H Ω] {g : H} (hg : g ≠ 1) :
    ∃ ω : Ω, g • ω ≠ ω := by
  by_contra hn
  apply hg
  apply eq_of_smul_eq_smul (α := Ω)
  intro ω
  have hfix : g • ω = ω := by
    by_contra h
    exact hn ⟨ω, h⟩
  simpa only [one_smul] using hfix

/-- A q-Sylow subgroup contained in a 2-group is trivial when q is an
odd prime. This does not assume that the group action is faithful. -/
theorem sylow_eq_bot_of_le_twoGroup {q : ℕ} (hq : q.Prime) (hne : q ≠ 2)
    (S : Subgroup H) (hS : IsPGroup 2 S) (Q : Sylow q H)
    (hQ : Q.toSubgroup ≤ S) : Q.toSubgroup = ⊥ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hd : Disjoint S Q.toSubgroup :=
    IsPGroup.disjoint_of_ne 2 q (Ne.symm hne) S Q.toSubgroup hS Q.isPGroup'
  apply le_bot_iff.mp
  calc
    Q.toSubgroup ≤ S ⊓ Q.toSubgroup := le_inf hQ le_rfl
    _ = ⊥ := hd.eq_bot

/-- A proper subgroup of a p-group cannot contain any ambient Sylow
p-subgroup: maximality of that Sylow subgroup would force equality. -/
theorem no_sylow_le_of_lt_pGroup {p : ℕ} {T S : Subgroup H}
    (hS : IsPGroup p S) (hlt : T < S) (Q : Sylow p H) :
    ¬ Q.toSubgroup ≤ T := by
  intro hQ
  have heq : S = Q.toSubgroup := Q.is_maximal' hS (hQ.trans hlt.le)
  apply (not_le_of_gt hlt)
  rw [heq]
  exact hQ

/-- The single-point third-color argument from the manuscript. It preserves
all odd-prime exclusions and also excludes nontrivial Sylow 2-subgroups. -/
theorem three_coloring_of_binary_twoGroup [FaithfulSMul H Ω]
    (c : Ω → Bool) (hc : IsPGroup 2 (colorStabilizer (H := H) c)) :
    ∃ d : Ω → Option Bool, ∀ q : ℕ, q.Prime → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) d → Q.toSubgroup = ⊥ := by
  classical
  by_cases hcase : ∃ Q : Sylow 2 H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c ∧ Q.toSubgroup ≠ ⊥
  · obtain ⟨Q, hQ, hQne⟩ := hcase
    obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hQne
    have hg' : (g : H) ≠ 1 := fun h => hg (Subtype.ext h)
    obtain ⟨ω₀, hmove⟩ := exists_moved_point (Ω := Ω) hg'
    have hlt := singletonRefinement_stabilizer_lt c ω₀ (g : H) (hQ g.property) hmove
    refine ⟨singletonRefinement c ω₀, ?_⟩
    intro q hq R hR
    by_cases hq2 : q = 2
    · subst q
      exact False.elim (no_sylow_le_of_lt_pGroup hc hlt R hR)
    · exact sylow_eq_bot_of_le_twoGroup hq hq2 _ hc R (hR.trans hlt.le)
  · refine ⟨fun ω => some (c ω), ?_⟩
    intro q hq Q hQ
    rw [some_color_stabilizer] at hQ
    by_cases hq2 : q = 2
    · subst q
      by_contra hne
      exact hcase ⟨Q, hQ, hne⟩
    · exact sylow_eq_bot_of_le_twoGroup hq hq2 _ hc Q hQ

/-- A binary coloring regular for the normal odd subgroup has a 2-group
stabilizer, by its injection into the 2-group quotient. -/
theorem binary_twoGroup_of_gluck_normal_odd [Finite H] [Finite Ω]
    [IsSolvable H] [FaithfulSMul H Ω]
    (N : Subgroup H) [N.Normal] (hodd : ¬ 2 ∣ Nat.card N)
    (hquot : IsPGroup 2 (H ⧸ N)) (hGluck : GluckRegularSubsetInput N Ω) :
    ∃ c : Ω → Bool, IsPGroup 2 (colorStabilizer (H := H) c) := by
  obtain ⟨c, hc⟩ := binary_coloring_of_gluck hGluck hodd
  let S := colorStabilizer (H := H) c
  have hdis : Disjoint N S := by
    apply disjoint_iff.mpr
    apply bot_unique
    intro a ha
    have hlocal : (⟨a, ha.1⟩ : N) ∈ colorStabilizer (H := N) c := ha.2
    rw [hc] at hlocal
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hlocal))
  let f : S →* H ⧸ N := (QuotientGroup.mk' N).restrict S
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    change ((QuotientGroup.mk' N).restrict S).ker = ⊥
    rw [MonoidHom.ker_restrict, QuotientGroup.ker_mk']
    exact Subgroup.subgroupOf_eq_bot.mpr hdis
  exact ⟨c, hquot.of_injective f hf⟩

/-- The normal odd subgroup used in the coloring proof can be constructed
by mathlib's Burnside transfer theorem. This is an internal deduction, not
an additional literature input. -/
theorem binary_twoGroup_of_derived_odd [Finite H] [Finite Ω]
    [IsSolvable H] [FaithfulSMul H Ω]
    (hodd : ¬ 2 ∣ Nat.card (commutator H))
    (hGluck : ∀ N : Subgroup H, GluckRegularSubsetInput N Ω) :
    ∃ c : Ω → Bool, IsPGroup 2 (colorStabilizer (H := H) c) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := Huppert.chosenSylow 2 H
  have hNC := Huppert.normalizer_le_centralizer_of_not_dvd_commutator
    Nat.prime_two P hodd
  let f := MonoidHom.transferSylow P hNC
  have hNodd : ¬ 2 ∣ Nat.card f.ker :=
    MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hquot : IsPGroup 2 (H ⧸ f.ker) :=
    (P.isPGroup'.to_subgroup f.range).of_equiv
      (QuotientGroup.quotientKerEquivRange f).symm
  exact binary_twoGroup_of_gluck_normal_odd f.ker hNodd hquot (hGluck f.ker)

/-- In a faithful action, the accepted literature and the single-point
refinement exclude every nontrivial Sylow subgroup for primes in tau. -/
theorem three_coloring_faithful [Finite H] [Finite Ω]
    [IsSolvable H] [FaithfulSMul H Ω]
    (τ : Set ℕ) (hodd : 2 ∈ τ → ¬ 2 ∣ Nat.card (commutator H))
    (hGluck : ∀ N : Subgroup H, GluckRegularSubsetInput N Ω)
    (hSabatini : SabatiniThreeColourInput H Ω) :
    ∃ c : Ω → Option Bool, ∀ q ∈ τ, q.Prime → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c → Q.toSubgroup = ⊥ := by
  classical
  by_cases htwo : 2 ∈ τ
  · obtain ⟨c, hc⟩ := binary_twoGroup_of_derived_odd (hodd htwo) hGluck
    obtain ⟨d, hd⟩ := three_coloring_of_binary_twoGroup c hc
    exact ⟨d, fun q _ hq Q hQ => hd q hq Q hQ⟩
  · obtain ⟨c, hc⟩ :=
      hSabatini inferInstance inferInstance inferInstance inferInstance
    refine ⟨c, ?_⟩
    intro q hqτ hq Q hQ
    have hqne : q ≠ 2 := fun h => htwo (h ▸ hqτ)
    exact sylow_eq_bot_of_le_twoGroup hq hqne _ hc.isPGroup Q hQ

/-- The two-color conclusion needed when the distinguished prime is 2. -/
theorem two_coloring_faithful [Finite H] [Finite Ω]
    [IsSolvable H] [FaithfulSMul H Ω]
    (hodd : ¬ 2 ∣ Nat.card (commutator H))
    (hGluck : ∀ N : Subgroup H, GluckRegularSubsetInput N Ω) :
    ∃ c : Ω → Bool, ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c → Q.toSubgroup = ⊥ := by
  obtain ⟨c, hc⟩ := binary_twoGroup_of_derived_odd hodd hGluck
  exact ⟨c, fun q hq hqne Q hQ =>
    sylow_eq_bot_of_le_twoGroup hq hqne _ hc Q hQ⟩

/-- The manuscript's initial reduction through a surjective equivariant
map. An excluded nontrivial Sylow image means the original Sylow subgroup
fixes every point of the action. -/
theorem sylow_fixes_points_of_surjective_image
    {P : Type*} [Group P] [MulAction P Ω] [Finite H]
    (f : H →* P) (hf : Function.Surjective f)
    (hequiv : ∀ h : H, ∀ ω : Ω, f h • ω = h • ω)
    (c : Ω → C) {q : ℕ} (hq : q.Prime)
    (hexclude : ∀ R : Sylow q P,
      R.toSubgroup ≤ colorStabilizer (H := P) c → R.toSubgroup = ⊥)
    (Q : Sylow q H) (hQ : Q.toSubgroup ≤ colorStabilizer (H := H) c) :
    ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω := by
  letI : Fact q.Prime := ⟨hq⟩
  let R : Sylow q P := Q.mapSurjective hf
  have hR : R.toSubgroup ≤ colorStabilizer (H := P) c := by
    intro g hg
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg
    intro ω
    rw [hequiv]
    exact hQ hh ω
  have hbot := hexclude R hR
  intro h hh ω
  have hmem : f h ∈ R.toSubgroup := Subgroup.mem_map.mpr ⟨h, hh, rfl⟩
  rw [hbot] at hmem
  rw [← hequiv, Subgroup.mem_bot.mp hmem, one_smul]

/-- The actual permutation group induced by the given action. -/
abbrev PermutationImage (H Ω : Type*) [Group H] [MulAction H Ω] :=
  ↥(MulAction.toPermHom H Ω).range

/-- The canonical epimorphism onto the induced permutation group. -/
abbrev permutationImageHom (H Ω : Type*) [Group H] [MulAction H Ω] :
    H →* PermutationImage H Ω :=
  (MulAction.toPermHom H Ω).rangeRestrict

theorem permutationImageHom_surjective :
    Function.Surjective (permutationImageHom H Ω) :=
  (MulAction.toPermHom H Ω).rangeRestrict_surjective

@[simp] theorem permutationImageHom_smul (h : H) (ω : Ω) :
    permutationImageHom H Ω h • ω = h • ω := rfl

/-- Derived-subgroup order in an epimorphic image divides the original
derived-subgroup order. In particular, oddness passes to the image. -/
theorem derived_card_dvd_of_surjective {P : Type*} [Group P]
    (f : H →* P) (hf : Function.Surjective f) :
    Nat.card (commutator P) ∣ Nat.card (commutator H) := by
  have heq : (commutator H).map f = commutator P := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf]
    rfl
  rw [← heq]
  exact (commutator H).card_map_dvd f

/-- This is the part of the normal Hall tau-complement hypothesis used
in the coloring lemma: the abelian quotient puts H' inside Y. -/
theorem not_dvd_derived_of_abelian_quotient (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] {p : ℕ} (hnot : ¬ p ∣ Nat.card Y) :
    ¬ p ∣ Nat.card (commutator H) := by
  have hle : commutator H ≤ Y :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  exact fun h => hnot (h.trans (Subgroup.card_dvd_of_le hle))

/-- Three colors for the original, possibly nonfaithful, action. The
conclusion is stronger than the manuscript's three-color clause because
it excludes all tau-primes, without omitting its distinguished prime.

`havoid` is precisely the prime-avoidance part of saying that Y is a
Hall tau-complement; its index condition is not needed in this proof. The
literature inputs concern only the actual induced permutation group and
its subgroups. -/
theorem three_coloring [Finite H] [Finite Ω] [IsSolvable H]
    (τ : Set ℕ) (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hGluck : ∀ N : Subgroup (PermutationImage H Ω), GluckRegularSubsetInput N Ω)
    (hSabatini : SabatiniThreeColourInput (PermutationImage H Ω) Ω) :
    ∃ c : Ω → Option Bool, ∀ q ∈ τ, q.Prime → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω := by
  let f := permutationImageHom H Ω
  have hf : Function.Surjective f := permutationImageHom_surjective
  letI : IsSolvable (PermutationImage H Ω) := solvable_of_surjective hf
  have hodd : 2 ∈ τ → ¬ 2 ∣ Nat.card (commutator (PermutationImage H Ω)) := by
    intro htwo hdiv
    exact not_dvd_derived_of_abelian_quotient Y (havoid 2 htwo)
      (hdiv.trans (derived_card_dvd_of_surjective f hf))
  obtain ⟨c, hc⟩ := three_coloring_faithful τ hodd hGluck hSabatini
  refine ⟨c, ?_⟩
  intro q hqτ hq Q hQ
  exact sylow_fixes_points_of_surjective_image f hf
    (fun _ _ => rfl) c hq (hc q hqτ hq) Q hQ

/-- The manuscript's sharper two-color conclusion when b = 2. -/
theorem two_coloring [Finite H] [Finite Ω] [IsSolvable H]
    (τ : Set ℕ) (htwo : 2 ∈ τ) (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hGluck : ∀ N : Subgroup (PermutationImage H Ω), GluckRegularSubsetInput N Ω) :
    ∃ c : Ω → Bool, ∀ q ∈ τ, q.Prime → q ≠ 2 → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω := by
  let f := permutationImageHom H Ω
  have hf : Function.Surjective f := permutationImageHom_surjective
  letI : IsSolvable (PermutationImage H Ω) := solvable_of_surjective hf
  have hodd : ¬ 2 ∣ Nat.card (commutator (PermutationImage H Ω)) := by
    intro hdiv
    exact not_dvd_derived_of_abelian_quotient Y (havoid 2 htwo)
      (hdiv.trans (derived_card_dvd_of_surjective f hf))
  obtain ⟨c, hc⟩ := two_coloring_faithful hodd hGluck
  refine ⟨c, ?_⟩
  intro q _ hq hqne Q hQ
  exact sylow_fixes_points_of_surjective_image f hf
    (fun _ _ => rfl) c hq (hc q hq hqne) Q hQ

/-- Lemma Lemma 2.4, including its b = 2 specialization, with every
literature result kept as an explicit parameter. -/
theorem coloring_lemma [Finite H] [Finite Ω] [IsSolvable H]
    (τ : Set ℕ) (b : ℕ) (hb : b ∈ τ) (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hGluck : ∀ N : Subgroup (PermutationImage H Ω), GluckRegularSubsetInput N Ω)
    (hSabatini : SabatiniThreeColourInput (PermutationImage H Ω) Ω) :
    (∃ c : Ω → Option Bool, ∀ q ∈ τ, q.Prime → q ≠ b → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω) ∧
    (b = 2 → ∃ c : Ω → Bool, ∀ q ∈ τ, q.Prime → q ≠ b → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω) := by
  constructor
  · obtain ⟨c, hc⟩ := three_coloring τ Y havoid hGluck hSabatini
    exact ⟨c, fun q hqτ hq _ Q hQ => hc q hqτ hq Q hQ⟩
  · intro hb2
    subst b
    exact two_coloring τ hb Y havoid hGluck

end Huppert.Coloring
end File115

/- Huppert.SemilinearResidueColoring -/
section File116
/-!
# The actual residue color constraint and its Sylow consequence

The accepted coloring inputs produce a two-color or three-color action
coloring. Cardinality embeddings place those colors in ZMod b without
enumeration. The central-prime residue labels give its actual vector
realization condition, expressed in the same transporter coordinates as
the checked simultaneous-residue construction.
-/

namespace Huppert.Coloring

variable {H Ω : Type*} [Group H] [MulAction H Ω]
  [Finite H] [Finite Ω] [IsSolvable H]

/-- The accepted coloring conclusions encoded in the actual prime
residue ring. Only cardinality embeddings of the color types are used. -/
theorem exists_prime_residue_coloring (τ : Set ℕ) (b : ℕ) (hb : b.Prime) (hbτ : b ∈ τ)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hGluck : ∀ N : Subgroup (PermutationImage H Ω), GluckRegularSubsetInput N Ω)
    (hSabatini : SabatiniThreeColourInput (PermutationImage H Ω) Ω) :
    ∃ c : Ω → ZMod b, ∀ q ∈ τ, q.Prime → q ≠ b → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ g ∈ Q, ∀ ω : Ω, g • ω = ω := by
  letI : NeZero b := ⟨hb.ne_zero⟩
  obtain ⟨hthree, htwo⟩ := coloring_lemma τ b hbτ Y havoid hGluck hSabatini
  by_cases hb2 : b = 2
  · obtain ⟨c, hc⟩ := htwo hb2
    have hle : Fintype.card Bool ≤ Fintype.card (ZMod b) := by
      simpa only [Fintype.card_bool, ZMod.card] using hb.two_le
    obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun ω => encode (c ω), ?_⟩
    intro q hqτ hq hqb Q hQ
    apply hc q hqτ hq hqb Q
    intro g hg ω
    exact encode.injective (hQ hg ω)
  · obtain ⟨c, hc⟩ := hthree
    have hb3 : 3 ≤ b := by have h := hb.two_le; omega
    have hle : Fintype.card (Option Bool) ≤ Fintype.card (ZMod b) := by
      simpa only [Fintype.card_option, Fintype.card_bool, ZMod.card] using hb3
    obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun ω => encode (c ω), ?_⟩
    intro q hqτ hq hqb Q hQ
    apply hc q hqτ hq hqb Q
    intro g hg ω
    exact encode.injective (hQ hg ω)

end Huppert.Coloring

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Fintype k] [Group H] [Finite H] [IsSolvable H]
  [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)
variable (E : Type*) [Field E] [Algebra k E] [Finite E] (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)

/-- The complete color constraint for the actual semilinear block model.
Any vector satisfying this actual transporter-residue prescription has
the required fixed-block consequence for every relevant fixing Sylow.
The local residue invariance is derived, not assumed. -/
theorem System.exists_prime_residue_color_constraint
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (τ : Set ℕ) (hbτ : b ∈ τ)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (_hGluck : ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
      Coloring.GluckRegularSubsetInput N S.blocks)
      (_hSabatini : Coloring.SabatiniThreeColourInput
        (Coloring.PermutationImage H S.blocks) S.blocks),
    ∃ hm : b ∣ Nat.card E - 1, ∃ color : S.blocks → ZMod b,
      let V := fun B : S.blocks => (B : Submodule k W)
      let hV := assemble_bijective V S.internal
      ∀ w : fullSupport V hV S.permutes,
        (∀ B, blockFieldResidue V
          (S.fieldCoordinates E B0 base (S.orbitTransporters t J)
            (S.orbitTransporters_spec B0 t ht J)) xi hxi hm B
          (nonzeroCoordinate V S.permutes hV w B) = color B) →
        ∀ q ∈ τ, q.Prime → q ≠ b → ∀ Q : Sylow q H, Q.toSubgroup ≤ J →
          (∀ g ∈ Q, rho g w.val = w.val) →
          ∀ g ∈ Q, ∀ B : S.blocks, translate rho g (B : Submodule k W) = (B : Submodule k W) := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro hGluck hSabatini
  let V := fun B : S.blocks => (B : Submodule k W)
  let hV := assemble_bijective V S.internal
  have hm : b ∣ Nat.card E - 1 :=
    S.central_prime_dvd_model_field E B0 base z b hb hz hcentral hfixed
  obtain ⟨color, hcolor⟩ := Coloring.exists_prime_residue_coloring
    (H := H) (Ω := S.blocks) τ b hb hbτ Y havoid hGluck hSabatini
  refine ⟨hm, color, ?_⟩
  dsimp only
  intro w hw q hqτ hq hqb Q hQJ hQfix
  let F := S.orbitResidue B0 t ht E base xi hxi hm J
  have hFinv : ∀ g : H, g ∈ J → ∀ B u,
      F (g • B) (transport V S.permutes g B u) = F B u :=
    S.prime_orbitResidue_transport E B0 base t ht xi hxi
      z b hb hz hcentral hfixed hm J hJ
  have hlabels : ∀ B, F B (nonzeroCoordinate V S.permutes hV w B) = color B := by
    intro B
    dsimp only [F]
    rw [S.orbitResidue_eq_fieldResidue B0 t ht E base xi hxi hm J B]
    exact hw B
  have hQcolor : Q.toSubgroup ≤ Coloring.colorStabilizer (H := H) color := by
    intro g hg
    exact fixed_fullSupport_preserves_color V S.permutes hV J F hFinv
      id Function.injective_id color w hlabels g (hQJ hg) (hQfix g hg)
  intro g hg B
  exact congrArg Subtype.val (hcolor q hqτ hq hqb Q hQcolor g hg B)

end Huppert.RepresentationBlocks
end File116

/- Huppert.SemilinearCRTAssembly -/
section File117
/-!
# One actual vector for the color, two-power, and odd affine constraints

The finite index type is split structurally into the two-power condition,
the color condition, and the indexed odd-prime conditions. Every coordinate
family comes from actual transporters. The reference two-power transporter
is internally normalized at the base block. An odd statistic target is
placed in that one block and zero in the others, without dividing by the
number of blocks.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates SemilinearModulusFamily

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho) (B0 : S.blocks)
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))

/-- Replace just the base-block transporter by the identity. -/
noncomputable def System.normalizedTransporters : S.blocks → H := by
  classical
  exact fun B => if B = B0 then 1 else t B

@[simp] theorem System.normalizedTransporters_base : S.normalizedTransporters B0 t B0 = 1 := by
  classical
  simp [System.normalizedTransporters]

include ht in
theorem System.normalizedTransporters_spec (B : S.blocks) :
    translate rho (S.normalizedTransporters B0 t B) (B0 : Submodule k W) = (B : Submodule k W) := by
  classical
  by_cases h : B = B0
  · subst B
    rw [S.normalizedTransporters_base]
    exact translate_one rho (B0 : Submodule k W)
  · simpa only [System.normalizedTransporters, if_neg h] using ht B

variable (E : Type*) [Field E] [Algebra k E]
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)

/-- A normalized base transporter gives precisely the original base
model residue, not a separately chosen field coordinate. -/
theorem System.blockFieldResidue_base_of_transporter_one
    (ht0 : t B0 = 1) {m : ℕ} (hm : m ∣ Nat.card E - 1)
    (u : NonzeroBlock (fun B : S.blocks => (B : Submodule k W)) B0) :
    blockFieldResidue (fun B : S.blocks => (B : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm B0 u =
      S.blockResidue E B0 base xi hxi hm u := by
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
      (S.fieldVector E B0 base t ht B0 u) =
    FiniteFieldCoordinates.fieldResidue xi hxi hm
      (base.nonzeroCoordinate k E
        ((nonzeroVectorEquiv (fun B : S.blocks => (B : Submodule k W)) B0).symm u))
  apply congrArg (FiniteFieldCoordinates.fieldResidue xi hxi hm)
  apply Subtype.ext
  change base.coordinate.symm _ = base.coordinate.symm _
  apply congrArg base.coordinate.symm
  apply Subtype.ext
  change rho (t B0)⁻¹ u.val = u.val
  rw [ht0, inv_one, map_one]
  rfl

variable [Fintype k] [Finite E]

/-- One full-support ambient vector satisfies the actual color labels,
the original base model's two-power residue, and all odd block statistics. -/
theorem System.exists_fullSupport_color_two_odd_statistics
    {ι : Type*} [Fintype ι] (q : ι → ℕ) (mods : SelectedModuli k E q)
    (b : ℕ) (hb : b.Prime) (hbdiv : b ∣ Nat.card E - 1)
    (hne : ∀ i, mods.ell i ≠ b)
    (Jb : Subgroup H) (color : S.blocks → ZMod b)
    (a2 : ℕ) (hallowed : a2 = 0 ∨ b ≠ 2)
    (hm2 : 2 ^ a2 ∣ Nat.card E - 1) (y2 : ZMod (2 ^ a2))
    (tOdd : ι → S.blocks → H)
    (htOdd : ∀ i B, translate rho (tOdd i B) (B0 : Submodule k W) = (B : Submodule k W))
    (yOdd : (i : ι) → ZMod (mods.ell i)) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule k W)
    let hV := assemble_bijective V S.internal
    ∃ w : fullSupport V hV S.permutes,
      (∀ B, blockFieldResidue V
        (S.fieldCoordinates E B0 base (S.orbitTransporters t Jb)
          (S.orbitTransporters_spec B0 t ht Jb)) xi hxi hbdiv B
        (nonzeroCoordinate V S.permutes hV w B) = color B) ∧
      S.blockResidue E B0 base xi hxi hm2
        (nonzeroCoordinate V S.permutes hV w B0) = y2 ∧
      ∀ i, blockStatistic V hV S.permutes B0 (tOdd i)
        (fun B => Subtype.ext (htOdd i B))
        (S.blockResidue E B0 base xi hxi (mods.ell_dvd_card_sub_one i)) w = yOdd i := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  let V := fun B : S.blocks => (B : Submodule k W)
  let hV := assemble_bijective V S.internal
  let m : Option (Option ι) → ℕ := prependModulus (2 ^ a2) (prependModulus b mods.ell)
  have hnonzero : ∀ j, m j ≠ 0 := by
    intro j
    cases j with
    | none => exact pow_ne_zero _ (by decide)
    | some j =>
      cases j with
      | none => exact hb.ne_zero
      | some i => exact (mods.ell_prime i).ne_zero
  have hdiv : ∀ j, m j ∣ Nat.card E - 1 := by
    intro j
    cases j with
    | none => exact hm2
    | some j =>
      cases j with
      | none => exact hbdiv
      | some i => exact mods.ell_dvd_card_sub_one i
  have hcop : Pairwise fun i j => (m i).Coprime (m j) := by
    simpa only [SelectedModuli.colorTwoModuli, SelectedModuli.colorModuli, pow_one] using
      mods.colorTwoModuli_pairwise_coprime b 1 a2 hb hne hallowed
  let s : Option (Option ι) → S.blocks → H
    | none => S.normalizedTransporters B0 t
    | some none => S.orbitTransporters t Jb
    | some (some i) => tOdd i
  have hs : ∀ j B, translate rho (s j B) (B0 : Submodule k W) = (B : Submodule k W) := by
    intro j
    cases j with
    | none => exact S.normalizedTransporters_spec B0 t ht
    | some j =>
      cases j with
      | none => exact S.orbitTransporters_spec B0 t ht Jb
      | some i => exact htOdd i
  let target : (j : Option (Option ι)) → S.blocks → ZMod (m j)
    | none => fun _ => y2
    | some none => color
    | some (some i) => fun B => if B = B0 then yOdd i else 0
  obtain ⟨w, hw⟩ := S.exists_fullSupport_for_transporter_residues E B0 base t ht xi hxi
    m hnonzero hdiv hcop s hs target
  refine ⟨w, ?_, ?_, ?_⟩
  · intro B
    exact hw (some none) B
  · have h : blockFieldResidue V
        (S.fieldCoordinates E B0 base (S.normalizedTransporters B0 t)
          (S.normalizedTransporters_spec B0 t ht)) xi hxi hm2 B0
        (nonzeroCoordinate V S.permutes hV w B0) = y2 := hw none B0
    rw [S.blockFieldResidue_base_of_transporter_one B0
      (S.normalizedTransporters B0 t) (S.normalizedTransporters_spec B0 t ht)
      E base xi hxi (S.normalizedTransporters_base B0 t) hm2] at h
    exact h
  · intro i
    rw [S.blockStatistic_eq_sum_fieldResidues B0 (tOdd i) (htOdd i)
      E base xi hxi (mods.ell_dvd_card_sub_one i) w]
    calc
      ∑ B, blockFieldResidue V (S.fieldCoordinates E B0 base (tOdd i) (htOdd i))
          xi hxi (mods.ell_dvd_card_sub_one i) B
          (nonzeroCoordinate V S.permutes hV w B) =
        ∑ B : S.blocks, if B = B0 then yOdd i else 0 := by
          apply Finset.sum_congr rfl
          intro B _
          exact hw (some (some i)) B
      _ = yOdd i := by simp

end Huppert.RepresentationBlocks
end File117

/- Huppert.SylowMovementTransport -/
section File118
/-!
# Transport of actual Sylow movement

A good point detects every Sylow subgroup which fixes the block index
set and acts nontrivially on the original space. Conjugating the Sylow
subgroup proves that this property is preserved by every actual group
element, without identifying the faithful images of different blocks.
-/

namespace Huppert

open scoped Pointwise

variable {H W Ω : Type*} [Group H] [MulAction H W] [MulAction H Ω]

/-- Membership in the actual conjugate Sylow subgroup. -/
theorem conjugate_mem_sylow {p : ℕ} (t : H) (Q : Sylow p H) (g : H) (hg : g ∈ Q) :
    t * g * t⁻¹ ∈ t • Q := by
  change t * g * t⁻¹ ∈ (MulAut.conj t • Q.toSubgroup)
  have h := Subgroup.smul_mem_pointwise_smul g (MulAut.conj t) Q.toSubgroup hg
  simpa only [MulAut.smul_def, MulAut.conj_apply] using h

/-- Nontriviality of a Sylow action survives actual group conjugation. -/
theorem conjugate_sylow_acts_nontrivially {p : ℕ} (t : H) (Q : Sylow p H)
    (hQ : ∃ g ∈ Q, ∃ w : W, g • w ≠ w) :
    ∃ g ∈ t • Q, ∃ w : W, g • w ≠ w := by
  obtain ⟨g, hg, w, hw⟩ := hQ
  exact ⟨t * g * t⁻¹, conjugate_mem_sylow t Q g hg, t • w,
    (conjugate_moves_smul_iff t g w).mpr hw⟩

/-- In a finite group, one nontrivial Sylow action makes every Sylow
action for the same prime nontrivial. -/
theorem sylow_acts_nontrivially_of_one [Finite H] {p : ℕ} (hp : p.Prime)
    (Q : Sylow p H) (hQ : ∃ g ∈ Q, ∃ w : W, g • w ≠ w) (R : Sylow p H) :
    ∃ g ∈ R, ∃ w : W, g • w ≠ w := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq H Q R
  rw [← ht]
  exact conjugate_sylow_acts_nontrivially t Q hQ

/-- A point detects all Sylow subgroups fixing the index set and acting
nontrivially on the whole original space. -/
def GoodSylowPoint (u : W) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ Q : Sylow p H,
    (∀ g ∈ Q, ∀ i : Ω, g • i = i) →
    (∃ g ∈ Q, ∃ w : W, g • w ≠ w) →
    ∃ g ∈ Q, g • u ≠ u

/-- Actual transport preserves the good-point property. No invariant
label, transport property, or faithful-image equivalence is assumed. -/
theorem goodSylowPoint_smul (u : W) (hu : GoodSylowPoint (H := H) (Ω := Ω) u)
    (t : H) : GoodSylowPoint (H := H) (Ω := Ω) (t • u) := by
  intro p hp Q hQblocks hQnontrivial
  have hblocks : ∀ g ∈ t⁻¹ • Q, ∀ i : Ω, g • i = i := by
    intro g hg i
    have hmem : t * g * t⁻¹ ∈ Q := by
      have h := conjugate_mem_sylow t (t⁻¹ • Q) g hg
      simpa only [smul_inv_smul] using h
    have hfix := hQblocks (t * g * t⁻¹) hmem (t • i)
    apply (MulAction.toPerm t).injective
    change t • (g • i) = t • i
    simpa only [mul_smul, inv_smul_smul] using hfix
  have hnontrivial : ∃ g ∈ t⁻¹ • Q, ∃ w : W, g • w ≠ w :=
    conjugate_sylow_acts_nontrivially t⁻¹ Q hQnontrivial
  obtain ⟨g, hg, hmove⟩ := hu p hp (t⁻¹ • Q) hblocks hnontrivial
  refine ⟨t * g * t⁻¹, ?_, (conjugate_moves_smul_iff t g u).mpr hmove⟩
  have h := conjugate_mem_sylow t (t⁻¹ • Q) g hg
  simpa only [smul_inv_smul] using h

end Huppert
end File118

/- Huppert.SemilinearLinearVerification -/
section File119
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
end File119

/- Huppert.SemilinearLinear -/
section File120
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
end File120

/- Huppert.NormalGenerationLift -/
section File121
/-!
# Pulling normal generation back across an epimorphism

A normal subgroup containing the kernel and a lift of a normal generator
must be the whole source group. No finiteness assumption is required.
-/

namespace Huppert

variable {G L : Type*} [Group G] [Group L]

theorem eq_top_of_ker_le_of_normal_generator
    (phi : G →* L) (hphi : Function.Surjective phi)
    (M : Subgroup G) [M.Normal] (hker : phi.ker ≤ M)
    (g : G) (hg : g ∈ M)
    (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤) : M = ⊤ := by
  letI : (M.map phi).Normal := Subgroup.Normal.map inferInstance phi hphi
  have hmap : M.map phi = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Subgroup.normalClosure_le_normal
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact Subgroup.mem_map.mpr ⟨g, hg, rfl⟩
  have hcomap := congrArg (Subgroup.comap phi) hmap
  rw [Subgroup.comap_map_eq, Subgroup.comap_top, sup_eq_left.mpr hker] at hcomap
  exact hcomap

/-- A homomorphism trivial on the epimorphism kernel and on one lifted
normal generator is trivial everywhere. -/
theorem hom_eq_one_of_ker_le_of_normal_generator
    {A : Type*} [Group A]
    (phi : G →* L) (hphi : Function.Surjective phi)
    (rho : G →* A) (hker : phi.ker ≤ rho.ker)
    (g : G) (hg : rho g = 1)
    (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤) : rho = 1 := by
  have htop := eq_top_of_ker_le_of_normal_generator phi hphi rho.ker hker g hg hgen
  apply MonoidHom.ext
  intro x
  have hx : x ∈ rho.ker := by rw [htop]; trivial
  exact hx

end Huppert
end File121

/- Huppert.PartitionPrimes -/
section File122
/-!
# The residual derived primes in the structural partition

This is the last group-theoretic step of Proposition 4.2. Work modulo
the ambient image of K'. The image of K is abelian, so its Sylow image
is characteristic and its ambient centralizer is normal. Normal generation
of g in G/K forces that centralizer to contain all of G. Coprimality
then lifts centralization back to the original Sylow subgroup, contrary
to Burnside's normal-complement criterion for a derived prime.
-/

namespace Huppert

open scoped commutatorElement

section Intersections

variable {G : Type*} [Group G] {p : ℕ}

theorem inf_eq_bot_of_isPGroup_of_not_dvd_card (hp : p.Prime)
    (P D : Subgroup G) (hP : IsPGroup p P) (hD : ¬ p ∣ Nat.card D) :
    P ⊓ D = ⊥ := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpd : IsPGroup p ↥(P ⊓ D) := hP.to_le inf_le_left
  apply Subgroup.card_eq_one.mp
  exact hpd.card_eq_or_dvd.resolve_right
    (fun h => hD (h.trans (Subgroup.card_dvd_of_le inf_le_right)))

end Intersections

section SylowImages

variable {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]

/-- If a homomorphism kills K', the image of every Sylow subgroup of the
normal subgroup K is normal in the target of an epimorphism. -/
theorem sylow_image_normal_of_derived_le_ker
    (pi : G →* Q) (hpi : Function.Surjective pi)
    (K : Subgroup G) [K.Normal] {p : ℕ} (hp : p.Prime)
    (P : Sylow p K)
    (hkill : commutator K ≤ (pi.comp K.subtype).ker) :
    ((P.toSubgroup.map K.subtype).map pi).Normal := by
  letI : Fact p.Prime := ⟨hp⟩
  let f : K →* Q := pi.comp K.subtype
  have hR : f.range = K.map pi := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  letI : f.range.Normal := by
    rw [hR]
    exact Subgroup.Normal.map inferInstance pi hpi
  have hcomm : commutator f.range = ⊥ := by
    rw [← commutator_map_eq_of_surjective f.rangeRestrict f.rangeRestrict_surjective,
      Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict]
    exact hkill
  letI : IsMulCommutative f.range := (commutator_eq_bot_iff f.range).mp hcomm
  let W : Sylow p f.range := P.mapSurjective f.rangeRestrict_surjective
  letI : W.toSubgroup.Characteristic := W.characteristic_of_normal inferInstance
  have hnormal : (W.toSubgroup.map f.range.subtype).Normal := inferInstance
  have heq : W.toSubgroup.map f.range.subtype = (P.toSubgroup.map K.subtype).map pi := by
    change (P.toSubgroup.map f.rangeRestrict).map f.range.subtype = _
    rw [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict, Subgroup.map_map]
  exact heq ▸ hnormal

end SylowImages

section Residual

variable {G L : Type*} [Group G] [Group L] [Fintype G] {p : ℕ}

/-- Residual primes of G' divide the class size of any lift of a normal
generator of G/K, provided p avoids both [G:K] and |K'|. -/
theorem remaining_prime_dvd_classSize
    (hp : p.Prime) (phi : G →* L) (hphi : Function.Surjective phi)
    (g : G) (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤)
    (hderived : p ∣ Nat.card (commutator G))
    (hindex : ¬ p ∣ phi.ker.index)
    (hlocal : ¬ p ∣ Nat.card (commutator phi.ker)) :
    p ∣ classSize g := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let K : Subgroup G := phi.ker
  let D : Subgroup G := (commutator K).map K.subtype
  letI : D.Normal := inferInstance
  let pi : G →* G ⧸ D := QuotientGroup.mk' D
  have hpi : Function.Surjective pi := QuotientGroup.mk'_surjective D
  have hDcard : Nat.card D = Nat.card (commutator K) :=
    Subgroup.card_map_of_injective K.subtype_injective
  have hD : ¬ p ∣ Nat.card D := by rw [hDcard]; exact hlocal
  have hkill : commutator K ≤ (pi.comp K.subtype).ker := by
    intro z hz
    apply (QuotientGroup.eq_one_iff (z : G)).mpr
    exact Subgroup.mem_map.mpr ⟨z, hz, rfl⟩
  apply (dvd_classSize_iff_forall_sylow_not_centralized hp g).mpr
  intro P hgP
  have hPK : P.toSubgroup ≤ K := sylow_le_normal_of_not_dvd_index hp K hindex P
  let PK : Sylow p K := P.subtype hPK
  let W : Subgroup (G ⧸ D) := P.toSubgroup.map pi
  have hPmap : PK.toSubgroup.map K.subtype = P.toSubgroup :=
    Subgroup.map_subgroupOf_eq_of_le hPK
  letI : W.Normal := by
    have hn := sylow_image_normal_of_derived_le_ker pi hpi K hp PK hkill
    rw [hPmap] at hn
    exact hn
  let M : Subgroup G := (Subgroup.centralizer (W : Set (G ⧸ D))).comap pi
  letI : M.Normal := inferInstance
  have hKM : K ≤ M := by
    intro k hk
    change pi k ∈ Subgroup.centralizer (W : Set (G ⧸ D))
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hw
    let zK : K := ⟨z, hPK hz⟩
    let kK : K := ⟨k, hk⟩
    have hc : ⁅zK, kK⁆ ∈ commutator K :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hh : pi ⁅z, k⁆ = 1 := hkill hc
    rw [map_commutatorElement] at hh
    exact commutatorElement_eq_one_iff_mul_comm.mp hh
  have hgM : g ∈ M := by
    change pi g ∈ Subgroup.centralizer (W : Set (G ⧸ D))
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hw
    simpa only [map_mul] using congrArg pi (Subgroup.mem_centralizer_iff.mp hgP z hz)
  have hM : M = ⊤ :=
    eq_top_of_ker_le_of_normal_generator phi hphi M hKM g hgM hgen
  have hcommD : ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤ D := by
    apply Subgroup.commutator_le.mpr
    intro n _ z hz
    apply (QuotientGroup.eq_one_iff _).mp
    change pi ⁅n, z⁆ = 1
    rw [map_commutatorElement]
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    have hn : n ∈ M := by rw [hM]; trivial
    exact (Subgroup.mem_centralizer_iff.mp hn (pi z)
      (Subgroup.mem_map.mpr ⟨z, hz, rfl⟩)).symm
  have hcommP : ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤ P.toSubgroup :=
    Subgroup.le_normalizer_iff_commutator_le_right.mp le_rfl
  have hbot : P.toSubgroup ⊓ D = ⊥ :=
    inf_eq_bot_of_isPGroup_of_not_dvd_card hp P.toSubgroup D P.isPGroup' hD
  have hNC : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    apply le_bot_iff.mp
    exact (le_inf hcommP hcommD).trans_eq hbot
  exact not_dvd_card_commutator_of_normalizer_le_centralizer hp P hNC hderived

/-- The same residual-prime statement with an explicitly named normal
subgroup, convenient when the quotient has already been constructed. -/
theorem remaining_prime_dvd_classSize_quotient
    (hp : p.Prime) (K : Subgroup G) [K.Normal] (g : G)
    (hgen : Subgroup.normalClosure ({QuotientGroup.mk' K g} : Set (G ⧸ K)) = ⊤)
    (hderived : p ∣ Nat.card (commutator G))
    (hindex : ¬ p ∣ K.index)
    (hlocal : ¬ p ∣ Nat.card (commutator K)) : p ∣ classSize g := by
  apply remaining_prime_dvd_classSize hp (QuotientGroup.mk' K)
    (QuotientGroup.mk'_surjective K) g hgen hderived
  · simpa only [QuotientGroup.ker_mk'] using hindex
  · rw [QuotientGroup.ker_mk']
    exact hlocal

end Residual

end Huppert
end File122

/- Huppert.HallSylowAbelian -/
section File123
/-!
# Abelian Sylow images from the normal Hall hypothesis

A p-subgroup injects into an abelian quotient whose normal kernel has
order prime to p. Commutativity then passes to subgroup Sylows and to
the actual faithful image of a block representation.
-/

namespace Huppert

open scoped IsMulCommutative

variable {H J : Type*} [Group H] [Group J] {p : ℕ}

theorem pSubgroup_commutative_of_normal_quotient (hp : p.Prime)
    (Y P : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hY : ¬ p ∣ Nat.card Y) (hP : IsPGroup p P) : IsMulCommutative P := by
  let f := (QuotientGroup.mk' Y).comp P.subtype
  have hinf : P ⊓ Y = ⊥ := inf_eq_bot_of_isPGroup_of_not_dvd_card hp P Y hP hY
  have hinj : Function.Injective f := by
    intro a b hab
    have hmemY : (a : H)⁻¹ * (b : H) ∈ Y := QuotientGroup.eq.mp hab
    have hmem : (a : H)⁻¹ * (b : H) ∈ P ⊓ Y :=
      ⟨P.mul_mem (P.inv_mem a.property) b.property, hmemY⟩
    rw [hinf] at hmem
    exact Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem))
  refine ⟨⟨fun a b => hinj ?_⟩⟩
  rw [map_mul, map_mul, mul_comm]

theorem sylows_commutative_of_normal_quotient (hp : p.Prime)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hY : ¬ p ∣ Nat.card Y) (P : Sylow p H) : IsMulCommutative P :=
  pSubgroup_commutative_of_normal_quotient hp Y P.toSubgroup hY P.isPGroup'

/-- Commutativity of all ambient Sylow subgroups passes to every subgroup. -/
theorem sylows_commutative_subgroup
    (hcomm : ∀ P : Sylow p H, IsMulCommutative P) (K : Subgroup H)
    (Q : Sylow p K) : IsMulCommutative Q := by
  obtain ⟨P, hQP⟩ := (Q.isPGroup'.map K.subtype).exists_le_sylow
  letI : IsMulCommutative P := hcomm P
  apply IsMulCommutative.of_setLike_mul_comm
  intro a ha b hb
  apply Subtype.ext
  exact setLike_mul_comm (hQP (Subgroup.mem_map_of_mem K.subtype ha))
    (hQP (Subgroup.mem_map_of_mem K.subtype hb))

/-- Every target Sylow is an actual image of a source Sylow. -/
theorem sylows_commutative_surjective [Finite H] (hp : p.Prime)
    (f : H →* J) (hf : Function.Surjective f)
    (hcomm : ∀ P : Sylow p H, IsMulCommutative P) (Q : Sylow p J) :
    IsMulCommutative Q := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, rfl⟩ := Sylow.mapSurjective_surjective hf p Q
  letI : IsMulCommutative P := hcomm P
  change IsMulCommutative (P.toSubgroup.map f)
  infer_instance

open RepresentationBlocks RepresentationImage

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- The Hall hypothesis in the original group supplies exactly the Sylow
commutativity required to exclude the Liu--Yang exceptional block images. -/
theorem block_image_sylows_commutative_of_normal_quotient [Finite H]
    (rho : Representation k H W) (hp : p.Prime) (Y : Subgroup H)
    [Y.Normal] [IsMulCommutative (H ⧸ Y)] (hY : ¬ p ∣ Nat.card Y)
    (U : Submodule k W) (Q : Sylow p (Image (blockRepresentation rho U))) :
    IsMulCommutative Q := by
  apply sylows_commutative_surjective hp
    (toImage (blockRepresentation rho U)) (toImage_surjective (blockRepresentation rho U))
  intro P
  exact sylows_commutative_subgroup
    (sylows_commutative_of_normal_quotient hp Y hY) (stabilizer rho U) P

end Huppert
end File123

/- Huppert.NonsemilinearBlock -/
section File124
/-!
# Full-support vectors in actual nonsemilinear minimal blocks

The Liu--Yang and Clifford parameters are applied to the faithful image
of the actual block representation. All central-element, prime-order,
primitivity and Sylow-commutativity hypotheses are derived from the
original representation and normal Hall data.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage
open scoped IsMulCommutative

variable {H W : Type*} [Group H] [Fintype H] [IsSolvable H]
  [AddCommGroup W] [Finite W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]

/-- The primitive nonsemilinear case supplies a vector in the actual
chosen block with full prime support in its faithful acting image. -/
theorem exists_actual_block_full_support (S : System rho) (hS : S.IsMinimal)
    (U : S.blocks) (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hzcentral : z ∈ Subgroup.center H) (hY : ¬ b ∣ Nat.card Y)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hLiuYang : LiuYangQuotedInput r (representation (blockRepresentation rho
      (U : Submodule (ZMod r) W))))
    (hClifford : CliffordHomogeneousDecompositionInput
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hnonsemi : ¬ IsSemilinear r (representation
      (blockRepresentation rho (U : Submodule (ZMod r) W)))) :
    ∃ u : (U : Submodule (ZMod r) W), u ≠ 0 ∧
      FullPrimeSupport (representation (blockRepresentation rho
        (U : Submodule (ZMod r) W))) u := by
  classical
  let B := blockRepresentation rho (U : Submodule (ZMod r) W)
  let R := representation B
  letI : Nontrivial (U : Submodule (ZMod r) W) :=
    Submodule.nontrivial_iff_ne_bot.mpr (S.nonzero U U.property)
  letI : Representation.IsIrreducible B := blockRepresentation_isIrreducible rho S U
  letI : Representation.IsIrreducible R := RepresentationImage.isIrreducible B
  letI : IsSolvable (Image B) := solvable_of_surjective (toImage_surjective B)
  let zB : stabilizer rho (U : Submodule (ZMod r) W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed U⟩
  have hzBcentral : zB ∈ Subgroup.center (stabilizer rho (U : Submodule (ZMod r) W)) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hzcentral g
  have hzB : orderOf zB = b := by
    rw [← orderOf_injective (stabilizer rho (U : Submodule (ZMod r) W)).subtype
      Subtype.val_injective zB]
    exact hz
  have hfixedB : ∀ u : (U : Submodule (ZMod r) W), B zB u = u → u = 0 :=
    block_fixedPointFree rho U z zB.property hfixed
  have hzImage : orderOf (toImage B zB) = b :=
    prime_order_toImage B zB b hb hzB hfixedB
  have hcomm : ∀ P : Sylow (orderOf (toImage B zB)) (Image B),
      ∀ a ∈ P, ∀ c ∈ P, a * c = c * a := by
    rw [hzImage]
    intro P a ha c hc
    letI : IsMulCommutative P :=
      block_image_sylows_commutative_of_normal_quotient rho hb Y hY U P
    exact setLike_mul_comm ha hc
  exact exists_nonzero_full_support_of_primitive r R hLiuYang hClifford
    (faithful B)
    (RepresentationImage.isPrimitive B (blockRepresentation_isPrimitive rho S hS U))
    hnonsemi (toImage B zB) (central_toImage B zB hzBcentral)
    (hzImage.symm ▸ hb) hcomm

omit [IsSolvable H] [Finite W] in
/-- A full-support vector for the faithful block image cannot be fixed by
an ambient Sylow subgroup acting nontrivially and preserving all blocks. -/
theorem block_full_support_moves_ambient_sylow (S : System rho) (U : S.blocks)
    (u : (U : Submodule (ZMod r) W))
    (hfull : FullPrimeSupport (representation (blockRepresentation rho
      (U : Submodule (ZMod r) W))) u)
    (p : ℕ) (hp : p.Prime) (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks,
      translate rho g (V : Submodule (ZMod r) W) = V)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) :
    ∃ g ∈ Q, rho g (u : W) ≠ u := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let B := blockRepresentation rho (U : Submodule (ZMod r) W)
  let P := S.blockImageSylow hp Q hQ U
  have hPne : P.toSubgroup ≠ ⊥ := S.blockImageSylow_ne_bot hp Q hQ hnontrivial U
  have hpP : p ∣ Nat.card P := P.isPGroup'.card_eq_or_dvd.resolve_left
    (fun h => hPne (Subgroup.card_eq_one.mp h))
  have hpImage : p ∣ Nat.card (Image B) := hpP.trans P.toSubgroup.card_subgroup_dvd_card
  by_contra h
  push Not at h
  have hle : P.toSubgroup ≤ vectorStabilizer (representation B) u := by
    change (Q.subtype (S.sylow_le_stabilizer hp Q hQ Q U)).toSubgroup.map
      B.asGroupHom.rangeRestrict ≤ _
    rintro y ⟨g, hg, rfl⟩
    change B g u = u
    apply Subtype.ext
    exact h (g : H) hg
  exact P.not_dvd_index ((hfull p hp hpImage).trans (Subgroup.index_dvd_of_le hle))

end Huppert.LinearClassification
end File124

/- Huppert.ColorVectorSylowExclusion -/
section File125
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
end File125

/- Huppert.NonsemilinearLinear -/
section File126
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
end File126

/- Huppert.LinearBlockCases -/
section File127
/-!
# Actual minimal-block selection and the linear case split

The nonsemilinear branch already proves the manuscript's exact
LinearConclusion. The case-split theorem below chooses the minimal
system and its base block symbolically. Its explicitly named
`hSemilinearBranch` parameter is the internal semilinear-case interface.
`semilinearBranch` in `ClosedMainTheorems.lean` now supplies its proof. It is not a
literature input or an axiom.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage
open scoped IsMulCommutative

section Conclusion

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]

/-- Detecting all the relevant nontrivial Sylow actions directly implies
the exact linear conclusion, since its missing-prime premise is impossible. -/
theorem linearConclusion_of_sylow_detection
    (rho : Representation k H W) (tau : Set ℕ) (w : W) (hw : w ≠ 0)
    (hdetect : ∀ q ∈ tau, ∀ Q : Sylow q H,
      (∃ g ∈ Q, ∃ v : W, rho g v ≠ v) → q ∣ (vectorStabilizer rho w).index) :
    LinearConclusion rho tau w := by
  refine ⟨hw, ?_⟩
  intro q hq Q hQ hnot
  exact False.elim (hnot (hdetect q hq Q hQ))

end Conclusion

variable {H W : Type*} [Group H] [Fintype H] [IsSolvable H]
  [AddCommGroup W] [Finite W] [Nontrivial W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]

/-- Select an actual minimal system and an actual base block, then split
the two genuine representation alternatives. The semilinear branch is an
intermediate proof parameter, discharged in `ClosedMainTheorems`.
No block system or base block
has to be postulated for the original representation. -/
theorem exists_linearConclusion_by_minimal_block_cases
    (tau : Set ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ q ∈ tau, ¬ q ∣ Nat.card Y)
    (z : H) (b : ℕ) (hbtau : b ∈ tau) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hLiuYang : ∀ S : System rho, S.IsMinimal → ∀ U : S.blocks,
      LiuYangQuotedInput r
        (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hClifford : ∀ S : System rho, S.IsMinimal → ∀ U : S.blocks,
      CliffordHomogeneousDecompositionInput
        (representation (blockRepresentation rho (U : Submodule (ZMod r) W))))
    (hGluck : ∀ S : System rho, S.IsMinimal →
      letI := S.indexAction
      ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
        Coloring.GluckRegularSubsetInput N S.blocks)
    (hSabatini : ∀ S : System rho, S.IsMinimal →
      letI := S.indexAction
      Coloring.SabatiniThreeColourInput (Coloring.PermutationImage H S.blocks) S.blocks)
    (hSemilinearBranch : ∀ S : System rho, S.IsMinimal → ∀ U₀ : S.blocks,
      IsSemilinear r
        (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W))) →
      ∃ w : W, LinearConclusion rho tau w) :
    ∃ w : W, LinearConclusion rho tau w := by
  classical
  obtain ⟨S, hS⟩ := exists_minimal_system rho
  obtain ⟨U, hU⟩ := S.blocks_nonempty
  let U₀ : S.blocks := ⟨U, hU⟩
  by_cases hsemi : IsSemilinear r
      (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W)))
  · exact hSemilinearBranch S hS U₀ hsemi
  · obtain ⟨w, hw, hdetect⟩ := exists_nonsemilinear_vector_detecting_sylows r rho S hS U₀
      tau hprime Y havoid z b hbtau hz hcentral hfixed (hLiuYang S hS)
      (hClifford S hS) (hGluck S hS) (hSabatini S hS) hsemi
    exact ⟨w, linearConclusion_of_sylow_detection rho tau w hw hdetect⟩

end Huppert.LinearClassification
end File127

/- Huppert.MinimalNormal -/
section File128
/-! Actual minimal normal subgroups and their elementary structural properties. -/

namespace Huppert

variable {G : Type*} [Group G]

/-- Minimality among the nontrivial normal subgroups of the ambient group. -/
structure IsMinimalNormal (N : Subgroup G) : Prop where
  normal : N.Normal
  ne_bot : N ≠ ⊥
  eq_bot_or_eq : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- Every nontrivial normal subgroup in a finite group contains a minimal
normal subgroup. The proof minimizes subgroup cardinality in the natural numbers. -/
theorem exists_minimal_normal_le [Finite G] (D : Subgroup G) [D.Normal]
    (hD : D ≠ ⊥) : ∃ N : Subgroup G, IsMinimalNormal N ∧ N ≤ D := by
  obtain ⟨N, hN⟩ := exists_minimalFor_of_wellFoundedLT
    (fun S : Subgroup G => S.Normal ∧ S ≠ ⊥ ∧ S ≤ D)
    (fun S : Subgroup G => Nat.card S) ⟨D, inferInstance, hD, le_rfl⟩
  refine ⟨N, ⟨hN.prop.1, hN.prop.2.1, ?_⟩, hN.prop.2.2⟩
  intro M hM hMN
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  · have hcard := hN.2 ⟨hM, hbot, hMN.trans hN.prop.2.2⟩
      (Subgroup.card_le_of_le hMN)
    exact Or.inr (Subgroup.eq_of_le_of_card_ge hMN hcard)

namespace IsMinimalNormal

variable {N M : Subgroup G}

/-- A minimal normal subgroup of a solvable group is abelian. -/
theorem isMulCommutative [IsSolvable G] (hN : IsMinimalNormal N) :
    IsMulCommutative N := by
  letI : N.Normal := hN.normal
  have hlt : ⁅N, N⁆ < N := IsSolvable.commutator_lt_of_ne_bot hN.ne_bot
  have hbot : ⁅N, N⁆ = ⊥ := by
    rcases hN.eq_bot_or_eq ⁅N, N⁆ (Subgroup.commutator_normal N N) hlt.le with h | h
    · exact h
    · exact False.elim (hlt.ne h)
  exact Subgroup.le_centralizer_iff_isMulCommutative.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot)

/-- Distinct minimal normal subgroups have trivial intersection. -/
theorem disjoint_of_ne (hN : IsMinimalNormal N) (hM : IsMinimalNormal M)
    (hne : N ≠ M) : Disjoint N M := by
  letI : N.Normal := hN.normal
  letI : M.Normal := hM.normal
  apply disjoint_iff.mpr
  rcases hN.eq_bot_or_eq (N ⊓ M) inferInstance inf_le_left with hbot | heq
  · exact hbot
  · have hNM : N ≤ M := by rw [← heq]; exact inf_le_right
    rcases hM.eq_bot_or_eq N inferInstance hNM with h | h
    · exact False.elim (hN.ne_bot h)
    · exact False.elim (hne h)

/-- Any two minimal normal subgroups in a solvable group centralize each other. -/
theorem le_centralizer [IsSolvable G]
    (hN : IsMinimalNormal N) (hM : IsMinimalNormal M) :
    N ≤ Subgroup.centralizer (M : Set G) := by
  by_cases h : N = M
  · subst M
    exact Subgroup.le_centralizer_iff_isMulCommutative.mpr hN.isMulCommutative
  · letI : N.Normal := hN.normal
    letI : M.Normal := hM.normal
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
      (Subgroup.commutator_eq_bot_of_disjoint (hN.disjoint_of_ne hM h))

end IsMinimalNormal

end Huppert
end File128

/- Huppert.SolvableSocle -/
section File129
/-!
# The socle of a finite solvable group

The subgroup generated by the minimal normal subgroups is normal and abelian.
Every nontrivial normal subgroup meets it nontrivially. These facts give the
faithfulness of any complement without assuming a Fitting decomposition.
-/

namespace Huppert

variable (G : Type*) [Group G]

/-- The socle is the subgroup generated by all minimal normal subgroups. -/
def socle : Subgroup G := sSup {N : Subgroup G | IsMinimalNormal N}

instance socle_normal : (socle G).Normal :=
  Subgroup.sSup_normal _ (fun _ hN => hN.normal)

variable {G}

theorem IsMinimalNormal.le_socle {N : Subgroup G} (hN : IsMinimalNormal N) :
    N ≤ socle G := le_sSup hN

/-- Each minimal normal subgroup centralizes the entire socle. -/
theorem IsMinimalNormal.le_centralizer_socle [IsSolvable G]
    {N : Subgroup G} (hN : IsMinimalNormal N) :
    N ≤ Subgroup.centralizer (socle G : Set G) := by
  apply Subgroup.le_centralizer_iff.mpr
  apply sSup_le
  intro M hM
  exact hM.le_centralizer hN

instance socle_isMulCommutative [IsSolvable G] : IsMulCommutative (socle G) := by
  apply Subgroup.le_centralizer_iff_isMulCommutative.mp
  apply sSup_le
  intro N hN
  exact hN.le_centralizer_socle

/-- No nontrivial normal subgroup is disjoint from the socle. -/
theorem inf_socle_ne_bot [Finite G] (D : Subgroup G) [D.Normal] (hD : D ≠ ⊥) :
    D ⊓ socle G ≠ ⊥ := by
  obtain ⟨N, hN, hND⟩ := exists_minimal_normal_le D hD
  intro hinf
  apply hN.ne_bot
  apply le_bot_iff.mp
  exact (le_inf hND hN.le_socle).trans (le_of_eq hinf)

/-- A normal subgroup disjoint from the socle must be trivial. -/
theorem normal_eq_bot_of_disjoint_socle [Finite G]
    (D : Subgroup G) [D.Normal] (hD : Disjoint D (socle G)) : D = ⊥ := by
  by_contra hne
  exact inf_socle_ne_bot D hne hD.eq_bot

end Huppert
end File129

/- Huppert.SocleFactors -/
section File130
/-!
# Independent minimal normal factors of the solvable socle

A finite independent family of minimal normal subgroups is enlarged whenever
its supremum is smaller than the socle. Maximizing the order of its supremum
therefore gives the whole socle. The selection is symbolic and does not
enumerate subgroups of a concrete group.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] [IsSolvable G]

/-- The ambient image of a subgroup of the socle. -/
def socleImage (A : Subgroup (socle G)) : Subgroup G := A.map (socle G).subtype

omit [Finite G] [IsSolvable G] in
theorem socleImage_top : socleImage (⊤ : Subgroup (socle G)) = socle G := by
  rw [socleImage, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

omit [Finite G] [IsSolvable G] in
theorem socleImage_injective : Function.Injective (socleImage (G := G)) :=
  Subgroup.map_injective (socle G).subtype_injective

omit [Finite G] [IsSolvable G] in
/-- A finite supremum of factors whose ambient images are normal is normal. -/
theorem socleImage_sup_normal (s : Finset (Subgroup (socle G)))
    (hs : ∀ A ∈ s, (socleImage A).Normal) : (socleImage (s.sup id)).Normal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [socleImage]
  | @insert A s hA ih =>
    have hAn : (socleImage A).Normal := hs A (Finset.mem_insert_self _ _)
    have hsn : (socleImage (s.sup id)).Normal :=
      ih (fun B hB => hs B (Finset.mem_insert_of_mem hB))
    letI := hAn
    letI := hsn
    simpa [socleImage, Finset.sup_insert, Subgroup.map_sup] using
      (inferInstance : (socleImage A ⊔ socleImage (s.sup id)).Normal)

/-- Independent actual subgroups of the socle, with minimal-normal ambient
images, generate the entire socle. -/
theorem exists_independent_socle_factors :
    ∃ s : Finset (Subgroup (socle G)),
      (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧
      s.SupIndep id ∧ s.sup id = ⊤ := by
  classical
  letI : Finite (Subgroup (socle G)) :=
    Finite.of_injective (fun A : Subgroup (socle G) => (A : Set (socle G)))
      SetLike.coe_injective
  letI : Fintype (Subgroup (socle G)) := Fintype.ofFinite _
  let good : Set (Finset (Subgroup (socle G))) :=
    {s | (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧ s.SupIndep id}
  have hnonempty : good.Nonempty := by
    refine ⟨∅, ?_⟩
    change (∀ A ∈ (∅ : Finset (Subgroup (socle G))), IsMinimalNormal (socleImage A)) ∧
      (∅ : Finset (Subgroup (socle G))).SupIndep id
    constructor
    · simp
    · intro t ht A hA
      exact False.elim (Finset.notMem_empty A hA)
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image good
    (fun s : Finset (Subgroup (socle G)) => Nat.card ↥(s.sup id))
    (Set.toFinite good) hnonempty
  refine ⟨s, hs.1, hs.2, ?_⟩
  by_contra htop
  let T : Subgroup (socle G) := s.sup id
  letI : (socleImage T).Normal := socleImage_sup_normal s (fun A hA => (hs.1 A hA).normal)
  have hex : ∃ N : Subgroup G, IsMinimalNormal N ∧ ¬ N ≤ socleImage T := by
    by_contra hn
    have hle : socle G ≤ socleImage T := by
      apply sSup_le
      intro N hN
      by_contra h
      exact hn ⟨N, hN, h⟩
    have hrev : socleImage T ≤ socle G := by
      rintro x ⟨y, _, rfl⟩
      exact y.property
    apply htop
    apply socleImage_injective
    rw [socleImage_top]
    exact le_antisymm hrev hle
  obtain ⟨N, hN, hNT⟩ := hex
  let A : Subgroup (socle G) := N.subgroupOf (socle G)
  have hAN : socleImage A = N := by
    change (N.subgroupOf (socle G)).map (socle G).subtype = N
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hN.le_socle]
  letI : N.Normal := hN.normal
  have hdisN : Disjoint N (socleImage T) := by
    apply disjoint_iff.mpr
    rcases hN.eq_bot_or_eq (N ⊓ socleImage T) inferInstance inf_le_left with h | h
    · exact h
    · exact False.elim (hNT (by rw [← h]; exact inf_le_right))
  have hdis : Disjoint A T := by
    apply disjoint_iff.mpr
    apply socleImage_injective
    change (A ⊓ T).map (socle G).subtype = (⊥ : Subgroup (socle G)).map _
    rw [Subgroup.map_inf _ _ _ (socle G).subtype_injective, Subgroup.map_bot]
    change socleImage A ⊓ socleImage T = ⊥
    rw [hAN]
    exact hdisN.eq_bot
  have hins : insert A s ∈ good := by
    constructor
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact hAN ▸ hN
      · exact hs.1 B hB
    · exact hs.2.insert hdis
  have hcard := hmax (insert A s) hins
  have hST : s.sup id ≤ (insert A s).sup id := Finset.sup_mono (Finset.subset_insert _ _)
  have heq : s.sup id = (insert A s).sup id :=
    Subgroup.eq_of_le_of_card_ge hST hcard
  have hAT : A ≤ T := by
    change A ≤ s.sup id
    rw [heq, Finset.sup_insert]
    exact le_sup_left
  apply hNT
  rw [← hAN]
  exact Subgroup.map_mono hAT

end Huppert
end File130

/- Huppert.SocleDirectProduct -/
section File131
/-!
# Actual direct product of the minimal normal socle factors

The multiplication homomorphism of the independent factors is bijective.
This supplies an actual group equivalence, rather than a cardinal identity
or an assumed decomposition.
-/

namespace Huppert

open scoped IsMulCommutative

section Commutative

variable {A : Type*} [CommGroup A]

/-- Multiplication gives the internal direct-product equivalence. -/
noncomputable def independentProductEquiv (s : Finset (Subgroup A))
    (hind : s.SupIndep id) (hcover : s.sup id = ⊤) :
    ((i : s) → (i : Subgroup A)) ≃* A := by
  classical
  let hc : Pairwise (fun i j : s => ∀ x y : A,
      x ∈ (i : Subgroup A) → y ∈ (j : Subgroup A) → Commute x y) :=
    fun _ _ _ x y _ _ => Commute.all x y
  apply MulEquiv.ofBijective (Subgroup.noncommPiCoprod hc)
  constructor
  · exact Subgroup.injective_noncommPiCoprod_of_iSupIndep hind.independent
  · apply MonoidHom.range_eq_top.mp
    rw [Subgroup.noncommPiCoprod_range]
    simpa only [Finset.sup_eq_iSup, id_eq, iSup_subtype] using hcover

end Commutative

variable {G : Type*} [Group G] [Finite G] [IsSolvable G]

/-- The solvable socle is an actual finite direct product of factors whose
ambient images are minimal normal subgroups. -/
theorem exists_socle_directProduct :
    ∃ s : Finset (Subgroup (socle G)),
      (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧
      s.SupIndep id ∧ s.sup id = ⊤ ∧
      Nonempty (((i : s) → (i : Subgroup (socle G))) ≃* socle G) := by
  obtain ⟨s, hmin, hind, hcover⟩ := exists_independent_socle_factors (G := G)
  exact ⟨s, hmin, hind, hcover, ⟨independentProductEquiv s hind hcover⟩⟩

end Huppert
end File131

/- Huppert.ComplementReduction -/
section File132
/-!
# Complementing an abelian normal subgroup in a Frattini-free finite group

Among the subgroups supplementing the given abelian normal subgroup, choose
one of least cardinality.  A nontrivial intersection is normal in the whole
group.  Since the Frattini subgroup is trivial, a maximal subgroup avoids
that intersection and yields a smaller supplement, a contradiction.

The proof uses well-ordering and subgroup identities.  It does not enumerate
subgroups.  The final theorem supplies an actual semidirect-product group
isomorphism using the conjugation action of the complement.
-/

namespace Huppert.ComplementReduction

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Natural-number well-ordering chooses a supplement of least cardinality. -/
theorem exists_least_supplement (V : Subgroup G) :
    ∃ H : Subgroup G, V ⊔ H = ⊤ ∧
      ∀ K : Subgroup G, V ⊔ K = ⊤ → Nat.card H ≤ Nat.card K := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ H : Subgroup G, V ⊔ H = ⊤ ∧ Nat.card H = n
  have hex : ∃ n, P n := ⟨Nat.card (⊤ : Subgroup G), ⊤, by simp, rfl⟩
  obtain ⟨H, hH, hcard⟩ := Nat.find_spec hex
  refine ⟨H, hH, ?_⟩
  intro K hK
  rw [hcard]
  exact Nat.find_min' hex ⟨K, hK, rfl⟩

/-- The intersection of an abelian normal subgroup with a supplement is
normal in the ambient group. -/
theorem inf_normal_of_abelian_supplement (V H : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hVH : V ⊔ H = ⊤) :
    (V ⊓ H).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hVH]
  apply sup_le
  · have hcent : V ≤ Subgroup.centralizer ((V ⊓ H : Subgroup G) : Set G) := by
      intro v hv
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      exact setLike_mul_comm hx.1 hv
    exact hcent.trans (Subgroup.centralizer_le_normalizer _)
  · have hHV : H ≤ Subgroup.normalizer (V : Set G) :=
      Subgroup.le_normalizer_of_normal
    have hHH : H ≤ Subgroup.normalizer (H : Set G) := Subgroup.le_normalizer
    exact (le_inf hHV hHH).trans Subgroup.inf_normalizer_le_normalizer_inf

/-- A nontrivial subgroup in a Frattini-free group is avoided by some maximal
subgroup. This is the defining intersection property of the Frattini group. -/
theorem exists_coatom_not_containing (hfrat : frattini G = ⊥)
    (R : Subgroup G) (hR : R ≠ ⊥) :
    ∃ M : Subgroup G, IsCoatom M ∧ ¬R ≤ M := by
  classical
  by_contra hnone
  have hle : R ≤ frattini G := by
    rw [frattini, Order.radical, le_iInf_iff]
    intro M
    rw [le_iInf_iff]
    intro hM
    by_contra hRM
    exact hnone ⟨M, hM, hRM⟩
  exact hR (le_bot_iff.mp (hfrat ▸ hle))

/-- Dedekind's subgroup identity in the form used to reduce a supplement. -/
theorem eq_sup_inf_of_normal_sup_top (R H M : Subgroup G) [R.Normal]
    (hRH : R ≤ H) (hRM : R ⊔ M = ⊤) : H = R ⊔ (H ⊓ M) := by
  apply SetLike.coe_injective
  calc
    (H : Set G) = (↑(R ⊔ M) : Set G) ∩ H := by
      rw [hRM, Subgroup.coe_top, Set.univ_inter]
    _ = (R : Set G) * (M : Set G) ∩ H := by rw [Subgroup.normal_mul]
    _ = (R : Set G) * ↑(M ⊓ H) := (Subgroup.mul_inf_assoc R M H hRH).symm
    _ = (↑(R ⊔ (M ⊓ H)) : Set G) := (Subgroup.normal_mul R (M ⊓ H)).symm
    _ = (↑(R ⊔ (H ⊓ M)) : Set G) := by rw [inf_comm M H]

/-- A least-order supplement to an abelian normal subgroup is disjoint from
it when the ambient Frattini subgroup is trivial. -/
theorem least_supplement_disjoint [Finite G] (V H : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hfrat : frattini G = ⊥)
    (hVH : V ⊔ H = ⊤)
    (hmin : ∀ K : Subgroup G, V ⊔ K = ⊤ → Nat.card H ≤ Nat.card K) :
    Disjoint V H := by
  classical
  apply disjoint_iff.mpr
  by_contra hne
  let R : Subgroup G := V ⊓ H
  letI : R.Normal := inf_normal_of_abelian_supplement V H hVH
  obtain ⟨M, hM, hnot⟩ := exists_coatom_not_containing hfrat R hne
  have hRM : R ⊔ M = ⊤ := by
    rw [sup_comm]
    exact codisjoint_iff.mp (hM.not_le_iff_codisjoint.mp hnot)
  have hdecomp : H = R ⊔ (H ⊓ M) :=
    eq_sup_inf_of_normal_sup_top R H M inf_le_right hRM
  have hnew : V ⊔ (H ⊓ M) = ⊤ := by
    calc
      V ⊔ (H ⊓ M) = (V ⊔ R) ⊔ (H ⊓ M) := by
        rw [sup_eq_left.mpr (show R ≤ V from inf_le_left)]
      _ = V ⊔ (R ⊔ (H ⊓ M)) := sup_assoc _ _ _
      _ = V ⊔ H := by rw [← hdecomp]
      _ = ⊤ := hVH
  have hEq : H ⊓ M = H := Subgroup.eq_of_le_of_card_ge inf_le_left
    (hmin (H ⊓ M) hnew)
  have hHM : H ≤ M := by rw [← hEq]; exact inf_le_right
  exact hnot ((show R ≤ H from inf_le_right).trans hHM)

/-- Every abelian normal subgroup of a finite group with trivial Frattini
subgroup has an actual complement, with unique product decomposition. -/
theorem exists_complement_of_frattini_eq_bot [Finite G] (V : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hfrat : frattini G = ⊥) :
    ∃ H : Subgroup G, V.IsComplement' H := by
  obtain ⟨H, hVH, hmin⟩ := exists_least_supplement V
  have hdis := least_supplement_disjoint V H hfrat hVH hmin
  refine ⟨H, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdis ?_⟩
  rw [← Subgroup.normal_mul, hVH, Subgroup.coe_top]

/-- The complement-existence conclusion expressed by lattice conditions. -/
theorem exists_disjoint_supplement_of_frattini_eq_bot [Finite G] (V : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hfrat : frattini G = ⊥) :
    ∃ H : Subgroup G, Disjoint V H ∧ V ⊔ H = ⊤ := by
  obtain ⟨H, hH⟩ := exists_complement_of_frattini_eq_bot V hfrat
  exact ⟨H, hH.disjoint, hH.sup_eq_top⟩

/-- The actual conjugation action of a subgroup on a normal subgroup. -/
noncomputable def complementAction (V H : Subgroup G) [V.Normal] : H →* MulAut V :=
  (V.normalizerMonoidHom).comp
    (Subgroup.inclusion (V.normalizer_eq_top ▸ le_top))

/-- The complement constructed above identifies the ambient group with
the corresponding semidirect product, with its genuine conjugation action. -/
theorem exists_complement_and_semidirect [Finite G] (V : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hfrat : frattini G = ⊥) :
    ∃ H : Subgroup G, V.IsComplement' H ∧
      Nonempty (V ⋊[complementAction V H] H ≃* G) := by
  obtain ⟨H, hH⟩ := exists_complement_of_frattini_eq_bot V hfrat
  exact ⟨H, hH, ⟨SemidirectProduct.mulEquivSubgroup hH⟩⟩

end Huppert.ComplementReduction
end File132

/- Huppert.SemidirectPartitionCentralizer -/
section File133
/-!
# The actual complement centralizer in an abelian-by-group semidirect product

For w in the abelian normal factor, its centralizer is the inverse image
under the complement projection of the centralizer inside the complement.
Consequently its class size is exactly that complement-centralizer index.
Equivariant coordinate maps give the orbit-index divisibility used when
assembling the vector in the structural partition.
-/

namespace Huppert.SemidirectPartition

variable {N H : Type*} [CommGroup N] [Group H]

/-- The actual subgroup C_H(w), using the canonical complement embedding. -/
def complementCentralizer (phi : H →* MulAut N) (w : N) : Subgroup H :=
  (Subgroup.centralizer ({SemidirectProduct.inl w} : Set (N ⋊[phi] H))).comap
    SemidirectProduct.inr

theorem mem_complementCentralizer_iff (phi : H →* MulAut N) (w : N) (h : H) :
    h ∈ complementCentralizer phi w ↔ phi h w = w := by
  change (SemidirectProduct.inr h : N ⋊[phi] H) ∈
    Subgroup.centralizer ({SemidirectProduct.inl w} : Set (N ⋊[phi] H)) ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro heq
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, MulAut.one_apply,
      one_mul, mul_one] using congrArg SemidirectProduct.left heq
  · intro hfix
    apply SemidirectProduct.ext
    · simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, MulAut.one_apply,
        one_mul, mul_one] using hfix
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, one_mul, mul_one]

theorem centralizer_inl_eq_comap (phi : H →* MulAut N) (w : N) :
    Subgroup.centralizer ({SemidirectProduct.inl w} : Set (N ⋊[phi] H)) =
      (complementCentralizer phi w).comap SemidirectProduct.rightHom := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  change g * SemidirectProduct.inl w = SemidirectProduct.inl w * g ↔
    g.right ∈ complementCentralizer phi w
  rw [mem_complementCentralizer_iff]
  constructor
  · intro heq
    have hleft : g.left * phi g.right w = w * g.left := by
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] using
        congrArg SemidirectProduct.left heq
    exact mul_left_cancel (hleft.trans (mul_comm w g.left))
  · intro hfix
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, hfix]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        one_mul, mul_one]

/-- The orbit index in H is the actual conjugacy class size in N semidirect H. -/
theorem classSize_inl_eq_index (phi : H →* MulAut N) (w : N) :
    classSize (SemidirectProduct.inl w : N ⋊[phi] H) =
      (complementCentralizer phi w).index := by
  rw [classSize, centralizer_inl_eq_comap]
  exact (complementCentralizer phi w).index_comap_of_surjective
    SemidirectProduct.rightHom_surjective

theorem not_dvd_complementCentralizer_index [Finite H]
    (phi : H →* MulAut N) (w : N) {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ primeSupport (SemidirectProduct.inl w : N ⋊[phi] H)) :
    ¬ p ∣ (complementCentralizer phi w).index := by
  intro hd
  apply hnot
  rw [primeSupport, classSize_inl_eq_index]
  exact (Nat.mem_primeFactors_of_ne_zero
    (complementCentralizer phi w).index_ne_zero_of_finite).mpr ⟨hp, hd⟩

theorem not_dvd_orderOf_inl_of_not_dvd_card
    (phi : H →* MulAut N) (w : N) {p : ℕ} (hnot : ¬ p ∣ Nat.card N) :
    ¬ p ∣ orderOf (SemidirectProduct.inl w : N ⋊[phi] H) := by
  rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  exact fun hd => hnot (hd.trans (orderOf_dvd_natCard w))

section Coordinates

variable {M J : Type*} [CommGroup M] [Group J]

/-- An actual equivariant coordinate map makes the source stabilizer a
subgroup of the inverse image of the coordinate stabilizer. -/
theorem complementCentralizer_le_comap_of_equivariant
    (phi : H →* MulAut N) (psi : J →* MulAut M)
    (f : N →* M) (r : H →* J)
    (heq : ∀ h n, f (phi h n) = psi (r h) (f n)) (w : N) :
    complementCentralizer phi w ≤ (complementCentralizer psi (f w)).comap r := by
  intro h hh
  apply (mem_complementCentralizer_iff psi (f w) (r h)).mpr
  have hfix := congrArg f ((mem_complementCentralizer_iff phi w h).mp hh)
  rwa [heq] at hfix

/-- Every actual coordinate quotient orbit index divides the class size
of the full vector. Surjectivity is needed only for the acting-group map. -/
theorem coordinate_classSize_dvd
    (phi : H →* MulAut N) (psi : J →* MulAut M)
    (f : N →* M) (r : H →* J) (hr : Function.Surjective r)
    (heq : ∀ h n, f (phi h n) = psi (r h) (f n)) (w : N) :
    classSize (SemidirectProduct.inl (f w) : M ⋊[psi] J) ∣
      classSize (SemidirectProduct.inl w : N ⋊[phi] H) := by
  rw [classSize_inl_eq_index, classSize_inl_eq_index]
  have hd := Subgroup.index_dvd_of_le
    (complementCentralizer_le_comap_of_equivariant phi psi f r heq w)
  rwa [(complementCentralizer psi (f w)).index_comap_of_surjective hr] at hd

theorem coordinate_primeSupport_subset [Finite H]
    (phi : H →* MulAut N) (psi : J →* MulAut M)
    (f : N →* M) (r : H →* J) (hr : Function.Surjective r)
    (heq : ∀ h n, f (phi h n) = psi (r h) (f n)) (w : N) :
    primeSupport (SemidirectProduct.inl (f w) : M ⋊[psi] J) ⊆
      primeSupport (SemidirectProduct.inl w : N ⋊[phi] H) := by
  apply Nat.primeFactors_mono (coordinate_classSize_dvd phi psi f r hr heq w)
  rw [classSize_inl_eq_index]
  exact (complementCentralizer phi w).index_ne_zero_of_finite

end Coordinates

end Huppert.SemidirectPartition
end File133

/- Huppert.SocleFactorEquivariance -/
section File134
/-!
# Equivariance of the canonical internal direct-product coordinates

The equivalence used here is exactly `independentProductEquiv`, whose
forward map multiplies the actual subgroup elements. It is not an
arbitrarily chosen equivalence from a `Nonempty` existence assertion.
Stable factors acquire actual restricted actions; inverse coordinates
are surjective homomorphisms and are proved equivariant. Normality of the
ambient socle-factor images proves the required stability under H.
-/

namespace Huppert.FactorCoordinates

open scoped BigOperators

section RestrictedAction

variable {A H : Type*} [CommGroup A] [Group H]

/-- Restrict an actual automorphism action to an invariant subgroup. -/
def restrictedAction (act : H →* MulAut A) (B : Subgroup A)
    (hstable : ∀ h x, x ∈ B → act h x ∈ B) : H →* MulAut B where
  toFun h :=
    { toFun := fun x => ⟨act h x, hstable h x x.property⟩
      invFun := fun x => ⟨act h⁻¹ x, hstable h⁻¹ x x.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change act h⁻¹ (act h (x : A)) = (x : A)
        simpa only [map_inv, MulAut.inv_apply] using (act h).symm_apply_apply (x : A)
      right_inv := by
        intro x
        apply Subtype.ext
        change act h (act h⁻¹ (x : A)) = (x : A)
        simpa only [map_inv, MulAut.inv_apply] using (act h).apply_symm_apply (x : A)
      map_mul' := by
        intro x y
        apply Subtype.ext
        exact map_mul (act h) (x : A) (y : A) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change act 1 (x : A) = (x : A)
    simp only [map_one, MulAut.one_apply]
  map_mul' h k := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (act.map_mul h k) (x : A)

@[simp]
theorem restrictedAction_coe (act : H →* MulAut A) (B : Subgroup A)
    (hstable : ∀ h x, x ∈ B → act h x ∈ B) (h : H) (x : B) :
    (restrictedAction act B hstable h x : A) = act h (x : A) := rfl

end RestrictedAction

section Coordinates

variable {A H : Type*} [CommGroup A] [Group H]
  (s : Finset (Subgroup A)) (hind : s.SupIndep id) (hcover : s.sup id = ⊤)

/-- The canonical equivalence is multiplication of the actual factors. -/
theorem independentProductEquiv_apply_eq_prod (v : (i : s) → (i : Subgroup A)) :
    independentProductEquiv s hind hcover v = ∏ i, (v i : A) := by
  classical
  change Finset.noncommProd Finset.univ (fun i : s => (v i : A))
    (fun _ _ _ _ _ => Commute.all _ _) = _
  exact Finset.noncommProd_eq_prod _ _

/-- The actual inverse-coordinate homomorphism. -/
noncomputable def coordinate (i : s) : A →* (i : Subgroup A) :=
  (Pi.evalMonoidHom (fun j : s => (j : Subgroup A)) i).comp
    (independentProductEquiv s hind hcover).symm.toMonoidHom

@[simp]
theorem coordinate_assemble (i : s) (v : (j : s) → (j : Subgroup A)) :
    coordinate s hind hcover i (independentProductEquiv s hind hcover v) = v i :=
  congrFun ((independentProductEquiv s hind hcover).symm_apply_apply v) i

theorem coordinate_surjective (i : s) : Function.Surjective (coordinate s hind hcover i) := by
  classical
  intro x
  refine ⟨independentProductEquiv s hind hcover (Pi.mulSingle i x), ?_⟩
  rw [coordinate_assemble]
  exact Pi.mulSingle_eq_same (M := fun j : s => (j : Subgroup A)) i x

variable (act : H →* MulAut A)
  (hstable : ∀ i : s, ∀ h x, x ∈ (i : Subgroup A) → act h x ∈ (i : Subgroup A))

/-- Conjugation/automorphisms commute with the canonical factor product. -/
theorem independentProductEquiv_equivariant
    (h : H) (v : (i : s) → (i : Subgroup A)) :
    independentProductEquiv s hind hcover
        (fun i => restrictedAction act (i : Subgroup A) (hstable i) h (v i)) =
      act h (independentProductEquiv s hind hcover v) := by
  classical
  rw [independentProductEquiv_apply_eq_prod, independentProductEquiv_apply_eq_prod, map_prod]
  rfl

/-- Every inverse-coordinate homomorphism is equivariant for the genuine
restricted action on its actual factor. -/
theorem coordinate_equivariant (i : s) (h : H) (x : A) :
    coordinate s hind hcover i (act h x) =
      restrictedAction act (i : Subgroup A) (hstable i) h
        (coordinate s hind hcover i x) := by
  let e := independentProductEquiv s hind hcover
  have he := independentProductEquiv_equivariant s hind hcover act hstable h (e.symm x)
  rw [e.apply_symm_apply] at he
  have hc := congrArg (coordinate s hind hcover i) he
  rw [coordinate_assemble] at hc
  exact hc.symm

end Coordinates

section Conjugation

variable {X : Type*} [Group X]

/-- Normality of the ambient image proves factor stability under the
actual complement conjugation action. -/
theorem complement_preserves_factor
    (V H : Subgroup X) [V.Normal] (B : Subgroup V)
    (hB : (B.map V.subtype).Normal) (h : H) (x : V) (hx : x ∈ B) :
    ComplementReduction.complementAction V H h x ∈ B := by
  have hximage : (x : X) ∈ B.map V.subtype := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
  have hconj := hB.conj_mem (x : X) hximage (h : X)
  obtain ⟨y, hy, hyeq⟩ := Subgroup.mem_map.mp hconj
  have heq : y = ComplementReduction.complementAction V H h x := Subtype.ext hyeq
  exact heq ▸ hy

theorem socle_factors_stable (H : Subgroup X) (s : Finset (Subgroup (socle X)))
    (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B)) :
    ∀ i : s, ∀ h x, x ∈ (i : Subgroup (socle X)) →
      ComplementReduction.complementAction (socle X) H h x ∈ (i : Subgroup (socle X)) := by
  intro i h x hx
  exact complement_preserves_factor (socle X) H (i : Subgroup (socle X))
    (hmin i.val i.property).normal h x hx

end Conjugation

section Socle

open scoped IsMulCommutative

variable {X : Type*} [Group X] [Finite X] [IsSolvable X]
  (H : Subgroup X) (s : Finset (Subgroup (socle X)))
  (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B))
  (hind : s.SupIndep id) (hcover : s.sup id = ⊤)

/-- The factor action of H supplied by actual ambient conjugation. -/
noncomputable def socleFactorAction (i : s) : H →* MulAut (i : Subgroup (socle X)) :=
  restrictedAction (ComplementReduction.complementAction (socle X) H)
    (i : Subgroup (socle X)) (socle_factors_stable H s hmin i)

omit [Finite X] in
/-- Canonical socle coordinates, with stability discharged by the
minimal-normal-factor data from `minimal_lemma`. -/
theorem socle_coordinate_equivariant (i : s) (h : H) (x : socle X) :
    coordinate s hind hcover i (ComplementReduction.complementAction (socle X) H h x) =
      socleFactorAction H s hmin i h (coordinate s hind hcover i x) :=
  coordinate_equivariant s hind hcover
    (ComplementReduction.complementAction (socle X) H)
    (socle_factors_stable H s hmin) i h x

omit [Finite X] in
theorem socle_assemble_equivariant (h : H) (v : (i : s) → (i : Subgroup (socle X))) :
    independentProductEquiv s hind hcover (fun i => socleFactorAction H s hmin i h (v i)) =
      ComplementReduction.complementAction (socle X) H h
        (independentProductEquiv s hind hcover v) :=
  independentProductEquiv_equivariant s hind hcover
    (ComplementReduction.complementAction (socle X) H)
    (socle_factors_stable H s hmin) h v

end Socle

end Huppert.FactorCoordinates
end File134

/- Huppert.PrimeExponentModule -/
section File135
/-!
# The actual module of a commutative group of prime exponent

Scalar multiplication is supplied by mathlib's `AddCommGroup.zmodModule`,
using the proved power identity.  The construction works over `ZMod n` for
every natural number n; when n is prime, the usual field instance turns it
into a vector space without any further hypothesis on the group.
-/

namespace Huppert

open scoped IsMulCommutative

variable {A : Type*} [Group A] [IsMulCommutative A]

/-- A commutative group whose elements satisfy `a ^ p = 1` has its actual
`ZMod p`-module structure after changing to additive notation. Install this
reducible non-instance with `letI := primeExponentModule p hpow`.

Primality is unnecessary for the module construction itself. To use this as
a vector space, also install `Fact p.Prime` from the proved prime hypothesis. -/
abbrev primeExponentModule (p : ℕ) (hpow : ∀ a : A, a ^ p = 1) :
    Module (ZMod p) (Additive A) :=
  AddCommGroup.zmodModule (fun a : Additive A => by
    change a.toMul ^ p = (1 : A)
    exact hpow a.toMul)

end Huppert
end File135

/- Huppert.ConjugationRepresentation -/
section File136
/-!
# The linear conjugation representation of a normal abelian subgroup

The maps are the actual conjugation automorphisms restricted to a subgroup
of the ambient group. Every additive homomorphism of `ZMod p`-modules is
`ZMod p`-linear, so the genuine conjugation homomorphism supplies the
representation without assuming a transformation law.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G]

section AnyModule

variable (N : Subgroup G) [N.Normal] [IsMulCommutative N]
  (p : ℕ) [Module (ZMod p) (Additive N)]

/-- Conjugation by a subgroup of the ambient group, as an actual linear
representation on the normal abelian subgroup. -/
def conjugationRepresentation (H : Subgroup G) :
    Representation (ZMod p) H (Additive N) where
  toFun h :=
    (MulAut.conjNormal (H := N) (h : G)).toMonoidHom.toAdditive.toZModLinearMap p
  map_one' := by
    apply LinearMap.ext
    intro n
    change (MulAut.conjNormal (H := N) (1 : G)) n.toMul = n.toMul
    exact DFunLike.congr_fun (MulAut.conjNormal (H := N)).map_one n.toMul
  map_mul' g h := by
    apply LinearMap.ext
    intro n
    change (MulAut.conjNormal (H := N) ((g : G) * (h : G))) n.toMul =
      (MulAut.conjNormal (H := N) (g : G))
        ((MulAut.conjNormal (H := N) (h : G)) n.toMul)
    exact DFunLike.congr_fun
      ((MulAut.conjNormal (H := N)).map_mul (g : G) (h : G)) n.toMul

/-- On an element written in additive notation, the representation is
precisely the normal-subgroup conjugation automorphism. -/
@[simp] theorem conjugationRepresentation_apply_ofMul
    (H : Subgroup G) (h : H) (n : N) :
    (conjugationRepresentation N p H h) (Additive.ofMul n) =
      Additive.ofMul (MulAut.conjNormal (H := N) (h : G) n) := rfl

/-- Multiplicative-coordinate form of the actual representation. -/
@[simp] theorem conjugationRepresentation_apply_toMul
    (H : Subgroup G) (h : H) (n : Additive N) :
    (conjugationRepresentation N p H h n).toMul =
      MulAut.conjNormal (H := N) (h : G) n.toMul := rfl

/-- After coercion to the ambient group, the action is `h * n * h⁻¹`. -/
theorem conjugationRepresentation_apply_toMul_coe
    (H : Subgroup G) (h : H) (n : Additive N) :
    ((conjugationRepresentation N p H h n).toMul : G) =
      (h : G) * (n.toMul : G) * (h : G)⁻¹ :=
  MulAut.conjNormal_apply (h : G) n.toMul

end AnyModule

/-- The same representation with the module structure constructed explicitly
from the proved exponent identity. The generic `conjugationRepresentation`
is convenient after installing this module with a local `letI`. -/
abbrev primeExponentConjugationRepresentation
    (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (p : ℕ) (hpow : ∀ n : N, n ^ p = 1) (H : Subgroup G) :
    (letI : Module (ZMod p) (Additive N) := primeExponentModule p hpow
     Representation (ZMod p) H (Additive N)) := by
  letI : Module (ZMod p) (Additive N) := primeExponentModule p hpow
  exact conjugationRepresentation N p H

end Huppert
end File136

/- Huppert.SocleFactorTransport -/
section File137
/-!
# Canonical transport from nested factors to their ambient images

The factor `B : Subgroup V` and its ambient image `B.map V.subtype` have
different Lean carrier types. The map used here is the canonical injective
image equivalence. It intertwines the actual conjugation actions and the
prime-field representations. In particular, stabilizer indices can be
transferred without a new mathematical assumption.
-/

namespace Huppert.FactorCoordinates

open scoped IsMulCommutative

section Ambient

variable {X : Type*} [Group X] (V H : Subgroup X) (B : Subgroup V)

/-- The canonical inclusion-image equivalence for an actual factor. -/
noncomputable def ambientFactorEquiv : B ≃* B.map V.subtype :=
  B.equivMapOfInjective V.subtype V.subtype_injective

@[simp]
theorem ambientFactorEquiv_coe (x : B) :
    (ambientFactorEquiv V B x : X) = (x : V) := rfl

variable [IsMulCommutative V] (p : ℕ) [Module (ZMod p) (Additive B)]
  [Module (ZMod p) (Additive (B.map V.subtype))]

/-- The same canonical carrier map is linear over the prime field (or
over ZMod n generally) for the actual installed module structures. -/
noncomputable def ambientFactorLinearEquiv :
    Additive B ≃ₗ[ZMod p] Additive (B.map V.subtype) := by
  apply LinearEquiv.ofBijective
    ((ambientFactorEquiv V B).toMonoidHom.toAdditive.toZModLinearMap p)
  constructor
  · intro x y hxy
    exact (ambientFactorEquiv V B).injective hxy
  · intro y
    exact ⟨Additive.ofMul ((ambientFactorEquiv V B).symm y.toMul),
      (ambientFactorEquiv V B).apply_symm_apply y.toMul⟩

@[simp]
theorem ambientFactorLinearEquiv_apply (w : Additive B) :
    ambientFactorLinearEquiv V B p w =
      Additive.ofMul (ambientFactorEquiv V B w.toMul) := rfl

variable [V.Normal] [(B.map V.subtype).Normal]

/-- The genuine H-conjugation action on the nested factor. -/
noncomputable def nestedFactorAction : H →* MulAut B :=
  restrictedAction (ComplementReduction.complementAction V H) B
    (complement_preserves_factor V H B inferInstance)

@[simp]
theorem nestedFactorAction_coe (h : H) (x : B) :
    ((nestedFactorAction V H B h x : B) : V) =
      ComplementReduction.complementAction V H h (x : V) := rfl

/-- The canonical image equivalence intertwines the two actual actions. -/
theorem ambientFactorEquiv_equivariant (h : H) (x : B) :
    ambientFactorEquiv V B (nestedFactorAction V H B h x) =
      ComplementReduction.complementAction (B.map V.subtype) H h
        (ambientFactorEquiv V B x) := by
  apply Subtype.ext
  rfl

/-- The actual ambient conjugation representation agrees with the nested
factor action under the canonical linear carrier equivalence. -/
theorem ambientFactorLinearEquiv_intertwines (h : H) (w : Additive B) :
    ambientFactorLinearEquiv V B p
        (Additive.ofMul (nestedFactorAction V H B h w.toMul)) =
      conjugationRepresentation (B.map V.subtype) p H h
        (ambientFactorLinearEquiv V B p w) := by
  change ambientFactorEquiv V B (nestedFactorAction V H B h w.toMul) = _
  apply Subtype.ext
  rfl

theorem ambientFactorLinearEquiv_fixed_iff (h : H) (w : Additive B) :
    conjugationRepresentation (B.map V.subtype) p H h
        (ambientFactorLinearEquiv V B p w) = ambientFactorLinearEquiv V B p w ↔
      nestedFactorAction V H B h w.toMul = w.toMul := by
  rw [← ambientFactorLinearEquiv_intertwines]
  constructor
  · intro hw
    exact (ambientFactorLinearEquiv V B p).injective hw
  · intro hw
    exact congrArg (ambientFactorLinearEquiv V B p) hw

end Ambient

section Stabilizers

variable {A M H : Type*} [CommGroup A] [CommGroup M] [Group H]

/-- An equivariant injective coordinate equivalence identifies the actual
complement centralizers, not only their cardinalities. -/
theorem complementCentralizer_eq_of_equivariant_equiv
    (act : H →* MulAut A) (other : H →* MulAut M) (e : A ≃* M)
    (heq : ∀ h x, e (act h x) = other h (e x)) (w : A) :
    SemidirectPartition.complementCentralizer act w =
      SemidirectPartition.complementCentralizer other (e w) := by
  ext h
  rw [SemidirectPartition.mem_complementCentralizer_iff,
    SemidirectPartition.mem_complementCentralizer_iff]
  constructor
  · intro hw
    rw [← heq, hw]
  · intro hw
    apply e.injective
    rw [heq, hw]

theorem classSize_eq_of_equivariant_equiv
    (act : H →* MulAut A) (other : H →* MulAut M) (e : A ≃* M)
    (heq : ∀ h x, e (act h x) = other h (e x)) (w : A) :
    classSize (SemidirectProduct.inl w : A ⋊[act] H) =
      classSize (SemidirectProduct.inl (e w) : M ⋊[other] H) := by
  rw [SemidirectPartition.classSize_inl_eq_index,
    SemidirectPartition.classSize_inl_eq_index,
    complementCentralizer_eq_of_equivariant_equiv act other e heq]

theorem primeSupport_eq_of_equivariant_equiv
    (act : H →* MulAut A) (other : H →* MulAut M) (e : A ≃* M)
    (heq : ∀ h x, e (act h x) = other h (e x)) (w : A) :
    primeSupport (SemidirectProduct.inl w : A ⋊[act] H) =
      primeSupport (SemidirectProduct.inl (e w) : M ⋊[other] H) := by
  rw [primeSupport, primeSupport,
    classSize_eq_of_equivariant_equiv act other e heq]

end Stabilizers

section AmbientStabilizers

variable {X : Type*} [Group X] (V H : Subgroup X) [V.Normal]
  [IsMulCommutative V] (B : Subgroup V) [(B.map V.subtype).Normal]

/-- Exact transport of the local orbit index between the nested and
ambient subgroup carriers used by the socle and linear arguments. -/
theorem ambientFactor_complementCentralizer_eq (w : B) :
    SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w =
      SemidirectPartition.complementCentralizer
        (ComplementReduction.complementAction (B.map V.subtype) H)
        (ambientFactorEquiv V B w) :=
  complementCentralizer_eq_of_equivariant_equiv
    (nestedFactorAction V H B)
    (ComplementReduction.complementAction (B.map V.subtype) H)
    (ambientFactorEquiv V B) (ambientFactorEquiv_equivariant V H B) w

end AmbientStabilizers

end Huppert.FactorCoordinates
end File137

/- Huppert.MinimalNormalPrime -/
section File138
/-!
# Prime exponent of finite solvable minimal normal subgroups

Inside an abelian normal subgroup, the elements killed by a fixed power form
an actual normal subgroup of the ambient group.  Cauchy's theorem makes this
subgroup nontrivial for a prime dividing the subgroup order.  Minimal
normality therefore makes it the whole subgroup, proving prime exponent.
The corresponding group order is then a positive power of that prime.
-/

namespace Huppert.MinimalNormalPrime

variable {G : Type*} [Group G]

/-- The elements of an abelian subgroup whose m-th powers are one, viewed
as a subgroup of the ambient group. -/
def exponentSubgroup (N : Subgroup G) [IsMulCommutative N] (m : ℕ) : Subgroup G where
  carrier := {x | x ∈ N ∧ x ^ m = 1}
  one_mem' := ⟨N.one_mem, one_pow m⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨N.mul_mem ha.1 hb.1, ?_⟩
    have hab : Commute a b := (commute_iff_eq a b).mpr (setLike_mul_comm ha.1 hb.1)
    rw [hab.mul_pow, ha.2, hb.2, mul_one]
  inv_mem' := by
    intro a ha
    refine ⟨N.inv_mem ha.1, ?_⟩
    rw [inv_pow, ha.2, inv_one]

@[simp] theorem mem_exponentSubgroup (N : Subgroup G) [IsMulCommutative N]
    (m : ℕ) (x : G) : x ∈ exponentSubgroup N m ↔ x ∈ N ∧ x ^ m = 1 := Iff.rfl

/-- The power-killed subgroup of an abelian normal subgroup is normal in
the ambient group, since conjugation commutes with taking powers. -/
theorem exponentSubgroup_normal (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (m : ℕ) : (exponentSubgroup N m).Normal := by
  constructor
  intro x hx g
  refine ⟨(inferInstance : N.Normal).conj_mem x hx.1 g, ?_⟩
  change (MulAut.conj g x) ^ m = 1
  rw [← map_pow, hx.2, map_one]

/-- The power-killed subgroup is contained in the original subgroup. -/
theorem exponentSubgroup_le (N : Subgroup G) [IsMulCommutative N] (m : ℕ) :
    exponentSubgroup N m ≤ N := fun _ hx => hx.1

end Huppert.MinimalNormalPrime

namespace Huppert.IsMinimalNormal

open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] {N : Subgroup G}

/-- For an abelian minimal normal subgroup, any prime divisor of its order
annihilates every element. The exponent conclusion is proved using Cauchy. -/
theorem pow_eq_one_of_prime_dvd_card (hN : Huppert.IsMinimalNormal N)
    [IsMulCommutative N] {p : ℕ} (hp : p.Prime) (hpd : p ∣ Nat.card N) :
    ∀ n : N, n ^ p = 1 := by
  letI : N.Normal := hN.normal
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpd
  have hnne : n ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hn
    exact hp.ne_one hn.symm
  have hnpow : n ^ p = 1 := by
    rw [← hn]
    exact pow_orderOf_eq_one n
  let T : Subgroup G := MinimalNormalPrime.exponentSubgroup N p
  have hTnormal : T.Normal := MinimalNormalPrime.exponentSubgroup_normal N p
  have hTne : T ≠ ⊥ := by
    intro hTbot
    have hnmem : (n : G) ∈ T := ⟨n.property, congrArg Subtype.val hnpow⟩
    have hngone : (n : G) = 1 := Subgroup.mem_bot.mp (hTbot ▸ hnmem)
    exact hnne (Subtype.ext hngone)
  have hT : T = N :=
    (hN.eq_bot_or_eq T hTnormal (MinimalNormalPrime.exponentSubgroup_le N p)).resolve_left hTne
  intro x
  have hx : (x : G) ∈ T := by rw [hT]; exact x.property
  exact Subtype.ext hx.2

/-- Every minimal normal subgroup of a finite solvable group has prime
exponent. Its abelianness is supplied by the proved solvable-group theorem. -/
theorem exists_prime_exponent [IsSolvable G] (hN : Huppert.IsMinimalNormal N) :
    ∃ p : ℕ, p.Prime ∧ ∀ n : N, n ^ p = 1 := by
  letI : IsMulCommutative N := hN.isMulCommutative
  have hcard : Nat.card N ≠ 1 := fun h => hN.ne_bot (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcard
  exact ⟨p, hp, hN.pow_eq_one_of_prime_dvd_card hp hpd⟩

/-- The same subgroup has order p^d with d positive, for the prime p that
annihilates every element. -/
theorem exists_prime_exponent_and_card [IsSolvable G]
    (hN : Huppert.IsMinimalNormal N) :
    ∃ p : ℕ, p.Prime ∧ (∀ n : N, n ^ p = 1) ∧
      ∃ d : ℕ, 0 < d ∧ Nat.card N = p ^ d := by
  obtain ⟨p, hp, hpow⟩ := hN.exists_prime_exponent
  letI : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p N := fun n => ⟨1, by simpa only [pow_one] using hpow n⟩
  obtain ⟨d, hd⟩ := hP.exists_card_eq
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hcard : Nat.card N = 1 := by simpa only [hd0, pow_zero] using hd
    exact hN.ne_bot (Subgroup.card_eq_one.mp hcard)
  exact ⟨p, hp, hpow, d, hdpos, hd⟩

/-- A chosen prime proved to annihilate the minimal normal subgroup. -/
noncomputable def elementaryPrime [IsSolvable G] (hN : Huppert.IsMinimalNormal N) : ℕ :=
  hN.exists_prime_exponent.choose

/-- The chosen elementary characteristic is a prime. -/
theorem elementaryPrime_prime [IsSolvable G] (hN : Huppert.IsMinimalNormal N) :
    hN.elementaryPrime.Prime :=
  hN.exists_prime_exponent.choose_spec.1

/-- Every element is killed by the chosen elementary characteristic. -/
theorem pow_elementaryPrime [IsSolvable G] (hN : Huppert.IsMinimalNormal N) (n : N) :
    n ^ hN.elementaryPrime = 1 :=
  hN.exists_prime_exponent.choose_spec.2 n

/-- The actual module on the additive type of the minimal normal subgroup.
Both commutativity and the annihilating prime used in its construction have
been proved above. Install the returned structure with `letI` when using it. -/
noncomputable abbrev elementaryModule [IsSolvable G] (hN : Huppert.IsMinimalNormal N) :
    letI : IsMulCommutative N := hN.isMulCommutative
    Module (ZMod hN.elementaryPrime) (Additive N) := by
  letI : IsMulCommutative N := hN.isMulCommutative
  exact Huppert.primeExponentModule hN.elementaryPrime hN.pow_elementaryPrime

end Huppert.IsMinimalNormal
end File138

/- Huppert.MinimalNormalRepresentation -/
section File139
/-!
# Irreducibility of the actual conjugation representation

An invariant submodule of the additive form of a minimal normal subgroup
defines an actual subgroup of the ambient group.  The abelian supplement
factor centralizes this subgroup, while invariance makes the complement
normalize it.  Since these two factors generate the ambient group, the
subgroup is normal.  Minimal normality then proves that the submodule is
zero or the whole space.
-/

namespace Huppert.MinimalNormalRepresentation

open scoped IsMulCommutative

variable {G : Type*} [Group G]
variable (N : Subgroup G) [IsMulCommutative N]
variable (p : ℕ) [Module (ZMod p) (Additive N)]

/-- The multiplicative subgroup underlying an additive submodule. -/
def subgroupOfSubmodule (S : Submodule (ZMod p) (Additive N)) : Subgroup N where
  carrier := {n | Additive.ofMul n ∈ S}
  one_mem' := S.zero_mem
  mul_mem' := fun ha hb => S.add_mem ha hb
  inv_mem' := fun ha => S.neg_mem ha

/-- The underlying subgroup embedded in the original ambient group. -/
def ambientSubgroup (S : Submodule (ZMod p) (Additive N)) : Subgroup G :=
  (subgroupOfSubmodule N p S).map N.subtype

/-- Submodule membership is exactly membership in the embedded subgroup. -/
@[simp] theorem mem_ambientSubgroup (S : Submodule (ZMod p) (Additive N)) (n : N) :
    (n : G) ∈ ambientSubgroup N p S ↔ Additive.ofMul n ∈ S :=
  Subgroup.mem_map_iff_mem N.subtype_injective

/-- The embedded subgroup lies in the minimal normal subgroup. -/
theorem ambientSubgroup_le (S : Submodule (ZMod p) (Additive N)) :
    ambientSubgroup N p S ≤ N :=
  Subgroup.map_subtype_le (subgroupOfSubmodule N p S)

/-- A trivial embedded subgroup gives the zero submodule. -/
theorem submodule_eq_bot_of_ambient_eq_bot (S : Submodule (ZMod p) (Additive N))
    (hbot : ambientSubgroup N p S = ⊥) : S = ⊥ := by
  apply le_bot_iff.mp
  intro w hw
  have hm : (w.toMul : G) ∈ ambientSubgroup N p S :=
    (mem_ambientSubgroup N p S w.toMul).mpr hw
  rw [hbot] at hm
  have hgone : (w.toMul : G) = 1 := Subgroup.mem_bot.mp hm
  have hone : w.toMul = 1 := Subtype.ext hgone
  exact (Submodule.mem_bot (ZMod p)).mpr (congrArg Additive.ofMul hone)

/-- An embedded subgroup equal to N gives the whole submodule. -/
theorem submodule_eq_top_of_ambient_eq (S : Submodule (ZMod p) (Additive N))
    (htop : ambientSubgroup N p S = N) : S = ⊤ := by
  apply top_unique
  intro w _
  have hm : (w.toMul : G) ∈ ambientSubgroup N p S := by
    rw [htop]
    exact w.toMul.property
  exact (mem_ambientSubgroup N p S w.toMul).mp hm

variable [N.Normal]

/-- Stability under the complement's genuine conjugation, together with
centralization by an abelian generating factor, gives ambient normality. -/
theorem ambientSubgroup_normal_of_conjugation_invariant
    (V H : Subgroup G) [IsMulCommutative V]
    (hNV : N ≤ V) (hVH : V ⊔ H = ⊤)
    (S : Submodule (ZMod p) (Additive N))
    (hstable : ∀ h : H, ∀ n : N, Additive.ofMul n ∈ S →
      Additive.ofMul (MulAut.conjNormal (H := N) (h : G) n) ∈ S) :
    (ambientSubgroup N p S).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hVH]
  apply sup_le
  · have hcent : V ≤ Subgroup.centralizer (ambientSubgroup N p S : Set G) := by
      intro v hv
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      exact setLike_mul_comm (hNV (ambientSubgroup_le N p S hx)) hv
    exact hcent.trans (Subgroup.centralizer_le_normalizer _)
  · apply Subgroup.le_normalizer_iff.mpr
    intro h hh x hx
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
    have hsn : Additive.ofMul n ∈ S := hn
    have hconj := hstable ⟨h, hh⟩ n hsn
    have hmem : (MulAut.conjNormal (H := N) h n : G) ∈ ambientSubgroup N p S :=
      (mem_ambientSubgroup N p S _).mpr hconj
    change h * (n : G) * h⁻¹ ∈ ambientSubgroup N p S
    exact hmem

/-- The actual linear conjugation representation has no proper nonzero
invariant submodule when N is minimal normal and V is an abelian supplement
factor. This is the invariant-subspace formulation of irreducibility. -/
theorem invariant_submodule_eq_bot_or_top (hN : Huppert.IsMinimalNormal N)
    (V H : Subgroup G) [IsMulCommutative V]
    (hNV : N ≤ V) (hVH : V ⊔ H = ⊤)
    (S : Submodule (ZMod p) (Additive N))
    (hstable : ∀ h : H, ∀ w ∈ S, conjugationRepresentation N p H h w ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have hraw : ∀ h : H, ∀ n : N, Additive.ofMul n ∈ S →
      Additive.ofMul (MulAut.conjNormal (H := N) (h : G) n) ∈ S := by
    intro h n hn
    simpa only [conjugationRepresentation_apply_ofMul] using
      hstable h (Additive.ofMul n) hn
  have hnormal := ambientSubgroup_normal_of_conjugation_invariant N p V H hNV hVH S hraw
  rcases hN.eq_bot_or_eq (ambientSubgroup N p S) hnormal (ambientSubgroup_le N p S) with
    hbot | htop
  · exact Or.inl (submodule_eq_bot_of_ambient_eq_bot N p S hbot)
  · exact Or.inr (submodule_eq_top_of_ambient_eq N p S htop)

end Huppert.MinimalNormalRepresentation

namespace Huppert.IsMinimalNormal

open scoped IsMulCommutative

variable {G : Type*} [Group G] {N : Subgroup G}

/-- The additive space associated to a minimal normal subgroup is nontrivial. -/
theorem additive_nontrivial (hN : Huppert.IsMinimalNormal N) : Nontrivial (Additive N) := by
  classical
  letI : Nontrivial N := by
    apply (Subgroup.nontrivial_iff_exists_ne_one N).mpr
    by_contra hnone
    apply hN.ne_bot
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    by_contra hne
    exact hnone ⟨x, hx, hne⟩
  infer_instance

variable [Finite G] [IsSolvable G]

/-- The actual prime-field conjugation representation attached to the
minimal normal subgroup. Its prime and module structure are the constructions
already proved in `MinimalNormalPrime`. -/
noncomputable abbrev linearRepresentation (hN : Huppert.IsMinimalNormal N) (H : Subgroup G) :
    letI : N.Normal := hN.normal
    letI : IsMulCommutative N := hN.isMulCommutative
    letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
    Representation (ZMod hN.elementaryPrime) H (Additive N) := by
  letI : N.Normal := hN.normal
  letI : IsMulCommutative N := hN.isMulCommutative
  letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
  exact conjugationRepresentation N hN.elementaryPrime H

end Huppert.IsMinimalNormal
end File139

/- Huppert.MinimalNormalIrreducible -/
section File140
/-!
# Irreducibility and simple group-algebra module of a minimal normal factor

The constructed conjugation representation is irreducible in mathlib's
native sense.  The proof uses the previously established normal-subgroup
argument for invariant submodules and the nontriviality of the minimal
normal subgroup.  The corresponding module over the group algebra is then
simple by the standard representation/submodule correspondence.
-/

namespace Huppert.IsMinimalNormal

open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] [IsSolvable G] {N : Subgroup G}

/-- The actual prime-field conjugation representation, with irreducibility
expressed by mathlib's native `Representation.IsIrreducible` proposition. -/
theorem linearRepresentation_isIrreducible (hN : Huppert.IsMinimalNormal N)
    (V H : Subgroup G) [IsMulCommutative V]
    (hNV : N ≤ V) (hVH : V ⊔ H = ⊤) :
    letI : N.Normal := hN.normal
    letI : IsMulCommutative N := hN.isMulCommutative
    letI : Fact hN.elementaryPrime.Prime := ⟨hN.elementaryPrime_prime⟩
    letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
    Representation.IsIrreducible (k := ZMod hN.elementaryPrime) (G := H)
      (V := Additive N) (hN.linearRepresentation H) := by
  letI : N.Normal := hN.normal
  letI : IsMulCommutative N := hN.isMulCommutative
  letI : Fact hN.elementaryPrime.Prime := ⟨hN.elementaryPrime_prime⟩
  letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
  letI : Nontrivial (Additive N) := hN.additive_nontrivial
  let rho := hN.linearRepresentation H
  have hne : (⊥ : Subrepresentation rho) ≠ ⊤ := by
    intro heq
    have hmod := congrArg (fun T : Subrepresentation rho => T.toSubmodule) heq
    exact bot_ne_top hmod
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := ?_ }
  intro S
  have hcases := MinimalNormalRepresentation.invariant_submodule_eq_bot_or_top
    N hN.elementaryPrime hN V H hNV hVH S.toSubmodule
    (fun h _ hw => S.apply_mem_toSubmodule h hw)
  rcases hcases with hbot | htop
  · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
  · exact Or.inr (Subrepresentation.toSubmodule_injective htop)

/-- The corresponding actual module over the prime-field group algebra of
the complement is simple. No irreducibility assumption is supplied. -/
theorem linearRepresentation_isSimpleModule (hN : Huppert.IsMinimalNormal N)
    (V H : Subgroup G) [IsMulCommutative V]
    (hNV : N ≤ V) (hVH : V ⊔ H = ⊤) :
    letI : N.Normal := hN.normal
    letI : IsMulCommutative N := hN.isMulCommutative
    letI : Fact hN.elementaryPrime.Prime := ⟨hN.elementaryPrime_prime⟩
    letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
    IsSimpleModule (MonoidAlgebra (ZMod hN.elementaryPrime) H)
      (hN.linearRepresentation H).asModule := by
  letI : N.Normal := hN.normal
  letI : IsMulCommutative N := hN.isMulCommutative
  letI : Fact hN.elementaryPrime.Prime := ⟨hN.elementaryPrime_prime⟩
  letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
  exact (Representation.irreducible_iff_isSimpleModule_asModule
    (k := ZMod hN.elementaryPrime) (G := H) (V := Additive N)
    (hN.linearRepresentation H)).mp (hN.linearRepresentation_isIrreducible V H hNV hVH)

end Huppert.IsMinimalNormal
end File140

/- Huppert.MinimalQuotient -/
section File141
/-!
# Choosing a quotient of least order

The choice is made by the well-ordering of the natural numbers, applied to
the orders of normal quotients retaining the prescribed class primes.
No list of subgroups or concrete finite groups is constructed or evaluated.
The first isomorphism theorem makes the resulting minimality apply to every
surjective image, including a further normal quotient of the selected group.
-/

namespace Huppert.MinimalQuotient

noncomputable section

/-- A normal subgroup bundled with its normality proof. -/
structure NormalKernel (G : Type*) [Group G] where
  subgroup : Subgroup G
  normal : subgroup.Normal

attribute [instance] NormalKernel.normal

variable {G : Type*} [Group G] [Fintype G]

local instance quotientFintype (N : Subgroup G) : Fintype (G ⧸ N) :=
  Fintype.ofFinite _

/-- The selected normal quotient retains every prescribed prime, and has
least cardinality among all normal quotients with that property. -/
def IsMinimal (tau : Finset ℕ) (N : NormalKernel G) : Prop :=
  tau ⊆ classPrimes (G ⧸ N.subgroup) ∧
    ∀ M : NormalKernel G, tau ⊆ classPrimes (G ⧸ M.subgroup) →
      Nat.card (G ⧸ N.subgroup) ≤ Nat.card (G ⧸ M.subgroup)

/-- Well-ordering supplies a normal quotient of least order preserving a
prescribed collection of class primes. -/
theorem exists_minimal (tau : Finset ℕ) (htau : tau ⊆ classPrimes G) :
    ∃ N : NormalKernel G, IsMinimal tau N := by
  classical
  let B : NormalKernel G := ⟨⊥, inferInstance⟩
  have hB : tau ⊆ classPrimes (G ⧸ B.subgroup) := by
    exact htau.trans (classPrimes_surjective_subset
      (QuotientGroup.quotientBot.toMonoidHom : G ⧸ (⊥ : Subgroup G) →* G)
      QuotientGroup.quotientBot.surjective)
  let P : ℕ → Prop := fun n =>
    ∃ N : NormalKernel G, tau ⊆ classPrimes (G ⧸ N.subgroup) ∧
      Nat.card (G ⧸ N.subgroup) = n
  have hex : ∃ n, P n := ⟨Nat.card (G ⧸ B.subgroup), B, hB, rfl⟩
  obtain ⟨N, hN, hcard⟩ := Nat.find_spec hex
  refine ⟨N, hN, ?_⟩
  intro M hM
  rw [hcard]
  exact Nat.find_min' hex ⟨M, hM, rfl⟩

/-- Retention of the prescribed primes is part of the minimality conclusion. -/
theorem retains {tau : Finset ℕ} {N : NormalKernel G} (hN : IsMinimal tau N) :
    tau ⊆ classPrimes (G ⧸ N.subgroup) := hN.1

/-- The first isomorphism theorem extends minimality from named normal
quotients to arbitrary surjective images retaining the prescribed primes. -/
theorem card_le_of_surjective {tau : Finset ℕ} {N : NormalKernel G}
    (hN : IsMinimal tau N) {H : Type*} [Group H] [Fintype H]
    (phi : G →* H) (hphi : Function.Surjective phi)
    (htau : tau ⊆ classPrimes H) : Nat.card (G ⧸ N.subgroup) ≤ Nat.card H := by
  let M : NormalKernel G := ⟨phi.ker, inferInstance⟩
  let e : G ⧸ phi.ker ≃* H := QuotientGroup.quotientKerEquivOfSurjective phi hphi
  have hM : tau ⊆ classPrimes (G ⧸ M.subgroup) :=
    htau.trans (classPrimes_surjective_subset e.toMonoidHom e.surjective)
  have hle := hN.2 M hM
  have heq : Nat.card (G ⧸ M.subgroup) = Nat.card H := Nat.card_congr e.toEquiv
  exact heq ▸ hle

/-- Every nontrivial normal subgroup of the selected quotient loses at least
one prescribed class prime when factored out. -/
theorem exists_missing_prime {tau : Finset ℕ} {N : NormalKernel G}
    (hN : IsMinimal tau N) (D : Subgroup (G ⧸ N.subgroup)) [D.Normal]
    (hD : D ≠ ⊥) :
    ∃ q ∈ tau, q ∉ classPrimes ((G ⧸ N.subgroup) ⧸ D) := by
  classical
  by_contra hmissing
  have hkeep : tau ⊆ classPrimes ((G ⧸ N.subgroup) ⧸ D) := by
    intro q hq
    by_contra hq'
    exact hmissing ⟨q, hq, hq'⟩
  let phi : G →* ((G ⧸ N.subgroup) ⧸ D) :=
    (QuotientGroup.mk' D).comp (QuotientGroup.mk' N.subgroup)
  have hphi : Function.Surjective phi :=
    (QuotientGroup.mk'_surjective D).comp
      (QuotientGroup.mk'_surjective N.subgroup)
  have hle := card_le_of_surjective hN phi hphi hkeep
  have hlt := Huppert.quotient_card_lt_of_ne_bot D hD
  omega

/-- The prime lost by a further quotient is a genuine prime already present
among the selected group's class primes. -/
theorem exists_prime_lost_by_normal_quotient {tau : Finset ℕ} {N : NormalKernel G}
    (hN : IsMinimal tau N) (D : Subgroup (G ⧸ N.subgroup)) [D.Normal]
    (hD : D ≠ ⊥) :
    ∃ q ∈ tau, q.Prime ∧ q ∈ classPrimes (G ⧸ N.subgroup) ∧
      q ∉ classPrimes ((G ⧸ N.subgroup) ⧸ D) := by
  obtain ⟨q, hq, hlost⟩ := exists_missing_prime hN D hD
  have hclass := hN.1 hq
  exact ⟨q, hq, prime_of_mem_classPrimes hclass, hclass, hlost⟩

/-- Exclusion of derived-group primes descends from the original group to
every normal quotient, in particular to the chosen minimal quotient. -/
theorem disjoint_derivedPrimes (tau : Finset ℕ) (N : NormalKernel G)
    (hdis : Disjoint tau (Huppert.derivedPrimes G)) :
    Disjoint tau (Huppert.derivedPrimes (G ⧸ N.subgroup)) :=
  Huppert.disjoint_derivedPrimes_quotient N.subgroup tau hdis

/-- The normal quotient required at the start of the manuscript's minimal
quotient argument, together with its actual inherited derived-prime exclusion. -/
theorem exists_minimal_with_derived_exclusion (tau : Finset ℕ)
    (htau : tau ⊆ classPrimes G) (hdis : Disjoint tau (Huppert.derivedPrimes G)) :
    ∃ N : NormalKernel G, IsMinimal tau N ∧
      Disjoint tau (Huppert.derivedPrimes (G ⧸ N.subgroup)) := by
  obtain ⟨N, hN⟩ := exists_minimal tau htau
  exact ⟨N, hN, disjoint_derivedPrimes tau N hdis⟩

end

end Huppert.MinimalQuotient
end File141

/- Huppert.NormalPSubgroup -/
section File142
/-!
# Normal prime-power subgroups outside the derived primes

A prime-power subgroup has trivial intersection with the derived subgroup
when that prime does not divide the derived-subgroup order.  If the subgroup
is normal, its commutators with the whole group lie in this intersection;
consequently it is central.
-/

namespace Huppert

variable {G : Type*} [Group G] {q : ℕ}

/-- A q-subgroup meets the derived subgroup trivially when q does not divide
the derived-subgroup cardinality. -/
theorem pSubgroup_inf_commutator_eq_bot_of_not_dvd
    (hq : q.Prime) (R : Subgroup G) (hR : IsPGroup q R)
    (hnot : ¬ q ∣ Nat.card (commutator G)) : R ⊓ commutator G = ⊥ := by
  letI : Fact q.Prime := ⟨hq⟩
  have hinf : IsPGroup q ↥(R ⊓ commutator G) := hR.to_le inf_le_left
  have hcard : Nat.card ↥(R ⊓ commutator G) = 1 :=
    hinf.card_eq_or_dvd.resolve_right (fun h =>
      hnot (h.trans (Subgroup.card_dvd_of_le inf_le_right)))
  exact Subgroup.card_eq_one.mp hcard

/-- A normal q-subgroup is central if q does not divide the derived-subgroup
cardinality. No Sylow maximality assumption is needed. -/
theorem normal_pSubgroup_le_center_of_not_dvd_commutator
    (hq : q.Prime) (R : Subgroup G) [R.Normal] (hR : IsPGroup q R)
    (hnot : ¬ q ∣ Nat.card (commutator G)) : R ≤ Subgroup.center G := by
  have hinf := pSubgroup_inf_commutator_eq_bot_of_not_dvd hq R hR hnot
  have hcommR : ⁅R, (⊤ : Subgroup G)⁆ ≤ R :=
    Subgroup.commutator_le_left R ⊤
  have hcommD : ⁅R, (⊤ : Subgroup G)⁆ ≤ commutator G :=
    Subgroup.commutator_mono le_top le_top
  have hcomm : ⁅R, (⊤ : Subgroup G)⁆ = ⊥ := by
    apply le_bot_iff.mp
    calc
      ⁅R, (⊤ : Subgroup G)⁆ ≤ R ⊓ commutator G := le_inf hcommR hcommD
      _ = ⊥ := hinf
  have hcentral := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hcentral

/-- The same centrality conclusion expressed using the genuine finite set
of derived primes. -/
theorem normal_pSubgroup_le_center_of_not_mem_derivedPrimes [Finite G]
    (hq : q.Prime) (R : Subgroup G) [R.Normal] (hR : IsPGroup q R)
    (hnot : q ∉ derivedPrimes G) : R ≤ Subgroup.center G := by
  apply normal_pSubgroup_le_center_of_not_dvd_commutator hq R hR
  intro hdiv
  apply hnot
  exact (Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := commutator G)).ne').mpr
    ⟨hq, hdiv⟩

end Huppert
end File142

/- Huppert.MinimalStructure -/
section File143
/-!
# Initial structure of the selected minimal quotient

Loss of a class prime in a quotient centralizes the image of every Sylow
subgroup for that prime.  Its commutator with the whole original group is
therefore contained in the kernel, but is nontrivial if the prime occurs in
the original class sizes.  Together with exclusion of the derived primes,
Frattini's argument proves that the selected minimal quotient has trivial
Frattini subgroup.
-/

namespace Huppert.MinimalStructure

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {q : ℕ}

local instance quotientFintype (D : Subgroup G) : Fintype (G ⧸ D) :=
  Fintype.ofFinite _

/-- A Sylow subgroup for a prime missing from the class primes is central. -/
theorem sylow_le_center_of_not_mem_classPrimes (hq : q.Prime) (P : Sylow q G)
    (hnot : q ∉ classPrimes G) : (P : Subgroup G) ≤ Subgroup.center G := by
  apply sylow_le_center_of_no_class_divisibility hq P
  intro g hdiv
  exact hnot (mem_classPrimes.mpr ⟨g, mem_primeSupport.mpr ⟨hq, hdiv⟩⟩)

/-- A class prime cannot have a central Sylow subgroup. -/
theorem sylow_not_le_center_of_mem_classPrimes (hq : q.Prime) (P : Sylow q G)
    (hmem : q ∈ classPrimes G) : ¬(P : Subgroup G) ≤ Subgroup.center G := by
  intro hP
  have hnot := (not_dvd_index_iff_exists_sylow_le hq (Subgroup.center G)).mpr ⟨P, hP⟩
  exact hnot ((mem_classPrimes_iff_dvd_center_index hq).mp hmem)

/-- Occurrence as a class prime makes the Sylow commutator nontrivial. -/
theorem sylow_commutator_ne_bot (hq : q.Prime) (P : Sylow q G)
    (hmem : q ∈ classPrimes G) : ⁅(P : Subgroup G), (⊤ : Subgroup G)⁆ ≠ ⊥ := by
  intro hbot
  apply sylow_not_le_center_of_mem_classPrimes hq P hmem
  have hcentral := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hcentral

/-- When a normal quotient loses q from its class primes, the image of a
Sylow q-subgroup is central in the actual quotient group. -/
theorem sylow_image_le_center (hq : q.Prime) (P : Sylow q G)
    (D : Subgroup G) [D.Normal] (hnot : q ∉ classPrimes (G ⧸ D)) :
    (P : Subgroup G).map (QuotientGroup.mk' D) ≤ Subgroup.center (G ⧸ D) := by
  letI : Fact q.Prime := ⟨hq⟩
  exact sylow_le_center_of_not_mem_classPrimes hq
    (P.mapSurjective (QuotientGroup.mk'_surjective D)) hnot

/-- The Sylow commutator lies in the kernel of a quotient that loses q. -/
theorem sylow_commutator_le_of_quotient_loss (hq : q.Prime) (P : Sylow q G)
    (D : Subgroup G) [D.Normal] (hnot : q ∉ classPrimes (G ⧸ D)) :
    ⁅(P : Subgroup G), (⊤ : Subgroup G)⁆ ≤ D := by
  have hcentral := sylow_image_le_center hq P D hnot
  have hmap : (⁅(P : Subgroup G), (⊤ : Subgroup G)⁆).map
      (QuotientGroup.mk' D) = ⊥ := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _
      (QuotientGroup.mk'_surjective D)]
    apply Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
    simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hcentral
  intro x hx
  have hxmap : QuotientGroup.mk' D x ∈
      (⁅(P : Subgroup G), (⊤ : Subgroup G)⁆).map (QuotientGroup.mk' D) :=
    Subgroup.mem_map_of_mem _ hx
  rw [hmap] at hxmap
  exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hxmap)

omit [Fintype G] in
/-- A central image modulo a normal subgroup has a normal full preimage. -/
theorem sup_normal_of_image_le_center (D R : Subgroup G) [D.Normal]
    (hcentral : R.map (QuotientGroup.mk' D) ≤ Subgroup.center (G ⧸ D)) :
    (D ⊔ R).Normal := by
  have hnormal : (R.map (QuotientGroup.mk' D)).Normal := by
    constructor
    intro x hx g
    have hc := Subgroup.mem_center_iff.mp (hcentral hx) g
    simpa only [hc, mul_assoc, mul_inv_cancel, mul_one] using hx
  have hpre := hnormal.comap (QuotientGroup.mk' D)
  simpa only [QuotientGroup.comap_map_mk'] using hpre

/-- Every nontrivial normal subgroup of the minimal quotient contains a
nontrivial Sylow commutator for some prescribed prime. -/
theorem exists_nontrivial_sylow_commutator_le {tau : Finset ℕ}
    {N : MinimalQuotient.NormalKernel G} (hN : MinimalQuotient.IsMinimal tau N)
    (D : Subgroup (G ⧸ N.subgroup)) [D.Normal] (hD : D ≠ ⊥) :
    ∃ q ∈ tau, q.Prime ∧ ∀ P : Sylow q (G ⧸ N.subgroup),
      ⁅(P : Subgroup (G ⧸ N.subgroup)), (⊤ : Subgroup (G ⧸ N.subgroup))⁆ ≠ ⊥ ∧
        ⁅(P : Subgroup (G ⧸ N.subgroup)), (⊤ : Subgroup (G ⧸ N.subgroup))⁆ ≤ D := by
  obtain ⟨q, hq, hprime, hclass, hlost⟩ :=
    MinimalQuotient.exists_prime_lost_by_normal_quotient hN D hD
  refine ⟨q, hq, hprime, ?_⟩
  intro P
  exact ⟨sylow_commutator_ne_bot hprime P hclass,
    sylow_commutator_le_of_quotient_loss hprime P D hlost⟩

/-- Excluding the prescribed primes from the original derived subgroup
centralizes each normal q-subgroup of the selected quotient. -/
theorem normal_pSubgroup_le_center_in_quotient {tau : Finset ℕ}
    (N : MinimalQuotient.NormalKernel G)
    (hdis : Disjoint tau (derivedPrimes G)) (hq : q.Prime) (hqtau : q ∈ tau)
    (R : Subgroup (G ⧸ N.subgroup)) [R.Normal] (hR : IsPGroup q R) :
    R ≤ Subgroup.center (G ⧸ N.subgroup) := by
  apply normal_pSubgroup_le_center_of_not_mem_derivedPrimes hq R hR
  exact fun h => Finset.disjoint_left.mp
    (MinimalQuotient.disjoint_derivedPrimes tau N hdis) hqtau h

/-- The selected least-order quotient has trivial Frattini subgroup.
This follows from its proved prime-loss property, Frattini's argument, and
the centrality of normal prime-power subgroups outside the derived primes. -/
theorem frattini_eq_bot {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) :
    frattini (G ⧸ N.subgroup) = ⊥ := by
  classical
  let X := G ⧸ N.subgroup
  change frattini X = ⊥
  by_contra hfrat
  obtain ⟨q, hqtau, hq, hclass, hlost⟩ :=
    MinimalQuotient.exists_prime_lost_by_normal_quotient hN (frattini X) hfrat
  letI : Fact q.Prime := ⟨hq⟩
  let P : Sylow q X := chosenSylow q X
  have hcentral := sylow_image_le_center hq P (frattini X) hlost
  letI : (frattini X ⊔ (P : Subgroup X)).Normal :=
    sup_normal_of_image_le_center (frattini X) (P : Subgroup X) hcentral
  have hargument := Sylow.normalizer_sup_eq_top'
    (N := frattini X ⊔ (P : Subgroup X)) P le_sup_right
  have hPN : (P : Subgroup X) ≤ Subgroup.normalizer (P : Set X) :=
    Subgroup.le_normalizer
  have hsup : Subgroup.normalizer (P : Set X) ⊔ frattini X = ⊤ := by
    rw [sup_comm (frattini X) (P : Subgroup X), ← sup_assoc] at hargument
    rw [sup_eq_left.mpr hPN] at hargument
    exact hargument
  have hnormalizer := frattini_nongenerating hsup
  letI : (P : Subgroup X).Normal := Subgroup.normalizer_eq_top_iff.mp hnormalizer
  have hP := normal_pSubgroup_le_center_in_quotient N hdis hq hqtau
    (P : Subgroup X) P.isPGroup'
  exact sylow_not_le_center_of_mem_classPrimes hq P hclass hP

end

end Huppert.MinimalStructure
end File143

/- Huppert.MinimalCenter -/
section File144
/-! The selected minimal quotient has trivial center. -/

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G]

/-- The least quotient retaining the prescribed class primes is centerless
when those primes avoid the original derived group. The central Frattini
lemma replaces the element-order calculation in the manuscript. -/
theorem center_eq_bot {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) :
    Subgroup.center (G ⧸ N.subgroup) = ⊥ := by
  classical
  let X := G ⧸ N.subgroup
  change Subgroup.center X = ⊥
  by_contra hZ
  obtain ⟨q, _, hq, hcomm⟩ := exists_nontrivial_sylow_commutator_le hN
    (Subgroup.center X) hZ
  let P := chosenSylow q X
  obtain ⟨hne, hle⟩ := hcomm P
  apply hne
  apply le_bot_iff.mp
  have hderived : ⁅(P : Subgroup X), (⊤ : Subgroup X)⁆ ≤ commutator X :=
    Subgroup.commutator_mono le_top le_top
  have htriv : Subgroup.center X ⊓ commutator X = ⊥ :=
    center_inf_commutator_eq_bot_of_frattini_eq_bot (frattini_eq_bot hN hdis)
  exact (le_inf hle hderived).trans (le_of_eq htriv)

end Huppert.MinimalStructure
end File144

/- Huppert.MinimalPrimeAvoidance -/
section File145
/-!
# Prime exclusion for the abelian normal factor

In a finite centerless group, a prime outside the derived-subgroup order
cannot divide an abelian normal subgroup.  Its prime-torsion subgroup would
otherwise be a nontrivial normal prime-power subgroup, hence central.
This applies directly to the whole socle of the selected minimal quotient.
-/

namespace Huppert

variable {G : Type*} [Group G] [Finite G] {q : ℕ}

/-- The order of an abelian normal subgroup of a centerless finite group
has no prime divisor outside the derived-subgroup order. -/
theorem not_dvd_card_abelian_normal_of_center_eq_bot
    (V : Subgroup G) [V.Normal] [IsMulCommutative V]
    (hcenter : Subgroup.center G = ⊥) (hq : q.Prime)
    (hnot : q ∉ derivedPrimes G) : ¬ q ∣ Nat.card V := by
  intro hdiv
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := V) q hdiv
  have hvne : v ≠ 1 := by
    intro heq
    rw [heq, orderOf_one] at hv
    exact hq.ne_one hv.symm
  have hvpow : v ^ q = 1 := by
    rw [← hv]
    exact pow_orderOf_eq_one v
  let T : Subgroup G := MinimalNormalPrime.exponentSubgroup V q
  letI : T.Normal := MinimalNormalPrime.exponentSubgroup_normal V q
  have hT : IsPGroup q T := by
    intro t
    refine ⟨1, ?_⟩
    apply Subtype.ext
    change (t : G) ^ (q ^ 1) = 1
    simpa only [pow_one] using t.property.2
  have hcentral : T ≤ Subgroup.center G :=
    normal_pSubgroup_le_center_of_not_mem_derivedPrimes hq T hT hnot
  have hvT : (v : G) ∈ T := ⟨v.property, congrArg Subtype.val hvpow⟩
  have hvbot : (v : G) ∈ (⊥ : Subgroup G) := hcenter ▸ hcentral hvT
  exact hvne (Subtype.ext (Subgroup.mem_bot.mp hvbot))

end Huppert

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G] {q : ℕ}

/-- Every abelian normal subgroup of the selected minimal quotient has
order prime to every prescribed prime. -/
theorem not_dvd_card_abelian_normal_in_minimal_quotient
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (V : Subgroup (G ⧸ N.subgroup)) [V.Normal] [IsMulCommutative V]
    (hq : q.Prime) (hqtau : q ∈ tau) : ¬ q ∣ Nat.card V := by
  apply not_dvd_card_abelian_normal_of_center_eq_bot V (center_eq_bot hN hdis) hq
  exact fun h => Finset.disjoint_left.mp
    (MinimalQuotient.disjoint_derivedPrimes tau N hdis) hqtau h

/-- The actual socle of the selected solvable minimal quotient avoids all
prescribed primes. This proves the whole-factor prime exclusion directly. -/
theorem not_dvd_card_socle [IsSolvable G]
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (hq : q.Prime) (hqtau : q ∈ tau) :
    ¬ q ∣ Nat.card (socle (G ⧸ N.subgroup)) :=
  not_dvd_card_abelian_normal_in_minimal_quotient hN hdis
    (socle (G ⧸ N.subgroup)) hq hqtau

/-- In particular every actual minimal normal factor avoids the prescribed
primes, without assuming a prime-power description as extra data. -/
theorem not_dvd_card_minimal_normal [IsSolvable G]
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (D : Subgroup (G ⧸ N.subgroup)) (hD : IsMinimalNormal D)
    (hq : q.Prime) (hqtau : q ∈ tau) : ¬ q ∣ Nat.card D := by
  letI : D.Normal := hD.normal
  letI : IsMulCommutative D := hD.isMulCommutative
  exact not_dvd_card_abelian_normal_in_minimal_quotient hN hdis D hq hqtau

end Huppert.MinimalStructure
end File145

/- Huppert.SocleComplement -/
section File146
/-!
# A faithful complement to the socle

The centralizer inside a complement is normal in the ambient group. Since
every nontrivial normal subgroup meets the socle, that centralizer is trivial.
The result includes injectivity of the actual conjugation homomorphism.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The elements of a supplement centralizing a normal subgroup form a
normal subgroup of the ambient group. -/
theorem supplement_inf_centralizer_normal (V H : Subgroup G) [V.Normal]
    (hcover : V ⊔ H = ⊤) : (H ⊓ Subgroup.centralizer (V : Set G)).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hcover]
  apply sup_le
  · have hc : V ≤ Subgroup.centralizer
        ((H ⊓ Subgroup.centralizer (V : Set G) : Subgroup G) : Set G) :=
      Subgroup.le_centralizer_iff.mpr inf_le_right
    exact hc.trans (Subgroup.centralizer_le_normalizer _)
  · exact (le_inf Subgroup.le_normalizer
      (show H ≤ Subgroup.normalizer
        (Subgroup.centralizer (V : Set G) : Set G) from Subgroup.le_normalizer_of_normal)).trans
      Subgroup.inf_normalizer_le_normalizer_inf

/-- A complement to a normal subgroup containing the socle has trivial
centralizer on that normal subgroup. -/
theorem complement_inf_centralizer_eq_bot [Finite G]
    (V H : Subgroup G) [V.Normal] (hsocle : socle G ≤ V)
    (hcomp : V.IsComplement' H) : H ⊓ Subgroup.centralizer (V : Set G) = ⊥ := by
  let D := H ⊓ Subgroup.centralizer (V : Set G)
  letI : D.Normal := supplement_inf_centralizer_normal V H hcomp.sup_eq_top
  apply normal_eq_bot_of_disjoint_socle D
  exact hcomp.disjoint.symm.mono inf_le_left hsocle

/-- The conjugation action of the complement is faithful as an actual
homomorphism to automorphisms of the normal subgroup. -/
theorem complementAction_injective [Finite G]
    (V H : Subgroup G) [V.Normal] (hsocle : socle G ≤ V)
    (hcomp : V.IsComplement' H) :
    Function.Injective (ComplementReduction.complementAction V H) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro h hh
  have hcent : (h : G) ∈ Subgroup.centralizer (V : Set G) := by
    apply (normalizer_action_eq_one_iff V
      ⟨(h : G), Subgroup.le_normalizer_of_normal (show (h : G) ∈ (⊤ : Subgroup G) from trivial)⟩).mp
    exact hh
  have hmem : (h : G) ∈ H ⊓ Subgroup.centralizer (V : Set G) := ⟨h.property, hcent⟩
  rw [complement_inf_centralizer_eq_bot V H hsocle hcomp] at hmem
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hmem))

/-- A finite solvable Frattini-free group is an actual semidirect product
of its abelian socle and a complement acting faithfully on that socle. -/
theorem exists_faithful_socle_complement [Finite G] [IsSolvable G]
    (hfrat : frattini G = ⊥) :
    ∃ H : Subgroup G, (socle G).IsComplement' H ∧
      Function.Injective (ComplementReduction.complementAction (socle G) H) ∧
      Nonempty ((socle G) ⋊[ComplementReduction.complementAction (socle G) H] H ≃* G) := by
  obtain ⟨H, hcomp, hequiv⟩ :=
    ComplementReduction.exists_complement_and_semidirect (socle G) hfrat
  exact ⟨H, hcomp, complementAction_injective (socle G) H le_rfl hcomp, hequiv⟩

end Huppert
end File146

/- Huppert.MinimalCentralElements -/
section File147
/-!
# Central prime-order elements separating minimal normal factors

The prime lost on quotienting by a minimal normal factor yields a Sylow
subgroup inside the actual socle complement. Its commutators lie in that
factor. It is therefore central in the complement and centralizes every
other minimal normal subgroup. Cauchy's theorem selects a prime-order
element; faithfulness on the socle proves that its action on the selected
factor is nontrivial.
-/

namespace Huppert.MinimalCentralElements

variable {G : Type*} [Group G]

/-- If all commutators with P lie in D, and the commutators with K also
lie in K, disjointness of D and K makes P centralize K. -/
theorem le_centralizer_of_commutator_le_disjoint
    (P D K : Subgroup G)
    (hPD : ⁅P, (⊤ : Subgroup G)⁆ ≤ D)
    (hPK : ⁅P, K⁆ ≤ K) (hdis : Disjoint K D) :
    P ≤ Subgroup.centralizer (K : Set G) := by
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  apply le_bot_iff.mp
  have hD : ⁅P, K⁆ ≤ D :=
    (Subgroup.commutator_mono le_rfl le_top).trans hPD
  exact (le_inf hPK hD).trans (le_of_eq hdis.eq_bot)

/-- The preceding criterion for a second normal subgroup. -/
theorem le_centralizer_normal_of_commutator_le_disjoint
    (P D K : Subgroup G) [K.Normal]
    (hPD : ⁅P, (⊤ : Subgroup G)⁆ ≤ D) (hdis : Disjoint K D) :
    P ≤ Subgroup.centralizer (K : Set G) :=
  le_centralizer_of_commutator_le_disjoint P D K hPD
    (Subgroup.commutator_le_right P K) hdis

/-- A Sylow subgroup inside a complement becomes central in that complement
when its ambient commutators lie in a disjoint normal factor. -/
theorem le_centralizer_complement_of_commutator_le
    (P D V H : Subgroup G) (hcomp : V.IsComplement' H)
    (hPH : P ≤ H) (hDV : D ≤ V)
    (hPD : ⁅P, (⊤ : Subgroup G)⁆ ≤ D) :
    P ≤ Subgroup.centralizer (H : Set G) := by
  apply le_centralizer_of_commutator_le_disjoint P D H hPD
  · exact (Subgroup.commutator_le_sup P H).trans (sup_le hPH le_rfl)
  · exact hcomp.disjoint.symm.mono le_rfl hDV

end Huppert.MinimalCentralElements

namespace Huppert.MinimalStructure

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [IsSolvable G]

local instance centralElementsQuotientFintype (D : Subgroup G) : Fintype (G ⧸ D) :=
  Fintype.ofFinite _

/-- For each actual minimal normal subgroup of the selected quotient, an
actual prime-order central element of its socle complement centralizes
every other minimal normal subgroup and acts nontrivially on this one. -/
theorem exists_central_prime_order_element
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (H : Subgroup (G ⧸ N.subgroup))
    (hcomp : (socle (G ⧸ N.subgroup)).IsComplement' H)
    (D : Subgroup (G ⧸ N.subgroup)) (hD : IsMinimalNormal D) :
    ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
      orderOf z = b ∧ z ∈ Subgroup.center H ∧
      (∀ E : Subgroup (G ⧸ N.subgroup), IsMinimalNormal E → E ≠ D →
        (z : G ⧸ N.subgroup) ∈ Subgroup.centralizer (E : Set (G ⧸ N.subgroup))) ∧
      (z : G ⧸ N.subgroup) ∉ Subgroup.centralizer (D : Set (G ⧸ N.subgroup)) := by
  classical
  let X := G ⧸ N.subgroup
  letI : D.Normal := hD.normal
  obtain ⟨b, hbtau, hb, hbclass, hblost⟩ :=
    MinimalQuotient.exists_prime_lost_by_normal_quotient hN D hD.ne_bot
  letI : Fact b.Prime := ⟨hb⟩
  have hbV : ¬ b ∣ Nat.card (socle X) := not_dvd_card_socle hN hdis hb hbtau
  have hbindex : ¬ b ∣ H.index := by
    rw [hcomp.index_eq_card]
    exact hbV
  obtain ⟨P, hPH⟩ := (not_dvd_index_iff_exists_sylow_le hb H).mp hbindex
  have hPD : ⁅(P : Subgroup X), (⊤ : Subgroup X)⁆ ≤ D :=
    sylow_commutator_le_of_quotient_loss hb P D hblost
  have hPHcent : (P : Subgroup X) ≤ Subgroup.centralizer (H : Set X) :=
    MinimalCentralElements.le_centralizer_complement_of_commutator_le
      (P : Subgroup X) D (socle X) H hcomp hPH hD.le_socle hPD
  have hother (E : Subgroup X) (hE : IsMinimalNormal E) (hne : E ≠ D) :
      (P : Subgroup X) ≤ Subgroup.centralizer (E : Set X) := by
    letI : E.Normal := hE.normal
    exact MinimalCentralElements.le_centralizer_normal_of_commutator_le_disjoint
      (P : Subgroup X) D E hPD (hE.disjoint_of_ne hD hne)
  have hbcard : b ∣ Nat.card X :=
    ((mem_classPrimes_iff_dvd_center_index hb).mp hbclass).trans
      (Subgroup.center X).index_dvd_card
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := P) b
    (P.dvd_card_of_dvd_card hbcard)
  let z : H := ⟨(u : X), hPH u.property⟩
  have hzorder : orderOf z = b := by
    calc
      orderOf z = orderOf (z : X) :=
        (orderOf_injective H.subtype H.subtype_injective z).symm
      _ = orderOf u :=
        orderOf_injective (P : Subgroup X).subtype (P : Subgroup X).subtype_injective u
      _ = b := hu
  have hzcenter : z ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro h
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp (hPHcent u.property) (h : X) h.property
  have hzother (E : Subgroup X) (hE : IsMinimalNormal E) (hne : E ≠ D) :
      (z : X) ∈ Subgroup.centralizer (E : Set X) := hother E hE hne u.property
  refine ⟨b, hbtau, hb, z, hzorder, hzcenter, hzother, ?_⟩
  intro hzD
  have hzV : (z : X) ∈ Subgroup.centralizer (socle X : Set X) := by
    apply (le_centralizer_singleton_iff_mem_centralizer (socle X) (z : X)).mp
    apply sSup_le
    intro E hE
    apply (le_centralizer_singleton_iff_mem_centralizer E (z : X)).mpr
    by_cases hED : E = D
    · simpa only [hED] using hzD
    · exact hzother E hE hED
  have hzbot : (z : X) ∈ (⊥ : Subgroup X) := by
    rw [← complement_inf_centralizer_eq_bot (socle X) H le_rfl hcomp]
    exact ⟨z.property, hzV⟩
  have hzone : z = 1 := Subtype.ext (Subgroup.mem_bot.mp hzbot)
  rw [hzone, orderOf_one] at hzorder
  exact hb.ne_one hzorder.symm

end

end Huppert.MinimalStructure
end File147

/- Huppert.MinimalFixedPoints -/
section File148
/-!
# Fixed-point-free action on the selected factor

For a central element of a complement, the fixed subgroup in an abelian
minimal normal factor is normal in the whole group. Minimal normality and
the previously proved nontrivial action force that fixed subgroup to be
trivial. The statement is expressed using actual ambient centralizers.
-/

namespace Huppert.IsMinimalNormal

variable {G : Type*} [Group G] {D : Subgroup G}

/-- A central element of a supplement makes its fixed subgroup in D normal
in the whole group, when an abelian subgroup containing D completes the
supplement to the whole group. -/
theorem inf_centralizer_normal (hD : Huppert.IsMinimalNormal D)
    (V H : Subgroup G) [IsMulCommutative V]
    (hDV : D ≤ V) (hVH : V ⊔ H = ⊤)
    (z : H) (hz : z ∈ Subgroup.center H) :
    (D ⊓ Subgroup.centralizer ({(z : G)} : Set G)).Normal := by
  let C := D ⊓ Subgroup.centralizer ({(z : G)} : Set G)
  have hHC : H ≤ Subgroup.centralizer ({(z : G)} : Set G) := by
    intro h hh
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨h, hh⟩)
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hVH]
  apply sup_le
  · have hVC : V ≤ Subgroup.centralizer (C : Set G) := by
      intro v hv
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      exact setLike_mul_comm (hDV hx.1) hv
    exact hVC.trans (Subgroup.centralizer_le_normalizer _)
  · apply Subgroup.le_normalizer_iff.mpr
    intro h hh x hx
    refine ⟨hD.normal.conj_mem x hx.1 h, ?_⟩
    exact (Subgroup.centralizer ({(z : G)} : Set G)).mul_mem
      ((Subgroup.centralizer ({(z : G)} : Set G)).mul_mem (hHC hh) hx.2)
      ((Subgroup.centralizer ({(z : G)} : Set G)).inv_mem (hHC hh))

/-- A nontrivial action by a central complement element has no nonidentity
fixed point on the actual minimal normal subgroup. -/
theorem inf_centralizer_eq_bot (hD : Huppert.IsMinimalNormal D)
    (V H : Subgroup G) [IsMulCommutative V]
    (hDV : D ≤ V) (hVH : V ⊔ H = ⊤)
    (z : H) (hz : z ∈ Subgroup.center H)
    (hnontriv : (z : G) ∉ Subgroup.centralizer (D : Set G)) :
    D ⊓ Subgroup.centralizer ({(z : G)} : Set G) = ⊥ := by
  rcases hD.eq_bot_or_eq (D ⊓ Subgroup.centralizer ({(z : G)} : Set G))
    (hD.inf_centralizer_normal V H hDV hVH z hz) inf_le_left with hbot | hwhole
  · exact hbot
  · apply False.elim
    apply hnontriv
    apply (le_centralizer_singleton_iff_mem_centralizer D (z : G)).mp
    rw [← hwhole]
    exact inf_le_right

/-- The preceding ambient-centralizer statement in elementwise form. -/
theorem eq_one_of_commute_central_complement
    (hD : Huppert.IsMinimalNormal D)
    (V H : Subgroup G) [IsMulCommutative V]
    (hDV : D ≤ V) (hVH : V ⊔ H = ⊤)
    (z : H) (hz : z ∈ Subgroup.center H)
    (hnontriv : (z : G) ∉ Subgroup.centralizer (D : Set G))
    (d : D) (hd : Commute (d : G) (z : G)) : d = 1 := by
  have hmem : (d : G) ∈ D ⊓ Subgroup.centralizer ({(z : G)} : Set G) :=
    ⟨d.property, Subgroup.mem_centralizer_singleton_iff.mpr hd.eq⟩
  rw [hD.inf_centralizer_eq_bot V H hDV hVH z hz hnontriv] at hmem
  exact Subtype.ext (Subgroup.mem_bot.mp hmem)

end Huppert.IsMinimalNormal

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G] [IsSolvable G]

/-- The complete central-element conclusion for a minimal normal factor:
the chosen prime-order central element fixes only the identity in that
factor and fixes every element in each other minimal normal subgroup. -/
theorem exists_central_prime_order_element_fixedPointFree
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (H : Subgroup (G ⧸ N.subgroup))
    (hcomp : (socle (G ⧸ N.subgroup)).IsComplement' H)
    (D : Subgroup (G ⧸ N.subgroup)) (hD : IsMinimalNormal D) :
    ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
      orderOf z = b ∧ z ∈ Subgroup.center H ∧
      D ⊓ Subgroup.centralizer ({(z : G ⧸ N.subgroup)} : Set (G ⧸ N.subgroup)) = ⊥ ∧
      ∀ E : Subgroup (G ⧸ N.subgroup), IsMinimalNormal E → E ≠ D →
        E ⊓ Subgroup.centralizer ({(z : G ⧸ N.subgroup)} : Set (G ⧸ N.subgroup)) = E := by
  obtain ⟨b, hb, hbprime, z, hzorder, hzcenter, hzother, hznontriv⟩ :=
    exists_central_prime_order_element hN hdis H hcomp D hD
  refine ⟨b, hb, hbprime, z, hzorder, hzcenter, ?_, ?_⟩
  · exact hD.inf_centralizer_eq_bot (socle (G ⧸ N.subgroup)) H
      hD.le_socle hcomp.sup_eq_top z hzcenter hznontriv
  · intro E hE hne
    apply inf_eq_left.mpr
    exact (le_centralizer_singleton_iff_mem_centralizer E (z : G ⧸ N.subgroup)).mpr
      (hzother E hE hne)

end Huppert.MinimalStructure
end File148

/- Huppert.MinimalLinearFixedPoints -/
section File149
/-!
# Fixed vectors for the actual prime-field conjugation representation

The ambient-group centralizer statements imply that the genuine linear
conjugation action has zero fixed space on the selected minimal normal
factor. The module structure is the actual one installed by the caller,
in particular the previously constructed prime-exponent module.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G]
variable (D : Subgroup G) [D.Normal] [IsMulCommutative D]
variable (p : ℕ) [Module (ZMod p) (Additive D)]

/-- A fixed vector in the genuine conjugation representation is exactly an
element of D commuting with the acting element in the ambient group. -/
theorem conjugation_fixed_iff_commute (H : Subgroup G) (z : H) (w : Additive D) :
    conjugationRepresentation D p H z w = w ↔ Commute (w.toMul : G) (z : G) := by
  constructor
  · intro hw
    have hg := congrArg (fun x : Additive D => (x.toMul : G)) hw
    rw [conjugationRepresentation_apply_toMul_coe] at hg
    exact (commute_iff_eq _ _).mpr ((mul_inv_eq_iff_eq_mul.mp hg).symm)
  · intro hw
    change (conjugationRepresentation D p H z w).toMul = w.toMul
    apply Subtype.ext
    rw [conjugationRepresentation_apply_toMul_coe]
    exact mul_inv_eq_iff_eq_mul.mpr hw.eq.symm

/-- For a central element of a complement acting nontrivially on a minimal
normal factor, the actual prime-field representation has no nonzero fixed
vector. No irreducibility assumption is added. -/
theorem conjugation_fixed_eq_zero (hD : IsMinimalNormal D)
    (V H : Subgroup G) [IsMulCommutative V]
    (hDV : D ≤ V) (hVH : V ⊔ H = ⊤)
    (z : H) (hz : z ∈ Subgroup.center H)
    (hnontriv : (z : G) ∉ Subgroup.centralizer (D : Set G))
    (w : Additive D) (hw : conjugationRepresentation D p H z w = w) : w = 0 := by
  have hc := (conjugation_fixed_iff_commute D p H z w).mp hw
  have hone := hD.eq_one_of_commute_central_complement V H hDV hVH z hz hnontriv w.toMul hc
  exact congrArg Additive.ofMul hone

end Huppert
end File149

/- Huppert.LinearSocleFactor -/
section File150
/-!
# Applying the full linear proposition to one actual socle factor

The characteristic, module structure, nontriviality and irreducibility
are derived from the actual minimal normal ambient image. The canonical
image equivalence transfers the selected vector and its exact stabilizer
back to the nested factor. `LinearInput` is the intermediate interface;
its proof is supplied by `ClosedMainTheorems.linearInput_of_four_literature`.
-/

namespace Huppert.FactorCoordinates

open scoped IsMulCommutative
open LinearClassification

universe u

section Stabilizer

variable {X : Type u} [Group X] (V H : Subgroup X) [V.Normal]
  [IsMulCommutative V] (B : Subgroup V) [(B.map V.subtype).Normal]
  (p : ℕ) [Module (ZMod p) (Additive (B.map V.subtype))]

/-- Exact fixed-vector correspondence with no extra module structure on
the nested carrier. Both sides are genuine conjugation actions. -/
theorem ambient_fixed_iff_nested (h : H) (w : B) :
    conjugationRepresentation (B.map V.subtype) p H h
        (Additive.ofMul (ambientFactorEquiv V B w)) =
      Additive.ofMul (ambientFactorEquiv V B w) ↔
    nestedFactorAction V H B h w = w := by
  constructor
  · intro hf
    apply (ambientFactorEquiv V B).injective
    apply Subtype.ext
    exact congrArg (fun t : Additive (B.map V.subtype) => (t.toMul : X)) hf
  · intro hf
    change (conjugationRepresentation (B.map V.subtype) p H h
      (Additive.ofMul (ambientFactorEquiv V B w))).toMul = ambientFactorEquiv V B w
    apply Subtype.ext
    exact congrArg (fun t : B => ((t : V) : X)) hf

/-- The representation stabilizer is the exact nested complement
centralizer, so orbit divisibility transports by equality. -/
theorem ambient_vectorStabilizer_eq_nested [Fact p.Prime] (w : B) :
    vectorStabilizer (conjugationRepresentation (B.map V.subtype) p H)
        (Additive.ofMul (ambientFactorEquiv V B w)) =
      SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w := by
  ext h
  rw [SemidirectPartition.mem_complementCentralizer_iff]
  exact ambient_fixed_iff_nested V H B p h w

end Stabilizer

section Factor

variable {X : Type u} [Group X]
  (V H : Subgroup X) [V.Normal] [IsMulCommutative V]
  (B : Subgroup V) [(B.map V.subtype).Normal]

/-- The conclusion of Proposition 3.1 on the nested factor carrier. -/
def NestedLinearConclusion (tau : Set ℕ) (w : B) : Prop :=
  w ≠ 1 ∧ ∀ q ∈ tau, ∀ Q : Sylow q H,
    (∃ h ∈ Q, ∃ v : B, nestedFactorAction V H B h v ≠ v) →
    ¬ q ∣ (SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w).index →
    ∃ F : FrobeniusData H q,
      F.ell ∣ (SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w).index

variable [Finite X] [IsSolvable X]

/-- A minimal normal ambient factor supplies every hypothesis needed for
Proposition 3.1. Only that exact proposition is a parameter. -/
theorem exists_nested_factor_vector (hlinear : LinearInput.{u, u})
    (hB : IsMinimalNormal (B.map V.subtype)) (hcover : V ⊔ H = ⊤)
    (tau : Set ℕ) (hprime : ∀ p ∈ tau, p.Prime)
    (havoid : ∀ p ∈ tau, ¬ p ∣ Nat.card V)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hYcard : ∀ p ∈ tau, ¬ p ∣ Nat.card Y)
    (hYindex : ∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ tau)
    (z : H) (b : ℕ) (hb : b.Prime) (hbtau : b ∈ tau)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (hfixed : (B.map V.subtype) ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥) :
    ∃ w : B, NestedLinearConclusion V H B tau w := by
  classical
  let D := B.map V.subtype
  let r := hB.elementaryPrime
  letI : Fintype H := Fintype.ofFinite _
  letI : IsMulCommutative D := hB.isMulCommutative
  letI : Fact r.Prime := ⟨hB.elementaryPrime_prime⟩
  letI : Module (ZMod r) (Additive D) := hB.elementaryModule
  letI : Nontrivial (Additive D) := hB.additive_nontrivial
  let rho := hB.linearRepresentation H
  have hDV : D ≤ V := Subgroup.map_subtype_le B
  letI : Representation.IsIrreducible rho :=
    hB.linearRepresentation_isIrreducible V H hDV hcover
  have hrnot : r ∉ tau := by
    intro hrtau
    have hP : IsPGroup r D := fun x => ⟨1, by
      simpa only [pow_one] using hB.pow_elementaryPrime x⟩
    have hd : r ∣ Nat.card D := hP.card_eq_or_dvd.resolve_left
      (fun hc => hB.ne_bot (Subgroup.card_eq_one.mp hc))
    exact havoid r hrtau (hd.trans (Subgroup.card_dvd_of_le hDV))
  have hfixlinear : ∀ u : Additive D, rho z u = u → u = 0 := by
    intro u hu
    have hc : Commute (u.toMul : X) (z : X) :=
      (conjugation_fixed_iff_commute D r H z u).mp hu
    have hmem : (u.toMul : X) ∈ D ⊓ Subgroup.centralizer ({(z : X)} : Set X) :=
      ⟨u.toMul.property, Subgroup.mem_centralizer_singleton_iff.mpr hc.eq⟩
    rw [hfixed] at hmem
    have hone : u.toMul = 1 := Subtype.ext (Subgroup.mem_bot.mp hmem)
    exact congrArg Additive.ofMul hone
  obtain ⟨u, hu⟩ := hlinear H (Additive D) r rho tau hprime hrnot
    Y hYcard hYindex z b hb hbtau hz hcentral hfixlinear
  let e := ambientFactorEquiv V B
  let w : B := e.symm u.toMul
  have hwu : Additive.ofMul (e w) = u := e.apply_symm_apply u.toMul
  have hstab : vectorStabilizer rho u =
      SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w := by
    rw [← hwu]
    exact ambient_vectorStabilizer_eq_nested V H B r w
  refine ⟨w, ?_, ?_⟩
  · intro hw
    apply hu.1
    rw [← hwu, hw, map_one]
    rfl
  · intro q hqtau Q hnontrivial hnot
    have hnonlinear : ∃ h ∈ Q, ∃ v : Additive D, rho h v ≠ v := by
      obtain ⟨h, hh, x, hx⟩ := hnontrivial
      refine ⟨h, hh, Additive.ofMul (e x), ?_⟩
      intro hf
      exact hx ((ambient_fixed_iff_nested V H B r h x).mp hf)
    obtain ⟨F, hF⟩ := hu.2 q hqtau Q hnonlinear (by rwa [hstab])
    exact ⟨F, by rwa [hstab] at hF⟩

end Factor

end Huppert.FactorCoordinates
end File150

/- Huppert.SocleFactorSupport -/
section File151
/-!
# One assembled vector and its initial partition support

The vector is the image of the selected factor vectors under the existing
canonical internal direct-product equivalence. Its exact coordinates and
the actual orbit-index divisibilities are proved. The beta definition and
the local ell-prime orbit divisors then give the entire initial support
required by `PartitionFromSemidirect`.
-/

namespace Huppert.FactorCoordinates

section General

variable {A H : Type*} [CommGroup A] [Group H]
  (s : Finset (Subgroup A)) (hind : s.SupIndep id) (hcover : s.sup id = ⊤)
  (act : H →* MulAut A)
  (hstable : ∀ i : s, ∀ h x, x ∈ (i : Subgroup A) → act h x ∈ (i : Subgroup A))
  (v : (i : s) → (i : Subgroup A))

/-- Each selected factor's actual orbit class size divides the class size
of the single assembled vector. -/
theorem factor_classSize_dvd_assembled (i : s) :
    classSize (SemidirectProduct.inl (v i) :
      (i : Subgroup A) ⋊[restrictedAction act (i : Subgroup A) (hstable i)] H) ∣
    classSize (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
      A ⋊[act] H) := by
  have hd := SemidirectPartition.coordinate_classSize_dvd act
    (restrictedAction act (i : Subgroup A) (hstable i))
    (coordinate s hind hcover i) (MonoidHom.id H) (fun h => ⟨h, rfl⟩)
    (fun h x => coordinate_equivariant s hind hcover act hstable i h x)
    (independentProductEquiv s hind hcover v)
  simpa only [coordinate_assemble] using hd

theorem factor_orbit_index_dvd_assembled (i : s) :
    (SemidirectPartition.complementCentralizer
      (restrictedAction act (i : Subgroup A) (hstable i)) (v i)).index ∣
    classSize (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
      A ⋊[act] H) := by
  rw [← SemidirectPartition.classSize_inl_eq_index]
  exact factor_classSize_dvd_assembled s hind hcover act hstable v i

theorem factor_primeSupport_subset_assembled [Finite H] (i : s) :
    primeSupport (SemidirectProduct.inl (v i) :
      (i : Subgroup A) ⋊[restrictedAction act (i : Subgroup A) (hstable i)] H) ⊆
    primeSupport (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
      A ⋊[act] H) := by
  have hs := SemidirectPartition.coordinate_primeSupport_subset act
    (restrictedAction act (i : Subgroup A) (hstable i))
    (coordinate s hind hcover i) (MonoidHom.id H) (fun h => ⟨h, rfl⟩)
    (fun h x => coordinate_equivariant s hind hcover act hstable i h x)
    (independentProductEquiv s hind hcover v)
  simpa only [coordinate_assemble] using hs

theorem orbit_prime_mem_assembled [Finite H] (i : s) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ (SemidirectPartition.complementCentralizer
      (restrictedAction act (i : Subgroup A) (hstable i)) (v i)).index) :
    p ∈ primeSupport (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
      A ⋊[act] H) := by
  have hdiv := hd.trans (factor_orbit_index_dvd_assembled s hind hcover act hstable v i)
  apply (Nat.mem_primeFactors_of_ne_zero ?_).mpr ⟨hp, hdiv⟩
  rw [SemidirectPartition.classSize_inl_eq_index]
  exact (SemidirectPartition.complementCentralizer act
    (independentProductEquiv s hind hcover v)).index_ne_zero_of_finite

/-- The manuscript's `(tau \ beta) union zeta` inclusion, with beta
defined from the one actual assembled vector. -/
theorem initial_support_of_factor_orbit_primes [Finite H]
    {κ : Type*} [Fintype κ] (tau : Finset ℕ) (ell : κ → ℕ) (select : κ → s)
    (hell : ∀ k, (ell k).Prime)
    (hellOrbit : ∀ k, ell k ∣ (SemidirectPartition.complementCentralizer
      (restrictedAction act (select k : Subgroup A) (hstable (select k))) (v (select k))).index) :
    (tau \ (tau \ primeSupport
      (SemidirectProduct.inl (independentProductEquiv s hind hcover v) : A ⋊[act] H))) ∪
      Finset.univ.image ell ⊆ primeSupport
        (SemidirectProduct.inl (independentProductEquiv s hind hcover v) : A ⋊[act] H) := by
  classical
  intro p hp
  rcases Finset.mem_union.mp hp with htau | hzeta
  · obtain ⟨hptau, hpnot⟩ := Finset.mem_sdiff.mp htau
    by_contra hpsupport
    exact hpnot (Finset.mem_sdiff.mpr ⟨hptau, hpsupport⟩)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzeta
    exact orbit_prime_mem_assembled s hind hcover act hstable v (select k)
      (hell k) (hellOrbit k)

/-- The exact initial-support input of `PartitionFromSemidirect`, using
the source group's tau and an explicitly identified beta enumeration. -/
theorem partition_initial_support_of_beta_eq [Finite H]
    {G κ : Type*} [Group G] [Fintype G] [Fintype κ]
    (ell q : κ → ℕ) (select : κ → s) (hell : ∀ k, (ell k).Prime)
    (hellOrbit : ∀ k, ell k ∣ (SemidirectPartition.complementCentralizer
      (restrictedAction act (select k : Subgroup A) (hstable (select k))) (v (select k))).index)
    (hbeta : Finset.univ.image q =
      (classPrimes G \ derivedPrimes G) \ primeSupport
        (SemidirectProduct.inl (independentProductEquiv s hind hcover v) : A ⋊[act] H)) :
    (classPrimes G \ (derivedPrimes G ∪ Finset.univ.image q)) ∪ Finset.univ.image ell ⊆
      primeSupport (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
        A ⋊[act] H) := by
  classical
  have hs := initial_support_of_factor_orbit_primes s hind hcover act hstable v
    (classPrimes G \ derivedPrimes G) ell select hell hellOrbit
  intro p hp
  apply hs
  rcases Finset.mem_union.mp hp with hleft | hright
  · apply Finset.mem_union_left
    obtain ⟨hpclass, hpnot⟩ := Finset.mem_sdiff.mp hleft
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hpclass, ?_⟩, ?_⟩
    · exact fun hd => hpnot (Finset.mem_union_left _ hd)
    · rw [← hbeta]
      exact fun hb => hpnot (Finset.mem_union_right _ hb)
  · exact Finset.mem_union_right _ hright

end General

section Socle

open scoped IsMulCommutative

variable {X : Type*} [Group X] [Finite X] [IsSolvable X]
  (H : Subgroup X) (s : Finset (Subgroup (socle X)))
  (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B))
  (hind : s.SupIndep id) (hcover : s.sup id = ⊤)
  (v : (i : s) → (i : Subgroup (socle X)))

/-- Assemble the selected vectors in the real socle, retaining every exact
coordinate and the support required by the actual partition constructor. -/
theorem exists_socle_vector_with_partition_support
    {G κ : Type*} [Group G] [Fintype G] [Fintype κ]
    (ell q : κ → ℕ) (select : κ → s) (hell : ∀ k, (ell k).Prime)
    (hellOrbit : ∀ k, ell k ∣ (SemidirectPartition.complementCentralizer
      (socleFactorAction H s hmin (select k)) (v (select k))).index)
    (hbeta : Finset.univ.image q = (classPrimes G \ derivedPrimes G) \ primeSupport
      (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
        (socle X) ⋊[ComplementReduction.complementAction (socle X) H] H)) :
    ∃ w : socle X,
      (∀ i : s, coordinate s hind hcover i w = v i) ∧
      (classPrimes G \ (derivedPrimes G ∪ Finset.univ.image q)) ∪ Finset.univ.image ell ⊆
        primeSupport (SemidirectProduct.inl w :
          (socle X) ⋊[ComplementReduction.complementAction (socle X) H] H) := by
  refine ⟨independentProductEquiv s hind hcover v, ?_, ?_⟩
  · intro i
    exact coordinate_assemble s hind hcover i v
  · exact partition_initial_support_of_beta_eq s hind hcover
      (ComplementReduction.complementAction (socle X) H) (socle_factors_stable H s hmin)
      v ell q select hell hellOrbit hbeta

end Socle

end Huppert.FactorCoordinates
end File151

/- Huppert.SocleFactorDetection -/
section File152
/-!
# A faithful socle action is detected by an actual factor

If an element fixed every factor pointwise, equivariance of the canonical
product would make it fix the entire socle. Faithfulness therefore detects
every nonidentity element, and in particular every nontrivial Sylow subgroup,
on at least one actual factor. No group or element enumeration is used.
-/

namespace Huppert.FactorCoordinates

section General

variable {A H : Type*} [CommGroup A] [Group H]
  (s : Finset (Subgroup A)) (hind : s.SupIndep id) (hcover : s.sup id = ⊤)
  (act : H →* MulAut A)
  (hstable : ∀ i : s, ∀ h x, x ∈ (i : Subgroup A) → act h x ∈ (i : Subgroup A))
  (hfaithful : Function.Injective act)

include hind hcover hfaithful

/-- Every nonidentity acting element moves a vector in an actual factor. -/
theorem exists_moved_factor {h : H} (hh : h ≠ 1) :
    ∃ i : s, ∃ x : (i : Subgroup A),
      restrictedAction act (i : Subgroup A) (hstable i) h x ≠ x := by
  classical
  by_contra hnone
  push Not at hnone
  apply hh
  apply hfaithful
  rw [map_one]
  apply MulEquiv.ext
  intro x
  let e := independentProductEquiv s hind hcover
  have he := independentProductEquiv_equivariant s hind hcover act hstable h (e.symm x)
  have htuple :
      (fun i : s => restrictedAction act (i : Subgroup A) (hstable i) h (e.symm x i)) =
        e.symm x := funext (fun i => hnone i (e.symm x i))
  rw [htuple, e.apply_symm_apply] at he
  exact he.symm

/-- A nontrivial subgroup has a nontrivial action on some actual factor. -/
theorem exists_moved_factor_of_subgroup_ne_bot (P : Subgroup H) (hP : P ≠ ⊥) :
    ∃ i : s, ∃ h ∈ P, ∃ x : (i : Subgroup A),
      restrictedAction act (i : Subgroup A) (hstable i) h x ≠ x := by
  classical
  have hex : ∃ h ∈ P, h ≠ 1 := by
    by_contra hnone
    push Not at hnone
    apply hP
    apply bot_unique
    intro h hhP
    exact Subgroup.mem_bot.mpr (hnone h hhP)
  obtain ⟨h, hhP, hh⟩ := hex
  obtain ⟨i, x, hx⟩ := exists_moved_factor s hind hcover act hstable hfaithful hh
  exact ⟨i, h, hhP, x, hx⟩

/-- Each Sylow for a prime dividing the complement order is detected on
some factor. This is the real nontriviality premise for the local theorem. -/
theorem exists_moved_factor_of_sylow [Finite H] {p : ℕ} (hp : p.Prime)
    (P : Sylow p H) (hpd : p ∣ Nat.card H) :
    ∃ i : s, ∃ h ∈ P, ∃ x : (i : Subgroup A),
      restrictedAction act (i : Subgroup A) (hstable i) h x ≠ x := by
  letI : Fact p.Prime := ⟨hp⟩
  exact exists_moved_factor_of_subgroup_ne_bot s hind hcover act hstable hfaithful
    P.toSubgroup (P.ne_bot_of_dvd_card hpd)

end General

section Socle

open scoped IsMulCommutative

variable {X : Type*} [Group X] [Finite X] [IsSolvable X]
  (H : Subgroup X) (hcomp : (socle X).IsComplement' H)
  (s : Finset (Subgroup (socle X)))
  (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B))
  (hind : s.SupIndep id) (hcover : s.sup id = ⊤)

include hcomp hind hcover

/-- An actual Sylow subgroup of the socle complement acts nontrivially on
at least one selected minimal-normal socle factor. -/
theorem exists_socle_factor_moved_by_sylow {p : ℕ} (hp : p.Prime)
    (P : Sylow p H) (hpd : p ∣ Nat.card H) :
    ∃ i : s, ∃ h ∈ P, ∃ x : (i : Subgroup (socle X)),
      socleFactorAction H s hmin i h x ≠ x :=
  exists_moved_factor_of_sylow s hind hcover
    (ComplementReduction.complementAction (socle X) H)
    (socle_factors_stable H s hmin)
    (complementAction_injective (socle X) H le_rfl hcomp) hp P hpd

end Socle

end Huppert.FactorCoordinates
end File152

/- Huppert.SocleLinearAssembly -/
section File153
/-!
# All local linear vectors assembled in the actual socle

The individual module characteristics and representations are derived by
`LinearSocleFactor`. The vectors selected by the one explicit manuscript
linear dependency are assembled using the canonical internal product.
Every prime missing from this vector detects an actual factor, to which
the local conclusion gives a genuine Frobenius epimorphism of H.
-/

namespace Huppert.FactorCoordinates

open scoped IsMulCommutative
open LinearClassification

universe u

variable {X : Type u} [Group X] [Fintype X] [IsSolvable X]
  (H : Subgroup X) (s : Finset (Subgroup (socle X)))
  (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B))

/-- The local conclusion on the canonical restricted socle-factor action. -/
def SocleLinearConclusion (i : s) (tau : Set ℕ) (w : (i : Subgroup (socle X))) : Prop :=
  w ≠ 1 ∧ ∀ q ∈ tau, ∀ Q : Sylow q H,
    (∃ h ∈ Q, ∃ v : (i : Subgroup (socle X)), socleFactorAction H s hmin i h v ≠ v) →
    ¬ q ∣ (SemidirectPartition.complementCentralizer (socleFactorAction H s hmin i) w).index →
    ∃ F : FrobeniusData H q,
      F.ell ∣ (SemidirectPartition.complementCentralizer (socleFactorAction H s hmin i) w).index

/-- Apply Proposition 3.1 to each factor to obtain the required vectors. -/
theorem exists_socle_linear_tuple (hlinear : LinearInput.{u, u})
    (hcomp : (socle X).IsComplement' H)
    (tau : Set ℕ) (hprime : ∀ p ∈ tau, p.Prime)
    (havoid : ∀ p ∈ tau, ¬ p ∣ Nat.card (socle X))
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hYcard : ∀ p ∈ tau, ¬ p ∣ Nat.card Y)
    (hYindex : ∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ tau)
    (hcentral : ∀ D : Subgroup X, IsMinimalNormal D →
      ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
        orderOf z = b ∧ z ∈ Subgroup.center H ∧
        D ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥) :
    ∃ v : (i : s) → (i : Subgroup (socle X)),
      ∀ i : s, SocleLinearConclusion H s hmin i tau (v i) := by
  classical
  have hex : ∀ i : s, ∃ w : (i : Subgroup (socle X)),
      SocleLinearConclusion H s hmin i tau w := by
    intro i
    letI : ((i : Subgroup (socle X)).map (socle X).subtype).Normal :=
      (hmin i.val i.property).normal
    obtain ⟨b, hbtau, hb, z, hz, hzc, hfix⟩ :=
      hcentral (socleImage (i : Subgroup (socle X))) (hmin i.val i.property)
    exact exists_nested_factor_vector (socle X) H (i : Subgroup (socle X))
      hlinear (hmin i.val i.property) hcomp.sup_eq_top tau hprime havoid
      Y hYcard hYindex z b hb hbtau hz hzc hfix
  choose v hv using hex
  exact ⟨v, hv⟩

variable (hind : s.SupIndep id) (hcover : s.sup id = ⊤)
  (v : (i : s) → (i : Subgroup (socle X)))

omit [IsSolvable X] in
/-- A prime retained in X and absent from the socle order must divide
the actual complement order. -/
theorem dvd_complement_card_of_classPrime (hcomp : (socle X).IsComplement' H)
    {q : ℕ} (hq : q ∈ classPrimes X) (havoid : ¬ q ∣ Nat.card (socle X)) :
    q ∣ Nat.card H := by
  obtain ⟨x, hx⟩ := mem_classPrimes.mp hq
  obtain ⟨hqp, hqd⟩ := mem_primeSupport.mp hx
  have hd := hqd.trans (classSize_dvd_card x)
  rw [← hcomp.card_mul] at hd
  exact (hqp.dvd_mul.mp hd).resolve_left havoid

/-- A prime absent from the single assembled vector yields an actual
Frobenius quotient of the whole complement, with its translation prime
already in that same vector's class support. -/
theorem exists_frobenius_data_of_missing_socle_prime
    (hcomp : (socle X).IsComplement' H) (tau : Set ℕ)
    (hprime : ∀ p ∈ tau, p.Prime)
    (hv : ∀ i : s, SocleLinearConclusion H s hmin i tau (v i))
    {q : ℕ} (hqtau : q ∈ tau) (hqclass : q ∈ classPrimes X)
    (havoid : ¬ q ∣ Nat.card (socle X))
    (hmissing : q ∉ primeSupport
      (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
        (socle X) ⋊[ComplementReduction.complementAction (socle X) H] H)) :
    ∃ F : FrobeniusData H q,
      F.ell ∈ primeSupport
        (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
          (socle X) ⋊[ComplementReduction.complementAction (socle X) H] H) := by
  classical
  letI : Fintype H := Fintype.ofFinite _
  have hq := hprime q hqtau
  let Q : Sylow q H := chosenSylow q H
  have hdH := dvd_complement_card_of_classPrime H hcomp hqclass havoid
  obtain ⟨i, h, hh, x, hx⟩ :=
    exists_socle_factor_moved_by_sylow H hcomp s hmin hind hcover hq Q hdH
  have hlocal : ¬ q ∣ (SemidirectPartition.complementCentralizer
      (socleFactorAction H s hmin i) (v i)).index := by
    intro hd
    apply hmissing
    exact orbit_prime_mem_assembled s hind hcover
      (ComplementReduction.complementAction (socle X) H)
      (socle_factors_stable H s hmin) v i hq hd
  obtain ⟨F, hF⟩ := (hv i).2 q hqtau Q ⟨h, hh, x, hx⟩ hlocal
  exact ⟨F, orbit_prime_mem_assembled s hind hcover
    (ComplementReduction.complementAction (socle X) H)
    (socle_factors_stable H s hmin) v i F.ell_prime hF⟩

end Huppert.FactorCoordinates
end File153

/- Huppert.SocleFitting -/
section File154
/-!
# The socle is the Fitting subgroup in the Frattini-free solvable case

A nilpotent normal subgroup centralizes every minimal normal subgroup.
Otherwise the latter survives every term of the former's lower central
series. A faithful socle complement then makes the socle self-centralizing.
Thus every nilpotent normal subgroup lies in the socle.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- A nilpotent normal subgroup centralizes each minimal normal subgroup. -/
theorem IsMinimalNormal.le_centralizer_nilpotent (N D : Subgroup G)
    (hN : IsMinimalNormal N) [D.Normal] [Group.IsNilpotent D] :
    N ≤ Subgroup.centralizer (D : Set G) := by
  letI : N.Normal := hN.normal
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  rcases hN.eq_bot_or_eq ⁅N, D⁆ inferInstance (Subgroup.commutator_le_left N D) with h | h
  · exact h
  · obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries D).mp inferInstance
    have hle : ∀ k, N ≤ D.lowerCentralSeries k := by
      intro k
      induction k with
      | zero =>
        rw [Subgroup.lowerCentralSeries_zero, ← h]
        exact Subgroup.commutator_le_right N D
      | succ k ih =>
        rw [Subgroup.lowerCentralSeries_succ, ← h]
        exact Subgroup.commutator_mono ih le_rfl
    have hbot : N = ⊥ := le_bot_iff.mp (hn ▸ hle n)
    exact False.elim (hN.ne_bot hbot)

/-- Every nilpotent normal subgroup centralizes the socle. -/
theorem nilpotent_normal_le_centralizer_socle (D : Subgroup G)
    [D.Normal] [Group.IsNilpotent D] :
    D ≤ Subgroup.centralizer (socle G : Set G) := by
  apply Subgroup.le_centralizer_iff.mpr
  apply sSup_le
  intro N hN
  exact hN.le_centralizer_nilpotent N D

/-- In a finite solvable Frattini-free group, the socle is self-centralizing. -/
theorem centralizer_socle_eq_socle [Finite G] [IsSolvable G]
    (hfrat : frattini G = ⊥) :
    Subgroup.centralizer (socle G : Set G) = socle G := by
  have hs : socle G ≤ Subgroup.centralizer (socle G : Set G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
  obtain ⟨H, hc, _⟩ := exists_faithful_socle_complement hfrat
  apply le_antisymm ?_ hs
  intro x hx
  have hxcover : x ∈ socle G ⊔ H := by rw [hc.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hxcover
  have hbcent : b ∈ Subgroup.centralizer (socle G : Set G) := by
    have h := (Subgroup.centralizer (socle G : Set G)).mul_mem
      ((Subgroup.centralizer (socle G : Set G)).inv_mem (hs ha)) hx
    rw [← hab, inv_mul_cancel_left] at h
    exact h
  have hb1 : b = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← complement_inf_centralizer_eq_bot (socle G) H le_rfl hc]
    exact ⟨hb, hbcent⟩
  rw [← hab, hb1, mul_one]
  exact ha

/-- Every nilpotent normal subgroup lies in the socle under these hypotheses. -/
theorem nilpotent_normal_le_socle [Finite G] [IsSolvable G]
    (hfrat : frattini G = ⊥) (D : Subgroup G)
    [D.Normal] [Group.IsNilpotent D] : D ≤ socle G := by
  rw [← centralizer_socle_eq_socle hfrat]
  exact nilpotent_normal_le_centralizer_socle D

/-- The Fitting subgroup, defined as the join of the nilpotent normal subgroups. -/
def fitting (G : Type*) [Group G] : Subgroup G :=
  sSup {D : Subgroup G | D.Normal ∧ Group.IsNilpotent D}

/-- Identification with the actual Fitting subgroup; no decomposition is assumed. -/
theorem fitting_eq_socle [Finite G] [IsSolvable G]
    (hfrat : frattini G = ⊥) : fitting G = socle G := by
  apply le_antisymm
  · apply sSup_le
    rintro D ⟨hDn, hDnil⟩
    letI := hDn
    letI := hDnil
    exact nilpotent_normal_le_socle hfrat D
  · exact le_sSup ⟨inferInstance, inferInstance⟩

end Huppert
end File154

/- Huppert.MinimalDecomposition -/
section File155
/-!
# The actual decomposition of the selected minimal quotient

This theorem assembles the proved Fitting identification, independent
minimal normal factors, faithful complement, prime exclusion, and the
central prime-order elements with the required fixed subgroups.
The normal Hall subgroup of the complement is not asserted here.
-/

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G] [IsSolvable G]

/-- Structural data proved for the minimal quotient, including actual
semidirect/direct-product equivalences and all central elements. -/
theorem decomposition {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) :
    let X := G ⧸ N.subgroup
    fitting X = socle X ∧
    (∀ q ∈ tau, ¬ q ∣ Nat.card (socle X)) ∧
    ∃ H : Subgroup X,
      (socle X).IsComplement' H ∧
      Function.Injective (ComplementReduction.complementAction (socle X) H) ∧
      Nonempty ((socle X) ⋊[ComplementReduction.complementAction (socle X) H] H ≃* X) ∧
      (∃ s : Finset (Subgroup (socle X)),
        (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧
        s.SupIndep id ∧ s.sup id = ⊤ ∧
        Nonempty (((i : s) → (i : Subgroup (socle X))) ≃* socle X)) ∧
      (∀ D : Subgroup X, IsMinimalNormal D →
        ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
          orderOf z = b ∧ z ∈ Subgroup.center H ∧
          D ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥ ∧
          ∀ E : Subgroup X, IsMinimalNormal E → E ≠ D →
            E ⊓ Subgroup.centralizer ({(z : X)} : Set X) = E) := by
  classical
  letI : Fintype (G ⧸ N.subgroup) := Fintype.ofFinite _
  let X := G ⧸ N.subgroup
  have hf : frattini X = ⊥ := frattini_eq_bot hN hdis
  refine ⟨fitting_eq_socle hf, ?_, ?_⟩
  · intro q hq
    exact not_dvd_card_socle hN hdis (prime_of_mem_classPrimes (hN.1 hq)) hq
  · obtain ⟨H, hcomp, hfaithful, hequiv⟩ := exists_faithful_socle_complement hf
    refine ⟨H, hcomp, hfaithful, hequiv, exists_socle_directProduct (G := X), ?_⟩
    intro D hD
    exact exists_central_prime_order_element_fixedPointFree hN hdis H hcomp D hD

end Huppert.MinimalStructure
end File155

/- Huppert.MinimalLemma -/
section File156
/-!
# The complete minimal-quotient lemma

All structural conclusions are obtained from the actual minimal quotient.
In particular the normal Hall complement is constructed in the chosen
complement, rather than passed as additional structure data.
-/

namespace Huppert

variable {G : Type*} [Group G] [Finite G]

/-- Derived-group primes of a subgroup are derived-group primes of the
ambient finite group. -/
theorem derivedPrimes_subgroup_subset (H : Subgroup G) :
    derivedPrimes H ⊆ derivedPrimes G := by
  intro p hp
  have hHpos : Nat.card (commutator H) ≠ 0 := (Nat.card_pos (α := commutator H)).ne'
  have hGpos : Nat.card (commutator G) ≠ 0 := (Nat.card_pos (α := commutator G)).ne'
  obtain ⟨hpp, hpd⟩ := (Nat.mem_primeFactors_of_ne_zero hHpos).mp hp
  have hle : ⁅H, H⁆ ≤ commutator G := Subgroup.commutator_mono le_top le_top
  have hcard := Subgroup.card_dvd_of_le hle
  rw [← H.map_subtype_commutator, Subgroup.card_subtype] at hcard
  exact (Nat.mem_primeFactors_of_ne_zero hGpos).mpr ⟨hpp, hpd.trans hcard⟩

end Huppert

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G] [IsSolvable G]

omit [IsSolvable G] in
/-- Every subgroup of the selected quotient has the required normal Hall
complement, with an abelian quotient. The application below takes the
faithful complement to the socle. -/
theorem exists_normalHall_in_subgroup
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) (H : Subgroup (G ⧸ N.subgroup)) :
    ∃ (Y : Subgroup H) (hY : Y.Normal), letI : Y.Normal := hY
      IsMulCommutative (H ⧸ Y) ∧
      (∀ q ∈ tau, ¬ q ∣ Nat.card Y) ∧
      (∀ q : ℕ, q.Prime → q ∣ Y.index → q ∈ tau) := by
  classical
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype (G ⧸ N.subgroup) := Fintype.ofFinite _
  have hprime : ∀ q ∈ tau, q.Prime := fun _ hq => prime_of_mem_classPrimes (hN.1 hq)
  have hdisX := MinimalQuotient.disjoint_derivedPrimes tau N hdis
  have hdisH : Disjoint tau (derivedPrimes H) :=
    Finset.disjoint_left.mpr (fun _ hp hh =>
      Finset.disjoint_left.mp hdisX hp (derivedPrimes_subgroup_subset H hh))
  refine ⟨normalHallSubgroup tau hprime, inferInstance,
    normalHallSubgroup_quotient_isMulCommutative tau hprime, ?_, ?_⟩
  · exact fun _ hq => not_dvd_card_normalHallSubgroup tau hprime hdisH hq
  · exact fun _ hq hd => prime_mem_of_dvd_normalHallSubgroup_index tau hprime hq hd

/-- All conclusions of the manuscript's minimal-quotient lemma. The finite
direct product uses the actual independent subgroups of the socle; their
ambient images are minimal normal subgroups of the selected quotient. -/
theorem minimal_lemma {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) :
    let X := G ⧸ N.subgroup
    fitting X = socle X ∧
    (∀ q ∈ tau, ¬ q ∣ Nat.card (socle X)) ∧
    ∃ H : Subgroup X,
      (socle X).IsComplement' H ∧
      Function.Injective (ComplementReduction.complementAction (socle X) H) ∧
      Nonempty ((socle X) ⋊[ComplementReduction.complementAction (socle X) H] H ≃* X) ∧
      (∃ s : Finset (Subgroup (socle X)),
        (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧
        s.SupIndep id ∧ s.sup id = ⊤ ∧
        Nonempty (((i : s) → (i : Subgroup (socle X))) ≃* socle X)) ∧
      (∃ (Y : Subgroup H) (hY : Y.Normal), letI : Y.Normal := hY
        IsMulCommutative (H ⧸ Y) ∧
        (∀ q ∈ tau, ¬ q ∣ Nat.card Y) ∧
        (∀ q : ℕ, q.Prime → q ∣ Y.index → q ∈ tau)) ∧
      (∀ D : Subgroup X, IsMinimalNormal D →
        ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
          orderOf z = b ∧ z ∈ Subgroup.center H ∧
          D ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥ ∧
          ∀ E : Subgroup X, IsMinimalNormal E → E ≠ D →
            E ⊓ Subgroup.centralizer ({(z : X)} : Set X) = E) := by
  obtain ⟨hfit, havoid, H, hcomp, hfaithful, hequiv, hfactors, hcentral⟩ :=
    decomposition hN hdis
  exact ⟨hfit, havoid, H, hcomp, hfaithful, hequiv, hfactors,
    exists_normalHall_in_subgroup hN hdis H, hcentral⟩

end Huppert.MinimalStructure
end File156

/- Huppert.ProductFrobeniusHall -/
section File157
/-!
# Every Hall beta subgroup of the Frobenius product

Hall subgroups are described by the standard prime-divisor conditions on
their order and index. Projection to the canonical complement is proved
bijective on every such subgroup. Cyclicity and the generator conclusions
then follow without invoking a Hall-conjugacy theorem.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

/-- The usual order/index definition of a Hall beta subgroup, for a finite
ambient group and a set beta of primes. -/
def IsHallFor {G : Type*} [Group G] (beta : Set ℕ) (B : Subgroup G) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ Nat.card B → p ∈ beta) ∧
  (∀ p ∈ beta, ¬ p ∣ B.index)

section Projection

variable {ι : Type*} [Fintype ι]
  (ell q a : ι → ℕ)
  (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
    MulAut (Multiplicative (ZMod (ell i))))

omit [Fintype ι] in
/-- Order-prime avoidance makes the Hall subgroup disjoint from the
translation kernel, hence projection is injective on it. -/
theorem projection_restrict_injective (hell : ∀ i, (ell i).Prime)
    (B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (havoid : ∀ i, ¬ ell i ∣ Nat.card B) :
    Function.Injective ((productRight phi).restrict B) := by
  apply (MonoidHom.ker_eq_bot_iff ((productRight phi).restrict B)).mp
  apply bot_unique
  intro b hb
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  funext i
  have hmem : (b : ∀ j, Factor (ell j) (q j) (a j) (phi j)) i ∈
      (SemidirectProduct.inl : Multiplicative (ZMod (ell i)) →*
        Factor (ell i) (q i) (a i) (phi i)).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact congrFun hb i
  obtain ⟨n, hn⟩ := hmem
  by_contra hne
  have hnne : n ≠ 1 := by
    intro hnone
    apply hne
    rw [← hn, hnone, map_one]
    rfl
  have hprime : (Nat.card (Multiplicative (ZMod (ell i)))).Prime := by
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  have hord : orderOf ((b : ∀ j, Factor (ell j) (q j) (a j) (phi j)) i) = ell i := by
    rw [← hn, orderOf_inl_prime (phi i) hprime n hnne]
    exact Nat.card_zmod _
  have hpow : ((b : ∀ j, Factor (ell j) (q j) (a j) (phi j)) i) ^ Nat.card B = 1 :=
    congrArg (fun x : B => (x : ∀ j, Factor (ell j) (q j) (a j) (phi j)) i)
      (pow_card_eq_one' (x := b))
  exact havoid i (hord ▸ orderOf_dvd_of_pow_eq_one hpow)

/-- The index-prime condition forces the projection image to have index
one, since its index divides both the Hall index and the complement order. -/
theorem projection_restrict_surjective (hq : ∀ i, (q i).Prime)
    (B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (havoid : ∀ i, ¬ q i ∣ B.index) :
    Function.Surjective ((productRight phi).restrict B) := by
  let f := productRight phi
  have hcard : Nat.card (∀ i, Multiplicative (ZMod (q i ^ a i))) = ∏ i, q i ^ a i := by
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact Nat.card_zmod _
  have hindex : (B.map f).index = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hdiv : p ∣ ∏ i, q i ^ a i :=
      hcard ▸ hpdvd.trans (B.map f).index_dvd_card
    obtain ⟨i, _, hdi⟩ :=
      (Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun i => q i ^ a i) |>.mp hdiv
    have heq : p = q i :=
      (Nat.prime_dvd_prime_iff_eq hp (hq i)).mp (hp.dvd_of_dvd_pow hdi)
    exact havoid i (heq ▸ hpdvd.trans (B.index_map_dvd (productRight_surjective phi)))
  apply MonoidHom.range_eq_top.mp
  rw [MonoidHom.restrict_range]
  exact Subgroup.index_eq_one.mp hindex

end Projection

/-- Projection explicitly identifies any Hall beta subgroup with the
canonical complement. This is stronger than just proving cyclicity. -/
noncomputable def hallProjectionEquiv {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hB : IsHallFor (Set.range q) B) :
    B ≃* (∀ i, Multiplicative (ZMod (q i ^ a i))) := by
  apply MulEquiv.ofBijective ((productRight phi).restrict B)
  constructor
  · apply projection_restrict_injective ell q a phi hell B
    intro i hdiv
    obtain ⟨j, hj⟩ := hB.1 (ell i) (hell i) hdiv
    exact hell_avoid i j hj.symm
  · apply projection_restrict_surjective ell q a phi hq B
    intro i
    exact hB.2 (q i) ⟨i, rfl⟩

/-- Lemma 4.1 (3), with every Hall subgroup quantified directly.
The conclusions require neither a Hall-conjugacy input nor an assumed
normal-generation property. -/
theorem hall_subgroup_and_generators {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hB : IsHallFor (Set.range q) B) :
    IsCyclic B ∧ ∀ c : B, Subgroup.zpowers c = ⊤ →
      Subgroup.normalClosure ({(c : ∀ i, Factor (ell i) (q i) (a i) (phi i))} :
        Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
      classSize (c : ∀ i, Factor (ell i) (q i) (a i) (phi i)) = ∏ i, ell i := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  letI : ∀ i, Nontrivial (Multiplicative (ZMod (q i ^ a i))) := fun i =>
    Finite.one_lt_card_iff_nontrivial.mp (by
      change 1 < Nat.card (ZMod (q i ^ a i))
      rw [Nat.card_zmod]
      exact one_lt_pow₀ (hq i).one_lt (ne_of_gt (ha i)))
  let e := hallProjectionEquiv ell q a hell hq hell_avoid phi B hB
  letI : IsCyclic (∀ i, Multiplicative (ZMod (q i ^ a i))) := complement_isCyclic q a hq hqin
  refine ⟨isCyclic_of_injective e.toMonoidHom e.injective, ?_⟩
  intro c hc
  let f := (productRight phi).restrict B
  have hf : Function.Surjective f := e.surjective
  have hgen : Subgroup.zpowers (productRight phi (c : ∀ i,
      Factor (ell i) (q i) (a i) (phi i))) = ⊤ := by
    have hm := congrArg (Subgroup.map f) hc
    rw [MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf] at hm
    exact hm
  have hprime : ∀ i, (Nat.card (Multiplicative (ZMod (ell i)))).Prime := by
    intro i
    change (Nat.card (ZMod (ell i))).Prime
    simpa only [Nat.card_zmod] using hell i
  obtain ⟨hnormal, hclass⟩ := projection_generator_conclusions phi hfaithful hprime
    (c : ∀ i, Factor (ell i) (q i) (a i) (phi i)) hgen
  refine ⟨hnormal, hclass.trans ?_⟩
  apply Finset.prod_congr rfl
  intro i _
  exact Nat.card_zmod _

end Huppert.ProductFrobenius
end File157

/- Huppert.HallImageLift -/
section File158
/-!
# Actual Hall subgroups and lifts of cyclic image generators

Derived-prime exclusion gives a normal Hall complement. Schur-Zassenhaus
then supplies an actual Hall subgroup. Elementary cardinality and index
divisibility transport it through inclusions and epimorphisms.
-/

namespace Huppert

open ProductFrobenius

section Transport

variable {G L : Type*} [Group G] [Group L]

theorem isHallFor_map_of_surjective (beta : Set ℕ)
    (psi : G →* L) (hpsi : Function.Surjective psi)
    (A : Subgroup G) (hA : IsHallFor beta A) : IsHallFor beta (A.map psi) := by
  constructor
  · intro p hp hd
    exact hA.1 p hp (hd.trans (A.card_map_dvd psi))
  · intro p hp hd
    exact hA.2 p hp (hd.trans (A.index_map_dvd hpsi))

/-- A Hall subgroup of C remains Hall in G when C has beta-prime-free index. -/
theorem isHallFor_map_subtype_of_not_dvd_index
    (beta : Set ℕ) (hprime : ∀ p ∈ beta, p.Prime)
    (C : Subgroup G) (A : Subgroup C) (hA : IsHallFor beta A)
    (hC : ∀ p ∈ beta, ¬ p ∣ C.index) : IsHallFor beta (A.map C.subtype) := by
  constructor
  · intro p hp hd
    rw [Subgroup.card_map_of_injective C.subtype_injective] at hd
    exact hA.1 p hp hd
  · intro p hp
    rw [Subgroup.index_map_subtype]
    exact (hprime p hp).not_dvd_mul (hA.2 p hp) (hC p hp)

/-- A generator of a cyclic homomorphic image has an actual preimage in
the specified subgroup. No ambient surjectivity is needed. -/
theorem exists_lift_of_cyclic_subgroup_image
    (psi : G →* L) (A : Subgroup G) (hcyc : IsCyclic (A.map psi)) :
    ∃ a : A, ∃ c : A.map psi,
      psi (a : G) = (c : L) ∧ Subgroup.zpowers c = ⊤ := by
  obtain ⟨c, hc⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  obtain ⟨a, ha, hac⟩ := Subgroup.mem_map.mp c.property
  exact ⟨⟨a, ha⟩, c, hac, hc⟩

/-- The order of an image of a Hall-subgroup element is coprime to any
integer avoiding every prime of that Hall set. -/
theorem coprime_orderOf_image_of_isHallFor (beta : Set ℕ)
    (A : Subgroup G) (hA : IsHallFor beta A)
    (j : G →* L) (a : A) (m : ℕ) (hm : ∀ p ∈ beta, ¬ p ∣ m) :
    m.Coprime (orderOf (j (a : G))) := by
  have hd : orderOf (j (a : G)) ∣ Nat.card A :=
    (orderOf_map_dvd (j.comp A.subtype) a).trans (orderOf_dvd_natCard a)
  apply Nat.coprime_of_dvd
  intro p hp hpm hpa
  exact hm p (hA.1 p hp (hpa.trans hd)) hpm

end Transport

section Existence

variable {G : Type*} [Group G] [Fintype G]

/-- Derived-prime exclusion constructs an actual Hall beta subgroup,
using only the already proved normal complement and Schur-Zassenhaus. -/
theorem exists_isHallFor_of_disjoint_derivedPrimes
    (beta : Finset ℕ) (hprime : ∀ p ∈ beta, p.Prime)
    (hdis : Disjoint beta (derivedPrimes G)) :
    ∃ A : Subgroup G, IsHallFor (beta : Set ℕ) A := by
  let Y := normalHallSubgroup (G := G) beta hprime
  have hcop : (Nat.card Y).Coprime Y.index := by
    apply Nat.coprime_of_dvd
    intro p hp hpY hpindex
    have hpbeta := prime_mem_of_dvd_normalHallSubgroup_index beta hprime hp hpindex
    exact not_dvd_card_normalHallSubgroup beta hprime hdis hpbeta hpY
  obtain ⟨A, hA⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hcardA : Nat.card A = Y.index := hA.card_right
  refine ⟨A, ?_, ?_⟩
  · intro p hp hd
    rw [hcardA] at hd
    exact prime_mem_of_dvd_normalHallSubgroup_index beta hprime hp hd
  · intro p hp
    rw [hA.index_eq_card]
    exact not_dvd_card_normalHallSubgroup beta hprime hdis hp

/-- Choose the actual Hall subgroup inside a prescribed subgroup C,
then prove it is Hall in the ambient group. In the manuscript C is the
stabilizer/centralizer of the selected vector. -/
theorem exists_isHallFor_le_of_disjoint_derivedPrimes
    (beta : Finset ℕ) (hprime : ∀ p ∈ beta, p.Prime)
    (C : Subgroup G) (hdis : Disjoint beta (derivedPrimes C))
    (hC : ∀ p ∈ beta, ¬ p ∣ C.index) :
    ∃ A : Subgroup G, A ≤ C ∧ IsHallFor (beta : Set ℕ) A := by
  classical
  obtain ⟨A, hA⟩ := exists_isHallFor_of_disjoint_derivedPrimes beta hprime hdis
  exact ⟨A.map C.subtype, Subgroup.map_subtype_le A,
    isHallFor_map_subtype_of_not_dvd_index (beta : Set ℕ) hprime C A hA hC⟩

end Existence

end Huppert
end File158

/- Huppert.ProductHallGenerator -/
section File159
/-!
# Choosing and lifting a normal generator from an actual Hall image

The Frobenius-product theorem makes the image of an actual Hall subgroup
cyclic. Choosing its generator and lifting it produces an element with
the normal-generation and class-size properties needed for g0.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

section Product

variable {H ι : Type*} [Group H] [Fintype ι]

theorem exists_lifted_hall_image_normal_generator
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : H →* (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi)
    (A : Subgroup H) (hA : IsHallFor (Set.range q) A) :
    ∃ b : A,
      Subgroup.normalClosure ({psi (b : H)} :
        Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
      classSize (psi (b : H)) = ∏ i, ell i := by
  have hB := isHallFor_map_of_surjective (Set.range q) psi hpsi A hA
  obtain ⟨hcyc, hgens⟩ := hall_subgroup_and_generators ell q a hell hq ha hqin
    hell_avoid phi hfaithful (A.map psi) hB
  obtain ⟨b, c, hbc, hc⟩ := exists_lift_of_cyclic_subgroup_image psi A hcyc
  have hcon := hgens c hc
  rw [← hbc] at hcon
  exact ⟨b, hcon⟩

/-- Choose a Hall subgroup inside C and an element of it whose product
image normally generates the target. All existence statements are proved. -/
theorem exists_hall_le_and_lifted_normal_generator [Fintype H]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : H →* (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi)
    (C : Subgroup H)
    (hdis : Disjoint (Finset.univ.image q) (derivedPrimes C))
    (hC : ∀ i, ¬ q i ∣ C.index) :
    ∃ A : Subgroup H, A ≤ C ∧ IsHallFor (Set.range q) A ∧
      ∃ b : A,
        Subgroup.normalClosure ({psi (b : H)} :
          Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
        classSize (psi (b : H)) = ∏ i, ell i := by
  classical
  have hprime : ∀ p ∈ Finset.univ.image q, p.Prime := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hq i
  have hindex : ∀ p ∈ Finset.univ.image q, ¬ p ∣ C.index := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hC i
  obtain ⟨A, hAC, hA⟩ := exists_isHallFor_le_of_disjoint_derivedPrimes
    (Finset.univ.image q) hprime C hdis hindex
  have hset : (↑(Finset.univ.image q) : Set ℕ) = Set.range q := by
    ext p
    simp
  rw [hset] at hA
  exact ⟨A, hAC, hA, exists_lifted_hall_image_normal_generator
    ell q a hell hq ha hqin hell_avoid phi hfaithful psi hpsi A hA⟩

/-- In a concrete vector centralizer, the chosen Hall lift commutes with
w and has order coprime to w. The image remains a normal generator. -/
theorem exists_commuting_hall_normal_generator [Fintype H]
    {X : Type*} [Group X] (j : H →* X) (w : X)
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i k, ell i ≠ q k)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : H →* (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi)
    (hdis : Disjoint (Finset.univ.image q)
      (derivedPrimes ((Subgroup.centralizer ({w} : Set X)).comap j)))
    (hindex : ∀ i, ¬ q i ∣ ((Subgroup.centralizer ({w} : Set X)).comap j).index)
    (havoid : ∀ i, ¬ q i ∣ orderOf w) :
    ∃ b : H, Commute w (j b) ∧ (orderOf w).Coprime (orderOf (j b)) ∧
      Subgroup.normalClosure ({psi b} :
        Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
      classSize (psi b) = ∏ i, ell i := by
  let C : Subgroup H := (Subgroup.centralizer ({w} : Set X)).comap j
  obtain ⟨A, hAC, hA, b, hbgen, hbclass⟩ := exists_hall_le_and_lifted_normal_generator
    ell q a hell hq ha hqin hell_avoid phi hfaithful psi hpsi C hdis hindex
  have hcomm : Commute w (j (b : H)) := by
    apply (commute_iff_eq _ _).mpr
    exact (Subgroup.mem_centralizer_singleton_iff.mp (hAC b.property)).symm
  have hcop := coprime_orderOf_image_of_isHallFor (Set.range q) A hA j b (orderOf w)
    (by rintro p ⟨i, rfl⟩; exact havoid i)
  exact ⟨(b : H), hcomm, hcop, hbgen, hbclass⟩

end Product

end Huppert.ProductFrobenius
end File159

/- Huppert.SemidirectPartitionLift -/
section File160
/-!
# Actual semidirect-product lifts for the structural partition

The complement projection kills w in the normal factor. Thus every lift
of w * inr(b) has the same product-quotient image as b. The Hall generator
constructor is applied to the real complement centralizer, with its index
and coprimality premises now derived from the vector's class support and
the order of the normal factor.
-/

namespace Huppert.SemidirectPartition

open scoped BigOperators

section Lifts

variable {G N H L : Type*} [Group G] [CommGroup N] [Group H] [Group L]

theorem projected_quotient_surjective (act : H →* MulAut N)
    (theta : G →* (N ⋊[act] H)) (htheta : Function.Surjective theta)
    (psi : H →* L) (hpsi : Function.Surjective psi) :
    Function.Surjective ((psi.comp SemidirectProduct.rightHom).comp theta) :=
  hpsi.comp (SemidirectProduct.rightHom_surjective.comp htheta)

/-- The normal-factor vector disappears in the complement quotient. -/
theorem projected_image_of_lift (act : H →* MulAut N)
    (theta : G →* (N ⋊[act] H)) (psi : H →* L)
    (w : N) (b : H) (g : G)
    (hg : theta g = SemidirectProduct.inl w * SemidirectProduct.inr b) :
    ((psi.comp SemidirectProduct.rightHom).comp theta) g = psi b := by
  change psi (theta g).right = psi b
  rw [hg]
  simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
    SemidirectProduct.right_inr, one_mul]

/-- A real lift of the commuting coprime-order product simultaneously
preserves all vector class primes and the complement-quotient image. -/
theorem exists_lift_with_support_and_complement_image
    [Fintype G] [Finite N] [Finite H]
    (act : H →* MulAut N)
    (theta : G →* (N ⋊[act] H)) (htheta : Function.Surjective theta)
    (psi : H →* L) (w : N) (b : H)
    (hcomm : Commute (SemidirectProduct.inl w : N ⋊[act] H) (SemidirectProduct.inr b))
    (hcop : (orderOf (SemidirectProduct.inl w : N ⋊[act] H)).Coprime
      (orderOf (SemidirectProduct.inr b : N ⋊[act] H))) :
    ∃ g : G,
      theta g = SemidirectProduct.inl w * SemidirectProduct.inr b ∧
      primeSupport (SemidirectProduct.inl w : N ⋊[act] H) ⊆ primeSupport g ∧
      ((psi.comp SemidirectProduct.rightHom).comp theta) g = psi b := by
  letI : Finite (N ⋊[act] H) :=
    Finite.of_equiv (N × H) (SemidirectProduct.equivProd (φ := act)).symm
  letI : Fintype (N ⋊[act] H) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := htheta (SemidirectProduct.inl w * SemidirectProduct.inr b)
  exact ⟨g, hg, primeSupport_left_subset_lift_of_commute_of_coprime
    theta htheta _ _ hcomm hcop g hg, projected_image_of_lift act theta psi w b g hg⟩

/-- Each actual coordinate-quotient orbit support is retained by every
lift of the selected commuting product. -/
theorem coordinate_primeSupport_subset_lift
    [Fintype G] [Finite N] [Finite H]
    {M J : Type*} [CommGroup M] [Group J]
    (act : H →* MulAut N) (localAct : J →* MulAut M)
    (f : N →* M) (r : H →* J) (hr : Function.Surjective r)
    (heq : ∀ h n, f (act h n) = localAct (r h) (f n))
    (theta : G →* (N ⋊[act] H)) (htheta : Function.Surjective theta)
    (w : N) (b : H)
    (hcomm : Commute (SemidirectProduct.inl w : N ⋊[act] H) (SemidirectProduct.inr b))
    (hcop : (orderOf (SemidirectProduct.inl w : N ⋊[act] H)).Coprime
      (orderOf (SemidirectProduct.inr b : N ⋊[act] H)))
    (g : G) (hg : theta g = SemidirectProduct.inl w * SemidirectProduct.inr b) :
    primeSupport (SemidirectProduct.inl (f w) : M ⋊[localAct] J) ⊆ primeSupport g := by
  letI : Finite (N ⋊[act] H) :=
    Finite.of_equiv (N × H) (SemidirectProduct.equivProd (φ := act)).symm
  letI : Fintype (N ⋊[act] H) := Fintype.ofFinite _
  exact (coordinate_primeSupport_subset act localAct f r hr heq w).trans
    (primeSupport_left_subset_lift_of_commute_of_coprime theta htheta _ _ hcomm hcop g hg)

end Lifts

/-- The Hall choice and the same g0 lift, with the actual semidirect
centralizer conditions discharged. The remaining inputs are the vector,
its excluded beta primes, normal-factor prime avoidance, and actual
Frobenius quotient data. No linear-proposition conclusion is assumed as
an axiom or hidden in a typeclass. -/
theorem exists_lifted_vector_normal_generator
    {G N H ι : Type*} [Group G] [Fintype G] [CommGroup N] [Finite N]
    [Group H] [Fintype H] [Fintype ι]
    (act : H →* MulAut N)
    (theta : G →* (N ⋊[act] H)) (htheta : Function.Surjective theta)
    (w : N)
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : H →* (∀ i, ProductFrobenius.Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi)
    (hdis : Disjoint (Finset.univ.image q) (derivedPrimes H))
    (hbeta : ∀ i, q i ∉ primeSupport (SemidirectProduct.inl w : N ⋊[act] H))
    (havoid : ∀ i, ¬ q i ∣ Nat.card N) :
    ∃ g : G,
      primeSupport (SemidirectProduct.inl w : N ⋊[act] H) ⊆ primeSupport g ∧
      Subgroup.normalClosure
        ({((psi.comp SemidirectProduct.rightHom).comp theta) g} :
          Set (∀ i, ProductFrobenius.Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
      classSize (((psi.comp SemidirectProduct.rightHom).comp theta) g) = ∏ i, ell i := by
  classical
  let C : Subgroup H := complementCentralizer act w
  have hdisC : Disjoint (Finset.univ.image q) (derivedPrimes C) := by
    apply Finset.disjoint_left.mpr
    intro p hp hpc
    exact Finset.disjoint_left.mp hdis hp (derivedPrimes_subgroup_subset C hpc)
  have hindex : ∀ i, ¬ q i ∣ C.index :=
    fun i => not_dvd_complementCentralizer_index act w (hq i) (hbeta i)
  have horder : ∀ i, ¬ q i ∣ orderOf (SemidirectProduct.inl w : N ⋊[act] H) :=
    fun i => not_dvd_orderOf_inl_of_not_dvd_card act w (havoid i)
  obtain ⟨b, hcomm, hcop, hbgen, hbclass⟩ :=
    ProductFrobenius.exists_commuting_hall_normal_generator
      (SemidirectProduct.inr : H →* N ⋊[act] H) (SemidirectProduct.inl w)
      ell q a hell hq ha hqin hell_avoid phi hfaithful psi hpsi hdisC hindex horder
  obtain ⟨g, _, hcover, himage⟩ := exists_lift_with_support_and_complement_image
    act theta htheta psi w b hcomm hcop
  refine ⟨g, hcover, ?_, ?_⟩
  · rw [himage]
    exact hbgen
  · rw [himage]
    exact hbclass

end Huppert.SemidirectPartition
end File160

/- Huppert.LeastPrime -/
section File161
/-!
# The least class prime bounds local normalizer indices

For an arbitrary subgroup K of G, every normalizer-to-centralizer index in K
divides [G : Z(G)].  If such an index is greater than one, one of its prime
divisors is therefore a class prime of G.  This is the index estimate used
in the weighted proof of the manuscript.
-/

namespace Huppert

variable {G : Type*} [Group G] {p : ℕ}

/-- Restricting the global center to a subgroup gives elements centralizing
every local Sylow subgroup. -/
theorem center_comap_le_sylow_centralizer (K : Subgroup G) (P : Sylow p K) :
    (Subgroup.center G).comap K.subtype ≤ Subgroup.centralizer (P : Set K) := by
  intro a ha
  apply Subgroup.mem_centralizer_iff.mpr
  intro b _
  apply Subtype.ext
  have ha' : (a : G) ∈ Subgroup.center G := ha
  exact Subgroup.mem_center_iff.mp ha' (b : G)

/-- The local normalizer-to-centralizer index divides the global center
index. Neither normality of K nor primality of p is needed for this step. -/
theorem normalizerCentralizerIndex_dvd_center_index
    (K : Subgroup G) (P : Sylow p K) :
    normalizerCentralizerIndex P ∣ (Subgroup.center G).index := by
  have hlocal : normalizerCentralizerIndex P ∣
      (Subgroup.centralizer (P : Set K)).index :=
    Subgroup.relIndex_dvd_index_of_le (Subgroup.centralizer_le_normalizer (P : Set K))
  have hcenter : (Subgroup.centralizer (P : Set K)).index ∣
      ((Subgroup.center G).comap K.subtype).index :=
    Subgroup.index_dvd_of_le (center_comap_le_sylow_centralizer K P)
  have hglobal : ((Subgroup.center G).comap K.subtype).index ∣
      (Subgroup.center G).index := by
    rw [(Subgroup.center G).index_comap K.subtype, K.range_subtype]
    exact (Subgroup.center G).relIndex_dvd_index_of_normal K
  exact hlocal.trans (hcenter.trans hglobal)

section FiniteGroup

variable [Fintype G]

/-- The least prime dividing a conjugacy class size. -/
noncomputable def leastClassPrime (G : Type*) [Group G] [Fintype G]
    (hne : (classPrimes G).Nonempty) : ℕ :=
  (classPrimes G).min' hne

theorem leastClassPrime_mem (hne : (classPrimes G).Nonempty) :
    leastClassPrime G hne ∈ classPrimes G :=
  Finset.min'_mem (classPrimes G) hne

theorem leastClassPrime_prime (hne : (classPrimes G).Nonempty) :
    (leastClassPrime G hne).Prime :=
  prime_of_mem_classPrimes (leastClassPrime_mem hne)

theorem two_le_leastClassPrime (hne : (classPrimes G).Nonempty) :
    2 ≤ leastClassPrime G hne :=
  (leastClassPrime_prime hne).two_le

theorem leastClassPrime_le (hne : (classPrimes G).Nonempty)
    {q : ℕ} (hq : q ∈ classPrimes G) :
    leastClassPrime G hne ≤ q :=
  Finset.min'_le (classPrimes G) q hq

theorem leastClassPrime_dvd_center_index (hne : (classPrimes G).Nonempty) :
    leastClassPrime G hne ∣ (Subgroup.center G).index :=
  (mem_classPrimes_iff_dvd_center_index (leastClassPrime_prime hne)).mp
    (leastClassPrime_mem hne)

/-- Every divisor greater than one of the center index is at least the least
class prime. The minimum prime factor is used symbolically, without evaluation. -/
theorem leastClassPrime_le_of_dvd_center_index
    (hne : (classPrimes G).Nonempty) {n : ℕ}
    (hn : 1 < n) (hdiv : n ∣ (Subgroup.center G).index) :
    leastClassPrime G hne ≤ n := by
  have hprime : n.minFac.Prime := Nat.minFac_prime (ne_of_gt hn)
  have hmem : n.minFac ∈ classPrimes G :=
    (mem_classPrimes_iff_dvd_center_index hprime).mpr ((Nat.minFac_dvd n).trans hdiv)
  exact (leastClassPrime_le hne hmem).trans
    (Nat.le_of_dvd (lt_trans Nat.zero_lt_one hn) (Nat.minFac_dvd n))

/-- The exact local-index estimate used in the weighted probability argument. -/
theorem leastClassPrime_le_normalizerCentralizerIndex
    (hne : (classPrimes G).Nonempty) (K : Subgroup G) (P : Sylow p K)
    (hindex : 1 < normalizerCentralizerIndex P) :
    leastClassPrime G hne ≤ normalizerCentralizerIndex P :=
  leastClassPrime_le_of_dvd_center_index hne hindex
    (normalizerCentralizerIndex_dvd_center_index K P)

/-- Canonical-index form of the same estimate. -/
theorem leastClassPrime_le_sylowNormalizerIndex
    (hne : (classPrimes G).Nonempty) (K : Subgroup G)
    (hindex : 1 < sylowNormalizerIndex p K) :
    leastClassPrime G hne ≤ sylowNormalizerIndex p K :=
  leastClassPrime_le_normalizerCentralizerIndex hne K (chosenSylow p K) hindex

end FiniteGroup

end Huppert
end File161

/- Huppert.ProductPartitionCoset -/
section File162
/-!
# The beta coset and its least-prime coprimality

An actual epimorphism onto a product of faithful Frobenius factors gives
a coset all of whose elements detect every complement prime. A nonzero
translation tuple supplies the coset. Its quotient order has only the
translation primes, all strictly larger than the least class prime.

The construction uses only the indicated surjective homomorphisms.
-/

namespace Huppert.ProductFrobenius

section Epimorphism

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

omit [Fintype G] in
/-- Every element of a kernel coset has the same image. -/
theorem image_eq_of_mem_kernel_coset {L : Type*} [Group L]
    (psi : G →* L) (x g : G) (hg : x⁻¹ * g ∈ psi.ker) : psi g = psi x := by
  have h : (psi x)⁻¹ * psi g = 1 := by
    simpa only [MonoidHom.mem_ker, map_mul, map_inv] using hg
  exact (inv_mul_eq_one.mp h).symm

omit [Fintype G] in
/-- The quotient representative has precisely the order of its image,
without needing surjectivity of the homomorphism. -/
theorem orderOf_kernel_quotient_eq {L : Type*} [Group L]
    (psi : G →* L) (x : G) :
    orderOf (QuotientGroup.mk' psi.ker x) = orderOf (psi x) := by
  exact (orderOf_injective (QuotientGroup.kerLift psi)
    (QuotientGroup.kerLift_injective psi) (QuotientGroup.mk' psi.ker x)).symm

/-- The beta coverage and coprimality conclusions of the structural
partition, from an actual Frobenius-product quotient. The empty product
is included. No assumption beta subset tau is needed for this step. -/
theorem exists_partition_coset_of_product_epimorphism
    (hne : (classPrimes G).Nonempty)
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : G →* (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi) :
    ∃ x : G,
      (∀ g : CosetSample psi.ker x, Finset.univ.image q ⊆ primeSupport g.val) ∧
      (orderOf (QuotientGroup.mk' psi.ker x)).Coprime (leastClassPrime G hne) := by
  classical
  letI : ∀ i, Fact (ell i).Prime := fun i => ⟨hell i⟩
  let n (i : ι) : Multiplicative (ZMod (ell i)) := Multiplicative.ofAdd 1
  have hn : ∀ i, n i ≠ 1 := by
    intro i
    change (1 : ZMod (ell i)) ≠ 0
    exact one_ne_zero
  let u := translationVector phi n
  have hform := translation_vector_formulas ell q a hell hq ha phi hfaithful n hn
  obtain ⟨x, hx⟩ := hpsi u
  have hbeta : ∀ g : CosetSample psi.ker x,
      Finset.univ.image q ⊆ primeSupport g.val := by
    intro g
    have hg : psi g.val = u :=
      (image_eq_of_mem_kernel_coset psi x g.val g.property).trans hx
    have hsub := primeSupport_map_subset psi hpsi g.val
    rw [hg, hform.2.2.2] at hsub
    exact hsub
  have hbetax : Finset.univ.image q ⊆ primeSupport x :=
    hbeta ⟨x, by simp⟩
  have hp0 : (leastClassPrime G hne).Prime := leastClassPrime_prime hne
  have hp0lt : ∀ i, leastClassPrime G hne < ell i := by
    intro i
    have hqmem : q i ∈ classPrimes G := primeSupport_subset_classPrimes x
      (hbetax (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    exact (leastClassPrime_le hne hqmem).trans_lt
      (complement_prime_lt_translation_prime (hell i) (hq i) (ha i) (phi i) (hfaithful i))
  have hnot : leastClassPrime G hne ∉ (orderOf u).primeFactors := by
    rw [hform.2.2.1]
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact (ne_of_gt (hp0lt i)) hi
  have hune : orderOf u ≠ 0 := by
    rw [hform.1]
    exact Finset.lcm_ne_zero_iff.mpr (fun i _ => (hell i).ne_zero)
  have hcop : (orderOf u).Coprime (leastClassPrime G hne) := by
    apply Nat.Coprime.symm
    apply hp0.coprime_iff_not_dvd.mpr
    intro hd
    exact hnot ((Nat.mem_primeFactors_of_ne_zero hune).mpr ⟨hp0, hd⟩)
  refine ⟨x, hbeta, ?_⟩
  rw [orderOf_kernel_quotient_eq, hx]
  exact hcop

end Epimorphism

/-- The same coset construction from the individual factor epimorphisms.
The full product epimorphism is proved by the existing product lemma. -/
theorem exists_partition_coset_of_factor_epimorphisms
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (hne : (classPrimes G).Nonempty)
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : ∀ i, G →* Factor (ell i) (q i) (a i) (phi i))
    (hpsi : ∀ i, Function.Surjective (psi i)) :
    ∃ x : G,
      (∀ g : CosetSample (MonoidHom.pi psi).ker x,
        Finset.univ.image q ⊆ primeSupport g.val) ∧
      (orderOf (QuotientGroup.mk' (MonoidHom.pi psi).ker x)).Coprime
        (leastClassPrime G hne) :=
  exists_partition_coset_of_product_epimorphism hne ell q a hell hq ha phi hfaithful
    (MonoidHom.pi psi)
    (product_epimorphism_surjective ell q a hell hq ha hqin hell_avoid phi hfaithful psi hpsi)

end Huppert.ProductFrobenius
end File162

/- Huppert.PartitionPrimesCover -/
section File163
/-!
# Completing the alpha coverage from the residual-prime theorem

This is the finite-set bookkeeping at the end of Proposition 4.2.
The hypotheses are explicit intermediate coverage and quotient data;
they are not asserted to exist for arbitrary solvable groups.
-/

namespace Huppert

variable {G L : Type*} [Group G] [Group L] [Fintype G]

/-- Initial coverage outside G', coverage of zeta, the quotient-index
prime support, and a normal generator together give all alpha primes. -/
theorem alpha_subset_primeSupport_of_index_cover
    (phi : G →* L) (hphi : Function.Surjective phi) (g : G)
    (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤)
    (beta zeta : Finset ℕ)
    (hindex : phi.ker.index.primeFactors ⊆ beta ∪ zeta)
    (hinitial : (classPrimes G \ (derivedPrimes G ∪ beta)) ∪ zeta ⊆ primeSupport g) :
    classPrimes G \ (beta ∪ cosetGamma phi.ker) ⊆ primeSupport g := by
  classical
  intro p hpalpha
  obtain ⟨hpclass, hpnot⟩ := Finset.mem_sdiff.mp hpalpha
  have hp : p.Prime := prime_of_mem_classPrimes hpclass
  have hpnotbeta : p ∉ beta := fun h => hpnot (Finset.mem_union_left _ h)
  have hpnotgamma : p ∉ cosetGamma phi.ker := fun h => hpnot (Finset.mem_union_right _ h)
  by_cases hpzeta : p ∈ zeta
  · exact hinitial (Finset.mem_union_right _ hpzeta)
  by_cases hpderived : p ∈ derivedPrimes G
  · have hpindex : ¬ p ∣ phi.ker.index := by
      intro hd
      have hmem := hindex ((Nat.mem_primeFactors_of_ne_zero
        phi.ker.index_ne_zero_of_finite).mpr ⟨hp, hd⟩)
      exact (Finset.mem_union.mp hmem).elim hpnotbeta hpzeta
    have hplocal : ¬ p ∣ Nat.card (commutator phi.ker) := by
      intro hd
      apply hpnotgamma
      change p ∈ derivedPrimes phi.ker \ phi.ker.index.primeFactors
      apply Finset.mem_sdiff.mpr
      refine ⟨?_, ?_⟩
      · exact (Nat.mem_primeFactors_of_ne_zero
          (Nat.card_pos (α := commutator phi.ker)).ne').mpr ⟨hp, hd⟩
      · intro hmem
        exact hpindex (Nat.dvd_of_mem_primeFactors hmem)
    apply mem_primeSupport.mpr
    exact ⟨hp, remaining_prime_dvd_classSize hp phi hphi g hgen
      (Nat.dvd_of_mem_primeFactors hpderived) hpindex hplocal⟩
  · apply hinitial
    apply Finset.mem_union_left
    apply Finset.mem_sdiff.mpr
    refine ⟨hpclass, ?_⟩
    intro hmem
    exact (Finset.mem_union.mp hmem).elim hpderived hpnotbeta

/-- A version with the two initial coverage premises kept separate. -/
theorem alpha_subset_primeSupport_of_index_cover_separate
    (phi : G →* L) (hphi : Function.Surjective phi) (g : G)
    (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤)
    (beta zeta : Finset ℕ)
    (hindex : phi.ker.index.primeFactors ⊆ beta ∪ zeta)
    (htau : classPrimes G \ (derivedPrimes G ∪ beta) ⊆ primeSupport g)
    (hzeta : zeta ⊆ primeSupport g) :
    classPrimes G \ (beta ∪ cosetGamma phi.ker) ⊆ primeSupport g := by
  apply alpha_subset_primeSupport_of_index_cover phi hphi g hgen beta zeta hindex
  intro p hp
  exact (Finset.mem_union.mp hp).elim (fun h => htau h) (fun h => hzeta h)

end Huppert
end File163

/- Huppert.DistributionMap -/
section File164
namespace Huppert.Distribution
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Push a finite distribution along a function, summing the masses of each
fiber. In particular this embeds a coset distribution into its ambient group. -/
noncomputable def map (μ : Huppert.Distribution X) (f : X → Y) :
    Huppert.Distribution Y := by
  classical
  exact {
    mass := fun y => ∑ x, if f x = y then μ.mass x else 0
    nonneg := fun y => Finset.sum_nonneg (fun x _ => by
      split_ifs
      · exact μ.nonneg x
      · exact le_rfl)
    total := by rw [Finset.sum_comm]; simpa using μ.total
  }

/-- Event probabilities under a pushforward are the probabilities of the
preimage events. No injectivity of the function is required. -/
theorem event_map (μ : Huppert.Distribution X) (f : X → Y) (E : Y → Prop) :
    (μ.map f).event E = μ.event (fun x => E (f x)) := by
  classical
  have hterm (y : Y) :
      (if E y then (∑ x, if f x = y then μ.mass x else 0) else 0) =
        ∑ x, if f x = y then (if E (f x) then μ.mass x else 0) else 0 := by
    by_cases hy : E y
    · simp only [if_pos hy]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxy : f x = y <;> simp [hxy, hy]
    · simp only [if_neg hy]
      symm
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxy : f x = y <;> simp [hxy, hy]
  calc
    (μ.map f).event E =
        ∑ y, ∑ x, if f x = y then (if E (f x) then μ.mass x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      exact hterm y
    _ = ∑ x, ∑ y, if f x = y then (if E (f x) then μ.mass x else 0) else 0 :=
      Finset.sum_comm
    _ = μ.event (fun x => E (f x)) := by simp [event]

end Huppert.Distribution
end File164

/- Huppert.ProbabilityBridge -/
section File165
/-!
# From event probabilities to actual group invariants

The theorems in this file are conditional on explicitly supplied probability
bounds or partition-cover data.  They do not assert that such data have been
constructed for every nonabelian solvable group.
-/

namespace Huppert

open Finset

variable (G : Type*) [Group G] [Fintype G]

/-- The finite type of primes appearing in a conjugacy class size. -/
abbrev PrimeIndex := ↥(classPrimes G)

variable {G}

/-- The event that the given class prime divides the class size of an element. -/
def primeEvent (p : PrimeIndex G) (x : G) : Prop :=
  p.val ∈ primeSupport x

/-- Unit weights on all class primes sum to rho. -/
theorem sum_one_primeIndex :
    (∑ _p : PrimeIndex G, (1 : ℝ)) = (rho G : ℝ) := by
  classical
  simp [rho, PrimeIndex]

/-- The all-one event score is exactly the number of distinct prime divisors
of the actual conjugacy class size. -/
theorem score_one_eq_primeSupport_card (x : G) :
    Distribution.score (primeEvent (G := G)) (fun _ => (1 : ℝ)) x =
      ((primeSupport x).card : ℝ) := by
  classical
  let f : ℕ → ℝ := fun p => if p ∈ primeSupport x then 1 else 0
  have hsum : Distribution.score (primeEvent (G := G)) (fun _ => (1 : ℝ)) x =
      ∑ p : ↥(classPrimes G), f p := by
    unfold Distribution.score primeEvent
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [f]
    split_ifs <;> rfl
  rw [hsum, Finset.sum_coe_sort]
  dsimp only [f]
  rw [← Finset.sum_filter]
  have hfilter : (classPrimes G).filter (fun p => p ∈ primeSupport x) =
      primeSupport x := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨primeSupport_subset_classPrimes x h, h⟩
  rw [hfilter]
  simp

/-- A common strict event lower bound gives the numerical class-prime bound.
Nonemptiness is explicit; no solvability or nonabelianness theorem is assumed. -/
theorem rho_mul_lt_sigma_of_event_bound (μ : Distribution G) (c : ℝ)
    (hne : (classPrimes G).Nonempty)
    (hevent : ∀ p : PrimeIndex G, c < μ.event (primeEvent p)) :
    c * (rho G : ℝ) < (sigma G : ℝ) := by
  have hwpos : ∃ _p : PrimeIndex G, 0 < (1 : ℝ) := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨⟨p, hp⟩, zero_lt_one⟩
  obtain ⟨x, hx⟩ := μ.exists_weighted_witness
    (primeEvent (G := G)) (fun _ => (1 : ℝ)) c hevent
    (fun _ => zero_le_one) hwpos
  rw [sum_one_primeIndex, score_one_eq_primeSupport_card] at hx
  exact hx.trans_le (Nat.cast_le.mpr (primeSupport_card_le_sigma x))

/-- A distribution detecting each class prime with probability greater than
one third implies the additive form of the first global bound. -/
theorem first_bound_of_event_bound (μ : Distribution G)
    (hne : (classPrimes G).Nonempty)
    (hevent : ∀ p : PrimeIndex G, (1 / 3 : ℝ) < μ.event (primeEvent p)) :
    rho G + 1 ≤ 3 * sigma G := by
  have hprob := rho_mul_lt_sigma_of_event_bound μ (1 / 3) hne hevent
  have hreal : (rho G : ℝ) < 3 * (sigma G : ℝ) := by linarith
  have hcast : (rho G : ℝ) < ((3 * sigma G : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal
  have hnat : rho G < 3 * sigma G := Nat.cast_lt.mp hcast
  exact Arithmetic.first_bound_of_strict hnat

/-- The corresponding subtraction form, still conditional on the distribution. -/
theorem first_bound_sub_of_event_bound (μ : Distribution G)
    (hne : (classPrimes G).Nonempty)
    (hevent : ∀ p : PrimeIndex G, (1 / 3 : ℝ) < μ.event (primeEvent p)) :
    rho G ≤ 3 * sigma G - 1 :=
  Arithmetic.first_bound_sub (first_bound_of_event_bound μ hne hevent)

/-- The probability and arithmetic end of the manuscript's partition argument.
The cover, the point covering alpha, and the distribution covering beta and
strictly more than half of each gamma event remain explicit hypotheses. -/
theorem first_bound_of_partition_cover
    (a b gamma : Finset ℕ) (x : G) (ν : Distribution G)
    (hne : (classPrimes G).Nonempty)
    (hcover : ∀ p ∈ classPrimes G, p ∈ a ∨ p ∈ b ∨ p ∈ gamma)
    (ha : ∀ p ∈ a, p ∈ primeSupport x)
    (hb : ∀ p ∈ b, ν.event (fun y => p ∈ primeSupport y) = 1)
    (hgamma : ∀ p ∈ gamma, (1 / 2 : ℝ) < ν.event (fun y => p ∈ primeSupport y)) :
    rho G + 1 ≤ 3 * sigma G := by
  obtain ⟨μ, hμ⟩ := Distribution.exists_mixture_cover
    (classPrimes G) a b gamma (fun p y => p ∈ primeSupport y) x ν (1 / 3 : ℝ)
    (by norm_num) (by norm_num) hcover ha hb (by
      intro p hp
      have h := hgamma p hp
      linarith)
  apply first_bound_of_event_bound μ hne
  intro p
  exact hμ p.val p.property

end Huppert
end File165

/- Huppert.WeightedFromPartition -/
section File166
/-!
# The weighted bound from Proposition 4.2

The partition supplies a normal subgroup, a coset whose elements cover
beta, an element covering alpha, and a coprimality condition. From
these data we construct the distribution and derive the weighted bound.
-/

namespace Huppert

open Finset

private theorem event_eq_one_of_forall {X : Type*} [Fintype X]
    (μ : Distribution X) (E : X → Prop) (hE : ∀ x, E x) : μ.event E = 1 := by
  classical
  simpa only [Distribution.event, hE, if_true] using μ.total

variable {G : Type*} [Group G] [Fintype G]

/-- For every gamma prime, the least class prime of G is a lower bound on
the local normalizer-to-centralizer index. This uses the actual derived
subgroup and the proved Burnside consequence. -/
theorem leastClassPrime_le_index_of_mem_cosetGamma
    (hne : (classPrimes G).Nonempty) (K : Subgroup G) {p : ℕ}
    (hp : p ∈ cosetGamma K) :
    leastClassPrime G hne ≤ sylowNormalizerIndex p K := by
  apply leastClassPrime_le_sylowNormalizerIndex hne K
  have hpprime : p.Prime := prime_of_mem_cosetGamma K hp
  have hpderived : p ∣ Nat.card (commutator K) :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  exact one_lt_normalizerCentralizerIndex_of_dvd_commutator
    hpprime (chosenSylow p K) hpderived

/-- Concrete partition coverage gives a probability distribution on the
actual group which detects every class prime above the least-prime
threshold. The distribution is independent of any later choice of weights. -/
theorem exists_weighted_distribution_of_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (β : Finset ℕ)
    (hα : classPrimes G \ (β ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hβ : ∀ g : CosetSample K x, β ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne)) :
    ∃ μ : Distribution G, ∀ p : PrimeIndex G,
      ((leastClassPrime G hne : ℝ) - 1) /
          (2 * (leastClassPrime G hne : ℝ) - 1) < μ.event (primeEvent p) := by
  classical
  have hindex : ∀ p ∈ cosetGamma K,
      leastClassPrime G hne ≤ sylowNormalizerIndex p K :=
    fun _ hp => leastClassPrime_le_index_of_mem_cosetGamma hne K hp
  obtain ⟨ν₀, hν₀⟩ := coset_lemma_strict K x (leastClassPrime G hne)
    (leastClassPrime_prime hne) hindex hcop
  let ν : Distribution G := ν₀.map (fun g : CosetSample K x => g.val)
  have hβevent : ∀ p ∈ β, ν.event (fun g => p ∈ primeSupport g) = 1 := by
    intro p hp
    change (ν₀.map (fun g : CosetSample K x => g.val)).event
      (fun g => p ∈ primeSupport g) = 1
    rw [Distribution.event_map]
    exact event_eq_one_of_forall ν₀ _ (fun g => hβ g hp)
  have hγevent : ∀ p ∈ cosetGamma K,
      1 - 1 / (leastClassPrime G hne : ℝ) <
        ν.event (fun g => p ∈ primeSupport g) := by
    intro p hp
    have hpprime := prime_of_mem_cosetGamma K hp
    simpa only [ν, Distribution.event_map, mem_primeSupport, hpprime, true_and]
      using hν₀ p hp
  have hcover : ∀ p ∈ classPrimes G,
      p ∈ classPrimes G \ (β ∪ cosetGamma K) ∨ p ∈ β ∨ p ∈ cosetGamma K := by
    intro p hp
    by_cases hb : p ∈ β
    · exact Or.inr (Or.inl hb)
    · by_cases hg : p ∈ cosetGamma K
      · exact Or.inr (Or.inr hg)
      · apply Or.inl
        exact Finset.mem_sdiff.mpr ⟨hp, by
          simp only [Finset.mem_union]
          exact not_or_intro hb hg⟩
  have hr : (2 : ℝ) ≤ (leastClassPrime G hne : ℝ) := by
    exact_mod_cast two_le_leastClassPrime hne
  obtain ⟨μ, hμ⟩ := distribution_from_partition
    (classPrimes G) (classPrimes G \ (β ∪ cosetGamma K)) β (cosetGamma K)
    (fun p g => p ∈ primeSupport g) g₀ ν (leastClassPrime G hne : ℝ) hr
    hcover (fun _ hp => hα hp) hβevent hγevent
  refine ⟨μ, ?_⟩
  intro p
  exact hμ p.val p.property

/-- The weighted inequality with an actual group element as witness. It is
therefore also valid with the maximum weighted score over the finite group.
Only the concrete structural partition data remain hypotheses. -/
theorem exists_weighted_witness_of_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (β : Finset ℕ)
    (hα : classPrimes G \ (β ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hβ : ∀ g : CosetSample K x, β ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (w : PrimeIndex G → ℝ) (hw : ∀ p, 0 ≤ w p) (hwpos : ∃ p, 0 < w p) :
    ∃ g : G, (∑ p, w p) <
      ((2 * (leastClassPrime G hne : ℝ) - 1) /
        ((leastClassPrime G hne : ℝ) - 1)) *
          Distribution.score (primeEvent (G := G)) w g := by
  obtain ⟨μ, hμ⟩ := exists_weighted_distribution_of_partition hne K x g₀ β hα hβ hcop
  have hr : (2 : ℝ) ≤ (leastClassPrime G hne : ℝ) := by
    exact_mod_cast two_le_leastClassPrime hne
  have hc : 0 < ((leastClassPrime G hne : ℝ) - 1) /
      (2 * (leastClassPrime G hne : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  obtain ⟨g, hg⟩ := μ.exists_weighted_witness_div (primeEvent (G := G)) w
    (((leastClassPrime G hne : ℝ) - 1) /
      (2 * (leastClassPrime G hne : ℝ) - 1)) hc hμ hw hwpos
  refine ⟨g, ?_⟩
  calc
    (∑ p, w p) < Distribution.score (primeEvent (G := G)) w g /
        (((leastClassPrime G hne : ℝ) - 1) /
          (2 * (leastClassPrime G hne : ℝ) - 1)) := hg
    _ = ((2 * (leastClassPrime G hne : ℝ) - 1) /
        ((leastClassPrime G hne : ℝ) - 1)) *
          Distribution.score (primeEvent (G := G)) w g := by
      rw [div_div_eq_mul_div]
      ring

/-- The maximum weighted class-prime score over the actual finite group.
The identity element supplies the nonempty-domain witness. -/
noncomputable def maxWeightedScore (w : PrimeIndex G → ℝ) : ℝ :=
  (Finset.univ : Finset G).sup' ⟨1, Finset.mem_univ 1⟩
    (Distribution.score (primeEvent (G := G)) w)

theorem score_le_maxWeightedScore (w : PrimeIndex G → ℝ) (g : G) :
    Distribution.score (primeEvent (G := G)) w g ≤ maxWeightedScore w :=
  Finset.le_sup' (Distribution.score (primeEvent (G := G)) w) (Finset.mem_univ g)

/-- The value called a maximum is attained by a group element. -/
theorem exists_score_eq_maxWeightedScore (w : PrimeIndex G → ℝ) :
    ∃ g : G, Distribution.score (primeEvent (G := G)) w g = maxWeightedScore w := by
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset G)) ⟨1, Finset.mem_univ 1⟩
      (Distribution.score (primeEvent (G := G)) w)
  exact ⟨g, hg.symm⟩

/-- The weighted inequality in the manuscript's maximum form, conditional
only on the concrete output of the structural partition proposition. -/
theorem weighted_bound_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (β : Finset ℕ)
    (hα : classPrimes G \ (β ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hβ : ∀ g : CosetSample K x, β ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (w : PrimeIndex G → ℝ) (hw : ∀ p, 0 ≤ w p) (hwpos : ∃ p, 0 < w p) :
    (∑ p, w p) <
      ((2 * (leastClassPrime G hne : ℝ) - 1) /
        ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore w := by
  obtain ⟨g, hg⟩ := exists_weighted_witness_of_partition
    hne K x g₀ β hα hβ hcop w hw hwpos
  have hr : (2 : ℝ) ≤ (leastClassPrime G hne : ℝ) := by
    exact_mod_cast two_le_leastClassPrime hne
  have hfactor : 0 ≤ (2 * (leastClassPrime G hne : ℝ) - 1) /
      ((leastClassPrime G hne : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  exact hg.trans_le (mul_le_mul_of_nonneg_left (score_le_maxWeightedScore w g) hfactor)

/-- The first global numerical bound follows from the structural
partition data. All probability estimates and the integrality step are
proved, and no solvable-group partition-existence theorem is assumed. -/
theorem first_bound_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (β : Finset ℕ)
    (hα : classPrimes G \ (β ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hβ : ∀ g : CosetSample K x, β ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne)) :
    rho G + 1 ≤ 3 * sigma G := by
  obtain ⟨μ, hμ⟩ := exists_weighted_distribution_of_partition hne K x g₀ β hα hβ hcop
  have hr : (2 : ℝ) ≤ (leastClassPrime G hne : ℝ) := by
    exact_mod_cast two_le_leastClassPrime hne
  have hden : 0 < 2 * (leastClassPrime G hne : ℝ) - 1 := by linarith
  have hthreshold : (1 / 3 : ℝ) ≤ ((leastClassPrime G hne : ℝ) - 1) /
      (2 * (leastClassPrime G hne : ℝ) - 1) := by
    apply (le_div_iff₀ hden).mpr
    linarith
  apply first_bound_of_event_bound μ hne
  intro p
  exact hthreshold.trans_lt (hμ p)

end Huppert
end File166

/- Huppert.PartitionFromSemidirect -/
section File167
/-!
# Full structural-partition data from an actual semidirect quotient

The inputs are actual vector and Frobenius-factor maps, plus the initial
orbit support supplied by the linear proposition. Every subsequent step
is proved: product surjectivity, the Hall choice and g0 lift, residual
prime coverage, the beta coset, and least-prime coprimality. No alpha,
beta-coset, residual-prime, or normal-generation conclusion is assumed.
-/

namespace Huppert.SemidirectPartition

open scoped BigOperators

section Quotient

variable {G N H ι : Type*} [Group G] [CommGroup N] [Group H]
  {L : ι → Type*} [∀ i, Group (L i)]

/-- The real quotient of G obtained by projecting its semidirect quotient
to H and then applying every supplied factor homomorphism. -/
def factorQuotient (act : H →* MulAut N) (theta : G →* (N ⋊[act] H))
    (psi : ∀ i, H →* L i) : G →* (∀ i, L i) :=
  ((MonoidHom.pi psi).comp SemidirectProduct.rightHom).comp theta

end Quotient

section Partition

variable {G N H ι : Type*} [Group G] [Fintype G] [CommGroup N] [Finite N]
  [Group H] [Fintype H] [Fintype ι]

variable (hne : (classPrimes G).Nonempty)
  (act : H →* MulAut N)
  (theta : G →* (N ⋊[act] H)) (htheta : Function.Surjective theta)
  (w : N)
  (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
  (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
  (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
    MulAut (Multiplicative (ZMod (ell i))))
  (hfaithful : ∀ i, Function.Injective (phi i))
  (psi : ∀ i, H →* ProductFrobenius.Factor (ell i) (q i) (a i) (phi i))
  (hpsi : ∀ i, Function.Surjective (psi i))
  (hdis : Disjoint (Finset.univ.image q) (derivedPrimes H))
  (hbeta : ∀ i, q i ∉ primeSupport (SemidirectProduct.inl w : N ⋊[act] H))
  (havoid : ∀ i, ¬ q i ∣ Nat.card N)
  (hinitial : (classPrimes G \ (derivedPrimes G ∪ Finset.univ.image q)) ∪
    Finset.univ.image ell ⊆ primeSupport (SemidirectProduct.inl w : N ⋊[act] H))

include htheta hell hq ha hqin hfaithful hpsi hdis hbeta havoid hinitial in
/-- Full concrete partition data with a specified, constructed kernel.
The only upstream support premise concerns the actual vector w. -/
theorem exists_partition_data_of_semidirect_factors :
    ∃ x g : G,
      classPrimes G \ (Finset.univ.image q ∪ cosetGamma (factorQuotient act theta psi).ker) ⊆
        primeSupport g ∧
      (∀ y : CosetSample (factorQuotient act theta psi).ker x,
        Finset.univ.image q ⊆ primeSupport y.val) ∧
      (orderOf (QuotientGroup.mk' (factorQuotient act theta psi).ker x)).Coprime
        (leastClassPrime G hne) := by
  classical
  have hcross : ∀ i j, ell i ≠ q j := by
    intro i j heq
    have hd := ProductFrobenius.translation_prime_dvd_source_commutator
      (hell i) (hq i) (ha i) (phi i) (hfaithful i) (psi i) (hpsi i)
    rw [heq] at hd
    have hmem : q j ∈ derivedPrimes H :=
      (Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := commutator H)).ne').mpr
        ⟨hq j, hd⟩
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) hmem
  let Psi := MonoidHom.pi psi
  have hPsi : Function.Surjective Psi := ProductFrobenius.product_epimorphism_surjective
    ell q a hell hq ha hqin hcross phi hfaithful psi hpsi
  let Phi := factorQuotient act theta psi
  have hPhi : Function.Surjective Phi := projected_quotient_surjective
    act theta htheta Psi hPsi
  obtain ⟨g, hsupport, hgen, _⟩ := exists_lifted_vector_normal_generator
    act theta htheta w ell q a hell hq ha hqin hcross phi hfaithful Psi hPsi
      hdis hbeta havoid
  have hindex : Phi.ker.index.primeFactors ⊆
      Finset.univ.image q ∪ Finset.univ.image ell := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hPhi, Subgroup.card_top]
    exact le_of_eq ((ProductFrobenius.product_card_primeFactors ell q a hell hq ha phi).trans
      (Finset.union_comm _ _))
  have halpha := alpha_subset_primeSupport_of_index_cover Phi hPhi g hgen
    (Finset.univ.image q) (Finset.univ.image ell) hindex (hinitial.trans hsupport)
  obtain ⟨x, hbetacoset, hcop⟩ := ProductFrobenius.exists_partition_coset_of_product_epimorphism
    hne ell q a hell hq ha phi hfaithful Phi hPhi
  exact ⟨x, g, halpha, hbetacoset, hcop⟩

include hne htheta hell hq ha hqin hfaithful hpsi hdis hbeta havoid hinitial in
/-- The weighted theorem after all post-linear structural deductions are
discharged from actual semidirect and factor maps. -/
theorem weighted_bound_of_semidirect_factors
    (weight : PrimeIndex G → ℝ) (hweight : ∀ p, 0 ≤ weight p)
    (hpositive : ∃ p, 0 < weight p) :
    (∑ p, weight p) <
      ((2 * (leastClassPrime G hne : ℝ) - 1) /
        ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore weight := by
  obtain ⟨x, g, halpha, hbetacoset, hcop⟩ :=
    exists_partition_data_of_semidirect_factors hne act theta htheta w ell q a hell hq ha hqin
      phi hfaithful psi hpsi hdis hbeta havoid hinitial
  exact weighted_bound_of_structural_partition hne (factorQuotient act theta psi).ker x g
    (Finset.univ.image q) halpha hbetacoset hcop weight hweight hpositive

include hne htheta hell hq ha hqin hfaithful hpsi hdis hbeta havoid hinitial in
/-- The first numerical bound under only the explicit actual linear-vector
and Frobenius-quotient inputs above, with all partition tails proved. -/
theorem first_bound_of_semidirect_factors : rho G + 1 ≤ 3 * sigma G := by
  obtain ⟨x, g, halpha, hbetacoset, hcop⟩ :=
    exists_partition_data_of_semidirect_factors hne act theta htheta w ell q a hell hq ha hqin
      phi hfaithful psi hpsi hdis hbeta havoid hinitial
  exact first_bound_of_structural_partition hne (factorQuotient act theta psi).ker x g
    (Finset.univ.image q) halpha hbetacoset hcop

end Partition

end Huppert.SemidirectPartition
end File167

/- Huppert.PartitionFromLinear -/
section File168
/-!
# Proposition 4.2 from Proposition 3.1

We construct the required normal subgroup, coset, element and set of
primes. The proof uses Proposition 3.1 in the form `LinearInput`,
proved by `linearInput_of_four_literature` in `ClosedMainTheorems`.
-/

namespace Huppert

open scoped IsMulCommutative
open FactorCoordinates LinearClassification

universe u

variable {G : Type u} [Group G] [Fintype G] [IsSolvable G]

/-- Full concrete structural partition for a finite nonabelian solvable
group, with the exact manuscript linear proposition abstracted as an
interface. `ClosedMainTheorems` supplies that proof parameter. -/
theorem exists_partition_of_linear_input (hlinear : LinearInput.{u, u})
    (hne : (classPrimes G).Nonempty) :
    ∃ (K : Subgroup G) (hK : K.Normal), letI : K.Normal := hK
      ∃ (x g : G) (beta : Finset ℕ),
        beta ⊆ classPrimes G \ derivedPrimes G ∧
        classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g ∧
        (∀ y : CosetSample K x, beta ⊆ primeSupport y.val) ∧
        (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne) := by
  classical
  let tau := classPrimes G \ derivedPrimes G
  have htau : tau ⊆ classPrimes G := Finset.sdiff_subset
  have hdisTau : Disjoint tau (derivedPrimes G) := Finset.sdiff_disjoint
  have hprime : ∀ p ∈ tau, p.Prime := fun _ hp => prime_of_mem_classPrimes (htau hp)
  obtain ⟨N, hN⟩ := MinimalQuotient.exists_minimal tau htau
  let X := G ⧸ N.subgroup
  letI : Fintype X := Fintype.ofFinite _
  obtain ⟨_, havoid, H, hcomp, _, _, hfactors, hHall, hcentral⟩ :=
    MinimalStructure.minimal_lemma hN hdisTau
  letI : Fintype H := Fintype.ofFinite _
  obtain ⟨s, hmin, hind, hcover, _⟩ := hfactors
  obtain ⟨Y, hYnormal, hYrest⟩ := hHall
  letI : Y.Normal := hYnormal
  obtain ⟨hYcomm, hYcard, hYindex⟩ := hYrest
  letI : IsMulCommutative (H ⧸ Y) := hYcomm
  obtain ⟨v, hv⟩ := exists_socle_linear_tuple H s hmin hlinear hcomp
    (tau : Set ℕ) hprime havoid Y hYcard hYindex (by
      intro D hD
      obtain ⟨b, hbtau, hb, z, hz, hzc, hfix, _⟩ := hcentral D hD
      exact ⟨b, hbtau, hb, z, hz, hzc, hfix⟩)
  let act := ComplementReduction.complementAction (socle X) H
  let w : socle X := independentProductEquiv s hind hcover v
  let supp := primeSupport (SemidirectProduct.inl w : (socle X) ⋊[act] H)
  let beta : Finset ℕ := tau \ supp
  have hF : ∀ i : beta, ∃ F : FrobeniusData H i.val, F.ell ∈ supp := by
    intro i
    have hiTau : i.val ∈ tau := (Finset.mem_sdiff.mp i.property).1
    exact exists_frobenius_data_of_missing_socle_prime H s hmin hind hcover v
      hcomp (tau : Set ℕ) hprime hv hiTau (hN.1 hiTau)
      (havoid i.val hiTau) (Finset.mem_sdiff.mp i.property).2
  choose F hFsupp using hF
  let q : beta → ℕ := fun i => i.val
  let ell : beta → ℕ := fun i => (F i).ell
  let a : beta → ℕ := fun i => (F i).a
  let phi : ∀ i : beta, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))) := fun i => (F i).phi
  let psi : ∀ i : beta, H →* ProductFrobenius.Factor (ell i) (q i) (a i) (phi i) :=
    fun i => (F i).psi
  have hq : ∀ i : beta, (q i).Prime :=
    fun i => hprime i.val (Finset.mem_sdiff.mp i.property).1
  have hqin : Function.Injective q := Subtype.val_injective
  have himage : Finset.univ.image q = beta := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact i.property
    · intro hp
      exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
  have hdisH : Disjoint tau (derivedPrimes H) := by
    apply Finset.disjoint_left.mpr
    intro p hp hd
    exact Finset.disjoint_left.mp
      (MinimalQuotient.disjoint_derivedPrimes tau N hdisTau) hp
      (derivedPrimes_subgroup_subset H hd)
  have hdisBeta : Disjoint (Finset.univ.image q) (derivedPrimes H) := by
    rw [himage]
    exact Finset.disjoint_left.mpr (fun _ hp hd =>
      Finset.disjoint_left.mp hdisH (Finset.mem_sdiff.mp hp).1 hd)
  have hbeta : ∀ i : beta, q i ∉ supp :=
    fun i => (Finset.mem_sdiff.mp i.property).2
  have havoidBeta : ∀ i : beta, ¬ q i ∣ Nat.card (socle X) :=
    fun i => havoid i.val (Finset.mem_sdiff.mp i.property).1
  have hinitial :
      (classPrimes G \ (derivedPrimes G ∪ Finset.univ.image q)) ∪ Finset.univ.image ell ⊆
        supp := by
    intro p hp
    rcases Finset.mem_union.mp hp with hleft | hright
    · obtain ⟨hpclass, hpnot⟩ := Finset.mem_sdiff.mp hleft
      have hptau : p ∈ tau := Finset.mem_sdiff.mpr
        ⟨hpclass, fun hd => hpnot (Finset.mem_union_left _ hd)⟩
      by_contra hpsupp
      have hpbeta : p ∈ beta := Finset.mem_sdiff.mpr ⟨hptau, hpsupp⟩
      apply hpnot
      apply Finset.mem_union_right
      rwa [himage]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hright
      exact hFsupp i
  let e : (socle X) ⋊[act] H ≃* X := SemidirectProduct.mulEquivSubgroup hcomp
  let theta : G →* (socle X) ⋊[act] H := e.symm.toMonoidHom.comp (QuotientGroup.mk' N.subgroup)
  have htheta : Function.Surjective theta :=
    e.symm.surjective.comp (QuotientGroup.mk'_surjective N.subgroup)
  obtain ⟨x, g, halpha, hbetacoset, hcop⟩ :=
    SemidirectPartition.exists_partition_data_of_semidirect_factors hne act theta htheta w
      ell q a (fun i => (F i).ell_prime) hq (fun i => (F i).a_pos) hqin
      phi (fun i => (F i).phi_injective) psi (fun i => (F i).psi_surjective)
      hdisBeta hbeta havoidBeta hinitial
  refine ⟨(SemidirectPartition.factorQuotient act theta psi).ker, inferInstance,
    x, g, beta, Finset.sdiff_subset, ?_, ?_, hcop⟩
  · simpa only [himage] using halpha
  · simpa only [himage] using hbetacoset

end Huppert
end File168

/- Huppert.DerivedStrict -/
section File169
/-!
# Strict coverage of derived-subgroup primes

This proves the manuscript's strict derived-prime corollary from the actual
coset construction with K = G and r = 2.  No distribution, numerical bound,
or group-theoretic counting estimate is an additional hypothesis.
-/

namespace Huppert

open Finset

variable {G : Type*} [Group G]

/-- Passing to the top subgroup does not change the derived subgroup order.
The proof uses the injective inclusion and the image of the commutator. -/
theorem card_commutator_top :
    Nat.card (commutator (⊤ : Subgroup G)) = Nat.card (commutator G) := by
  have hmap : (commutator (⊤ : Subgroup G)).map (⊤ : Subgroup G).subtype =
      commutator G := (⊤ : Subgroup G).map_subtype_commutator
  rw [← hmap]
  exact (Subgroup.card_map_of_injective (⊤ : Subgroup G).subtype_injective).symm

section FiniteGroup

variable [Fintype G]

omit [Fintype G] in
/-- Counting unit-weight events indexed by eta gives the cardinality of the
intersection with eta, on any finite sample space mapped into G. -/
theorem score_one_eq_intersection_card {X : Type*} [Fintype X]
    (eta : Finset ℕ) (f : X → G) (x : X) :
    Distribution.score
      (fun p : ↥eta => fun y : X => p.val ∈ primeSupport (f y))
      (fun _ => (1 : ℝ)) x = ((primeSupport (f x) ∩ eta).card : ℝ) := by
  classical
  let indicator : ℕ → ℝ := fun p => if p ∈ primeSupport (f x) then 1 else 0
  have hsum : Distribution.score
      (fun p : ↥eta => fun y : X => p.val ∈ primeSupport (f y))
      (fun _ => (1 : ℝ)) x = ∑ p : ↥eta, indicator p := by
    unfold Distribution.score
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [indicator]
    split_ifs <;> rfl
  rw [hsum, Finset.sum_coe_sort]
  dsimp only [indicator]
  rw [← Finset.sum_filter]
  have hfilter : eta.filter (fun p => p ∈ primeSupport (f x)) =
      primeSupport (f x) ∩ eta := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
  rw [hfilter]
  simp

/-- Every nonempty subset of the derived-prime set is met by some class in
strictly more than half of its primes. This is Corollary 2.2 in the manuscript. -/
theorem exists_class_meeting_derived_subset_gt_half
    (eta : Finset ℕ) (hne : eta.Nonempty) (heta : eta ⊆ derivedPrimes G) :
    ∃ x : G, (eta.card : ℝ) / 2 < ((primeSupport x ∩ eta).card : ℝ) := by
  classical
  have hprime : ∀ p ∈ eta, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (heta hp)
  have hindex : ∀ p ∈ eta,
      2 ≤ normalizerCentralizerIndex (chosenSylow p (⊤ : Subgroup G)) := by
    intro p hp
    apply two_le_normalizerCentralizerIndex_of_dvd_commutator
      (hprime p hp) (chosenSylow p (⊤ : Subgroup G))
    rw [card_commutator_top]
    exact Nat.dvd_of_mem_primeFactors (heta hp)
  obtain ⟨ν, hν⟩ := exists_strict_coset_distribution
    (⊤ : Subgroup G) (1 : G) eta 2 le_rfl
    (fun p => chosenSylow p (⊤ : Subgroup G)) hprime
    (fun p hp => by
      rw [Subgroup.index_top]
      exact (hprime p hp).not_dvd_one)
    hindex (by simp)
  have hevent : ∀ p : ↥eta, (1 / 2 : ℝ) <
      ν.event (fun g => p.val ∈ primeSupport g.val) := by
    intro p
    have hsame : (fun g : CosetSample (⊤ : Subgroup G) (1 : G) =>
        p.val ∈ primeSupport g.val) = (fun g => p.val ∣ classSize g.val) := by
      funext g
      apply propext
      simp only [mem_primeSupport, hprime p.val p.property, true_and]
    rw [hsame]
    have h := hν p.val p.property
    norm_num at h ⊢
    exact h
  have hwpos : ∃ _p : ↥eta, 0 < (1 : ℝ) := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨⟨p, hp⟩, zero_lt_one⟩
  obtain ⟨u, hu⟩ := ν.exists_weighted_witness
    (fun p : ↥eta => fun g => p.val ∈ primeSupport g.val)
    (fun _ => (1 : ℝ)) (1 / 2) hevent (fun _ => zero_le_one) hwpos
  rw [score_one_eq_intersection_card eta
    (fun g : CosetSample (⊤ : Subgroup G) (1 : G) => g.val) u] at hu
  have hsum : (∑ _p : ↥eta, (1 : ℝ)) = (eta.card : ℝ) := by simp
  rw [hsum] at hu
  have hhalf : (1 / 2 : ℝ) * (eta.card : ℝ) = (eta.card : ℝ) / 2 := by ring
  rw [hhalf] at hu
  exact ⟨u.val, hu⟩

/-- The derived-prime cardinality is strictly less than twice sigma. -/
theorem derivedPrimes_card_bound (hne : (derivedPrimes G).Nonempty) :
    (derivedPrimes G).card + 1 ≤ 2 * sigma G := by
  obtain ⟨x, hx⟩ := exists_class_meeting_derived_subset_gt_half
    (derivedPrimes G) hne (fun _ hp => hp)
  have hcard : (primeSupport x ∩ derivedPrimes G).card ≤ sigma G :=
    (Finset.card_le_card Finset.inter_subset_left).trans (primeSupport_card_le_sigma x)
  have hcardR : ((primeSupport x ∩ derivedPrimes G).card : ℝ) ≤ (sigma G : ℝ) :=
    Nat.cast_le.mpr hcard
  have hreal : ((derivedPrimes G).card : ℝ) < 2 * (sigma G : ℝ) := by linarith
  have hcast : ((derivedPrimes G).card : ℝ) < ((2 * sigma G : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal
  have hnat : (derivedPrimes G).card < 2 * sigma G := Nat.cast_lt.mp hcast
  omega

/-- A finite nonabelian group has a nonempty derived-prime set. -/
theorem derivedPrimes_nonempty_of_nonabelian (hG : ¬ IsMulCommutative G) :
    (derivedPrimes G).Nonempty := by
  apply Nat.nonempty_primeFactors.mpr
  apply (Subgroup.one_lt_card_iff_ne_bot (H := commutator G)).mpr
  intro hbot
  exact hG ((commutator_eq_bot_iff G).mp hbot)

/-- The additive integer form of the corollary for every finite nonabelian group. -/
theorem derivedPrimes_card_bound_of_nonabelian (hG : ¬ IsMulCommutative G) :
    (derivedPrimes G).card + 1 ≤ 2 * sigma G :=
  derivedPrimes_card_bound (derivedPrimes_nonempty_of_nonabelian hG)

/-- The subtraction form displayed in the manuscript. -/
theorem derivedPrimes_card_bound_sub_of_nonabelian (hG : ¬ IsMulCommutative G) :
    (derivedPrimes G).card ≤ 2 * sigma G - 1 := by
  have h := derivedPrimes_card_bound_of_nonabelian hG
  omega

end FiniteGroup

end Huppert
end File169

/- Huppert.Nonabelian -/
section File170
/-!
# Nonabelianness and nonempty prime sets

Nonabelianness is expressed by actual elements whose products do not
commute. The lemmas connect this predicate to the concrete class-prime
and derived-prime sets used in the manuscript.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- Class size one is exactly membership in the center. -/
theorem classSize_eq_one_iff_mem_center (x : G) :
    classSize x = 1 ↔ x ∈ Subgroup.center G := by
  rw [classSize, Subgroup.index_eq_one, Subgroup.centralizer_eq_top_iff_subset]
  exact Set.singleton_subset_iff

/-- A nontrivial derived subgroup is equivalent to a concrete pair of
noncommuting elements. -/
theorem commutator_ne_bot_iff_exists_noncommuting :
    commutator G ≠ ⊥ ↔ ∃ x y : G, x * y ≠ y * x := by
  classical
  simp only [ne_eq, commutator_eq_bot_iff, isMulCommutative_iff, not_forall]

section FiniteGroup

variable [Fintype G]

/-- A finite group has a class-size prime exactly when it has two
noncommuting elements. -/
theorem classPrimes_nonempty_iff_exists_noncommuting :
    (classPrimes G).Nonempty ↔ ∃ x y : G, x * y ≠ y * x := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨x, hpx⟩ := mem_classPrimes.mp hp
    have hsize : 1 < classSize x :=
      Nat.nonempty_primeFactors.mp (show (primeSupport x).Nonempty from ⟨p, hpx⟩)
    have hnotcenter : x ∉ Subgroup.center G := by
      intro hx
      exact (ne_of_gt hsize) ((classSize_eq_one_iff_mem_center x).mpr hx)
    have hnotall : ¬ ∀ y : G, y * x = x * y :=
      fun h => hnotcenter (Subgroup.mem_center_iff.mpr h)
    obtain ⟨y, hy⟩ := not_forall.mp hnotall
    exact ⟨y, x, hy⟩
  · rintro ⟨x, y, hxy⟩
    have hne : classSize y ≠ 1 := by
      intro hy
      exact hxy (Subgroup.mem_center_iff.mp
        ((classSize_eq_one_iff_mem_center y).mp hy) x)
    have hsize : 1 < classSize y := by
      have hz := classSize_ne_zero y
      omega
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hsize
    exact ⟨p, mem_classPrimes.mpr ⟨y, hp⟩⟩

/-- The derived-prime set is nonempty exactly when the derived subgroup
is nontrivial. -/
theorem derivedPrimes_nonempty_iff_commutator_ne_bot :
    (derivedPrimes G).Nonempty ↔ commutator G ≠ ⊥ := by
  rw [derivedPrimes, Nat.nonempty_primeFactors]
  constructor
  · intro h hbot
    have hcard : Nat.card ↥(commutator G) = 1 := Subgroup.card_eq_one.mpr hbot
    omega
  · intro hne
    have hcard : Nat.card ↥(commutator G) ≠ 1 :=
      fun h => hne (Subgroup.card_eq_one.mp h)
    have hpos : 0 < Nat.card ↥(commutator G) := Nat.card_pos
    omega

/-- A finite group has a derived-subgroup prime exactly when it has two
noncommuting elements. -/
theorem derivedPrimes_nonempty_iff_exists_noncommuting :
    (derivedPrimes G).Nonempty ↔ ∃ x y : G, x * y ≠ y * x :=
  derivedPrimes_nonempty_iff_commutator_ne_bot.trans
    commutator_ne_bot_iff_exists_noncommuting

/-- The two prime sets have the same nonemptiness condition. -/
theorem classPrimes_nonempty_iff_derivedPrimes_nonempty :
    (classPrimes G).Nonempty ↔ (derivedPrimes G).Nonempty :=
  classPrimes_nonempty_iff_exists_noncommuting.trans
    derivedPrimes_nonempty_iff_exists_noncommuting.symm

theorem rho_pos_iff_exists_noncommuting :
    0 < rho G ↔ ∃ x y : G, x * y ≠ y * x := by
  change 0 < (classPrimes G).card ↔ _
  rw [Finset.card_pos]
  exact classPrimes_nonempty_iff_exists_noncommuting

theorem sigma_pos_iff_exists_noncommuting :
    0 < sigma G ↔ ∃ x y : G, x * y ≠ y * x := by
  constructor
  · intro hs
    exact rho_pos_iff_exists_noncommuting.mp (hs.trans_le sigma_le_rho)
  · intro hnon
    obtain ⟨p, hp⟩ := classPrimes_nonempty_iff_exists_noncommuting.mpr hnon
    obtain ⟨x, hx⟩ := mem_classPrimes.mp hp
    have hpos : 0 < (primeSupport x).card := Finset.card_pos.mpr ⟨p, hx⟩
    exact hpos.trans_le (primeSupport_card_le_sigma x)

end FiniteGroup
end Huppert
end File170

/- Huppert.PartitionBoundaryPrimes -/
section File171
/-! Prime-set containments and cardinalities for the boundary analysis. -/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- Every derived-subgroup prime is detected by an actual class size. -/
theorem derivedPrimes_subset_classPrimes : derivedPrimes G ⊆ classPrimes G := by
  classical
  intro p hp
  obtain ⟨x, hx⟩ := exists_class_meeting_derived_subset_gt_half
    ({p} : Finset ℕ) (Finset.singleton_nonempty p) (Finset.singleton_subset_iff.mpr hp)
  apply mem_classPrimes.mpr
  refine ⟨x, ?_⟩
  by_contra hnot
  have hinter : primeSupport x ∩ {p} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hrsupport, hrp⟩ := Finset.mem_inter.mp hr
    have heq : r = p := Finset.mem_singleton.mp hrp
    exact hnot (heq ▸ hrsupport)
  rw [hinter] at hx
  norm_num at hx

/-- The coset gamma primes belong to the ambient derived-prime set. -/
theorem cosetGamma_subset_derivedPrimes (K : Subgroup G) :
    cosetGamma K ⊆ derivedPrimes G := by
  intro p hp
  exact derivedPrimes_subgroup_subset K (Finset.mem_sdiff.mp hp).1

/-- The gamma primes are genuine ambient class primes. -/
theorem cosetGamma_subset_classPrimes (K : Subgroup G) :
    cosetGamma K ⊆ classPrimes G :=
  (cosetGamma_subset_derivedPrimes K).trans derivedPrimes_subset_classPrimes

/-- Delta and its complement within the class primes have total size rho. -/
theorem derivedPrimes_card_add_complement_card :
    (derivedPrimes G).card + (classPrimes G \ derivedPrimes G).card = rho G := by
  simpa only [rho, Nat.add_comm] using
    (Finset.card_sdiff_add_card_eq_card (derivedPrimes_subset_classPrimes (G := G)))

end Huppert
end File171

/- Huppert.PartitionBoundaryCoset -/
section File172
/-!
# The strict beta-gamma cardinality bound from an actual coset

The strict coset distribution supplies a witness detecting more than
half of gamma. Its class detects every beta prime as well. Disjointness
then gives 2|beta| + |gamma| + 1 <= 2 sigma by integrality.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- The strict numerical coset estimate, derived from the concrete coset
data and the already checked strict probability lemma. -/
theorem strict_beta_gamma_card_bound_of_coset
    (hne : (classPrimes G).Nonempty) (K : Subgroup G) [K.Normal]
    (x : G) (beta : Finset ℕ)
    (hbeta : ∀ g : CosetSample K x, beta ⊆ primeSupport g.val)
    (hdis : Disjoint beta (cosetGamma K))
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (hgamma : (cosetGamma K).Nonempty) :
    2 * beta.card + (cosetGamma K).card + 1 ≤ 2 * sigma G := by
  classical
  obtain ⟨ν, hν⟩ := coset_lemma_strict K x (leastClassPrime G hne)
    (leastClassPrime_prime hne)
    (fun _ hp => leastClassPrime_le_index_of_mem_cosetGamma hne K hp) hcop
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    (Nat.cast_le.mpr (two_le_leastClassPrime hne))
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (leastClassPrime G hne : ℝ) := by linarith
  have hevent : ∀ p : ↥(cosetGamma K), (1 / 2 : ℝ) <
      ν.event (fun g => p.val ∈ primeSupport g.val) := by
    intro p
    apply hhalf.trans_lt
    simpa only [mem_primeSupport, prime_of_mem_cosetGamma K p.property, true_and]
      using hν p.val p.property
  have hwpos : ∃ _p : ↥(cosetGamma K), (0 : ℝ) < 1 := by
    obtain ⟨p, hp⟩ := hgamma
    exact ⟨⟨p, hp⟩, zero_lt_one⟩
  obtain ⟨u, hu⟩ := ν.exists_weighted_witness
    (fun p : ↥(cosetGamma K) => fun g : CosetSample K x => p.val ∈ primeSupport g.val)
    (fun _ => (1 : ℝ)) (1 / 2) hevent (fun _ => zero_le_one) hwpos
  rw [score_one_eq_intersection_card (cosetGamma K)
    (fun g : CosetSample K x => g.val) u] at hu
  have hsum : (∑ _p : ↥(cosetGamma K), (1 : ℝ)) = ((cosetGamma K).card : ℝ) := by simp
  rw [hsum] at hu
  have hdisT : Disjoint beta (primeSupport u.val ∩ cosetGamma K) := by
    apply Finset.disjoint_left.mpr
    intro p hpb hpt
    exact Finset.disjoint_left.mp hdis hpb (Finset.mem_inter.mp hpt).2
  have hcover : beta ∪ (primeSupport u.val ∩ cosetGamma K) ⊆ primeSupport u.val :=
    Finset.union_subset (hbeta u) Finset.inter_subset_left
  have hcard := (Finset.card_le_card hcover).trans (primeSupport_card_le_sigma u.val)
  rw [Finset.card_union_of_disjoint hdisT] at hcard
  have hcardR : (beta.card : ℝ) + ((primeSupport u.val ∩ cosetGamma K).card : ℝ) ≤
      (sigma G : ℝ) := by exact_mod_cast hcard
  have hreal : 2 * (beta.card : ℝ) + ((cosetGamma K).card : ℝ) < 2 * (sigma G : ℝ) := by
    linarith
  have hnat : 2 * beta.card + (cosetGamma K).card < 2 * sigma G := by exact_mod_cast hreal
  omega

end Huppert
end File172

/- Huppert.PartitionBoundary -/
section File173
/-!
# Actual group cardinalities forced by the first-bound equality

The structural partition data yield |tau| = sigma and
|pi(G')| + 1 = 2 sigma at equality. We replace beta by beta minus gamma
for counting, so no extra disjointness assumption on supplied data is needed.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- The actual structural data force the two cardinalities needed by the
normalizer-index graph at the proposed first-bound equality. -/
theorem boundary_cardinalities_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (beta : Finset ℕ)
    (halpha : classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hbeta : ∀ g : CosetSample K x, beta ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (hsigma : 2 ≤ sigma G) (hboundary : rho G + 1 = 3 * sigma G) :
    (classPrimes G \ derivedPrimes G).card = sigma G ∧
      (derivedPrimes G).card + 1 = 2 * sigma G := by
  classical
  let A := classPrimes G \ (beta ∪ cosetGamma K)
  let B := beta \ cosetGamma K
  let T := classPrimes G \ derivedPrimes G
  let xC : CosetSample K x := ⟨x, by simp⟩
  have hbetaClass : beta ⊆ classPrimes G :=
    (hbeta xC).trans (primeSupport_subset_classPrimes x)
  have hBbeta : B ⊆ beta := Finset.sdiff_subset
  have hsub : beta ∪ cosetGamma K ⊆ classPrimes G :=
    Finset.union_subset hbetaClass (cosetGamma_subset_classPrimes K)
  have hpartition : A.card + B.card + (cosetGamma K).card = rho G := by
    have h₁ := Finset.card_sdiff_add_card_eq_card hsub
    have h₂ := Finset.card_sdiff_add_card beta (cosetGamma K)
    change A.card + (beta ∪ cosetGamma K).card = rho G at h₁
    change B.card + (cosetGamma K).card = (beta ∪ cosetGamma K).card at h₂
    omega
  have hAcard : A.card ≤ sigma G :=
    (Finset.card_le_card halpha).trans (primeSupport_card_le_sigma g₀)
  have hBcard : B.card ≤ sigma G :=
    (Finset.card_le_card (hBbeta.trans (hbeta xC))).trans (primeSupport_card_le_sigma x)
  have hdelta : (derivedPrimes G).card + 1 ≤ 2 * sigma G :=
    derivedPrimes_card_bound (classPrimes_nonempty_iff_derivedPrimes_nonempty.mp hne)
  have hcover : T ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hpclass, hpnotD⟩ := Finset.mem_sdiff.mp hp
    have hpnotGamma : p ∉ cosetGamma K :=
      fun h => hpnotD (cosetGamma_subset_derivedPrimes K h)
    by_cases hpbeta : p ∈ beta
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpbeta, hpnotGamma⟩)
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨hpclass, fun h =>
        (Finset.mem_union.mp h).elim hpbeta hpnotGamma⟩
  have hcoverage : T.card ≤ A.card + B.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le A B)
  have hstrict : 0 < (cosetGamma K).card →
      2 * B.card + (cosetGamma K).card + 1 ≤ 2 * sigma G := by
    intro hgamma
    exact strict_beta_gamma_card_bound_of_coset hne K x B
      (fun g => hBbeta.trans (hbeta g)) Finset.sdiff_disjoint hcop
      (Finset.card_pos.mp hgamma)
  have hresult := Arithmetic.partition_boundary_analysis hpartition
    (derivedPrimes_card_add_complement_card (G := G)) hAcard hBcard hdelta
    hcoverage hstrict hsigma hboundary
  exact ⟨hresult.2.2.1, hresult.2.2.2.1⟩

end Huppert
end File173

/- Huppert.NormalizerUniform -/
section File174
/-!
# Uniform normalizer-index bounds on the actual finite group

The Sylow centralizer cover gives the lower bound 1 - 1/n_p(G) directly
on G. Summing over any finite set of primes is strictly below sigma(G)
when sigma is positive, because the identity contributes zero.
-/

namespace Huppert

open Finset

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- The uniform class-prime probability on G has the precise local
normalizer-index lower bound. -/
theorem uniform_primeSupport_event_ge (hp : p.Prime) :
    1 - 1 / (sylowNormalizerIndex p G : ℝ) ≤
      (Distribution.uniform : Distribution G).event (fun g => p ∈ primeSupport g) := by
  classical
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  let P := chosenSylow p G
  let c := Nat.card ↥(Subgroup.centralizer (P : Set G))
  have hvolume : Fintype.card G = sylowNormalizerIndex p G *
      (Fintype.card (Sylow p G) * c) := by
    have h := sylow_centralizer_volume hp P
    rw [Nat.card_eq_fintype_card (α := G),
      Nat.card_eq_fintype_card (α := Sylow p G)] at h
    rw [normalizerCentralizerIndex_eq_sylowNormalizerIndex hp P] at h
    simpa only [c, mul_comm (sylowNormalizerIndex p G)] using h.symm
  have hbad (g : G) : ¬ p ∣ classSize g ↔
      ∃ Q : Sylow p G, g ∈ sylowCentralizerCell Q := by
    simp only [mem_sylowCentralizerCell]
    exact not_dvd_classSize_iff_exists_sylow_centralized hp g
  have hcell (Q : Sylow p G) : (sylowCentralizerCell Q).card ≤ c := by
    rw [sylowCentralizerCell_card]
    exact (sylow_centralizer_card_eq hp Q P).le
  have hbound := Distribution.uniform_event_ge_of_finite_cover
    sylowCentralizerCell (fun g : G => p ∣ classSize g) c (sylowNormalizerIndex p G)
    (sylowNormalizerIndex_pos p G) hbad hcell hvolume
  simpa only [mem_primeSupport, hp, true_and] using hbound

/-- The sum of normalizer-index lower bounds over a finite prime set is
strictly below sigma. The identity supplies the strictness. -/
theorem sum_normalizer_weights_lt_sigma
    (eta : Finset ℕ) (hprime : ∀ p ∈ eta, p.Prime) (hsigma : 0 < sigma G) :
    (∑ p ∈ eta, (1 - 1 / (sylowNormalizerIndex p G : ℝ))) < (sigma G : ℝ) := by
  classical
  let E : ↥eta → G → Prop := fun p g => p.val ∈ primeSupport g
  let μ : Distribution G := Distribution.uniform
  have hstrict : μ.expectation (Distribution.score E (fun _ => (1 : ℝ))) <
      (sigma G : ℝ) := by
    apply Distribution.uniform_expectation_lt
    · intro g
      rw [score_one_eq_intersection_card eta (fun g : G => g) g]
      exact Nat.cast_le.mpr
        ((Finset.card_le_card Finset.inter_subset_left).trans (primeSupport_card_le_sigma g))
    · refine ⟨1, ?_⟩
      rw [score_one_eq_intersection_card eta (fun g : G => g) 1]
      simpa only [primeSupport_one, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
        using (Nat.cast_pos.mpr hsigma : (0 : ℝ) < (sigma G : ℝ))
  calc
    (∑ p ∈ eta, (1 - 1 / (sylowNormalizerIndex p G : ℝ))) =
        ∑ p : ↥eta, (1 - 1 / (sylowNormalizerIndex p.val G : ℝ)) :=
      (Finset.sum_coe_sort eta _).symm
    _ ≤ ∑ p : ↥eta, (1 : ℝ) * μ.event (E p) := by
      apply Finset.sum_le_sum
      intro p _
      simpa only [one_mul] using uniform_primeSupport_event_ge (hprime p.val p.property)
    _ = μ.expectation (Distribution.score E (fun _ => (1 : ℝ))) :=
      Distribution.weighted_sum_identity μ E (fun _ => (1 : ℝ))
    _ < (sigma G : ℝ) := hstrict

end Huppert
end File174

/- Huppert.NormalizerWeightBounds -/
section File175
/-!
# Two large normalizer indices rule out the extremal derived count

Indices at least six and three contribute 5/6 and 2/3. All remaining
derived primes contribute at least 1/2. The resulting sum reaches sigma
at the proposed boundary, contradicting the strict uniform upper bound.
-/

namespace Huppert

open Finset

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
/-- A positive integer lower bound for the index gives the corresponding
lower bound for its normalizer weight. -/
theorem normalizer_weight_ge_of_index_ge (p r : ℕ) (hr : 0 < r)
    (hindex : r ≤ sylowNormalizerIndex p G) :
    1 - 1 / (r : ℝ) ≤ 1 - 1 / (sylowNormalizerIndex p G : ℝ) := by
  have hinv := one_div_le_one_div_of_le
    (Nat.cast_pos.mpr hr : (0 : ℝ) < r) (Nat.cast_le.mpr hindex)
  linarith

omit [Fintype G] in
/-- The six/three configuration increases the half-per-prime baseline
by one half. -/
theorem sum_normalizer_weights_ge_of_six_three
    (eta : Finset ℕ) (p₁ p₂ : ℕ) (hp₁ : p₁ ∈ eta) (hp₂ : p₂ ∈ eta)
    (hne : p₁ ≠ p₂) (hsix : 6 ≤ sylowNormalizerIndex p₁ G)
    (hthree : 3 ≤ sylowNormalizerIndex p₂ G)
    (htwo : ∀ p ∈ eta, 2 ≤ sylowNormalizerIndex p G) :
    ((eta.card : ℝ) + 1) / 2 ≤
      ∑ p ∈ eta, (1 - 1 / (sylowNormalizerIndex p G : ℝ)) := by
  classical
  let b : ℕ → ℝ := fun p => (1 / 2 : ℝ) +
    (if p = p₁ then 1 / 3 else 0) + (if p = p₂ then 1 / 6 else 0)
  have hb : ∀ p ∈ eta, b p ≤ 1 - 1 / (sylowNormalizerIndex p G : ℝ) := by
    intro p hp
    by_cases h₁ : p = p₁
    · subst p
      have h := normalizer_weight_ge_of_index_ge (G := G) p₁ 6 (by omega) hsix
      simp only [b, if_neg hne]
      norm_num at h ⊢
      exact h
    · by_cases h₂ : p = p₂
      · subst p
        have h := normalizer_weight_ge_of_index_ge (G := G) p₂ 3 (by omega) hthree
        simp only [b, if_neg h₁]
        norm_num at h ⊢
        exact h
      · have h := normalizer_weight_ge_of_index_ge (G := G) p 2 (by omega) (htwo p hp)
        simp only [b, if_neg h₁, if_neg h₂, add_zero]
        norm_num at h
        simpa only [one_div] using h
  have hsum : (∑ p ∈ eta, b p) ≤
      ∑ p ∈ eta, (1 - 1 / (sylowNormalizerIndex p G : ℝ)) :=
    Finset.sum_le_sum hb
  have hbSum : (∑ p ∈ eta, b p) = (eta.card : ℝ) / 2 + 1 / 3 + 1 / 6 := by
    simp [b, Finset.sum_add_distrib, hp₁, hp₂, div_eq_mul_inv]
  rw [hbSum] at hsum
  linarith

/-- Two distinct derived primes with indices at least six and three
exclude the equality |pi(G')| + 1 = 2 sigma(G). -/
theorem derivedPrimes_extremal_eq_impossible_of_six_three
    (p₁ p₂ : ℕ) (hp₁ : p₁ ∈ derivedPrimes G) (hp₂ : p₂ ∈ derivedPrimes G)
    (hne : p₁ ≠ p₂) (hsix : 6 ≤ sylowNormalizerIndex p₁ G)
    (hthree : 3 ≤ sylowNormalizerIndex p₂ G) (hsigma : 0 < sigma G) :
    (derivedPrimes G).card + 1 ≠ 2 * sigma G := by
  intro heq
  have hlower := sum_normalizer_weights_ge_of_six_three
    (derivedPrimes G) p₁ p₂ hp₁ hp₂ hne hsix hthree (by
      intro p hp
      exact two_le_normalizerCentralizerIndex_of_dvd_commutator
        (Nat.prime_of_mem_primeFactors hp) (chosenSylow p G)
        (Nat.dvd_of_mem_primeFactors hp))
  have hupper := sum_normalizer_weights_lt_sigma (derivedPrimes G)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsigma
  have heqR : ((derivedPrimes G).card : ℝ) + 1 = 2 * (sigma G : ℝ) := by
    exact_mod_cast heq
  linarith

end Huppert
end File175

/- Huppert.QuotientPrimeKernel -/
section File176
/-!
# Prime divisors surviving a normal p-group kernel

The restriction of the quotient map to a subgroup has p-group kernel.
The cardinality formula therefore preserves every other prime divisor.
Applied to the derived subgroup, this proves the precise prime-set
inclusion needed for the final quotient argument.
-/

namespace Huppert

variable {G : Type*} [Group G] [Finite G] {p r : ℕ}

/-- Every prime other than p dividing a subgroup order survives its image
under quotienting by a normal p-subgroup. -/
theorem prime_dvd_card_map_of_normal_p_kernel
    (hp : p.Prime) (M K : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (hr : r.Prime) (hrp : r ≠ p) (hrK : r ∣ Nat.card K) :
    r ∣ Nat.card (K.map (QuotientGroup.mk' M)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hC : IsPGroup p (M.subgroupOf K) := hM.comap_subtype
  obtain ⟨k, hk⟩ := hC.exists_card_eq
  have hindex : (M.subgroupOf K).index =
      Nat.card (K.map (QuotientGroup.mk' M)) := by
    change M.relIndex K = _
    simpa only [QuotientGroup.ker_mk'] using
      (Subgroup.relIndex_ker K (QuotientGroup.mk' M))
  have hprod : Nat.card (M.subgroupOf K) *
      Nat.card (K.map (QuotientGroup.mk' M)) = Nat.card K := by
    rw [← hindex]
    exact (M.subgroupOf K).card_mul_index
  rw [← hprod] at hrK
  rcases hr.dvd_mul.mp hrK with hrC | hrimage
  · rw [hk] at hrC
    exact False.elim (hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp
      (hr.dvd_of_dvd_pow hrC)))
  · exact hrimage

/-- The derived-prime set loses at most the kernel prime on passage to
a quotient by a normal p-subgroup. -/
theorem derivedPrimes_erase_subset_quotient_of_normal_p_kernel
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M) :
    (derivedPrimes G).erase p ⊆ derivedPrimes (G ⧸ M) := by
  intro r hr
  obtain ⟨hrp, hrD⟩ := Finset.mem_erase.mp hr
  have hrprime := Nat.prime_of_mem_primeFactors hrD
  have hrimage := prime_dvd_card_map_of_normal_p_kernel hp M (commutator G) hM
    hrprime hrp (Nat.dvd_of_mem_primeFactors hrD)
  rw [commutator_map_eq_of_surjective (QuotientGroup.mk' M)
    (QuotientGroup.mk'_surjective M)] at hrimage
  exact (Nat.mem_primeFactors_of_ne_zero
    (Nat.card_pos (α := commutator (G ⧸ M))).ne').mpr ⟨hrprime, hrimage⟩

end Huppert
end File176

/- Huppert.QuotientCentralTranslate -/
section File177
/-!
# Central quotient translates and an additional class-size prime

Multiplication by a central element preserves a centralizer. If a has
central image modulo a normal p-subgroup M but does not centralize M,
one of x and xa detects p while preserving all class primes detected by
the quotient image of x.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- Multiplication by a central element does not change a centralizer. -/
theorem centralizer_mul_eq_of_mem_center (x z : G) (hz : z ∈ Subgroup.center G) :
    Subgroup.centralizer ({x * z} : Set G) =
      Subgroup.centralizer ({x} : Set G) := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  have hgZ : Commute g z := Subgroup.mem_center_iff.mp hz g
  constructor
  · intro h
    have hcomm : Commute g (x * z) := h
    simpa only [mul_inv_cancel_right] using (hcomm.mul_right hgZ.inv_right).eq
  · intro h
    exact ((show Commute g x from h).mul_right hgZ).eq

/-- Multiplication by a central element preserves the class size. -/
theorem classSize_mul_eq_of_mem_center (x z : G) (hz : z ∈ Subgroup.center G) :
    classSize (x * z) = classSize x := by
  unfold classSize
  rw [centralizer_mul_eq_of_mem_center x z hz]

/-- Multiplication by a central element preserves the prime support. -/
theorem primeSupport_mul_eq_of_mem_center (x z : G) (hz : z ∈ Subgroup.center G) :
    primeSupport (x * z) = primeSupport x := by
  unfold primeSupport
  rw [classSize_mul_eq_of_mem_center x z hz]

/-- If a is outside a subgroup, at least one of x and xa is outside it. -/
theorem not_mem_or_mul_not_mem_of_not_mem (C : Subgroup G) (x a : G)
    (ha : a ∉ C) : x ∉ C ∨ x * a ∉ C := by
  by_cases hx : x ∈ C
  · right
    intro hxa
    apply ha
    simpa only [inv_mul_cancel_left] using C.mul_mem (C.inv_mem hx) hxa
  · exact Or.inl hx

variable [Fintype G] {p : ℕ}

/-- Failure to centralize a normal p-subgroup forces p into the class size. -/
theorem dvd_classSize_of_not_centralizing_normal_p_subgroup
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (x : G) (hx : x ∉ Subgroup.centralizer (M : Set G)) : p ∣ classSize x := by
  apply (dvd_classSize_iff_forall_sylow_not_centralized hp x).mpr
  intro P hP
  apply hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro m hm
  exact Subgroup.mem_centralizer_iff.mp hP m (hM.le_sylow_of_normal P hm)

/-- A central quotient translate acting nontrivially on M adds p to the
entire quotient prime support of any chosen lift. -/
theorem exists_primeSupport_lift_with_extra_prime
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (a : G) (hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M))
    (hanontrivial : a ∉ Subgroup.centralizer (M : Set G)) (x : G) :
    ∃ y : G, insert p (primeSupport (QuotientGroup.mk' M x)) ⊆ primeSupport y := by
  classical
  let f := QuotientGroup.mk' M
  have hfirst : primeSupport (f x) ⊆ primeSupport x :=
    primeSupport_map_subset f (QuotientGroup.mk'_surjective M) x
  have hsecond : primeSupport (f x) ⊆ primeSupport (x * a) := by
    have hmap := primeSupport_map_subset f (QuotientGroup.mk'_surjective M) (x * a)
    rw [map_mul, primeSupport_mul_eq_of_mem_center (f x) (f a) hacentral] at hmap
    exact hmap
  rcases not_mem_or_mul_not_mem_of_not_mem
      (Subgroup.centralizer (M : Set G)) x a hanontrivial with hx | hxa
  · refine ⟨x, Finset.insert_subset_iff.mpr ⟨?_, hfirst⟩⟩
    exact mem_primeSupport.mpr
      ⟨hp, dvd_classSize_of_not_centralizing_normal_p_subgroup hp M hM x hx⟩
  · refine ⟨x * a, Finset.insert_subset_iff.mpr ⟨?_, hsecond⟩⟩
    exact mem_primeSupport.mpr
      ⟨hp, dvd_classSize_of_not_centralizing_normal_p_subgroup hp M hM (x * a) hxa⟩

end Huppert
end File177

/- Huppert.QuotientEqualityExclusion -/
section File178
/-!
# Excluding the extremal derived-prime count by a normal p-kernel

A noncentral element with central image modulo a normal p-subgroup adds
the prime p to a strict majority witness in the quotient. For a nonempty
derived-prime set excluding p this improves the strict derived bound by
one. In particular, when sigma is at least two, the equality
|pi(G')| + 1 = 2 sigma(G) is impossible in this configuration.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- A nonempty derived-prime subset of the quotient avoiding p gains an
additional class prime in G, beyond the strict majority supplied there. -/
theorem derived_subset_card_add_three_le_twice_sigma_of_quotient_translate
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (a : G) (hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M))
    (hanontrivial : a ∉ Subgroup.centralizer (M : Set G))
    (eta : Finset ℕ) (hne : eta.Nonempty)
    (heta : eta ⊆ derivedPrimes (G ⧸ M)) (hpnot : p ∉ eta) :
    eta.card + 3 ≤ 2 * sigma G := by
  classical
  letI : Fintype (G ⧸ M) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := exists_class_meeting_derived_subset_gt_half eta hne heta
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M u
  obtain ⟨y, hy⟩ := exists_primeSupport_lift_with_extra_prime
    hp M hM a hacentral hanontrivial x
  let T := primeSupport (QuotientGroup.mk' M x) ∩ eta
  have hpT : p ∉ T := fun h => hpnot (Finset.mem_inter.mp h).2
  have hsubset : insert p T ⊆ primeSupport y := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrT
    · exact hy (Finset.mem_insert_self _ _)
    · exact hy (Finset.mem_insert_of_mem (Finset.mem_inter.mp hrT).1)
  have hcard : T.card + 1 ≤ sigma G := by
    calc
      T.card + 1 = (insert p T).card := (Finset.card_insert_of_notMem hpT).symm
      _ ≤ (primeSupport y).card := Finset.card_le_card hsubset
      _ ≤ sigma G := primeSupport_card_le_sigma y
  have hreal : (eta.card : ℝ) < 2 * (T.card : ℝ) := by
    change (eta.card : ℝ) / 2 < (T.card : ℝ) at hu
    linarith
  have hnat : eta.card < 2 * T.card := by exact_mod_cast hreal
  omega

/-- With a nonempty set of derived primes other than p, a normal p-kernel
and a noncentral central quotient translate improve the bound by one. -/
theorem derivedPrimes_card_add_two_le_twice_sigma_of_normal_p_kernel
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (a : G) (hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M))
    (hanontrivial : a ∉ Subgroup.centralizer (M : Set G))
    (hne : ((derivedPrimes G).erase p).Nonempty) :
    (derivedPrimes G).card + 2 ≤ 2 * sigma G := by
  classical
  have hbound := derived_subset_card_add_three_le_twice_sigma_of_quotient_translate
    hp M hM a hacentral hanontrivial ((derivedPrimes G).erase p) hne
    (derivedPrimes_erase_subset_quotient_of_normal_p_kernel hp M hM)
    (Finset.notMem_erase p (derivedPrimes G))
  have hcard : (derivedPrimes G).card ≤ ((derivedPrimes G).erase p).card + 1 := by
    by_cases hpD : p ∈ derivedPrimes G
    · exact (Finset.card_erase_add_one hpD).ge
    · rw [Finset.erase_eq_of_notMem hpD]
      omega
  omega

/-- In the configuration used at a degree-one vertex, the extremal
derived-prime equality is impossible once sigma is at least two. -/
theorem derivedPrimes_extremal_eq_impossible_of_normal_p_kernel
    (hp : p.Prime) (M : Subgroup G) [M.Normal] (hM : IsPGroup p M)
    (a : G) (hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M))
    (hanontrivial : a ∉ Subgroup.centralizer (M : Set G))
    (hsigma : 2 ≤ sigma G) :
    (derivedPrimes G).card + 1 ≠ 2 * sigma G := by
  classical
  intro heq
  have hcard : (derivedPrimes G).card ≤ ((derivedPrimes G).erase p).card + 1 := by
    by_cases hpD : p ∈ derivedPrimes G
    · exact (Finset.card_erase_add_one hpD).ge
    · rw [Finset.erase_eq_of_notMem hpD]
      omega
  have hne : ((derivedPrimes G).erase p).Nonempty := Finset.card_pos.mp (by omega)
  have hbound := derivedPrimes_card_add_two_le_twice_sigma_of_normal_p_kernel
    hp M hM a hacentral hanontrivial hne
  omega

end Huppert
end File178

/- Huppert.CoprimeActionSylow -/
section File179
/-!
# Invariant Sylow subgroups under a coprime prime-group action

A q-group acting by automorphisms on a finite q'-group fixes a Sylow
p-subgroup. The proof counts the Sylow set symbolically and applies the
prime-group fixed-point theorem. A separate interface converts an actual
ambient conjugation action into containment in the ambient normalizer.
-/

namespace Huppert

open scoped Pointwise

variable {A N : Type*} [Group A] [Group N] [Finite N]
variable [MulDistribMulAction A N] {p q : ℕ}

/-- A prime-group action of coprime order fixes a Sylow subgroup. This is
an existence argument on the Sylow set, without enumeration. -/
theorem exists_invariant_sylow_of_prime_not_dvd_card
    (hp : p.Prime) (hq : q.Prime) (hA : IsPGroup q A)
    (hnot : ¬ q ∣ Nat.card N) :
    ∃ P : Sylow p N, ∀ a : A, a • P = P := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hcount : Nat.card (Sylow p N) ∣ Nat.card N :=
    (chosenSylow p N).card_dvd_index.trans (chosenSylow p N).toSubgroup.index_dvd_card
  have hnotSylow : ¬ q ∣ Nat.card (Sylow p N) := fun h => hnot (h.trans hcount)
  obtain ⟨P, hP⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p N) hnotSylow
  exact ⟨P, hP⟩

end Huppert

namespace Huppert

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

/-- In a normal q'-subgroup, an ambient q-subgroup normalizes some Sylow
p-subgroup after its actual inclusion into the ambient group. -/
theorem exists_sylow_normalized_by_pSubgroup
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N) :
    ∃ P : Sylow p N,
      Q ≤ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) := by
  let phi : Q →* MulAut N := (MulAut.conjNormal (H := N)).comp Q.subtype
  letI : MulDistribMulAction Q N := MulDistribMulAction.compHom N phi
  obtain ⟨P, hP⟩ := exists_invariant_sylow_of_prime_not_dvd_card hp hq hQ hnot
  refine ⟨P, Subgroup.le_normalizer_iff.mpr ?_⟩
  intro a ha x hx
  obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
  have hsmul : (⟨a, ha⟩ : Q) • P.toSubgroup = P.toSubgroup :=
    congrArg Sylow.toSubgroup (hP ⟨a, ha⟩)
  have hnsmul : (⟨a, ha⟩ : Q) • n ∈ P.toSubgroup := by
    rw [← hsmul]
    exact Subgroup.smul_mem_pointwise_smul n (⟨a, ha⟩ : Q) P.toSubgroup hn
  have hmem := Subgroup.mem_map_of_mem N.subtype hnsmul
  change a * (n : G) * a⁻¹ ∈ P.toSubgroup.map N.subtype at hmem
  exact hmem

end Huppert
end File179

/- Huppert.InvariantSylowActions -/
section File180
/-!
# Restricting an automorphism action to invariant subgroups

These interfaces keep the invariant-Sylow argument inside normalizers,
without constructing an action on a quotient by an intermediate subgroup.
-/

namespace Huppert.InvariantSylow

open scoped Pointwise

variable {A N : Type*} [Group A] [Group N] [MulDistribMulAction A N]

/-- An invariant subgroup is stable on elements under the action. -/
theorem smul_mem_of_invariant (D : Subgroup N) (hD : ∀ a : A, a • D = D)
    (a : A) {n : N} (hn : n ∈ D) : a • n ∈ D := by
  rw [← hD a]
  exact Subgroup.smul_mem_pointwise_smul n a D hn

/-- An action by automorphisms restricts to an invariant subgroup. -/
abbrev restrictedAction (D : Subgroup N) (hD : ∀ a : A, a • D = D) :
    MulDistribMulAction A D where
  smul a d := ⟨a • (d : N), smul_mem_of_invariant D hD a d.property⟩
  one_smul d := Subtype.ext (one_smul A (d : N))
  mul_smul a b d := Subtype.ext (mul_smul a b (d : N))
  smul_one a := Subtype.ext (smul_one a)
  smul_mul a d e := Subtype.ext (smul_mul' a (d : N) (e : N))

/-- Automorphisms carry the normalizer to the normalizer of the image. -/
theorem smul_normalizer (D : Subgroup N) (a : A) :
    a • Subgroup.normalizer (D : Set N) = Subgroup.normalizer ((a • D : Subgroup N) : Set N) := by
  exact Subgroup.map_equiv_normalizer_eq D (MulDistribMulAction.toMulAut A N a)

/-- Invariance of a subgroup implies invariance of its normalizer. -/
theorem normalizer_invariant (D : Subgroup N) (hD : ∀ a : A, a • D = D) :
    ∀ a : A, a • Subgroup.normalizer (D : Set N) = Subgroup.normalizer (D : Set N) := by
  intro a
  rw [smul_normalizer, hD a]

/-- Elementwise stability under a group action gives subgroup invariance. -/
theorem invariant_of_smul_mem (D : Subgroup N)
    (hD : ∀ a : A, ∀ n ∈ D, a • n ∈ D) : ∀ a : A, a • D = D := by
  intro a
  ext n
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · intro hn
    simpa only [smul_inv_smul] using hD a (a⁻¹ • n) hn
  · exact hD a⁻¹ n

end Huppert.InvariantSylow
end File180

/- Huppert.InvariantSylowContaining -/
section File181
/-!
# Invariant Sylow subgroups containing an invariant prime subgroup

Choose an invariant p-subgroup of greatest order containing the prescribed
subgroup. If it is not Sylow, its normalizer has a strictly larger p-part.
An invariant Sylow subgroup of that normalizer then gives a larger candidate.
This avoids quotient actions and uses only symbolic finite existence.
-/

namespace Huppert.InvariantSylow

open scoped Pointwise

variable {A N : Type*} [Group A] [Group N] [Finite N]
variable [MulDistribMulAction A N] {p q : ℕ}

/-- Under an action of a q-group on a finite q'-group, every invariant
p-subgroup is contained in an invariant Sylow p-subgroup. -/
theorem exists_invariant_sylow_containing
    (hp : p.Prime) (hq : q.Prime) (hA : IsPGroup q A)
    (hnot : ¬ q ∣ Nat.card N) (P0 : Subgroup N) (hP0 : IsPGroup p P0)
    (hP0inv : ∀ a : A, a • P0 = P0) :
    ∃ R : Sylow p N, P0 ≤ R.toSubgroup ∧ ∀ a : A, a • R = R := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Finite (Subgroup N) :=
    Finite.of_injective (fun D : Subgroup N => (D : Set N)) SetLike.coe_injective
  let good : Set (Subgroup N) :=
    {P | P0 ≤ P ∧ IsPGroup p P ∧ ∀ a : A, a • P = P}
  have hgood : good.Nonempty := ⟨P0, le_rfl, hP0, hP0inv⟩
  obtain ⟨P, hP, hmax⟩ := Set.exists_max_image good (fun P : Subgroup N => Nat.card P)
    (Set.toFinite good) hgood
  obtain ⟨R, hPR⟩ := hP.2.1.exists_le_sylow
  by_cases heq : P = R.toSubgroup
  · refine ⟨R, ?_, ?_⟩
    · exact heq ▸ hP.1
    · intro a
      apply Sylow.ext
      change a • R.toSubgroup = R.toSubgroup
      simpa only [heq] using hP.2.2 a
  · exfalso
    obtain ⟨n, hn⟩ := hP.2.1.exists_card_eq
    obtain ⟨r, hr⟩ := R.isPGroup'.exists_card_eq
    have hcardlt : Nat.card P < Nat.card R := by
      by_contra h
      exact heq (Subgroup.eq_of_le_of_card_ge hPR (Nat.le_of_not_gt h))
    have hnlt : n < r := by
      rw [hn, hr] at hcardlt
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hcardlt
    have hdvd : p ^ (n + 1) ∣ Nat.card N := by
      have hpowdvd : p ^ (n + 1) ∣ p ^ r := pow_dvd_pow p (by omega)
      rw [← hr] at hpowdvd
      exact hpowdvd.trans R.toSubgroup.card_subgroup_dvd_card
    let D : Subgroup N := Subgroup.normalizer (P : Set N)
    have hDinv : ∀ a : A, a • D = D := normalizer_invariant P hP.2.2
    letI : MulDistribMulAction A D := restrictedAction D hDinv
    have hnotD : ¬ q ∣ Nat.card D := fun h => hnot (h.trans D.card_subgroup_dvd_card)
    obtain ⟨S, hS⟩ := exists_invariant_sylow_of_prime_not_dvd_card hp hq hA hnotD
    have hPsub : IsPGroup p (P.subgroupOf D) := hP.2.1.comap_subtype
    letI : (P.subgroupOf D).Normal := Subgroup.normal_in_normalizer
    have hPS : P.subgroupOf D ≤ S.toSubgroup := hPsub.le_sylow_of_normal S
    let T : Subgroup N := S.toSubgroup.map D.subtype
    have hPT : P ≤ T := by
      intro x hx
      exact Subgroup.mem_map.mpr
        ⟨⟨x, Subgroup.le_normalizer hx⟩, hPS hx, rfl⟩
    have hTp : IsPGroup p T := S.isPGroup'.map D.subtype
    have hTinv : ∀ a : A, a • T = T := by
      apply invariant_of_smul_mem T
      intro a x hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      have hSsub : ∀ b : A, b • S.toSubgroup = S.toSubgroup :=
        fun b => congrArg Sylow.toSubgroup (hS b)
      have hay : a • y ∈ S.toSubgroup := smul_mem_of_invariant S.toSubgroup hSsub a hy
      have hmem := Subgroup.mem_map_of_mem D.subtype hay
      change a • (y : N) ∈ T at hmem
      exact hmem
    have hTmax : Nat.card T ≤ Nat.card P := hmax T ⟨hP.1.trans hPT, hTp, hTinv⟩
    have hTcard : Nat.card T = Nat.card S := Subgroup.card_subtype D S.toSubgroup
    have hdivD : p ^ (n + 1) ∣ Nat.card D := Sylow.prime_pow_dvd_card_normalizer hdvd hn
    have hdivS : p ^ (n + 1) ∣ Nat.card S := S.pow_dvd_card_of_pow_dvd_card hdivD
    have hleS : p ^ (n + 1) ≤ Nat.card S := Nat.le_of_dvd Nat.card_pos hdivS
    have hle : p ^ (n + 1) ≤ p ^ n := by
      rw [hTcard, hn] at hTmax
      exact hleS.trans hTmax
    have hlt : p ^ n < p ^ (n + 1) := by
      rw [pow_succ]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos n)
    exact (not_le_of_gt hlt) hle

end Huppert.InvariantSylow
end File181

/- Huppert.InvariantSylowAmbient -/
section File182
/-!
# Ambient invariant Sylow subgroups containing centralized p-subgroups

This is the group-theoretic interface needed after choosing a Sylow
p-subgroup of C_N(Q). The p-subgroup is included in N and centralized by Q;
the resulting Sylow subgroup of N contains it and is normalized by Q in G.
-/

namespace Huppert

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

/-- A p-subgroup of a normal q'-subgroup centralized by an ambient q-group
is contained in a Sylow p-subgroup normalized by that q-group. -/
theorem exists_normalized_sylow_containing_centralized_pSubgroup
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N)
    (P0 : Subgroup N) (hP0 : IsPGroup p P0)
    (hcentral : Q ≤ Subgroup.centralizer (P0.map N.subtype : Set G)) :
    ∃ P : Sylow p N, P0 ≤ P.toSubgroup ∧
      Q ≤ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) := by
  let phi : Q →* MulAut N := (MulAut.conjNormal (H := N)).comp Q.subtype
  letI : MulDistribMulAction Q N := MulDistribMulAction.compHom N phi
  have hP0inv : ∀ a : Q, a • P0 = P0 := by
    apply InvariantSylow.invariant_of_smul_mem P0
    intro a n hn
    have hcomm := Subgroup.mem_centralizer_iff.mp (hcentral a.property) (n : G)
      (Subgroup.mem_map_of_mem N.subtype hn)
    have hfixed : a • n = n := by
      apply Subtype.ext
      change (a : G) * (n : G) * (a : G)⁻¹ = (n : G)
      exact mul_inv_eq_iff_eq_mul.mpr hcomm.symm
    exact hfixed.symm ▸ hn
  obtain ⟨P, hP0P, hP⟩ := InvariantSylow.exists_invariant_sylow_containing
    hp hq hQ hnot P0 hP0 hP0inv
  refine ⟨P, hP0P, Subgroup.le_normalizer_iff.mpr ?_⟩
  intro a ha x hx
  obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
  have hPsub : ∀ b : Q, b • P.toSubgroup = P.toSubgroup :=
    fun b => congrArg Sylow.toSubgroup (hP b)
  have hnsmul : (⟨a, ha⟩ : Q) • n ∈ P.toSubgroup :=
    InvariantSylow.smul_mem_of_invariant P.toSubgroup hPsub (⟨a, ha⟩ : Q) hn
  have hmem := Subgroup.mem_map_of_mem N.subtype hnsmul
  change a * (n : G) * a⁻¹ ∈ P.toSubgroup.map N.subtype at hmem
  exact hmem

end Huppert
end File182

/- Huppert.CoprimeActionPrimeIndex -/
section File183
/-!
# Product decompositions from a prime-power subgroup index

If C has p-power index and an ambient Sylow p-subgroup P contains a Sylow
p-subgroup of C, its intersection with C has the full p-part of |C|.
Counting the cosets then proves that every group element is a product pc.
No normality of C and no enumeration are required.
-/

namespace Huppert.CoprimeAction

variable {G : Type*} [Group G]

/-- Inclusion of a subgroup induces an injection between the corresponding
coset types, without any normality assumption. -/
def subgroupCosetEmbedding (C P : Subgroup G) :
    (P ⧸ C.subgroupOf P) ↪ (G ⧸ C) where
  toFun := Quotient.map' P.subtype (by
    intro a b h
    apply QuotientGroup.leftRel_apply.mpr
    have hrel := (QuotientGroup.leftRel_apply (s := C.subgroupOf P)
      (x := a) (y := b)).mp h
    exact hrel)
  inj' := Quotient.ind₂' fun a b h => by
    apply Quotient.sound'
    apply QuotientGroup.leftRel_apply.mpr
    have hrel := (QuotientGroup.leftRel_apply (s := C)
      (x := (a : G)) (y := (b : G))).mp (Quotient.exact' h)
    exact hrel

/-- Equality of the relative and ambient indices makes every group
element a product of an element of P followed by an element of C. -/
theorem exists_mul_of_relIndex_eq_index [Finite G]
    (C P : Subgroup G) (hindex : C.relIndex P = C.index) (g : G) :
    ∃ u : P, ∃ c : C, g = (u : G) * (c : G) := by
  let f := subgroupCosetEmbedding C P
  have hcard : Nat.card (P ⧸ C.subgroupOf P) = Nat.card (G ⧸ C) := by
    rw [← (C.subgroupOf P).index_eq_card, ← C.index_eq_card]
    exact hindex
  have hsurj : Function.Surjective f :=
    (f.injective.bijective_of_nat_card_le hcard.ge).2
  obtain ⟨u, hu⟩ := hsurj (QuotientGroup.mk g)
  induction u using Quotient.inductionOn' with
  | h u =>
    change (QuotientGroup.mk (u : G) : G ⧸ C) = QuotientGroup.mk g at hu
    have hc : (u : G)⁻¹ * g ∈ C := QuotientGroup.eq.mp hu
    exact ⟨u, ⟨(u : G)⁻¹ * g, hc⟩, by simp⟩

variable [Finite G] {p : ℕ}

omit [Finite G] in
/-- A Sylow subgroup containing the included Sylow subgroup of C has
intersection with C equal to that included Sylow subgroup. -/
theorem sylow_subgroupOf_eq_of_contains
    (C : Subgroup G) (P : Sylow p G) (P0 : Sylow p C)
    (hP0P : P0.toSubgroup.map C.subtype ≤ P.toSubgroup) :
    P.toSubgroup.subgroupOf C = P0.toSubgroup := by
  apply P0.is_maximal' P.isPGroup'.comap_subtype
  intro c hc
  exact hP0P (Subgroup.mem_map_of_mem C.subtype hc)

/-- Under p-power index, the index of C within P equals the full index
of C, provided P contains a Sylow subgroup of C. -/
theorem sylow_relIndex_eq_of_prime_power_index
    (hp : p.Prime) (C : Subgroup G) (P : Sylow p G) (P0 : Sylow p C)
    (hP0P : P0.toSubgroup.map C.subtype ≤ P.toSubgroup)
    (k : ℕ) (hindex : C.index = p ^ k) :
    C.relIndex P.toSubgroup = C.index := by
  letI : Fact p.Prime := ⟨hp⟩
  have hsub := sylow_subgroupOf_eq_of_contains C P P0 hP0P
  have hinfcard : Nat.card (C.subgroupOf P.toSubgroup) = Nat.card P0 := by
    calc
      Nat.card (C.subgroupOf P.toSubgroup) =
          Nat.card ((C.subgroupOf P.toSubgroup).map P.toSubgroup.subtype) :=
        (Subgroup.card_subtype P.toSubgroup (C.subgroupOf P.toSubgroup)).symm
      _ = Nat.card ↥(C ⊓ P.toSubgroup) := by rw [Subgroup.subgroupOf_map_subtype]
      _ = Nat.card ↥(P.toSubgroup ⊓ C) := by rw [inf_comm]
      _ = Nat.card ((P.toSubgroup.subgroupOf C).map C.subtype) := by
        rw [Subgroup.subgroupOf_map_subtype]
      _ = Nat.card (P.toSubgroup.subgroupOf C) := Subgroup.card_subtype C _
      _ = Nat.card P0 := by rw [hsub]
  have hfactor : (Nat.card G).factorization p = k + (Nat.card C).factorization p := by
    rw [← C.index_mul_card, hindex,
      Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (Nat.card_pos (α := C)).ne']
    simp only [Finsupp.add_apply, Nat.factorization_pow_self hp]
  have hPcard : Nat.card P = C.index * Nat.card P0 := by
    rw [P.card_eq_multiplicity, hfactor, pow_add, ← P0.card_eq_multiplicity, ← hindex]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C.subgroupOf P.toSubgroup))
  change (C.subgroupOf P.toSubgroup).index * Nat.card (C.subgroupOf P.toSubgroup) = _
  rw [(C.subgroupOf P.toSubgroup).index_mul_card, hinfcard]
  exact hPcard

/-- An actual product decomposition for a subgroup of p-power index and
a Sylow p-subgroup containing one of its Sylow p-subgroups. -/
theorem exists_mul_sylow_of_prime_power_index
    (hp : p.Prime) (C : Subgroup G) (P : Sylow p G) (P0 : Sylow p C)
    (hP0P : P0.toSubgroup.map C.subtype ≤ P.toSubgroup)
    (k : ℕ) (hindex : C.index = p ^ k) (g : G) :
    ∃ u : P, ∃ c : C, g = (u : G) * (c : G) :=
  exists_mul_of_relIndex_eq_index C P.toSubgroup
    (sylow_relIndex_eq_of_prime_power_index hp C P P0 hP0P k hindex) g

end Huppert.CoprimeAction
end File183

/- Huppert.CoprimeActionNormalizer -/
section File184
/-!
# Detecting nontrivial prime-group actions in normalizer indices

If a q-group normalizes P and q does not divide [N(P):C(P)], taking that
index-th power is a bijection on the q-group. Every such power centralizes
P, so the whole q-group does. Its contrapositive supplies the graph edge
used in the sharper class-prime bound.
-/

namespace Huppert

variable {G : Type*} [Group G] {q p : ℕ}

/-- A q-subgroup normalizing P centralizes P when q does not divide the
normalizer-to-centralizer index. No finiteness assumption is needed. -/
theorem pSubgroup_le_centralizer_of_not_dvd_normalizer_index
    (hq : q.Prime) (Q P : Subgroup G) (hQ : IsPGroup q Q)
    (hnorm : Q ≤ Subgroup.normalizer (P : Set G))
    (hnot : ¬ q ∣ (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G))) :
    Q ≤ Subgroup.centralizer (P : Set G) := by
  intro a ha
  let n := (Subgroup.centralizer (P : Set G)).relIndex
    (Subgroup.normalizer (P : Set G))
  have hcop : q.Coprime n := hq.coprime_iff_not_dvd.mpr hnot
  obtain ⟨b, hb⟩ := (hQ.powEquiv hcop).surjective ⟨a, ha⟩
  have hbpow : (b : G) ^ n = a := congrArg Subtype.val hb
  have hcent := pow_normalizer_centralizer_index_mem P (hnorm b.property)
  rw [hbpow] at hcent
  exact hcent

/-- Nontrivial action of a q-subgroup on a normalized subgroup forces q
to divide the corresponding normalizer-to-centralizer index. -/
theorem dvd_normalizer_index_of_pSubgroup_not_centralizing
    (hq : q.Prime) (Q P : Subgroup G) (hQ : IsPGroup q Q)
    (hnorm : Q ≤ Subgroup.normalizer (P : Set G))
    (hnontriv : ¬ Q ≤ Subgroup.centralizer (P : Set G)) :
    q ∣ (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G)) := by
  by_contra hnot
  exact hnontriv (pSubgroup_le_centralizer_of_not_dvd_normalizer_index hq Q P hQ hnorm hnot)

/-- The same divisibility conclusion for the canonical Sylow invariant
n_p(G), independent of the particular normalized Sylow subgroup. -/
theorem dvd_sylowNormalizerIndex_of_pSubgroup_not_centralizing [Finite G]
    (hp : p.Prime) (hq : q.Prime) (Q : Subgroup G) (hQ : IsPGroup q Q)
    (P : Sylow p G) (hnorm : Q ≤ Subgroup.normalizer (P : Set G))
    (hnontriv : ¬ Q ≤ Subgroup.centralizer (P : Set G)) :
    q ∣ sylowNormalizerIndex p G := by
  have hdiv := dvd_normalizer_index_of_pSubgroup_not_centralizing hq Q
    (P : Subgroup G) hQ hnorm hnontriv
  change q ∣ normalizerCentralizerIndex P at hdiv
  rw [normalizerCentralizerIndex_eq_sylowNormalizerIndex hp P] at hdiv
  exact hdiv

/-- A nontrivially normalized Sylow p-subgroup detects p in the order of
the ambient derived subgroup. -/
theorem mem_derivedPrimes_of_pSubgroup_not_centralizing [Finite G]
    (hp : p.Prime) (hq : q.Prime) (Q : Subgroup G) (hQ : IsPGroup q Q)
    (P : Sylow p G) (hnorm : Q ≤ Subgroup.normalizer (P : Set G))
    (hnontriv : ¬ Q ≤ Subgroup.centralizer (P : Set G)) :
    p ∈ derivedPrimes G := by
  have hdiv := dvd_normalizer_index_of_pSubgroup_not_centralizing hq Q
    (P : Subgroup G) hQ hnorm hnontriv
  have hge : q ≤ normalizerCentralizerIndex P :=
    Nat.le_of_dvd (normalizerCentralizerIndex_pos P) hdiv
  have hpdiv : p ∣ Nat.card (commutator G) :=
    (dvd_card_commutator_iff_one_lt_normalizerCentralizerIndex hp P).mpr
      (hq.one_lt.trans_le hge)
  exact (Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := commutator G)).ne').mpr
    ⟨hp, hpdiv⟩

end Huppert
end File184

/- Huppert.CoprimeActionAdjacency -/
section File185
/-!
# Actual edges in the normalizer-index prime graph

A prime dividing the index of C_N(Q) supplies a Sylow subgroup of N that
Q normalizes but does not centralize. The previously proved coprime-action
criterion detects q in its normalizer index. The normal Hall decomposition
then ensures that every prescribed class prime has an actual neighbour.
-/

namespace Huppert.CoprimeAction

variable {G : Type*} [Group G]

/-- A subgroup in an abelian supplement that centralizes the other
generating factor is central in the whole group. -/
theorem le_center_of_centralizes_generating_factor
    (N A Q : Subgroup G) [IsMulCommutative A]
    (hcover : N ⊔ A = ⊤) (hQA : Q ≤ A)
    (hNQ : N ≤ Subgroup.centralizer (Q : Set G)) : Q ≤ Subgroup.center G := by
  have hAQ : A ≤ Subgroup.centralizer (Q : Set G) := by
    intro a ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro q hq
    exact setLike_mul_comm (hQA hq) ha
  have htop : (⊤ : Subgroup G) ≤ Subgroup.centralizer (Q : Set G) := by
    rw [← hcover]
    exact sup_le hNQ hAQ
  have hQtop := Subgroup.le_centralizer_iff.mpr htop
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hQtop

variable [Fintype G] {p q : ℕ}

/-- A prime divisor of [N:C_N(Q)] produces a genuine nontrivial action
on an ambient Sylow subgroup, hence an edge q | n_p(G) and p in pi(G'). -/
theorem prime_divisor_centralizer_index_gives_edge
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hqcard : ¬ q ∣ Nat.card N) (hpindex : ¬ p ∣ N.index)
    (hdiv : p ∣ ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index) :
    p ∈ derivedPrimes G ∧ q ∣ sylowNormalizerIndex p G := by
  letI : Fintype N := Fintype.ofFinite _
  obtain ⟨P, hnorm⟩ := exists_sylow_normalized_by_pSubgroup hp hq N Q hQ hqcard
  have hnontriv : ¬ Q ≤ Subgroup.centralizer (P.toSubgroup.map N.subtype : Set G) := by
    intro hcent
    have hPC : P.toSubgroup ≤ (Subgroup.centralizer (Q : Set G)).comap N.subtype := by
      intro n hn
      apply Subgroup.mem_centralizer_iff.mpr
      intro a ha
      exact (Subgroup.mem_centralizer_iff.mp (hcent ha) (n : G)
        (Subgroup.mem_map_of_mem N.subtype hn)).symm
    exact ((not_dvd_index_iff_exists_sylow_le hp
      ((Subgroup.centralizer (Q : Set G)).comap N.subtype)).mpr ⟨P, hPC⟩) hdiv
  let Pambient := sylowMapOfNotDvdIndex hp N hpindex P
  have hnormAmbient : Q ≤ Subgroup.normalizer (Pambient : Set G) := hnorm
  have hnontrivAmbient : ¬ Q ≤ Subgroup.centralizer (Pambient : Set G) := hnontriv
  exact ⟨mem_derivedPrimes_of_pSubgroup_not_centralizing hp hq Q hQ Pambient
      hnormAmbient hnontrivAmbient,
    dvd_sylowNormalizerIndex_of_pSubgroup_not_centralizing hp hq Q hQ Pambient
      hnormAmbient hnontrivAmbient⟩

/-- For the actual normal Hall subgroup, every prime divisor of its
centralizer index gives an edge to the prescribed prime q. -/
theorem normalHall_centralizer_index_gives_edge
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (Q : Subgroup G) (hQ : IsPGroup q Q) (hp : p.Prime)
    (hdiv : p ∣ ((Subgroup.centralizer (Q : Set G)).comap
      (normalHallSubgroup (G := G) tau hprime).subtype).index) :
    p ∈ derivedPrimes G ∧ q ∣ sylowNormalizerIndex p G := by
  let N := normalHallSubgroup (G := G) tau hprime
  have hpnot : p ∉ tau := by
    intro hptau
    exact not_dvd_card_normalHallSubgroup tau hprime hdis hptau
      (hdiv.trans ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index_dvd_card)
  exact prime_divisor_centralizer_index_gives_edge hp (hprime q hqtau) N Q hQ
    (not_dvd_card_normalHallSubgroup tau hprime hdis hqtau)
    (not_dvd_normalHallSubgroup_index_of_not_mem tau hprime hp hpnot) hdiv

/-- If q is a class prime and its ambient Sylow subgroup lies in an
abelian complement, C_N(Q) is proper and its index is not one. -/
theorem centralizer_index_ne_one_of_class_prime
    (N A : Subgroup G) [IsMulCommutative A] (hcover : N ⊔ A = ⊤)
    (hq : q.Prime) (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) :
    ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index ≠ 1 := by
  intro hindex
  have htop : (Subgroup.centralizer (Q : Set G)).comap N.subtype = ⊤ :=
    Subgroup.index_eq_one.mp hindex
  have hNQ : N ≤ Subgroup.centralizer (Q : Set G) := by
    intro n hn
    have hmem : (⟨n, hn⟩ : N) ∈
        (Subgroup.centralizer (Q : Set G)).comap N.subtype := by
      rw [htop]
      exact Subgroup.mem_top _
    exact hmem
  have hcenter : (Q : Subgroup G) ≤ Subgroup.center G :=
    le_center_of_centralizes_generating_factor N A (Q : Subgroup G) hcover hQA hNQ
  have hnot := (not_dvd_index_iff_exists_sylow_le hq (Subgroup.center G)).mpr ⟨Q, hcenter⟩
  exact hnot ((mem_classPrimes_iff_dvd_center_index hq).mp hqclass)

/-- Each prescribed class prime has an actual neighbour in the
normalizer-index bipartite graph. -/
theorem exists_neighbor_of_normalHall_complement
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (A : Subgroup G) [IsMulCommutative A]
    (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) :
    ∃ p ∈ derivedPrimes G, q ∣ sylowNormalizerIndex p G := by
  have hne := centralizer_index_ne_one_of_class_prime
    (normalHallSubgroup (G := G) tau hprime) A hcomp.sup_eq_top
    (hprime q hqtau) Q hQA hqclass
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd hne
  have hedge := normalHall_centralizer_index_gives_edge tau hprime hdis hqtau
    (Q : Subgroup G) Q.isPGroup' hp hdiv
  exact ⟨p, hedge.1, hedge.2⟩

end Huppert.CoprimeAction
end File185

/- Huppert.CoprimeActionCommutator -/
section File186
/-!
# Commutators with subgroups of an abelian supplement

For G = NA with N normal and A abelian, [N,Q] is normal whenever Q is a
subgroup of A. Modulo any normal subgroup containing [N,Q], the image of Q
is central. A proper centralizer in N ensures that [N,Q] is nontrivial.
-/

namespace Huppert.CoprimeAction

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- A subgroup of an abelian supplement gives a normal commutator subgroup. -/
theorem commutator_normal_of_abelian_supplement
    (N A Q : Subgroup G) [N.Normal] [IsMulCommutative A]
    (hcover : N ⊔ A = ⊤) (hQA : Q ≤ A) : (⁅N, Q⁆ : Subgroup G).Normal := by
  have hAQ : A ≤ Subgroup.normalizer (Q : Set G) := by
    apply Subgroup.le_normalizer_iff.mpr
    intro a ha q hq
    have hcomm : a * q = q * a := setLike_mul_comm ha (hQA hq)
    simpa only [hcomm, mul_inv_cancel_right] using hq
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_le_iff.mp
  rw [← hcover]
  refine sup_le (Subgroup.normalizer_commutator_ge_left N Q) ?_
  intro a ha
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  rw [Subgroup.map_commutator, Subgroup.Normal.map_conj_eq N a,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hAQ ha)]

/-- A proper centralizer in N means that its commutator with Q is nontrivial. -/
theorem commutator_ne_bot_of_centralizer_index_ne_one
    (N Q : Subgroup G)
    (hindex : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index ≠ 1) :
    (⁅N, Q⁆ : Subgroup G) ≠ ⊥ := by
  intro hbot
  apply hindex
  apply Subgroup.index_eq_one.mpr
  apply top_le_iff.mp
  intro n _
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot n.property

/-- Killing [N,Q] makes the image of Q central when N and an abelian
supplement containing Q generate G. -/
theorem quotient_map_le_center_of_commutator_le
    (N A Q M : Subgroup G) [IsMulCommutative A] [M.Normal]
    (hcover : N ⊔ A = ⊤) (hQA : Q ≤ A) (hcomm : ⁅N, Q⁆ ≤ M) :
    Q.map (QuotientGroup.mk' M) ≤ Subgroup.center (G ⧸ M) := by
  let f := QuotientGroup.mk' M
  have hNcent : N.map f ≤ Subgroup.centralizer (Q.map f : Set (G ⧸ M)) := by
    apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    rw [← Subgroup.map_commutator]
    apply (Subgroup.map_eq_bot_iff (⁅N, Q⁆ : Subgroup G)).mpr
    simpa only [f, QuotientGroup.ker_mk'] using hcomm
  have hAcent : A.map f ≤ Subgroup.centralizer (Q.map f : Set (G ⧸ M)) := by
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := Subgroup.mem_map.mp ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := Subgroup.mem_map.mp hq
    simpa only [map_mul] using congrArg f (setLike_mul_comm (hQA hq0) ha0)
  have hsup : N.map f ⊔ A.map f = ⊤ := by
    rw [← Subgroup.map_sup, hcover]
    exact Subgroup.map_top_of_surjective f (QuotientGroup.mk'_surjective M)
  have htop : (⊤ : Subgroup (G ⧸ M)) ≤
      Subgroup.centralizer (Q.map f : Set (G ⧸ M)) := by
    rw [← hsup]
    exact sup_le hNcent hAcent
  have hQtop := Subgroup.le_centralizer_iff.mpr htop
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hQtop

end Huppert.CoprimeAction
end File186

/- Huppert.CoprimeActionDegreeOne -/
section File187
/-!
# A prime-power centralizer index produces a normal p-subgroup

The coprime action gives an invariant Sylow subgroup containing a Sylow
subgroup of the centralizer. The exact index calculation gives N = PC_N(Q),
and hence [N,Q] lies in P. With an abelian supplement, this commutator is
normal, and the image of Q becomes central after factoring it out.
-/

namespace Huppert.CoprimeAction

open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

/-- A p-power centralizer index puts the commutator with a coprimely
acting q-subgroup inside a Q-normalized Sylow p-subgroup of N. -/
theorem commutator_le_sylow_of_prime_power_centralizer_index
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N)
    (k : ℕ)
    (hindex : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index = p ^ k) :
    ∃ P : Sylow p N,
      Q ≤ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) ∧
      ⁅N, Q⁆ ≤ P.toSubgroup.map N.subtype := by
  let C : Subgroup N := (Subgroup.centralizer (Q : Set G)).comap N.subtype
  let P0 : Sylow p C := chosenSylow p C
  have hcentral : Q ≤ Subgroup.centralizer
      ((P0.toSubgroup.map C.subtype).map N.subtype : Set G) := by
    intro a ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨c, _, rfl⟩ := Subgroup.mem_map.mp hn
    have hcQ : ((c : N) : G) ∈ Subgroup.centralizer (Q : Set G) := c.property
    exact (Subgroup.mem_centralizer_iff.mp hcQ a ha).symm
  obtain ⟨P, hP0P, hnorm⟩ :=
    exists_normalized_sylow_containing_centralized_pSubgroup hp hq N Q hQ hnot
      (P0.toSubgroup.map C.subtype) (P0.isPGroup'.map C.subtype) hcentral
  refine ⟨P, hnorm, Subgroup.commutator_le.mpr ?_⟩
  intro n hn a ha
  obtain ⟨u, c, huc⟩ := exists_mul_sylow_of_prime_power_index
    hp C P P0 hP0P k hindex (⟨n, hn⟩ : N)
  have hnuc : n = ((u : N) : G) * ((c : N) : G) :=
    congrArg (fun x : N => (x : G)) huc
  have hcQ : ((c : N) : G) ∈ Subgroup.centralizer (Q : Set G) := c.property
  have hca : Commute ((c : N) : G) a :=
    (Subgroup.mem_centralizer_iff.mp hcQ a ha).symm
  have hu : ((u : N) : G) ∈ P.toSubgroup.map N.subtype :=
    Subgroup.mem_map_of_mem N.subtype u.property
  have hcomm : ⁅((u : N) : G), a⁆ ∈ P.toSubgroup.map N.subtype := by
    have hconj : a * (((u : N) : G)⁻¹) * a⁻¹ ∈ P.toSubgroup.map N.subtype :=
      Subgroup.le_normalizer_iff.mp hnorm a ha _
        ((P.toSubgroup.map N.subtype).inv_mem hu)
    simpa only [commutatorElement_def, mul_assoc] using
      (P.toSubgroup.map N.subtype).mul_mem hu hconj
  rw [hnuc, commutatorElement_mul_left_eq_conj_mul, hca.commutator_eq]
  simpa only [mul_one, mul_inv_cancel, one_mul] using hcomm

/-- The coprime-action commutator is a p-group when the centralizer
index is a power of p. -/
theorem isPGroup_commutator_of_prime_power_centralizer_index
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N)
    (k : ℕ)
    (hindex : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index = p ^ k) :
    IsPGroup p (⁅N, Q⁆ : Subgroup G) := by
  obtain ⟨P, _, hP⟩ := commutator_le_sylow_of_prime_power_centralizer_index
    hp hq N Q hQ hnot k hindex
  exact (P.isPGroup'.map N.subtype).to_le hP

/-- The subgroup used to remove a degree-one vertex is the actual
nontrivial normal p-subgroup [N,Q]. -/
theorem normal_nontrivial_p_commutator_of_prime_power_centralizer_index
    (hp : p.Prime) (hq : q.Prime) (N A Q : Subgroup G)
    [N.Normal] [IsMulCommutative A]
    (hcover : N ⊔ A = ⊤) (hQA : Q ≤ A)
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N)
    (k : ℕ)
    (hindex : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index = p ^ k)
    (hne : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index ≠ 1) :
    (⁅N, Q⁆ : Subgroup G).Normal ∧
      (⁅N, Q⁆ : Subgroup G) ≠ ⊥ ∧ IsPGroup p (⁅N, Q⁆ : Subgroup G) := by
  exact ⟨commutator_normal_of_abelian_supplement N A Q hcover hQA,
    commutator_ne_bot_of_centralizer_index_ne_one N Q hne,
    isPGroup_commutator_of_prime_power_centralizer_index hp hq N Q hQ hnot k hindex⟩

end Huppert.CoprimeAction
end File187

/- Huppert.CoprimeActionNontrivial -/
section File188
/-!
# The coprime acting subgroup acts nontrivially on its commutator

If [N,Q] is a nontrivial p-group and Q is a q-group with (p,q)=1, then
some element of Q fails to centralize [N,Q]. The proof uses powers of one
commutator and the bijectivity of prime-to-p power maps; no enumeration
or stronger coprime-action theorem is assumed.
-/

namespace Huppert.CoprimeAction

open scoped commutatorElement

variable {G : Type*} [Group G] {p q : ℕ}

/-- If a commutator commutes with its second entry, a power killing that
entry also kills the commutator. -/
theorem commutator_pow_eq_one_of_commute
    (n a : G) (r : ℕ) (hcomm : Commute ⁅n, a⁆ a) (ha : a ^ r = 1) :
    ⁅n, a⁆ ^ r = 1 := by
  have hmul : ⁅n, a⁆ * a = MulAut.conj n a := by
    simp [commutatorElement_def, MulAut.conj_apply, mul_assoc]
  calc
    ⁅n, a⁆ ^ r = ⁅n, a⁆ ^ r * a ^ r := by rw [ha, mul_one]
    _ = (⁅n, a⁆ * a) ^ r := (hcomm.mul_pow r).symm
    _ = (MulAut.conj n a) ^ r := by rw [hmul]
    _ = MulAut.conj n (a ^ r) := (map_pow (MulAut.conj n) a r).symm
    _ = 1 := by rw [ha, map_one]

/-- A coprimely acting q-group cannot centralize its nontrivial p-group
commutator with N. -/
theorem not_le_centralizer_commutator_of_coprime
    (N Q : Subgroup G) (hcop : p.Coprime q) (hQ : IsPGroup q Q)
    (hM : IsPGroup p (⁅N, Q⁆ : Subgroup G))
    (hne : (⁅N, Q⁆ : Subgroup G) ≠ ⊥) :
    ¬ Q ≤ Subgroup.centralizer ((⁅N, Q⁆ : Subgroup G) : Set G) := by
  intro hcentral
  apply hne
  apply le_bot_iff.mp
  apply Subgroup.commutator_le.mpr
  intro n hn a ha
  have hm : ⁅n, a⁆ ∈ (⁅N, Q⁆ : Subgroup G) :=
    Subgroup.commutator_mem_commutator hn ha
  have hma : Commute ⁅n, a⁆ a :=
    Subgroup.mem_centralizer_iff.mp (hcentral ha) ⁅n, a⁆ hm
  obtain ⟨k, hak⟩ := hQ (⟨a, ha⟩ : Q)
  have haPow : a ^ q ^ k = 1 := congrArg Subtype.val hak
  have hmPow : (⟨⁅n, a⁆, hm⟩ : (⁅N, Q⁆ : Subgroup G)) ^ q ^ k = 1 := by
    apply Subtype.ext
    exact commutator_pow_eq_one_of_commute n a (q ^ k) hma haPow
  have hmOne : (⟨⁅n, a⁆, hm⟩ : (⁅N, Q⁆ : Subgroup G)) = 1 := by
    apply (hM.powEquiv (hcop.pow_right k)).injective
    change (⟨⁅n, a⁆, hm⟩ : (⁅N, Q⁆ : Subgroup G)) ^ q ^ k = 1 ^ q ^ k
    rw [hmPow, one_pow]
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmOne)

/-- An actual element witnessing nontrivial action on [N,Q]. -/
theorem exists_not_centralizing_commutator_of_coprime
    (N Q : Subgroup G) (hcop : p.Coprime q) (hQ : IsPGroup q Q)
    (hM : IsPGroup p (⁅N, Q⁆ : Subgroup G))
    (hne : (⁅N, Q⁆ : Subgroup G) ≠ ⊥) :
    ∃ a ∈ Q, a ∉ Subgroup.centralizer ((⁅N, Q⁆ : Subgroup G) : Set G) := by
  classical
  by_contra h
  apply not_le_centralizer_commutator_of_coprime N Q hcop hQ hM hne
  intro a ha
  by_contra hnot
  exact h ⟨a, ha, hnot⟩

end Huppert.CoprimeAction
end File188

/- Huppert.CoprimeActionUniqueNeighbor -/
section File189
/-!
# The subgroup construction attached to a unique neighbour

Every prime divisor of [N:C_N(Q)] gives a genuine neighbour of q.
Uniqueness forces this nontrivial index to be a positive power of p;
the previous coprime-action lemmas then produce the actual commutator
subgroup and an element of Q acting nontrivially on it.
-/

namespace Huppert.CoprimeAction

/-- A natural number different from one whose prime divisors all equal
p is a positive power of p. -/
theorem eq_pos_prime_power_of_unique_prime_divisors
    {n p : ℕ} (hp : p.Prime) (hne : n ≠ 1)
    (hunique : ∀ r, r.Prime → r ∣ n → r = p) :
    ∃ k > 0, n = p ^ k := by
  obtain ⟨r, hr, hrdiv⟩ := Nat.exists_prime_and_dvd hne
  have hpdiv : p ∣ n := hunique r hr hrdiv ▸ hrdiv
  have hprimepow : IsPrimePow n := isPrimePow_iff_unique_prime_dvd.mpr
    ⟨p, ⟨hp, hpdiv⟩, fun r hr => hunique r hr.1 hr.2⟩
  obtain ⟨r, k, hr, hk, hpow⟩ := (isPrimePow_nat_iff n).mp hprimepow
  have hrdiv : r ∣ n := by
    rw [← hpow]
    exact dvd_pow_self r hk.ne'
  have hrp := hunique r hr hrdiv
  exact ⟨k, hk, by simpa only [hrp] using hpow.symm⟩

variable {G : Type*} [Group G] [Fintype G] {p q : ℕ}

/-- The unique-neighbour condition in the actual normalizer-index graph
forces a positive p-power centralizer index. -/
theorem normalHall_centralizer_index_eq_prime_power_of_unique_neighbor
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (A : Subgroup G) [IsMulCommutative A]
    (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) (hp : p.Prime)
    (hunique : ∀ r ∈ derivedPrimes G, q ∣ sylowNormalizerIndex r G → r = p) :
    ∃ k > 0, ((Subgroup.centralizer (Q : Set G)).comap
      (normalHallSubgroup (G := G) tau hprime).subtype).index = p ^ k := by
  have hne := centralizer_index_ne_one_of_class_prime
    (normalHallSubgroup (G := G) tau hprime) A hcomp.sup_eq_top
    (hprime q hqtau) Q hQA hqclass
  apply eq_pos_prime_power_of_unique_prime_divisors hp hne
  intro r hr hrdiv
  have hedge := normalHall_centralizer_index_gives_edge tau hprime hdis hqtau
    (Q : Subgroup G) Q.isPGroup' hr hrdiv
  exact hunique r hedge.1 hedge.2

/-- All the non-quotient data at a degree-one vertex, with the carrier
specified to be [N,Q] rather than postulated as an existence hypothesis.
Its quotient-centrality follows from `quotient_map_le_center_of_commutator_le`. -/
theorem normalHall_commutator_data_of_unique_neighbor
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (A : Subgroup G) [IsMulCommutative A]
    (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) (hp : p.Prime)
    (hunique : ∀ r ∈ derivedPrimes G, q ∣ sylowNormalizerIndex r G → r = p) :
    let M : Subgroup G := ⁅normalHallSubgroup (G := G) tau hprime, (Q : Subgroup G)⁆
    M.Normal ∧ M ≠ ⊥ ∧ IsPGroup p M ∧
      ∃ a ∈ (Q : Subgroup G), a ∉ Subgroup.centralizer (M : Set G) := by
  let N := normalHallSubgroup (G := G) tau hprime
  let M : Subgroup G := ⁅N, (Q : Subgroup G)⁆
  change M.Normal ∧ M ≠ ⊥ ∧ IsPGroup p M ∧
    ∃ a ∈ (Q : Subgroup G), a ∉ Subgroup.centralizer (M : Set G)
  obtain ⟨k, hk, hindex⟩ :=
    normalHall_centralizer_index_eq_prime_power_of_unique_neighbor
      tau hprime hdis hqtau A hcomp Q hQA hqclass hp hunique
  have hne := centralizer_index_ne_one_of_class_prime
    N A hcomp.sup_eq_top (hprime q hqtau) Q hQA hqclass
  have hnot : ¬ q ∣ Nat.card N :=
    not_dvd_card_normalHallSubgroup tau hprime hdis hqtau
  have hdata := normal_nontrivial_p_commutator_of_prime_power_centralizer_index
    hp (hprime q hqtau) N A (Q : Subgroup G) hcomp.sup_eq_top hQA Q.isPGroup'
    hnot k hindex hne
  have hpdiv : p ∣ Nat.card N := by
    apply dvd_trans _ ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index_dvd_card
    rw [hindex]
    exact dvd_pow_self p hk.ne'
  have hqcopN : q.Coprime (Nat.card N) :=
    (hprime q hqtau).coprime_iff_not_dvd.mpr hnot
  have hcop : p.Coprime q := (hqcopN.coprime_dvd_right hpdiv).symm
  exact ⟨hdata.1, hdata.2.1, hdata.2.2,
    exists_not_centralizing_commutator_of_coprime N (Q : Subgroup G)
      hcop Q.isPGroup' hdata.2.2 hdata.2.1⟩

end Huppert.CoprimeAction
end File189

/- Huppert.QuotientDegreeOne -/
section File190
/-!
# A degree-one vertex excludes the extremal derived-prime equality

This joins the actual Hall-complement and commutator construction to the
quotient argument. The normal p-subgroup and the noncentral element with
central quotient image are derived here from the unique-neighbour input.
-/

namespace Huppert.CoprimeAction

variable {G : Type*} [Group G] [Fintype G] {p q : ℕ}

/-- The actual unique-neighbour configuration contradicts the extremal
derived-prime equality when sigma is at least two. -/
theorem derivedPrimes_extremal_eq_impossible_of_unique_neighbor
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (A : Subgroup G) [IsMulCommutative A]
    (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) (hp : p.Prime)
    (hunique : ∀ r ∈ derivedPrimes G, q ∣ sylowNormalizerIndex r G → r = p)
    (hsigma : 2 ≤ sigma G) :
    (derivedPrimes G).card + 1 ≠ 2 * sigma G := by
  let N := normalHallSubgroup (G := G) tau hprime
  let M : Subgroup G := ⁅N, (Q : Subgroup G)⁆
  have hdata := normalHall_commutator_data_of_unique_neighbor
    tau hprime hdis hqtau A hcomp Q hQA hqclass hp hunique
  change M.Normal ∧ M ≠ ⊥ ∧ IsPGroup p M ∧
    (∃ a ∈ (Q : Subgroup G), a ∉ Subgroup.centralizer (M : Set G)) at hdata
  letI : M.Normal := hdata.1
  obtain ⟨a, haQ, hanontrivial⟩ := hdata.2.2.2
  have hQcenter : (Q : Subgroup G).map (QuotientGroup.mk' M) ≤
      Subgroup.center (G ⧸ M) :=
    quotient_map_le_center_of_commutator_le N A (Q : Subgroup G) M
      hcomp.sup_eq_top hQA le_rfl
  have hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M) :=
    hQcenter (Subgroup.mem_map_of_mem (QuotientGroup.mk' M) haQ)
  exact derivedPrimes_extremal_eq_impossible_of_normal_p_kernel hp M hdata.2.2.1
    a hacentral hanontrivial hsigma

end Huppert.CoprimeAction
end File190

/- Huppert.NormalizerPrimeGraph -/
section File191
/-!
# The actual normalizer-index prime graph at the extremal cardinalities

Adjacency is q | n_p(G), on the specified prime set and the derived primes.
The real uniform estimate excludes the all-degrees-at-least-two case.
The actual Hall-complement construction then excludes degree one as well.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- At the proposed cardinalities, the normalizer-index graph has a
vertex with a unique neighbour, whenever every left vertex has a neighbour. -/
theorem normalizer_graph_exists_unique_neighbor
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (htau : tau.card = sigma G)
    (hdelta : (derivedPrimes G).card + 1 = 2 * sigma G)
    (hsigma : 0 < sigma G)
    (hneighbors : ∀ q ∈ tau, ∃ p ∈ derivedPrimes G, q ∣ sylowNormalizerIndex p G) :
    ∃ q ∈ tau, ∃ p ∈ derivedPrimes G, q ∣ sylowNormalizerIndex p G ∧
      ∀ r ∈ derivedPrimes G, q ∣ sylowNormalizerIndex r G → r = p := by
  classical
  let adj : ↥tau → ↥(derivedPrimes G) → Prop :=
    fun q p => q.val ∣ sylowNormalizerIndex p.val G
  by_contra hnone
  have hleft : ∀ q : ↥tau, 2 ≤ Bipartite.leftDegree adj q := by
    intro q
    by_contra hdegree
    have hle : (Finset.univ.filter (adj q)).card ≤ 1 := by
      have hleDegree : Bipartite.leftDegree adj q ≤ 1 := by omega
      have hcardEq : (Finset.univ.filter (adj q)).card = Bipartite.leftDegree adj q := by
        unfold Bipartite.leftDegree
        congr 1
        ext p
        simp only [Finset.mem_filter]
      rw [hcardEq]
      exact hleDegree
    obtain ⟨p, hpD, hqp⟩ := hneighbors q.val q.property
    let pD : ↥(derivedPrimes G) := ⟨p, hpD⟩
    have hpfilter : pD ∈ Finset.univ.filter (adj q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩
    apply hnone
    refine ⟨q.val, q.property, p, hpD, hqp, ?_⟩
    intro r hrD hqr
    have hrfilter : (⟨r, hrD⟩ : ↥(derivedPrimes G)) ∈
        Finset.univ.filter (adj q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr⟩
    exact congrArg Subtype.val (Finset.card_le_one.mp hle _ hrfilter _ hpfilter)
  have hcard : Fintype.card ↥(derivedPrimes G) < 2 * Fintype.card ↥tau := by
    simp only [Fintype.card_coe]
    omega
  obtain ⟨p₁, qA, qB, hAB, hA, hB⟩ :=
    Bipartite.exists_right_with_two_left_neighbors adj hleft hcard
  have hcollision : ∀ q₁ q₂ : ↥tau, q₁ ≠ q₂ → adj q₁ p₁ → adj q₂ p₁ →
      3 ≤ q₁.val → False := by
    intro q₁ q₂ hne h₁ h₂ hthreeQ
    obtain ⟨p₂, hqp₂, hp₂ne⟩ :=
      Bipartite.exists_other_right_neighbor adj q₁ p₁ (hleft q₁)
    have hvalne : q₁.val ≠ q₂.val := fun h => hne (Subtype.ext h)
    have hcop : q₁.val.Coprime q₂.val :=
      (Nat.coprime_primes (hprime _ q₁.property) (hprime _ q₂.property)).mpr hvalne
    have hprod : q₁.val * q₂.val ∣ sylowNormalizerIndex p₁.val G :=
      hcop.mul_dvd_of_dvd_of_dvd h₁ h₂
    have hsix : 6 ≤ sylowNormalizerIndex p₁.val G := by
      calc
        6 ≤ q₁.val * q₂.val := by
          simpa using Nat.mul_le_mul hthreeQ (hprime _ q₂.property).two_le
        _ ≤ sylowNormalizerIndex p₁.val G :=
          Nat.le_of_dvd (sylowNormalizerIndex_pos p₁.val G) hprod
    have hthree : 3 ≤ sylowNormalizerIndex p₂.val G :=
      hthreeQ.trans (Nat.le_of_dvd (sylowNormalizerIndex_pos p₂.val G) hqp₂)
    have hpne : p₁.val ≠ p₂.val := fun h => hp₂ne (Subtype.ext h.symm)
    exact derivedPrimes_extremal_eq_impossible_of_six_three p₁.val p₂.val
      p₁.property p₂.property hpne hsix hthree hsigma hdelta
  by_cases hthreeA : 3 ≤ qA.val
  · exact hcollision qA qB hAB hA hB hthreeA
  · have hvalne : qA.val ≠ qB.val := fun h => hAB (Subtype.ext h)
    have htwoA := (hprime _ qA.property).two_le
    have htwoB := (hprime _ qB.property).two_le
    have hthreeB : 3 ≤ qB.val := by omega
    exact hcollision qB qA hAB.symm hB hA hthreeB

/-- The actual graph and Hall-complement construction rule out the joint
cardinalities |tau| = sigma and |pi(G')| + 1 = 2 sigma, for sigma at least two. -/
theorem normalizer_graph_extremal_cardinalities_impossible
    (tau : Finset ℕ) (hclass : tau ⊆ classPrimes G)
    (hdis : Disjoint tau (derivedPrimes G)) (htau : tau.card = sigma G)
    (hsigma : 2 ≤ sigma G) :
    (derivedPrimes G).card + 1 ≠ 2 * sigma G := by
  intro hdelta
  have hprime : ∀ q ∈ tau, q.Prime := fun _ hq => prime_of_mem_classPrimes (hclass hq)
  obtain ⟨A, hcomp, hA⟩ := exists_abelian_normalHall_complement tau hprime hdis
  letI : IsMulCommutative A := hA
  have hneighbors : ∀ q ∈ tau, ∃ p ∈ derivedPrimes G,
      q ∣ sylowNormalizerIndex p G := by
    intro q hq
    obtain ⟨Q, hQA⟩ := exists_ambient_sylow_le_normalHall_complement tau hprime hdis A hcomp hq
    exact CoprimeAction.exists_neighbor_of_normalHall_complement
      tau hprime hdis hq A hcomp Q hQA (hclass hq)
  obtain ⟨q, hqtau, p, hpD, _, hunique⟩ :=
    normalizer_graph_exists_unique_neighbor tau hprime htau hdelta (by omega) hneighbors
  obtain ⟨Q, hQA⟩ :=
    exists_ambient_sylow_le_normalHall_complement tau hprime hdis A hcomp hqtau
  exact CoprimeAction.derivedPrimes_extremal_eq_impossible_of_unique_neighbor
    tau hprime hdis hqtau A hcomp Q hQA (hclass hqtau)
    (Nat.prime_of_mem_primeFactors hpD) hunique hsigma hdelta

end Huppert
end File191

/- Huppert.SecondBoundFromPartition -/
section File192
/-!
# The second global bound from concrete structural partition data

All equality analysis is proved here through imported actual group
constructions: strict coset counting, the normalizer-index prime graph,
the nontrivial normal p-commutator, and the quotient contradiction.
The only remaining inputs are the same concrete structural partition data
as for the first bound, together with sigma >= 2.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- The sharper additive bound, with all post-partition group theory and
the boundary-case exclusion discharged. -/
theorem second_bound_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (beta : Finset ℕ)
    (halpha : classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hbeta : ∀ g : CosetSample K x, beta ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (hsigma : 2 ≤ sigma G) :
    rho G + 2 ≤ 3 * sigma G := by
  have hfirst := first_bound_of_structural_partition hne K x g₀ beta halpha hbeta hcop
  apply Arithmetic.sharp_bound_of_no_boundary hfirst
  intro hboundary
  obtain ⟨htau, hdelta⟩ := boundary_cardinalities_of_structural_partition
    hne K x g₀ beta halpha hbeta hcop hsigma hboundary
  exact normalizer_graph_extremal_cardinalities_impossible
    (classPrimes G \ derivedPrimes G) Finset.sdiff_subset Finset.sdiff_disjoint
    htau hsigma hdelta

/-- The subtraction form displayed as the second assertion of the global theorem. -/
theorem second_bound_sub_of_structural_partition
    (hne : (classPrimes G).Nonempty)
    (K : Subgroup G) [K.Normal] (x g₀ : G) (beta : Finset ℕ)
    (halpha : classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g₀)
    (hbeta : ∀ g : CosetSample K x, beta ⊆ primeSupport g.val)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne))
    (hsigma : 2 ≤ sigma G) :
    rho G ≤ 3 * sigma G - 2 :=
  Arithmetic.sharp_bound_sub
    (second_bound_of_structural_partition hne K x g₀ beta halpha hbeta hcop hsigma)

end Huppert
end File192

/- Huppert.MainTheoremsFromLinear -/
section File193
/-!
# Theorems 1.1 and 1.2 from Proposition 3.1

For a finite nonabelian solvable group, `PartitionFromLinear` gives
the partition of Proposition 4.2 from `LinearInput`. We deduce the
two main theorems from this partition. The proof of `LinearInput`
appears in `ClosedMainTheorems`.
-/

namespace Huppert

open scoped BigOperators
open LinearClassification

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Nonabelianness supplies the nonempty set used to define p_0. -/
theorem classPrimes_nonempty_of_nonabelian (hG : ¬ IsMulCommutative G) :
    (classPrimes G).Nonempty :=
  classPrimes_nonempty_iff_derivedPrimes_nonempty.mpr
    (derivedPrimes_nonempty_of_nonabelian hG)

variable [IsSolvable G]

/-- The two numerical assertions of Theorem 1.1,
conditional only on the exact full manuscript linear proposition. -/
theorem global_theorem_of_linear_input (hlinear : LinearInput.{u, u})
    (hG : ¬ IsMulCommutative G) :
    rho G ≤ 3 * sigma G - 1 ∧ (2 ≤ sigma G → rho G ≤ 3 * sigma G - 2) := by
  let hne := classPrimes_nonempty_of_nonabelian hG
  obtain ⟨K, hK, x, g, beta, _, halpha, hbeta, hcop⟩ :=
    exists_partition_of_linear_input hlinear hne
  letI : K.Normal := hK
  constructor
  · exact Arithmetic.first_bound_sub
      (first_bound_of_structural_partition hne K x g beta halpha hbeta hcop)
  · intro hsigma
    exact second_bound_sub_of_structural_partition
      hne K x g beta halpha hbeta hcop hsigma

/-- The same probability distribution works for every class prime and
every subsequent choice of weights, as required by Theorem 1.2. -/
theorem weighted_theorem_of_linear_input (hlinear : LinearInput.{u, u})
    (hG : ¬ IsMulCommutative G) :
    let hne := classPrimes_nonempty_of_nonabelian hG
    ∃ μ : Distribution G,
      (∀ p : PrimeIndex G,
        ((leastClassPrime G hne : ℝ) - 1) /
          (2 * (leastClassPrime G hne : ℝ) - 1) < μ.event (primeEvent p)) ∧
      (∀ weight : PrimeIndex G → ℝ,
        (∀ p, 0 ≤ weight p) → (∃ p, 0 < weight p) →
        (∑ p, weight p) <
          ((2 * (leastClassPrime G hne : ℝ) - 1) /
            ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore weight) := by
  let hne := classPrimes_nonempty_of_nonabelian hG
  obtain ⟨K, hK, x, g, beta, _, halpha, hbeta, hcop⟩ :=
    exists_partition_of_linear_input hlinear hne
  letI : K.Normal := hK
  obtain ⟨μ, hμ⟩ := exists_weighted_distribution_of_partition hne K x g beta halpha hbeta hcop
  refine ⟨μ, hμ, ?_⟩
  intro weight hweight hpositive
  exact weighted_bound_of_structural_partition
    hne K x g beta halpha hbeta hcop weight hweight hpositive

end Huppert
end File193

/- Huppert.LinearLiteratureEndpoint -/
section File194
/-!
# The four literature inputs and the semilinear case

`FourLiteratureInputs` collects the results of Gluck, Sabatini, Liu and
Yang, and Clifford in the forms needed for the block actions and their
faithful images. Each hypothesis is stated in its defining module.

The proof of `LinearInput` in this file separates the semilinear case.
The theorem `semilinearBranch` in `ClosedMainTheorems` proves that case.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage

universe u v

section Literature

variable {H : Type u} {W : Type v} [Group H] [AddCommGroup W]
  (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
  (rho : Representation (ZMod r) H W)

/-- The four existing citation propositions on the actual objects used
by the block proof. This structure adds no new literature assertion. -/
structure FourLiteratureFor : Prop where
  liuYang : ∀ S : System rho, S.IsMinimal → ∀ U : S.blocks,
    LiuYangQuotedInput r
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W)))
  clifford : ∀ S : System rho, S.IsMinimal → ∀ U : S.blocks,
    CliffordHomogeneousDecompositionInput
      (representation (blockRepresentation rho (U : Submodule (ZMod r) W)))
  gluck : ∀ S : System rho, S.IsMinimal →
    letI := S.indexAction
    ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
      Coloring.GluckRegularSubsetInput N S.blocks
  sabatini : ∀ S : System rho, S.IsMinimal →
    letI := S.indexAction
    Coloring.SabatiniThreeColourInput (Coloring.PermutationImage H S.blocks) S.blocks

end Literature

/-- The four accepted citation inputs at exactly the universes needed by
the full linear proposition. Actual block-image carrier universes are
handled inside `FourLiteratureFor`, rather than equated to H artificially. -/
def FourLiteratureInputs : Prop :=
  ∀ (H : Type u) [Group H] [Fintype H] [IsSolvable H]
    (W : Type v) [AddCommGroup W] [Finite W] [Nontrivial W]
    (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
    (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho],
    FourLiteratureFor r rho

/-- The exact semilinear case of Proposition 3.1. All group and
module assumptions are the original proposition's assumptions. The only
external inputs needed in this branch are the two explicit coloring
propositions on the actual block permutation image. This internal interface
is proved by `semilinearBranch` in `ClosedMainTheorems.lean` and is not an external citation. -/
def SemilinearBranch : Prop :=
  ∀ (H : Type u) [Group H] [Fintype H] [IsSolvable H]
    (W : Type v) [AddCommGroup W] [Finite W] [Nontrivial W]
    (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
    (rho : Representation (ZMod r) H W) [Representation.IsIrreducible rho]
    (tau : Set ℕ),
    (∀ p ∈ tau, p.Prime) → r ∉ tau →
    ∀ (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)],
    (∀ p ∈ tau, ¬ p ∣ Nat.card Y) →
    (∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ tau) →
    ∀ (z : H) (b : ℕ), b.Prime → b ∈ tau → orderOf z = b →
    z ∈ Subgroup.center H →
    (∀ w : W, rho z w = w → w = 0) →
    ∀ S : System rho, S.IsMinimal → ∀ U₀ : S.blocks,
    (letI := S.indexAction;
      ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
        Coloring.GluckRegularSubsetInput N S.blocks
    ) →
    (letI := S.indexAction;
      Coloring.SabatiniThreeColourInput (Coloring.PermutationImage H S.blocks) S.blocks
    ) →
    IsSemilinear r
      (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W))) →
    ∃ w : W, LinearConclusion rho tau w

/-- Actual minimal-block selection and the already proved nonsemilinear
case reduce the entire linear proposition to the internal branch interface
whose proof is supplied in `ClosedMainTheorems`. -/
theorem linearInput_of_four_literature_and_semilinear
    (hLit : FourLiteratureInputs.{u, v}) (hSemi : SemilinearBranch.{u, v}) :
    LinearInput.{u, v} := by
  intro H instH instFinH instSolvH W instW instFinW instNontrivW
    r instPrime instModule rho instIrred tau hprime hrnot
    Y instYnormal instYcomm hYcard hYindex z b hb hbtau hz hcentral hfixed
  let L := hLit H W r rho
  apply exists_linearConclusion_by_minimal_block_cases r rho tau hprime Y hYcard
    z b hbtau hz hcentral hfixed L.liuYang L.clifford L.gluck L.sabatini
  intro S hS U₀ hsemi
  exact hSemi H W r rho tau hprime hrnot Y hYcard hYindex z b hb hbtau hz hcentral hfixed
    S hS U₀ (L.gluck S hS) (L.sabatini S hS) hsemi

end Huppert.LinearClassification

namespace Huppert

open scoped BigOperators
open LinearClassification

universe u

variable {G : Type u} [Group G] [Fintype G] [IsSolvable G]

/-- Direct main-theorem endpoint: only the four documented citation
parameters and the intermediate internal semilinear branch interface.
The latter is discharged in `ClosedMainTheorems`. -/
theorem global_theorem_of_four_literature_and_semilinear
    (hLit : FourLiteratureInputs.{u, u}) (hSemi : SemilinearBranch.{u, u})
    (hG : ¬ IsMulCommutative G) :
    rho G ≤ 3 * sigma G - 1 ∧ (2 ≤ sigma G → rho G ≤ 3 * sigma G - 2) :=
  global_theorem_of_linear_input (linearInput_of_four_literature_and_semilinear hLit hSemi) hG

/-- Direct weighted-theorem endpoint, including one probability
distribution valid before the weights are chosen. -/
theorem weighted_theorem_of_four_literature_and_semilinear
    (hLit : FourLiteratureInputs.{u, u}) (hSemi : SemilinearBranch.{u, u})
    (hG : ¬ IsMulCommutative G) :
    let hne := classPrimes_nonempty_of_nonabelian hG
    ∃ μ : Distribution G,
      (∀ p : PrimeIndex G,
        ((leastClassPrime G hne : ℝ) - 1) /
          (2 * (leastClassPrime G hne : ℝ) - 1) < μ.event (primeEvent p)) ∧
      (∀ weight : PrimeIndex G → ℝ,
        (∀ p, 0 ≤ weight p) → (∃ p, 0 < weight p) →
        (∑ p, weight p) <
          ((2 * (leastClassPrime G hne : ℝ) - 1) /
            ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore weight) :=
  weighted_theorem_of_linear_input (linearInput_of_four_literature_and_semilinear hLit hSemi) hG

end Huppert
end File194

/- Huppert.ClosedMainTheorems -/
section File195
/-!
# The linear and partition propositions and the main theorems

In the semilinear case, the canonical Galois field has a cyclic unit
group. Choosing a generator gives the exponent coordinates used in the
construction of the vector. This proves `SemilinearBranch`.

The results below derive Propositions 3.1 and 4.2 and Theorems 1.1
and 1.2 from the four statements in `FourLiteratureInputs`.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks RepresentationImage SemilinearAction

universe u v

/-- The semilinear case of Proposition 3.1, using a generator of the
unit group of the canonical finite field. -/
theorem semilinearBranch : SemilinearBranch.{u, v} := by
  intro H instH instFinH instSolvH W instW instFinW instNontrivW
    r instPrime instModule rho instIrred tau hprime hrnot
    Y instYnormal instYcomm hYcard hYindex z b hb hbtau hz hcentral hfixed
    S hS U₀ hGluck hSabatini hsemi
  classical
  let E := GaloisField r (Module.finrank (ZMod r) (U₀ : Submodule (ZMod r) W))
  letI : Finite E := inferInstanceAs
    (Finite (GaloisField r (Module.finrank (ZMod r) (U₀ : Submodule (ZMod r) W))))
  change Nonempty (Model (ZMod r) E
    (representation (blockRepresentation rho (U₀ : Submodule (ZMod r) W)))) at hsemi
  obtain ⟨model⟩ := hsemi
  obtain ⟨xi, hxiTop⟩ :=
    isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Eˣ)
  have hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi := by
    intro a
    rw [hxiTop]
    trivial
  exact exists_semilinear_linearConclusion r rho S E U₀ model xi hxi
    tau hprime hrnot Y hYcard z b hb hbtau hz hcentral hfixed hGluck hSabatini

/-- Proposition 3.1 under the four literature hypotheses. -/
theorem linearInput_of_four_literature (hLit : FourLiteratureInputs.{u, v}) :
    LinearInput.{u, v} :=
  linearInput_of_four_literature_and_semilinear hLit semilinearBranch

end Huppert.LinearClassification

namespace Huppert

open scoped BigOperators
open LinearClassification

universe u

variable {G : Type u} [Group G] [Fintype G] [IsSolvable G]

/-- The partition of Proposition 4.2 under the four literature hypotheses. -/
theorem exists_partition_of_four_literature (hLit : FourLiteratureInputs.{u, u})
    (hne : (classPrimes G).Nonempty) :
    ∃ (K : Subgroup G) (hK : K.Normal), letI : K.Normal := hK
      ∃ (x g : G) (beta : Finset ℕ),
        beta ⊆ classPrimes G \ derivedPrimes G ∧
        classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g ∧
        (∀ y : CosetSample K x, beta ⊆ primeSupport y.val) ∧
        (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne) :=
  exists_partition_of_linear_input (linearInput_of_four_literature hLit) hne

/-- Theorem 1.1 for arbitrary finite nonabelian
solvable groups, conditional only on the four named external inputs. -/
theorem global_theorem_of_four_literature (hLit : FourLiteratureInputs.{u, u})
    (hG : ¬ IsMulCommutative G) :
    rho G ≤ 3 * sigma G - 1 ∧ (2 ≤ sigma G → rho G ≤ 3 * sigma G - 2) :=
  global_theorem_of_four_literature_and_semilinear hLit semilinearBranch hG

/-- Theorem 1.2 gives one probability distribution for
every class prime, followed by the strict bound for all nonzero
nonnegative weights. Only the four named external inputs remain. -/
theorem weighted_theorem_of_four_literature (hLit : FourLiteratureInputs.{u, u})
    (hG : ¬ IsMulCommutative G) :
    let hne := classPrimes_nonempty_of_nonabelian hG
    ∃ μ : Distribution G,
      (∀ p : PrimeIndex G,
        ((leastClassPrime G hne : ℝ) - 1) /
          (2 * (leastClassPrime G hne : ℝ) - 1) < μ.event (primeEvent p)) ∧
      (∀ weight : PrimeIndex G → ℝ,
        (∀ p, 0 ≤ weight p) → (∃ p, 0 < weight p) →
        (∑ p, weight p) <
          ((2 * (leastClassPrime G hne : ℝ) - 1) /
            ((leastClassPrime G hne : ℝ) - 1)) * maxWeightedScore weight) :=
  weighted_theorem_of_four_literature_and_semilinear hLit semilinearBranch hG

end Huppert
end File195

/- Huppert.Example43Class -/
section File196
/-!
# Example 4.3: the class of the commuting product

Here N represents the additive group V × T in multiplicative notation.
The stabilizer and fixed-point data are hypotheses on the action. We
derive the centralizer and the class size, without enumerating elements.
-/

namespace Huppert.Example43

open SemidirectPartition

variable {N H : Type*} [CommGroup N] [Group H]

/-- In the example the centralizer consists exactly of pairs whose first
coordinate is fixed by a and whose second belongs to the cyclic group of a. -/
theorem mem_centralizer_wa [Finite N] [Finite H]
    (φ : H →* MulAut N) (w : N) (a : H)
    (hstab : complementCentralizer φ w = Subgroup.zpowers a)
    (hcop : (orderOf w).Coprime (orderOf a)) (g : N ⋊[φ] H) :
    g ∈ Subgroup.centralizer
      ({SemidirectProduct.inl w * SemidirectProduct.inr a} : Set (N ⋊[φ] H)) ↔
      φ a g.left = g.left ∧ g.right ∈ Subgroup.zpowers a := by
  letI : Finite (N ⋊[φ] H) :=
    Finite.of_equiv (N × H) (SemidirectProduct.equivProd (φ := φ)).symm
  let W : N ⋊[φ] H := SemidirectProduct.inl w
  let A : N ⋊[φ] H := SemidirectProduct.inr a
  have hmem : a ∈ complementCentralizer φ w := hstab.symm ▸ Subgroup.mem_zpowers a
  have hc : Commute A W := Subgroup.mem_centralizer_singleton_iff.mp
    (show A ∈ Subgroup.centralizer ({W} : Set (N ⋊[φ] H)) from hmem)
  have horders : (orderOf W).Coprime (orderOf A) := by
    unfold W A
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
        orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
    exact hcop
  have hW : g ∈ Subgroup.centralizer ({W} : Set (N ⋊[φ] H)) ↔
      g.right ∈ Subgroup.zpowers a := by
    unfold W
    rw [centralizer_inl_eq_comap, hstab]
    rfl
  constructor
  · intro hg
    obtain ⟨e, _, he⟩ := exists_pos_pow_mul_eq_left W A hc.symm horders
    obtain ⟨f, _, hf⟩ := exists_pos_pow_mul_eq_left A W hc horders.symm
    rw [hc.eq] at hf
    have hgW := centralizer_le_centralizer_pow (W * A) e hg
    have hgA := centralizer_le_centralizer_pow (W * A) f hg
    rw [he] at hgW
    rw [hf] at hgA
    refine ⟨?_, hW.mp hgW⟩
    have h := congrArg SemidirectProduct.left (Subgroup.mem_centralizer_singleton_iff.mp hgA)
    simpa only [A, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, mul_one, one_mul] using h.symm
  · rintro ⟨hfix, hpow⟩
    have hcentral : Subgroup.zpowers a ≤ Subgroup.centralizer ({a} : Set H) :=
      Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have hgA : Commute g A := by
      apply (commute_iff_eq _ _).mpr
      apply SemidirectProduct.ext
      · simp only [A, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
          SemidirectProduct.right_inr, map_one, mul_one, one_mul, hfix]
      · exact Subgroup.mem_centralizer_singleton_iff.mp (hcentral hpow)
    have hgW : Commute g W := Subgroup.mem_centralizer_singleton_iff.mp (hW.mpr hpow)
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hgW.mul_right hgA).eq

/-- With the orders and fixed-point data of the example, the class of wa
has size 21700 and is divisible by 7. -/
theorem classSize_wa [Finite N] [Finite H]
    (φ : H →* MulAut N) (w : N) (a : H)
    (hN : Nat.card N = 125 * 7) (hH : Nat.card H = 124 * 3)
    (ha : orderOf a = 3) (hstab : complementCentralizer φ w = Subgroup.zpowers a)
    (hfix : Nat.card {n : N // φ a n = n} = 5) :
    let g : N ⋊[φ] H := SemidirectProduct.inl w * SemidirectProduct.inr a
    Nat.card (Subgroup.centralizer ({g} : Set (N ⋊[φ] H))) = 15 ∧
    classSize g = 21700 ∧ 7 ∣ classSize g := by
  intro g
  have hcop : (orderOf w).Coprime (orderOf a) := by
    apply Nat.Coprime.coprime_dvd_left (orderOf_dvd_natCard w)
    rw [ha, hN]
    decide
  let C := Subgroup.centralizer ({g} : Set (N ⋊[φ] H))
  have hmem := mem_centralizer_wa φ w a hstab hcop
  let e : C ≃ {n : N // φ a n = n} × ↥(Subgroup.zpowers a) :=
    { toFun := fun z => (⟨z.val.left, ((hmem z.val).mp z.property).1⟩,
          ⟨z.val.right, ((hmem z.val).mp z.property).2⟩)
      invFun := fun z => ⟨⟨z.1.val, z.2.val⟩, (hmem _).mpr ⟨z.1.property, z.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hC : Nat.card C = 15 := by
    rw [Nat.card_congr e, Nat.card_prod, hfix, Nat.card_zpowers, ha]
  have hindex : classSize g * Nat.card C = Nat.card (N ⋊[φ] H) := C.index_mul_card
  rw [hC, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hN, hH] at hindex
  have hclass : classSize g = 21700 := by omega
  exact ⟨hC, hclass, by rw [hclass]; decide⟩

/-- The orbit of w in the quotient has size 124, leaving just 3 from
the two primes in τ. This calculation requires only the stabilizer in H. -/
theorem classSize_w (φ : H →* MulAut N) (w : N) (a : H)
    (hH : Nat.card H = 124 * 3) (ha : orderOf a = 3)
    (hstab : complementCentralizer φ w = Subgroup.zpowers a) :
    let x : N ⋊[φ] H := SemidirectProduct.inl w
    classSize x = 124 ∧ ({2, 3} : Finset ℕ) \ primeSupport x = {3} := by
  intro x
  have hclass : classSize x = 124 := by
    unfold x
    rw [classSize_inl_eq_index, hstab]
    have h := (Subgroup.zpowers a).index_mul_card
    rw [Nat.card_zpowers, ha, hH] at h
    omega
  refine ⟨hclass, ?_⟩
  unfold primeSupport
  rw [hclass]
  have htwo : 2 ∈ (124 : ℕ).primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero (by decide : (124 : ℕ) ≠ 0)).mpr (by decide)
  have hthree : 3 ∉ (124 : ℕ).primeFactors := fun h =>
    (by decide : ¬ (3 : ℕ) ∣ 124) (Nat.dvd_of_mem_primeFactors h)
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hp, hn⟩
    · exact (hn htwo).elim
    · exact hp
  · rintro rfl
    exact ⟨Or.inr rfl, hthree⟩

/-- In the quotient V ⋊ H, the order and all conjugacy class sizes avoid 7. -/
theorem quotient_avoids_seven {V : Type*} [Group V] (ψ : H →* MulAut V)
    (hV : Nat.card V = 125) (hH : Nat.card H = 124 * 3) :
    Nat.card (V ⋊[ψ] H) = 46500 ∧ ¬ 7 ∣ Nat.card (V ⋊[ψ] H) ∧
    ∀ x : V ⋊[ψ] H, ¬ 7 ∣ classSize x := by
  have hX : Nat.card (V ⋊[ψ] H) = 46500 := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hV, hH]
  have hn : ¬ 7 ∣ Nat.card (V ⋊[ψ] H) := by rw [hX]; decide
  exact ⟨hX, hn, fun x hx => hn (hx.trans (classSize_dvd_card x))⟩

end Huppert.Example43
end File196

/- Huppert.Example43Field -/
section File197
/-!
# Example 4.3 over the field with 125 elements

The complement is the actual semilinear group. Frobenius acts by squaring
on the cyclic group of order seven, written multiplicatively. We determine
the stabilizer and fixed points used in the class-size computation.
-/

noncomputable section
namespace Huppert.Example43

open SemilinearAction SemidirectProduct SemidirectPartition

scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev k := ZMod 5
abbrev E := GaloisField 5 3
abbrev A := E ≃ₐ[k] E
abbrev V := Multiplicative E
abbrev T := Multiplicative (ZMod 7)
abbrev H := GroupModel k E

instance : Finite H := Finite.of_equiv (Eˣ × A) (SemidirectProduct.equivProd).symm

def frob : A := FiniteField.frobeniusAlgEquivOfAlgebraic k E

theorem frob_order : orderOf frob = 3 :=
  (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k E).trans
    (GaloisField.finrank 5 (by decide))

theorem frob_generates (s : A) : s ∈ Subgroup.zpowers frob := by
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).2 s
  rw [← hn]
  exact Subgroup.npow_mem_zpowers frob n

theorem card_E : Nat.card E = 125 := GaloisField.card 5 3 (by decide)
theorem card_V : Nat.card V = 125 := (Nat.card_congr Multiplicative.toAdd).trans card_E
theorem card_T : Nat.card T = 7 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 7)

theorem card_H : Nat.card H = 124 * 3 := by
  have h : Nat.card A = 3 :=
    (IsGalois.card_aut_eq_finrank k E).trans (GaloisField.finrank 5 (by decide))
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_units, card_E, h]

def dbl : MulAut T :=
  AddEquiv.toMultiplicative
    (Units.mulLeftLinearEquiv (ZMod 7) (ZMod 7)
      (Units.mk0 (2 : ZMod 7) (by decide))).toAddEquiv

theorem dbl_apply (x : T) : (dbl x).toAdd = 2 * x.toAdd := rfl

theorem dbl_order : orderOf dbl ∣ orderOf frob := by
  rw [frob_order, orderOf_dvd_iff_pow_eq_one]
  ext x
  apply Multiplicative.toAdd.injective
  rw [pow_succ, sq, MulAut.mul_apply, MulAut.mul_apply, dbl_apply, dbl_apply,
    dbl_apply, ← mul_assoc, ← mul_assoc,
    show (2 : ZMod 7) * 2 * 2 = 1 by decide, one_mul, MulAut.one_apply]

def onT : A →* MulAut T := monoidHomOfForallMemZpowers frob_generates dbl_order

theorem onT_frob : onT frob = dbl :=
  monoidHomOfForallMemZpowers_apply_gen frob_generates dbl_order

def onV : H →* MulAut V where
  toFun h := AddEquiv.toMultiplicative (linearAction k E h).toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def action : H →* MulAut (V × T) where
  toFun h := (onV h).prodCongr (onT h.right)
  map_one' := by rw [map_one, one_right, map_one]; rfl
  map_mul' g h := by rw [map_mul, mul_right, map_mul]; rfl

abbrev G := (V × T) ⋊[action] H
abbrev X := V ⋊[onV] H
def a : H := inr frob
def w : V := Multiplicative.ofAdd 1
def g₀ : G := inl (w, (1 : T)) * inr a

theorem a_order : orderOf a = 3 := by
  unfold a
  rw [orderOf_injective inr inr_injective, frob_order]

theorem stabilizer_V : complementCentralizer onV w = Subgroup.zpowers a := by
  ext h
  rw [mem_complementCentralizer_iff]
  have hfix : onV h w = w ↔ h.left = 1 := by
    rw [← Multiplicative.toAdd.injective.eq_iff]
    change (h.left : E) * h.right 1 = 1 ↔ _
    rw [map_one, mul_one]
    exact ⟨fun he => Units.ext he, fun he => congrArg Units.val he⟩
  rw [hfix]
  constructor
  · intro h1
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (frob_generates h.right)
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
    unfold a
    rw [← map_zpow, hn]
    exact SemidirectProduct.ext h1.symm rfl
  · intro hh
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    unfold a
    rw [← map_zpow, left_inr]

theorem stabilizer : complementCentralizer action (w, 1) = Subgroup.zpowers a := by
  rw [← stabilizer_V]
  ext h
  rw [mem_complementCentralizer_iff, mem_complementCentralizer_iff]
  change (onV h w, onT h.right 1) = (w, 1) ↔ _
  rw [map_one, Prod.mk.injEq]
  exact and_iff_left rfl

theorem fixed_frob (v : E) :
    frob v = v ↔ v ∈ Set.range (algebraMap k E) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · intro h s
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).2 s
    have hp : ∀ i : ℕ, (frob ^ i) v = v := by
      intro i
      induction i with
      | zero => rw [pow_zero]; rfl
      | succ i hi =>
        rw [pow_succ]
        change (frob ^ i) (frob v) = v
        rw [h, hi]
    rw [← hn]
    exact hp n
  · exact fun h => h frob

theorem fixed_dbl (t : T) : dbl t = t ↔ t = 1 := by
  rw [← Multiplicative.toAdd.injective.eq_iff, dbl_apply, two_mul]
  change t.toAdd + t.toAdd = t.toAdd ↔ t = 1
  rw [add_eq_right]
  exact Multiplicative.toAdd.injective.eq_iff

theorem fixed_action (n : V × T) :
    action a n = n ↔ n.1.toAdd ∈ Set.range (algebraMap k E) ∧ n.2 = 1 := by
  change (onV a n.1, onT frob n.2) = (n.1, n.2) ↔ _
  rw [Prod.mk.injEq, onT_frob, fixed_dbl, ← fixed_frob]
  rw [← Multiplicative.toAdd.injective.eq_iff (a := onV a n.1)]
  change 1 * frob n.1.toAdd = n.1.toAdd ∧ n.2 = 1 ↔ _
  rw [one_mul]

theorem card_fixed : Nat.card {n : V × T // action a n = n} = 5 := by
  let e : k → {n : V × T // action a n = n} := fun u =>
    ⟨(Multiplicative.ofAdd (algebraMap k E u), 1), (fixed_action _).mpr ⟨⟨u,rfl⟩,rfl⟩⟩
  have hinj : Function.Injective e := by
    intro i j hij
    exact (algebraMap k E).injective
      (congrArg (fun z : {n : V × T // action a n = n} => z.val.1.toAdd) hij)
  have hsurj : Function.Surjective e := by
    intro n
    obtain ⟨⟨u, hu⟩, ht⟩ := (fixed_action n.val).mp n.property
    exact ⟨u, Subtype.ext (Prod.ext (congrArg Multiplicative.ofAdd hu) ht.symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩).symm).trans (Nat.card_zmod 5)

theorem classSize_g₀ : Nat.card (Subgroup.centralizer ({g₀} : Set G)) = 15 ∧
    classSize g₀ = 21700 ∧ 7 ∣ classSize g₀ := by
  exact classSize_wa action (w,1) a (by rw [Nat.card_prod, card_V, card_T])
    card_H a_order stabilizer card_fixed

theorem quotient_class :
    classSize (inl w : X) = 124 ∧ ({2, 3} : Finset ℕ) \ primeSupport (inl w : X) = {3} :=
  classSize_w onV w a card_H a_order stabilizer_V

theorem quotient_order : Nat.card X = 46500 ∧ ¬ 7 ∣ Nat.card X ∧
    ∀ x : X, ¬ 7 ∣ classSize x :=
  quotient_avoids_seven onV card_V card_H

/-- Forget the C₇ coordinate, keeping both the vector and its complement. -/
def projection : G →* X where
  toFun g := ⟨g.left.1, g.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem projection_surjective : Function.Surjective projection :=
  fun x => ⟨⟨(x.left, 1), x.right⟩, rfl⟩

theorem projection_ker (g : G) : g ∈ projection.ker ↔
    ∃ t : T, g = inl ((1 : V), t) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hv : g.left.1 = 1 := congrArg SemidirectProduct.left h
    have hh : g.right = 1 := congrArg SemidirectProduct.right h
    exact ⟨g.left.2, SemidirectProduct.ext (Prod.ext hv rfl) hh⟩
  · rintro ⟨t,rfl⟩
    rfl

def quotientEquiv : (G ⧸ projection.ker) ≃* X :=
  QuotientGroup.quotientKerEquivOfSurjective projection projection_surjective

/-- The extra prime occurs in the class of the specified lift, despite being
absent from the order of the quotient. -/
theorem example43 :
    Nat.card G = 325500 ∧ Nat.card (G ⧸ projection.ker) = 46500 ∧
    ¬ 7 ∣ Nat.card (G ⧸ projection.ker) ∧ classSize g₀ = 21700 ∧
    7 ∣ classSize g₀ ∧ ¬ 7 ∣ classSize (projection g₀) := by
  rw [Nat.card_congr quotientEquiv.toEquiv]
  refine ⟨?_, quotient_order.1, quotient_order.2.1, classSize_g₀.2.1,
    classSize_g₀.2.2, quotient_order.2.2 _⟩
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_prod,
    card_V, card_T, card_H]

end Huppert.Example43
end
end File197

/- Huppert.Example43Coset -/
section File198
/-!
# Example 4.3: the full coset

We work over the same field of order 125 as in the class computation.
Inside H every scalar outside the base field has class size three.
Its entire inverse image under G → H therefore has class size divisible
by three pointwise. Multiplying the scalar by a base-field unit preserves
this property, which gives the assertion on the entire K-coset.
-/

noncomputable section
namespace Huppert.Example43

open SemilinearAction SemidirectProduct SemidirectPartition

/-- Base-field units inside the larger unit group. -/
def B : Subgroup Eˣ := (Units.map (algebraMap k E).toMonoidHom).range

/-- The inverse image of the base-field scalars under G → H. -/
def K : Subgroup G := (B.map (inl : Eˣ →* H)).comap rightHom

theorem mem_B (u : Eˣ) : u ∈ B ↔ (u : E) ∈ Set.range (algebraMap k E) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val, rfl⟩
  · rintro ⟨v,hv⟩
    have hn : v ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hv
      exact u.ne_zero hv.symm
    exact ⟨Units.mk0 v hn, Units.ext hv⟩

theorem K_normal : K.Normal := by
  have hnormal : (B.map (inl : Eˣ →* H)).Normal := by
    constructor
    rintro _ ⟨b, hb, rfl⟩ y
    have hfix : unitAction k E y.right b = b := by
      apply Units.ext
      rw [unitAction_apply]
      obtain ⟨v,hv⟩ := (mem_B b).mp hb
      rw [← hv, y.right.commutes]
    have hc : y * inl b = inl b * y := by
      apply SemidirectProduct.ext
      · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, hfix]
        exact mul_comm _ _
      · simp only [mul_right, right_inl, one_mul, mul_one]
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨b, hb, rfl⟩
  exact hnormal.comap rightHom

theorem scalar_class (u : Eˣ) (hu : u ∉ B) : classSize (inl u : H) = 3 := by
  rw [classSize_inl_eq_index]
  have hA : Nat.card A = 3 :=
    (IsGalois.card_aut_eq_finrank k E).trans (GaloisField.finrank 5 (by decide))
  have hd := (complementCentralizer (unitAction k E) u).index_dvd_card
  rw [hA] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
  · have hf : frob ∈ complementCentralizer (unitAction k E) u :=
      (Subgroup.index_eq_one.mp h).symm ▸ Subgroup.mem_top _
    have hfixed := (mem_complementCentralizer_iff _ _ _).mp hf
    exact (hu ((mem_B u).mpr ((fixed_frob _).mp (congrArg Units.val hfixed)))).elim
  · exact h

/-- In H the centralizer of such a scalar is the whole scalar group. -/
theorem scalar_centralizer (u : Eˣ) (hu : u ∉ B) :
    Subgroup.centralizer ({inl u} : Set H) = (inl : Eˣ →* H).range := by
  have hA : Nat.card A = 3 :=
    (IsGalois.card_aut_eq_finrank k E).trans (GaloisField.finrank 5 (by decide))
  have hi := scalar_class u hu
  rw [classSize_inl_eq_index] at hi
  have hc := (complementCentralizer (unitAction k E) u).index_mul_card
  rw [hi, hA] at hc
  have hbot : complementCentralizer (unitAction k E) u = ⊥ :=
    Subgroup.card_eq_one.mp (by omega)
  rw [centralizer_inl_eq_comap, hbot, MonoidHom.comap_bot, range_inl_eq_ker_rightHom]

theorem three_dvd_of_scalar (g : G) (u : Eˣ) (hu : u ∉ B)
    (hg : g.right = inl u) : 3 ∣ classSize g := by
  have h := classSize_map_dvd (rightHom : G →* H) rightHom_surjective g
  change classSize g.right ∣ classSize g at h
  rwa [hg, scalar_class u hu] at h

/-- Every class on the same coset of K carries the missing prime. -/
theorem three_dvd_on_coset (u : Eˣ) (hu : u ∉ B) (g : G)
    (hg : (inr (inl u : H) : G)⁻¹ * g ∈ K) : 3 ∣ classSize g := by
  change rightHom ((inr (inl u : H) : G)⁻¹ * g) ∈ B.map (inl : Eˣ →* H) at hg
  rw [map_mul, map_inv] at hg
  obtain ⟨b, hb, he⟩ := hg
  change (inl b : H) = (inl u)⁻¹ * g.right at he
  have hub : u * b ∉ B := by
    intro hh
    exact hu (by simpa using B.mul_mem hh (B.inv_mem hb))
  apply three_dvd_of_scalar g (u * b) hub
  rw [map_mul, he, mul_inv_cancel_left]

/-- A nonidentity element of any subgroup of order 31 gives such a coset. -/
theorem example43_coset (U : Subgroup Eˣ) (hU : Nat.card U = 31)
    (u : Eˣ) (hu : u ∈ U) (hne : u ≠ 1) :
    ∀ g : G, (inr (inl u : H) : G)⁻¹ * g ∈ K → 3 ∣ classSize g := by
  apply three_dvd_on_coset u
  intro hb
  have hd : Nat.card B ∣ Nat.card kˣ :=
    Subgroup.card_range_dvd (Units.map (algebraMap k E).toMonoidHom)
  have hcard : Nat.card kˣ = 4 := by rw [Nat.card_units, Nat.card_zmod]
  rw [hcard] at hd
  have h31 := U.orderOf_dvd_natCard hu
  rw [hU] at h31
  exact hne (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 31 4) h31
      ((B.orderOf_dvd_natCard hb).trans hd)))

/-- The example supplies a nonidentity scalar of order 31 and the asserted
coset, with no additional hypotheses on the field or the group action. -/
theorem exists_example43_coset :
    K.Normal ∧ ∃ u : Eˣ, orderOf u = 31 ∧
      ∀ g : G, (inr (inl u : H) : G)⁻¹ * g ∈ K → 3 ∣ classSize g := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hd : 31 ∣ Nat.card Eˣ := by rw [Nat.card_units, card_E]; decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 31 hd
  have hne : u ≠ 1 := fun h => by rw [h, orderOf_one] at hu; contradiction
  exact ⟨K_normal, u, hu, example43_coset (Subgroup.zpowers u)
    ((Nat.card_zpowers u).trans hu) u (Subgroup.mem_zpowers u) hne⟩

end Huppert.Example43
end
end File198

/- Huppert.Example43Projection -/
section File199
/-!
# Example 4.3: the subgroup in the minimal quotient argument

Once the centralizer argument places D in V × T, the hypothesis D ∩ V = 1
makes projection onto T injective on D. The first projection is then
trivial because the two factors have coprime orders. This proves the
subgroup step independently of the construction of the ambient action.
-/

namespace Huppert.Example43

variable {V T : Type*} [Group V] [Group T]

/-- If D intersects V × 1 trivially, the second projection embeds D in T.
For coprime factor orders, D must itself lie in 1 × T. -/
theorem projection_of_coprime (D : Subgroup (V × T))
    (hD : D ⊓ (⊤ : Subgroup V).prod (⊥ : Subgroup T) = ⊥)
    (hcop : (Nat.card V).Coprime (Nat.card T)) :
    Function.Injective ((MonoidHom.snd V T).comp D.subtype) ∧
    Nat.card D ∣ Nat.card T ∧ D ≤ (⊥ : Subgroup V).prod (⊤ : Subgroup T) := by
  have hinj : Function.Injective ((MonoidHom.snd V T).comp D.subtype) := by
    apply (injective_iff_map_eq_one _).mpr
    intro d hd
    change d.val.2 = 1 at hd
    have hm : d.val ∈ D ⊓ (⊤ : Subgroup V).prod (⊥ : Subgroup T) :=
      ⟨d.property, Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr hd⟩⟩
    rw [hD] at hm
    exact Subtype.ext (Subgroup.mem_bot.mp hm)
  have hdvd : Nat.card D ∣ Nat.card T := Subgroup.card_dvd_of_injective _ hinj
  refine ⟨hinj, hdvd, ?_⟩
  intro x hx
  have hfst : orderOf x.1 ∣ Nat.card T :=
    (orderOf_map_dvd (MonoidHom.fst V T) x).trans ((D.orderOf_dvd_natCard hx).trans hdvd)
  have htriv : x.1 = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_natCard x.1) hfst)
  exact Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr htriv, Subgroup.mem_top _⟩

/-- The orders in Example 4.3 yield the divisibility by 7 and the inclusion
in the second factor without a separate Sylow uniqueness assumption. -/
theorem projection_125_7 (D : Subgroup (V × T))
    (hV : Nat.card V = 125) (hT : Nat.card T = 7)
    (hD : D ⊓ (⊤ : Subgroup V).prod (⊥ : Subgroup T) = ⊥) :
    Function.Injective ((MonoidHom.snd V T).comp D.subtype) ∧
    Nat.card D ∣ 7 ∧ D ≤ (⊥ : Subgroup V).prod (⊤ : Subgroup T) := by
  have hcop : (Nat.card V).Coprime (Nat.card T) := by
    rw [hV, hT]
    decide
  obtain ⟨hinj, hdvd, hle⟩ := projection_of_coprime D hD hcop
  exact ⟨hinj, hT ▸ hdvd, hle⟩

end Huppert.Example43
end File199

/- Huppert.Example43Normal -/
section File200
/-!
# Example 4.3: normal subgroups avoiding the vector group

The nonzero translations form a single orbit under scalar conjugation.
Thus a normal subgroup which misses even one translation intersects the
translation subgroup trivially. Its elements then centralize the vector
group and have trivial semilinear component.
-/

noncomputable section
namespace Huppert.Example43

open SemidirectProduct SemilinearAction

def vector : V →* G := inl.comp (MonoidHom.inl V T)

theorem conj_vector (g : G) (v : V) :
    g * vector v * g⁻¹ = vector (onV g.right v) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change g.left * (onV g.right v, onT g.right.right 1) =
      (onV g.right v, 1) * action 1 g.left
    rw [map_one, map_one, MulAut.one_apply, mul_comm]
  · change g.right * 1 = 1 * g.right
    rw [one_mul, mul_one]

variable (D : Subgroup G) [hD : D.Normal]

theorem vector_trivial_of_not_le (hne : ¬ vector.range ≤ D)
    {v : V} (hv : vector v ∈ D) : v = 1 := by
  by_contra hv'
  apply hne
  rintro _ ⟨u, rfl⟩
  by_cases hu : u = 1
  · rw [hu, map_one]
    exact D.one_mem
  have hu0 : u.toAdd ≠ 0 := fun h => hu (Multiplicative.toAdd.injective h)
  have hv0 : v.toAdd ≠ 0 := fun h => hv' (Multiplicative.toAdd.injective h)
  let b := Units.mk0 (u.toAdd / v.toAdd) (div_ne_zero hu0 hv0)
  let g : G := inr (⟨b,1⟩ : H)
  have heq : onV g.right v = u := by
    apply Multiplicative.toAdd.injective
    exact div_mul_cancel₀ u.toAdd hv0
  have hc := hD.conj_mem _ hv g
  rw [conj_vector, heq] at hc
  exact hc

theorem right_eq_one_of_not_le (hne : ¬ vector.range ≤ D)
    {d : G} (hd : d ∈ D) : d.right = 1 := by
  have hfix (v : V) : onV d.right v = v := by
    have hc := D.mul_mem hd (hD.conj_mem _ (D.inv_mem hd) (vector v))
    rw [← mul_assoc, ← mul_assoc, conj_vector, ← map_inv, ← map_mul] at hc
    exact mul_inv_eq_one.mp (vector_trivial_of_not_le D hne hc)
  apply linearAction_injective k E
  rw [map_one]
  apply LinearEquiv.ext
  intro x
  exact congrArg Multiplicative.toAdd (hfix (Multiplicative.ofAdd x))

/-- The second branch of the minimal-quotient argument in Example 4.3.
The kernel here is exactly the cyclic factor of order seven, by
`projection_ker`. -/
theorem normal_le_projection_ker (hne : ¬ vector.range ≤ D) : D ≤ projection.ker := by
  let D₀ : Subgroup (V × T) := D.comap inl
  have hint : D₀ ⊓ (⊤ : Subgroup V).prod (⊥ : Subgroup T) = ⊥ := by
    apply bot_unique
    rintro ⟨v,t⟩ h
    have ht : t = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp h.2).2
    subst t
    exact Subgroup.mem_bot.mpr (Prod.ext (vector_trivial_of_not_le D hne
      (v := v) h.1) rfl)
  have hle := (projection_125_7 D₀ card_V card_T hint).2.2
  intro d hd
  have hr := right_eq_one_of_not_le D hne hd
  have hl : d.left ∈ D₀ := by
    apply Subgroup.mem_comap.mpr
    have heq : (inl d.left : G) = d := SemidirectProduct.ext rfl hr.symm
    exact heq.symm ▸ hd
  have hv : d.left.1 = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp (hle hl)).1
  exact (projection_ker d).mpr ⟨d.left.2, SemidirectProduct.ext (Prod.ext hv rfl) hr⟩

end Huppert.Example43
end
end File200

/- Huppert.Example43Minimal -/
section File201
/-!
# Example 4.3. Minimality of the quotient retaining 2 and 3

The two cases for a normal subgroup D are complementary. If D contains
all translations from V, then the base-field scalars become central and
the index of the center is odd. Otherwise D lies in the kernel of G → X.
-/

noncomputable section
namespace Huppert.Example43

open SemidirectProduct SemilinearAction

local instance finiteG : Finite G :=
  Finite.of_equiv ((V × T) × H) SemidirectProduct.equivProd.symm
local instance finiteX : Finite X :=
  Finite.of_equiv (V × H) SemidirectProduct.equivProd.symm
local instance : Fintype G := Fintype.ofFinite _
local instance : Fintype X := Fintype.ofFinite _
local instance quotFinite (D : Subgroup G) : Fintype (G ⧸ D) := Fintype.ofFinite _

def baseUnits : kˣ →* G :=
  inr.comp (inl.comp (Units.map (algebraMap k E).toMonoidHom) : kˣ →* H)

theorem baseIndex : baseUnits.range.index = 81375 := by
  have hi : Function.Injective baseUnits :=
    inr_injective.comp (inl_injective.comp (Units.map_injective (algebraMap k E).injective))
  have hc : Nat.card baseUnits.range = 4 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, Nat.card_units, Nat.card_zmod]
  have hm := baseUnits.range.index_mul_card
  rw [hc, example43.1] at hm
  omega

/-- The projection forgetting V identifies every pair needed to show
that base-field units commute with G modulo V. -/
def forgetV : G →* T ⋊[onT.comp (rightHom : H →* A)] H where
  toFun g := ⟨g.left.2, g.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem forgetV_ker_le : forgetV.ker ≤ vector.range := by
  intro g hg
  have he := MonoidHom.mem_ker.mp hg
  have ht : g.left.2 = 1 := congrArg SemidirectProduct.left he
  have hh : g.right = 1 := congrArg SemidirectProduct.right he
  exact ⟨g.left.1, SemidirectProduct.ext (Prod.ext rfl ht.symm) hh.symm⟩

theorem base_central_mod_vector (g : G) (b : kˣ) :
    forgetV (g * baseUnits b) = forgetV (baseUnits b * g) := by
  let c : Eˣ := Units.map (algebraMap k E).toMonoidHom b
  have hfix : unitAction k E g.right.right c = c :=
    Units.ext (g.right.right.commutes (b : k))
  apply SemidirectProduct.ext
  · change g.left.2 * onT g.right.right 1 = 1 * onT 1 g.left.2
    rw [map_one, map_one, MulAut.one_apply, mul_one, one_mul]
  · change g.right * inl c = inl c * g.right
    apply SemidirectProduct.ext
    · simp only [mul_left, left_inl, right_inl, hfix, map_one, MulAut.one_apply]
      exact mul_comm _ _
    · simp only [mul_right, right_inl, mul_one, one_mul]

theorem loses_two (D : Subgroup G) [D.Normal] (hd : vector.range ≤ D) :
    2 ∉ classPrimes (G ⧸ D) := by
  let f := QuotientGroup.mk' D
  have hle : baseUnits.range ≤ (Subgroup.center (G ⧸ D)).comap f := by
    rintro _ ⟨b,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D y
    change f g * f (baseUnits b) = f (baseUnits b) * f g
    rw [← map_mul, ← map_mul]
    apply QuotientGroup.eq.mpr
    exact hd (forgetV_ker_le ((forgetV.eq_iff).mp (base_central_mod_vector g b).symm))
  have hdiv := Subgroup.index_dvd_of_le hle
  rw [baseIndex, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)] at hdiv
  intro h
  exact (by decide : ¬ (2 : ℕ) ∣ 81375)
    (((mem_classPrimes_iff_dvd_center_index (by decide : Nat.Prime 2)).mp h).trans hdiv)

theorem retains_two_three : ({2, 3} : Finset ℕ) ⊆ classPrimes X := by
  have h₂ : 2 ∈ classPrimes X := by
    apply mem_classPrimes.mpr
    refine ⟨inl w, mem_primeSupport.mpr ⟨by decide, ?_⟩⟩
    rw [quotient_class.1]
    decide
  obtain ⟨_, u, hu, _⟩ := exists_example43_coset
  have hub : u ∉ B := by
    intro h
    have hd : orderOf u ∣ Nat.card kˣ :=
      (B.orderOf_dvd_natCard h).trans (Subgroup.card_range_dvd _)
    rw [hu, Nat.card_units, Nat.card_zmod] at hd
    exact (by decide : ¬ (31 : ℕ) ∣ 5 - 1) hd
  have h₃ : 3 ∈ classPrimes X := by
    apply mem_classPrimes.mpr
    let x : X := inr (inl u : H)
    refine ⟨x, mem_primeSupport.mpr ⟨by decide, ?_⟩⟩
    exact (dvd_of_eq (scalar_class u hub).symm).trans
      (classSize_map_dvd (rightHom : X →* H) rightHom_surjective x)
  exact Finset.insert_subset h₂ (Finset.singleton_subset_iff.mpr h₃)

/-- The specific quotient in the example satisfies the very same
minimality predicate as in Lemma 2.3. -/
theorem minimal_quotient : MinimalQuotient.IsMinimal ({2, 3} : Finset ℕ)
    (⟨projection.ker, inferInstance⟩ : MinimalQuotient.NormalKernel G) := by
  constructor
  · exact retains_two_three.trans
      (classPrimes_surjective_subset quotientEquiv.toMonoidHom quotientEquiv.surjective)
  · intro D hD
    have hn : ¬ vector.range ≤ D.subgroup :=
      fun h => loses_two D.subgroup h (hD (by simp))
    exact Subgroup.index_antitone (normal_le_projection_ker D.subgroup hn)

end Huppert.Example43
end
end File201

/- Huppert.ExampleF8 -/
section File202
/-!
# Section 2. A subgroup orbit need not divide the whole class size

Write the affine semilinear group with the two complements grouped together,
so that its elements are translations followed by a scalar and a field
automorphism. Conjugating a translation only sees the latter two factors.
-/

noncomputable section
namespace Huppert.ExampleF8

open SemilinearAction SemidirectProduct

abbrev K := ZMod 2
abbrev E := GaloisField 2 3
abbrev A := E ≃ₐ[K] E
abbrev H := GroupModel K E

theorem card_E : Nat.card E = 8 := GaloisField.card 2 3 (by decide)

theorem galois_orbit (v : E) (hv : v ≠ 0) (hv' : v ≠ 1) :
    (MulAction.orbit A v).ncard = 3 := by
  have hc : Nat.card A = 3 :=
    (IsGalois.card_aut_eq_finrank K E).trans (GaloisField.finrank 2 (by decide))
  rw [← MulAction.index_stabilizer]
  have hd := (MulAction.stabilizer A v).index_dvd_card
  rw [hc] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
  · have hf : FiniteField.frobeniusAlgEquivOfAlgebraic K E ∈ MulAction.stabilizer A v :=
      (Subgroup.index_eq_one.mp h).symm ▸ Subgroup.mem_top _
    change FiniteField.frobeniusAlgEquivOfAlgebraic K E v = v at hf
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hf
    have hsq : v ^ 2 = v := by simpa [K, ZMod.card] using hf
    exact (hv' (mul_left_cancel₀ hv (show v * v = v * 1 by rw [← sq, hsq, mul_one]))).elim
  · exact h

def action : H →* MulAut (Multiplicative E) where
  toFun g := AddEquiv.toMultiplicative (linearAction K E g).toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

abbrev G := Multiplicative E ⋊[action] H

def tr (v : E) : G := inl (Multiplicative.ofAdd v)

theorem tr_injective : Function.Injective tr := by
  intro u v h
  exact congrArg Multiplicative.toAdd (inl_injective h)

theorem conj_tr (g : G) (v : E) :
    g * tr v * g⁻¹ = tr (linearAction K E g.right v) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change g.left * action g.right (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (linearAction K E g.right v) * action 1 g.left
    rw [map_one, MulAut.one_apply, mul_comm]
    rfl
  · change g.right * 1 = 1 * g.right
    rw [one_mul, mul_one]

/-- Field automorphisms form a genuine subgroup of the same affine group. -/
def embed : A →* G := inr.comp (inr : A →* H)

theorem embed_injective : Function.Injective embed :=
  inr_injective.comp inr_injective

theorem subgroup_orbit (v : E) (hv : v ≠ 0) (hv' : v ≠ 1) :
    (Set.range (fun s : A => embed s * tr v * (embed s)⁻¹)).ncard = 3 := by
  have heq : Set.range (fun s : A => embed s * tr v * (embed s)⁻¹) =
      tr '' MulAction.orbit A v := by
    have h (s : A) : embed s * tr v * (embed s)⁻¹ = tr (s • v) := by
      rw [conj_tr, linearAction_apply]
      change tr (1 * s v) = tr (s v)
      rw [one_mul]
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s • v, ⟨s,rfl⟩, (h s).symm⟩
    · rintro ⟨_, ⟨s,rfl⟩, rfl⟩
      exact ⟨s,h s⟩
  rw [heq, Set.ncard_image_of_injective _ tr_injective, galois_orbit v hv hv']

theorem class_size (v : E) (hv : v ≠ 0) : classSize (tr v) = 7 := by
  have hc : MulAction.orbit (ConjAct G) (tr v) = tr '' ({0} : Set E)ᶜ := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      dsimp only
      rw [ConjAct.smul_def, conj_tr]
      exact ⟨_, (linearAction K E _).map_ne_zero_iff.mpr hv, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      change y ≠ 0 at hy
      let a : Eˣ := Units.mk0 (y / v) (div_ne_zero hy hv)
      let g : G := inr (⟨a,1⟩ : H)
      refine ⟨ConjAct.toConjAct g, ?_⟩
      dsimp only
      rw [ConjAct.toConjAct_smul, conj_tr]
      exact congrArg tr (div_mul_cancel₀ y hv)
  rw [classSize_eq_orbit_ncard, hc, Set.ncard_image_of_injective _ tr_injective,
    Set.ncard_compl, Set.ncard_singleton, card_E]

theorem counterexample : ∃ v : E, v ≠ 0 ∧ v ≠ 1 ∧
    (MulAction.orbit A v).ncard = 3 ∧ classSize (tr v) = 7 ∧
    ¬ (MulAction.orbit A v).ncard ∣ classSize (tr v) := by
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (s := ({0,1} : Set E)ᶜ) (by
    rw [Set.ncard_compl, card_E, Set.ncard_pair zero_ne_one]; decide)
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  have ha := galois_orbit v hv.1 hv.2
  have hg := class_size v hv.1
  exact ⟨v,hv.1,hv.2,ha,hg,by rw [ha,hg]; decide⟩

end Huppert.ExampleF8
end
end File202

/- Huppert.FiniteFieldResidueMultiplier -/
section File203
/-!
# The prime-modulus Galois multiplier

This specializes the actual cyclic Galois homomorphism to the prime modulus
selected earlier. Frobenius maps to the residue of the characteristic; its
range and kernel have the exact orders used in the semilinear proof.
-/

namespace Huppert.FiniteFieldResidueMultiplier

variable {r q ell v n0 : ℕ} [Fact r.Prime] [Fact ell.Prime]
variable (E : Type*) [Field E] [Finite E] [Algebra (ZMod r) E]

theorem exists_multiplier (hq : q.Prime)
    (hdegree : Module.finrank (ZMod r) E = q ^ v * n0)
    (horder : orderOf (r : ZMod ell) = q ^ v) (hcop : q.Coprime n0) :
    ∃ f : Gal(E/ZMod r) →* (ZMod ell)ˣ,
      (f (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod r) E) : ZMod ell) = r ∧
      Nat.card f.range = q ^ v ∧ Nat.card f.ker = n0 ∧
      (∀ P : Subgroup Gal(E/ZMod r), IsPGroup q P →
        Function.Injective (f.comp P.subtype) ∧ Nat.card (P.map f) = Nat.card P) ∧
      (∀ J : Subgroup Gal(E/ZMod r), (Nat.card J).Coprime q → J ≤ f.ker) := by
  let u : (ZMod ell)ˣ := ZMod.unitOfCoprime r
    (PrimeModuli.base_coprime_modulus hq (Fact.out : ell.Prime) horder)
  have huval : (u : ZMod ell) = r := ZMod.coe_unitOfCoprime _ _
  have huorder : orderOf u = q ^ v := by
    rw [← orderOf_units, huval]
    exact horder
  have hud : orderOf u ∣ Module.finrank (ZMod r) E := by
    rw [huorder, hdegree]
    exact dvd_mul_right _ _
  let f := FiniteFieldMultiplier.multiplier (ZMod r) E u hud
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FiniteFieldMultiplier.multiplier_frobenius]
    exact huval
  · exact (FiniteFieldMultiplier.multiplier_range_card (ZMod r) E u hud).trans huorder
  · exact FiniteFieldMultiplier.multiplier_kernel_card (ZMod r) E u hud hq hdegree huorder
  · intro P hP
    exact ⟨FiniteFieldMultiplier.multiplier_injective_on_pgroup
      (ZMod r) E u hud hq hdegree huorder hcop P hP,
      FiniteFieldMultiplier.multiplier_image_card_on_pgroup
      (ZMod r) E u hud hq hdegree huorder hcop P hP⟩
  · intro J hJ
    exact FiniteFieldMultiplier.coprime_subgroup_le_multiplier_kernel
      (ZMod r) E u hud huorder J hJ

end Huppert.FiniteFieldResidueMultiplier
end File203

/- Huppert.ProductFrobeniusTheorem -/
section File204
/-!
# A single entry point for all three parts of Lemma 4.1

The final theorem has the manuscript's hypotheses on the concrete cyclic
semidirect-product factors. Each conclusion is about the actual product
group, its elements, and its Hall subgroups. No normal-generation,
cross-prime-avoidance, centralizer, or Hall-conjugacy conclusion is supplied
as an extra premise.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

/-- The translation formulas for arbitrary elements in the translation
subgroups, rather than already chosen translation coordinates. -/
theorem translation_tuple_formulas {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (u : ∀ i, Factor (ell i) (q i) (a i) (phi i))
    (hu : ∀ i, u i ∈ (SemidirectProduct.inl : Multiplicative (ZMod (ell i)) →*
      Factor (ell i) (q i) (a i) (phi i)).range)
    (hne : ∀ i, u i ≠ 1) :
    orderOf u = Finset.univ.lcm ell ∧
    classSize u = ∏ i, q i ^ a i ∧
    (orderOf u).primeFactors = Finset.univ.image ell ∧
    primeSupport u = Finset.univ.image q := by
  let n (i : ι) : Multiplicative (ZMod (ell i)) := Classical.choose (hu i)
  have hn (i : ι) : (SemidirectProduct.inl (n i) : Factor (ell i) (q i) (a i) (phi i)) = u i :=
    Classical.choose_spec (hu i)
  have hnne (i : ι) : n i ≠ 1 := by
    intro hi
    apply hne i
    rw [← hn i, hi, map_one]
  have heq : translationVector phi n = u := funext hn
  simpa only [heq] using translation_vector_formulas ell q a hell hq ha phi hfaithful n hnne

/-- All three conclusions of the manuscript's product lemma. -/
theorem product_lemma {ι H : Type*} [Fintype ι] [Group H] [Finite H]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : ∀ i, H →* Factor (ell i) (q i) (a i) (phi i))
    (hsurjective : ∀ i, Function.Surjective (psi i)) :
    Function.Surjective (MonoidHom.pi psi) ∧
    (∀ u : ∀ i, Factor (ell i) (q i) (a i) (phi i),
      (∀ i, u i ∈ (SemidirectProduct.inl : Multiplicative (ZMod (ell i)) →*
        Factor (ell i) (q i) (a i) (phi i)).range) →
      (∀ i, u i ≠ 1) →
      (orderOf u).primeFactors = Finset.univ.image ell ∧
        primeSupport u = Finset.univ.image q) ∧
    (∀ B : Subgroup (∀ i, Factor (ell i) (q i) (a i) (phi i)),
      IsHallFor (Set.range q) B → IsCyclic B ∧
      ∀ c : B, Subgroup.zpowers c = ⊤ →
        Subgroup.normalClosure ({(c : ∀ i, Factor (ell i) (q i) (a i) (phi i))} :
          Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
        classSize (c : ∀ i, Factor (ell i) (q i) (a i) (phi i)) = ∏ i, ell i) := by
  refine ⟨product_epimorphism_surjective ell q a hell hq ha hqin hell_avoid
    phi hfaithful psi hsurjective, ?_, ?_⟩
  · intro u hu hne
    exact (translation_tuple_formulas ell q a hell hq ha phi hfaithful u hu hne).2.2
  · intro B hB
    exact hall_subgroup_and_generators ell q a hell hq ha hqin hell_avoid phi hfaithful B hB

end Huppert.ProductFrobenius
end File204

/- Huppert.SecondBoundFromSemidirect -/
section File205
/-! The sharper global bound from the actual semidirect and factor data. -/

namespace Huppert.SemidirectPartition

variable {G N H ι : Type*} [Group G] [Fintype G] [CommGroup N] [Finite N]
  [Group H] [Fintype H] [Fintype ι]

variable (hne : (classPrimes G).Nonempty)
  (act : H →* MulAut N)
  (theta : G →* (N ⋊[act] H)) (htheta : Function.Surjective theta)
  (w : N)
  (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
  (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
  (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
    MulAut (Multiplicative (ZMod (ell i))))
  (hfaithful : ∀ i, Function.Injective (phi i))
  (psi : ∀ i, H →* ProductFrobenius.Factor (ell i) (q i) (a i) (phi i))
  (hpsi : ∀ i, Function.Surjective (psi i))
  (hdis : Disjoint (Finset.univ.image q) (derivedPrimes H))
  (hbeta : ∀ i, q i ∉ primeSupport (SemidirectProduct.inl w : N ⋊[act] H))
  (havoid : ∀ i, ¬ q i ∣ Nat.card N)
  (hinitial : (classPrimes G \ (derivedPrimes G ∪ Finset.univ.image q)) ∪
    Finset.univ.image ell ⊆ primeSupport (SemidirectProduct.inl w : N ⋊[act] H))

include hne htheta hell hq ha hqin hfaithful hpsi hdis hbeta havoid hinitial in
/-- The sharper bound with all structural-partition and equality-exclusion
steps derived from actual semidirect and Frobenius quotient data. -/
theorem second_bound_of_semidirect_factors (hsigma : 2 ≤ sigma G) :
    rho G + 2 ≤ 3 * sigma G := by
  obtain ⟨x, g, halpha, hbetacoset, hcop⟩ :=
    exists_partition_data_of_semidirect_factors hne act theta htheta w ell q a hell hq ha hqin
      phi hfaithful psi hpsi hdis hbeta havoid hinitial
  exact second_bound_of_structural_partition hne (factorQuotient act theta psi).ker x g
    (Finset.univ.image q) halpha hbetacoset hcop hsigma

end Huppert.SemidirectPartition
end File205

/- Huppert.Manuscript -/
section File206
/-!
# Numbered results of the paper

Theorems 1.1 and 1.2 appear at the end, in dependency order.
Each result lists the literature hypotheses it uses. Four lemmas are
aliases of more general statements proved in the corresponding modules.
-/

namespace Huppert.Paper

open LinearClassification
universe u v

section Preliminaries
variable {G : Type u} [Group G] [Fintype G]

/-- Lemma 2.1. Both parts refer to the same coset. The distribution in
the second part is chosen before any individual prime. -/
theorem lemma_2_1 (K : Subgroup G) [K.Normal] (x : G)
    (r : ℕ) (hr : r.Prime)
    (hindex : ∀ p ∈ cosetGamma K, r ≤ sylowNormalizerIndex p K) :
    (∀ p ∈ cosetGamma K,
      (Distribution.uniform : Distribution (CosetSample K x)).event
        (fun g => p ∣ classSize g.val) ≥ 1 - 1 / (sylowNormalizerIndex p K : ℝ) ∧
      1 - 1 / (sylowNormalizerIndex p K : ℝ) ≥ 1 - 1 / (r : ℝ)) ∧
    ((orderOf (QuotientGroup.mk' K x)).Coprime r →
      ∃ ν : Distribution (CosetSample K x), ∀ p ∈ cosetGamma K,
        ν.event (fun g => p ∣ classSize g.val) > 1 - 1 / (r : ℝ)) := by
  refine ⟨?_, coset_lemma_strict K x r hr hindex⟩
  intro p hp
  exact ⟨(coset_lemma_uniform K x r hr hindex p hp).1,
    normalizer_weight_ge_of_index_ge p r hr.pos (hindex p hp)⟩

/-- Corollary 2.2, including the bound on the number of derived primes. -/
theorem corollary_2_2 :
    (∀ η : Finset ℕ, η.Nonempty → η ⊆ derivedPrimes G →
      ∃ x : G, (η.card : ℝ) / 2 < ((primeSupport x ∩ η).card : ℝ)) ∧
    (¬ IsMulCommutative G → (derivedPrimes G).card ≤ 2 * sigma G - 1) :=
  ⟨exists_class_meeting_derived_subset_gt_half, derivedPrimes_card_bound_sub_of_nonabelian⟩

/-- Lemma 2.3. Minimality includes retention of all the primes in τ.
The statement also works when τ is empty. -/
theorem lemma_2_3 [IsSolvable G] {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (htau : tau ⊆ classPrimes G \ derivedPrimes G)
    (hN : MinimalQuotient.IsMinimal tau N) :
    let X := G ⧸ N.subgroup
    fitting X = socle X ∧
    (∀ q ∈ tau, ¬ q ∣ Nat.card (socle X)) ∧
    ∃ H : Subgroup X,
      (socle X).IsComplement' H ∧
      Function.Injective (ComplementReduction.complementAction (socle X) H) ∧
      Nonempty ((socle X) ⋊[ComplementReduction.complementAction (socle X) H] H ≃* X) ∧
      (∃ s : Finset (Subgroup (socle X)),
        (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧
        s.SupIndep id ∧ s.sup id = ⊤ ∧
        Nonempty (((i : s) → (i : Subgroup (socle X))) ≃* socle X)) ∧
      (∃ (Y : Subgroup H) (hY : Y.Normal), letI : Y.Normal := hY
        IsMulCommutative (H ⧸ Y) ∧
        (∀ q ∈ tau, ¬ q ∣ Nat.card Y) ∧
        (∀ q : ℕ, q.Prime → q ∣ Y.index → q ∈ tau)) ∧
      (∀ D : Subgroup X, IsMinimalNormal D →
        ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
          orderOf z = b ∧ z ∈ Subgroup.center H ∧
          D ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥ ∧
          ∀ E : Subgroup X, IsMinimalNormal E → E ≠ D →
            E ⊓ Subgroup.centralizer ({(z : X)} : Set X) = E) := by
  apply MinimalStructure.minimal_lemma hN
  exact Finset.disjoint_left.mpr (fun _ hp hd => (Finset.mem_sdiff.mp (htau hp)).2 hd)

end Preliminaries

-- Lemma 2.4. The two cited coloring results are explicit arguments.
alias lemma_2_4 := Coloring.coloring_lemma

/-- Proposition 3.1. There is one w for all q. The exceptional conclusion
is an isomorphism out of an actual quotient H / N. No faithfulness of the
given representation on the individual irreducible summand is assumed. -/
theorem proposition_3_1 (hLit : FourLiteratureInputs.{u,v})
    {H : Type u} [Group H] [Fintype H] [IsSolvable H]
    {W : Type v} [AddCommGroup W] [Finite W] [Nontrivial W]
    (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
    (ρ : Representation (ZMod r) H W) [Representation.IsIrreducible ρ]
    (τ : Set ℕ) (hτ : ∀ p ∈ τ, p.Prime) (hr : r ∉ τ)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hY : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hi : ∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ τ)
    (z : H) (b : ℕ) (hb : b.Prime) (hbt : b ∈ τ) (hz : orderOf z = b)
    (hc : z ∈ Subgroup.center H) (hfix : ∀ w : W, ρ z w = w → w = 0) :
    ∃ w : W, w ≠ 0 ∧ ∀ q ∈ τ,
      (∃ Q : Sylow q H, ∃ h ∈ Q, ∃ v : W, ρ h v ≠ v) →
      ¬ q ∣ (vectorStabilizer ρ w).index →
      Odd q ∧ ∃ ℓ a : ℕ, ℓ.Prime ∧ 1 ≤ a ∧ ℓ ∣ (vectorStabilizer ρ w).index ∧
        ∃ φ : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ℓ)),
          Function.Injective φ ∧ ∃ (N : Subgroup H) (hN : N.Normal), letI := hN
            Nonempty ((H ⧸ N) ≃* ProductFrobenius.Factor ℓ q a φ) := by
  obtain ⟨w, hw, h⟩ := linearInput_of_four_literature hLit H W r ρ τ hτ hr
    Y hY hi z b hb hbt hz hc hfix
  refine ⟨w, hw, ?_⟩
  rintro q hq ⟨Q, hQ⟩ hmiss
  obtain ⟨F, hdvd⟩ := h q hq Q hQ hmiss
  exact ⟨F.q_odd, F.ell, F.a, F.ell_prime, F.a_pos, hdvd, F.phi, F.phi_injective,
    F.psi.ker, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective F.psi F.psi_surjective⟩⟩

-- Lemma 3.2 also holds without requiring r ≠ q.
alias lemma_3_2 := PrimeSelection.manuscript_prime_selection
-- Lemma 3.3 uses a genuine internal direct sum and extends the multiplier.
alias lemma_3_3 := BlockCoordinates.affine_block_lemma_of_internal
-- Lemma 4.1 includes all three assertions and permits repeated values of ℓ.
alias lemma_4_1 := ProductFrobenius.product_lemma

section Main
variable {G : Type u} [Group G] [Fintype G]

/-- Proposition 4.2. The prime set of K' minus the prime divisors of
[G : K] is gamma. We choose the coset before quantifying over its elements. -/
theorem proposition_4_2 [IsSolvable G] (hLit : FourLiteratureInputs.{u,u})
    (hG : ¬ IsMulCommutative G) :
    ∃ (K : Subgroup G) (hK : K.Normal), letI : K.Normal := hK
      ∃ (x g₀ : G) (β : Finset ℕ),
        β ⊆ classPrimes G \ derivedPrimes G ∧
        (orderOf (QuotientGroup.mk' K x)).Coprime
          (leastClassPrime G (classPrimes_nonempty_of_nonabelian hG)) ∧
        (classPrimes G \ (β ∪ cosetGamma K)) ⊆ primeSupport g₀ ∧
        (∀ g : G, x⁻¹ * g ∈ K → β ⊆ primeSupport g) := by
  obtain ⟨K,hK,x,g₀,β,hsub,hα,hβ,hcop⟩ :=
    exists_partition_of_four_literature hLit (classPrimes_nonempty_of_nonabelian hG)
  exact ⟨K,hK,x,g₀,β,hsub,hcop,hα,fun g hg => hβ ⟨g,hg⟩⟩

/-- Theorem 1.2. Apply Proposition 4.2, then use the explicit minimum
in Huppert.explicit_mixture. The same μ proves the bound for every weight. -/
theorem theorem_1_2 [IsSolvable G] (hLit : FourLiteratureInputs.{u,u})
    (hG : ¬ IsMulCommutative G) :
    let p₀ : ℝ := leastClassPrime G (classPrimes_nonempty_of_nonabelian hG)
    ∃ μ : Distribution G,
      (∀ p : PrimeIndex G, (p₀ - 1) / (2 * p₀ - 1) < μ.event (primeEvent p)) ∧
      (∀ w : PrimeIndex G → ℝ, (∀ p, 0 ≤ w p) → (∃ p, 0 < w p) →
        (∑ p, w p) < ((2 * p₀ - 1) / (p₀ - 1)) * maxWeightedScore w) := by
  intro p₀
  have hne := classPrimes_nonempty_of_nonabelian hG
  obtain ⟨K,hK,x,g₀,β,_,hcop,hα,hβ⟩ := proposition_4_2 hLit hG
  letI : K.Normal := hK
  obtain ⟨μ,hμ⟩ := exists_weighted_distribution_of_partition hne K x g₀ β hα
    (fun g => hβ g.val g.property) hcop
  refine ⟨μ, hμ, ?_⟩
  intro w hw hpos
  have hp : 2 ≤ p₀ := Nat.ofNat_le_cast.mpr (two_le_leastClassPrime hne)
  have hc : 0 < (p₀ - 1) / (2 * p₀ - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨y,hy⟩ := μ.exists_weighted_witness_div (primeEvent (G := G)) w _ hc hμ hw hpos
  calc
    (∑ p, w p) < Distribution.score primeEvent w y / ((p₀ - 1) / (2 * p₀ - 1)) := hy
    _ = ((2 * p₀ - 1) / (p₀ - 1)) * Distribution.score primeEvent w y := by
      rw [div_div_eq_mul_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (score_le_maxWeightedScore w y)
      (div_nonneg (by linarith) (by linarith))

/-- The maximum score for the constant weight 1 is exactly σ(G). -/
theorem unit_weight_max :
    maxWeightedScore (G := G) (fun _ => 1) = (sigma G : ℝ) := by
  obtain ⟨x,hx⟩ := exists_score_eq_maxWeightedScore (G := G) (fun _ => 1)
  obtain ⟨y,hy⟩ := exists_primeSupport_card_eq_sigma (G := G)
  apply le_antisymm
  · rw [← hx, score_one_eq_primeSupport_card]
    exact Nat.cast_le.mpr (primeSupport_card_le_sigma x)
  · have h := score_le_maxWeightedScore (fun _ => 1) y
    rwa [score_one_eq_primeSupport_card, hy] at h

/-- The strict least-prime estimate displayed immediately after Theorem 1.2. -/
theorem unit_weight_bound [IsSolvable G] (hLit : FourLiteratureInputs.{u,u})
    (hG : ¬ IsMulCommutative G) :
    let p₀ : ℝ := leastClassPrime G (classPrimes_nonempty_of_nonabelian hG)
    (rho G : ℝ) < (2 * p₀ - 1) / (p₀ - 1) * sigma G ∧
      (2 * p₀ - 1) / (p₀ - 1) * sigma G ≤ 3 * (sigma G : ℝ) := by
  intro p₀
  have hne := classPrimes_nonempty_of_nonabelian hG
  obtain ⟨_, _, h⟩ := theorem_1_2 hLit hG
  have hp : 2 ≤ p₀ := Nat.ofNat_le_cast.mpr (two_le_leastClassPrime hne)
  have h₁ := h (fun _ => 1) (fun _ => zero_le_one) ⟨⟨_, hne.choose_spec⟩, zero_lt_one⟩
  rw [sum_one_primeIndex, unit_weight_max] at h₁
  exact ⟨h₁, mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by linarith : 0 < p₀ - 1)).mpr (by linarith)) (Nat.cast_nonneg _)⟩

/-- Theorem 1.1. Unit weights give the first assertion. The partition
equality case is ruled out by the normalizer graph and the quotient argument. -/
theorem theorem_1_1 [IsSolvable G] (hLit : FourLiteratureInputs.{u,u})
    (hG : ¬ IsMulCommutative G) :
    rho G ≤ 3 * sigma G - 1 ∧ (2 ≤ sigma G → rho G ≤ 3 * sigma G - 2) := by
  obtain ⟨h₁,h₂⟩ := unit_weight_bound hLit hG
  have hstrict : rho G < 3 * sigma G := by exact_mod_cast h₁.trans_le h₂
  refine ⟨Arithmetic.first_bound_sub (Arithmetic.first_bound_of_strict hstrict), ?_⟩
  intro hs
  obtain ⟨K,hK,x,g₀,β,_,hcop,hα,hβ⟩ := proposition_4_2 hLit hG
  letI : K.Normal := hK
  apply Arithmetic.sharp_bound_sub
  apply Arithmetic.sharp_bound_of_no_boundary (Arithmetic.first_bound_of_strict hstrict)
  intro heq
  obtain ⟨ht,hd⟩ := boundary_cardinalities_of_structural_partition
    (classPrimes_nonempty_of_nonabelian hG) K x g₀ β hα
    (fun g => hβ g.val g.property) hcop hs heq
  exact normalizer_graph_extremal_cardinalities_impossible
    (classPrimes G \ derivedPrimes G) Finset.sdiff_subset Finset.sdiff_disjoint ht hs hd

end Main
end Huppert.Paper
end File206

#print axioms Huppert.Paper.proposition_3_1
#print axioms Huppert.Paper.proposition_4_2
#print axioms Huppert.Paper.theorem_1_2
#print axioms Huppert.Paper.theorem_1_1
