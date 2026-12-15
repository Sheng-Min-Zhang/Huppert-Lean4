import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.Pretransitive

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
