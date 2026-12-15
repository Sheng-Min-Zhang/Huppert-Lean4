import Huppert.CoprimeActionSylow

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
