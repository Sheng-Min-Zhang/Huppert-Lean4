import Huppert.LiuYangExceptionalCenters
import Huppert.QuaternionSymbolicHom
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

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
