import Huppert.MinimalFixedPoints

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
