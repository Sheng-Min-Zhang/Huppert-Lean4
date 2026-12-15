import Huppert.SocleFactors
import Mathlib.GroupTheory.NoncommPiCoprod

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
