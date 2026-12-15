import Huppert.AffineSum
import Mathlib.GroupTheory.Index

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
