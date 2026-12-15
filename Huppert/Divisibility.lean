import Huppert.GroupDefinitions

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
