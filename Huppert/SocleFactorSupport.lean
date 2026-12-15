import Huppert.SocleFactorEquivariance
import Huppert.CosetLemma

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
