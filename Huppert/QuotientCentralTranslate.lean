import Huppert.Divisibility
import Huppert.SylowCriterion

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
