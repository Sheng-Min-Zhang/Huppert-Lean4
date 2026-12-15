import Huppert.SemidirectPartitionCentralizer
import Huppert.CommutingProductSupport
import Huppert.ProductHallGenerator
import Huppert.MinimalLemma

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
