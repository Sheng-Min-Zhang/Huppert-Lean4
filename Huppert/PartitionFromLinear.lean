import Huppert.SocleLinearAssembly
import Huppert.MinimalLemma
import Huppert.PartitionFromSemidirect

/-!
# Proposition 4.2 from Proposition 3.1

We construct the required normal subgroup, coset, element and set of
primes. The proof uses Proposition 3.1 in the form `LinearInput`,
proved by `linearInput_of_four_literature` in `ClosedMainTheorems`.
-/

namespace Huppert

open scoped IsMulCommutative
open FactorCoordinates LinearClassification

universe u

variable {G : Type u} [Group G] [Fintype G] [IsSolvable G]

/-- Full concrete structural partition for a finite nonabelian solvable
group, with the exact manuscript linear proposition abstracted as an
interface. `ClosedMainTheorems` supplies that proof parameter. -/
theorem exists_partition_of_linear_input (hlinear : LinearInput.{u, u})
    (hne : (classPrimes G).Nonempty) :
    ∃ (K : Subgroup G) (hK : K.Normal), letI : K.Normal := hK
      ∃ (x g : G) (beta : Finset ℕ),
        beta ⊆ classPrimes G \ derivedPrimes G ∧
        classPrimes G \ (beta ∪ cosetGamma K) ⊆ primeSupport g ∧
        (∀ y : CosetSample K x, beta ⊆ primeSupport y.val) ∧
        (orderOf (QuotientGroup.mk' K x)).Coprime (leastClassPrime G hne) := by
  classical
  let tau := classPrimes G \ derivedPrimes G
  have htau : tau ⊆ classPrimes G := Finset.sdiff_subset
  have hdisTau : Disjoint tau (derivedPrimes G) := Finset.sdiff_disjoint
  have hprime : ∀ p ∈ tau, p.Prime := fun _ hp => prime_of_mem_classPrimes (htau hp)
  obtain ⟨N, hN⟩ := MinimalQuotient.exists_minimal tau htau
  let X := G ⧸ N.subgroup
  letI : Fintype X := Fintype.ofFinite _
  obtain ⟨_, havoid, H, hcomp, _, _, hfactors, hHall, hcentral⟩ :=
    MinimalStructure.minimal_lemma hN hdisTau
  letI : Fintype H := Fintype.ofFinite _
  obtain ⟨s, hmin, hind, hcover, _⟩ := hfactors
  obtain ⟨Y, hYnormal, hYrest⟩ := hHall
  letI : Y.Normal := hYnormal
  obtain ⟨hYcomm, hYcard, hYindex⟩ := hYrest
  letI : IsMulCommutative (H ⧸ Y) := hYcomm
  obtain ⟨v, hv⟩ := exists_socle_linear_tuple H s hmin hlinear hcomp
    (tau : Set ℕ) hprime havoid Y hYcard hYindex (by
      intro D hD
      obtain ⟨b, hbtau, hb, z, hz, hzc, hfix, _⟩ := hcentral D hD
      exact ⟨b, hbtau, hb, z, hz, hzc, hfix⟩)
  let act := ComplementReduction.complementAction (socle X) H
  let w : socle X := independentProductEquiv s hind hcover v
  let supp := primeSupport (SemidirectProduct.inl w : (socle X) ⋊[act] H)
  let beta : Finset ℕ := tau \ supp
  have hF : ∀ i : beta, ∃ F : FrobeniusData H i.val, F.ell ∈ supp := by
    intro i
    have hiTau : i.val ∈ tau := (Finset.mem_sdiff.mp i.property).1
    exact exists_frobenius_data_of_missing_socle_prime H s hmin hind hcover v
      hcomp (tau : Set ℕ) hprime hv hiTau (hN.1 hiTau)
      (havoid i.val hiTau) (Finset.mem_sdiff.mp i.property).2
  choose F hFsupp using hF
  let q : beta → ℕ := fun i => i.val
  let ell : beta → ℕ := fun i => (F i).ell
  let a : beta → ℕ := fun i => (F i).a
  let phi : ∀ i : beta, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))) := fun i => (F i).phi
  let psi : ∀ i : beta, H →* ProductFrobenius.Factor (ell i) (q i) (a i) (phi i) :=
    fun i => (F i).psi
  have hq : ∀ i : beta, (q i).Prime :=
    fun i => hprime i.val (Finset.mem_sdiff.mp i.property).1
  have hqin : Function.Injective q := Subtype.val_injective
  have himage : Finset.univ.image q = beta := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact i.property
    · intro hp
      exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
  have hdisH : Disjoint tau (derivedPrimes H) := by
    apply Finset.disjoint_left.mpr
    intro p hp hd
    exact Finset.disjoint_left.mp
      (MinimalQuotient.disjoint_derivedPrimes tau N hdisTau) hp
      (derivedPrimes_subgroup_subset H hd)
  have hdisBeta : Disjoint (Finset.univ.image q) (derivedPrimes H) := by
    rw [himage]
    exact Finset.disjoint_left.mpr (fun _ hp hd =>
      Finset.disjoint_left.mp hdisH (Finset.mem_sdiff.mp hp).1 hd)
  have hbeta : ∀ i : beta, q i ∉ supp :=
    fun i => (Finset.mem_sdiff.mp i.property).2
  have havoidBeta : ∀ i : beta, ¬ q i ∣ Nat.card (socle X) :=
    fun i => havoid i.val (Finset.mem_sdiff.mp i.property).1
  have hinitial :
      (classPrimes G \ (derivedPrimes G ∪ Finset.univ.image q)) ∪ Finset.univ.image ell ⊆
        supp := by
    intro p hp
    rcases Finset.mem_union.mp hp with hleft | hright
    · obtain ⟨hpclass, hpnot⟩ := Finset.mem_sdiff.mp hleft
      have hptau : p ∈ tau := Finset.mem_sdiff.mpr
        ⟨hpclass, fun hd => hpnot (Finset.mem_union_left _ hd)⟩
      by_contra hpsupp
      have hpbeta : p ∈ beta := Finset.mem_sdiff.mpr ⟨hptau, hpsupp⟩
      apply hpnot
      apply Finset.mem_union_right
      rwa [himage]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hright
      exact hFsupp i
  let e : (socle X) ⋊[act] H ≃* X := SemidirectProduct.mulEquivSubgroup hcomp
  let theta : G →* (socle X) ⋊[act] H := e.symm.toMonoidHom.comp (QuotientGroup.mk' N.subgroup)
  have htheta : Function.Surjective theta :=
    e.symm.surjective.comp (QuotientGroup.mk'_surjective N.subgroup)
  obtain ⟨x, g, halpha, hbetacoset, hcop⟩ :=
    SemidirectPartition.exists_partition_data_of_semidirect_factors hne act theta htheta w
      ell q a (fun i => (F i).ell_prime) hq (fun i => (F i).a_pos) hqin
      phi (fun i => (F i).phi_injective) psi (fun i => (F i).psi_surjective)
      hdisBeta hbeta havoidBeta hinitial
  refine ⟨(SemidirectPartition.factorQuotient act theta psi).ker, inferInstance,
    x, g, beta, Finset.sdiff_subset, ?_, ?_, hcop⟩
  · simpa only [himage] using halpha
  · simpa only [himage] using hbetacoset

end Huppert
