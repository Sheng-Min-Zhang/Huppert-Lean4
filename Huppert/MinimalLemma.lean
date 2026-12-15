import Huppert.MinimalDecomposition
import Huppert.NormalHallComplement
import Huppert.MinimalNormalIrreducible
import Huppert.MinimalLinearFixedPoints

/-!
# The complete minimal-quotient lemma

All structural conclusions are obtained from the actual minimal quotient.
In particular the normal Hall complement is constructed in the chosen
complement, rather than passed as additional structure data.
-/

namespace Huppert

variable {G : Type*} [Group G] [Finite G]

/-- Derived-group primes of a subgroup are derived-group primes of the
ambient finite group. -/
theorem derivedPrimes_subgroup_subset (H : Subgroup G) :
    derivedPrimes H ⊆ derivedPrimes G := by
  intro p hp
  have hHpos : Nat.card (commutator H) ≠ 0 := (Nat.card_pos (α := commutator H)).ne'
  have hGpos : Nat.card (commutator G) ≠ 0 := (Nat.card_pos (α := commutator G)).ne'
  obtain ⟨hpp, hpd⟩ := (Nat.mem_primeFactors_of_ne_zero hHpos).mp hp
  have hle : ⁅H, H⁆ ≤ commutator G := Subgroup.commutator_mono le_top le_top
  have hcard := Subgroup.card_dvd_of_le hle
  rw [← H.map_subtype_commutator, Subgroup.card_subtype] at hcard
  exact (Nat.mem_primeFactors_of_ne_zero hGpos).mpr ⟨hpp, hpd.trans hcard⟩

end Huppert

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G] [IsSolvable G]

omit [IsSolvable G] in
/-- Every subgroup of the selected quotient has the required normal Hall
complement, with an abelian quotient. The application below takes the
faithful complement to the socle. -/
theorem exists_normalHall_in_subgroup
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) (H : Subgroup (G ⧸ N.subgroup)) :
    ∃ (Y : Subgroup H) (hY : Y.Normal), letI : Y.Normal := hY
      IsMulCommutative (H ⧸ Y) ∧
      (∀ q ∈ tau, ¬ q ∣ Nat.card Y) ∧
      (∀ q : ℕ, q.Prime → q ∣ Y.index → q ∈ tau) := by
  classical
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype (G ⧸ N.subgroup) := Fintype.ofFinite _
  have hprime : ∀ q ∈ tau, q.Prime := fun _ hq => prime_of_mem_classPrimes (hN.1 hq)
  have hdisX := MinimalQuotient.disjoint_derivedPrimes tau N hdis
  have hdisH : Disjoint tau (derivedPrimes H) :=
    Finset.disjoint_left.mpr (fun _ hp hh =>
      Finset.disjoint_left.mp hdisX hp (derivedPrimes_subgroup_subset H hh))
  refine ⟨normalHallSubgroup tau hprime, inferInstance,
    normalHallSubgroup_quotient_isMulCommutative tau hprime, ?_, ?_⟩
  · exact fun _ hq => not_dvd_card_normalHallSubgroup tau hprime hdisH hq
  · exact fun _ hq hd => prime_mem_of_dvd_normalHallSubgroup_index tau hprime hq hd

/-- All conclusions of the manuscript's minimal-quotient lemma. The finite
direct product uses the actual independent subgroups of the socle; their
ambient images are minimal normal subgroups of the selected quotient. -/
theorem minimal_lemma {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) :
    let X := G ⧸ N.subgroup
    fitting X = socle X ∧
    (∀ q ∈ tau, ¬ q ∣ Nat.card (socle X)) ∧
    ∃ H : Subgroup X,
      (socle X).IsComplement' H ∧
      Function.Injective (ComplementReduction.complementAction (socle X) H) ∧
      Nonempty ((socle X) ⋊[ComplementReduction.complementAction (socle X) H] H ≃* X) ∧
      (∃ s : Finset (Subgroup (socle X)),
        (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧
        s.SupIndep id ∧ s.sup id = ⊤ ∧
        Nonempty (((i : s) → (i : Subgroup (socle X))) ≃* socle X)) ∧
      (∃ (Y : Subgroup H) (hY : Y.Normal), letI : Y.Normal := hY
        IsMulCommutative (H ⧸ Y) ∧
        (∀ q ∈ tau, ¬ q ∣ Nat.card Y) ∧
        (∀ q : ℕ, q.Prime → q ∣ Y.index → q ∈ tau)) ∧
      (∀ D : Subgroup X, IsMinimalNormal D →
        ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
          orderOf z = b ∧ z ∈ Subgroup.center H ∧
          D ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥ ∧
          ∀ E : Subgroup X, IsMinimalNormal E → E ≠ D →
            E ⊓ Subgroup.centralizer ({(z : X)} : Set X) = E) := by
  obtain ⟨hfit, havoid, H, hcomp, hfaithful, hequiv, hfactors, hcentral⟩ :=
    decomposition hN hdis
  exact ⟨hfit, havoid, H, hcomp, hfaithful, hequiv, hfactors,
    exists_normalHall_in_subgroup hN hdis H, hcentral⟩

end Huppert.MinimalStructure
