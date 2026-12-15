import Huppert.MinimalQuotient
import Huppert.NormalPSubgroup
import Huppert.CentralSylow
import Mathlib.GroupTheory.Frattini

/-!
# Initial structure of the selected minimal quotient

Loss of a class prime in a quotient centralizes the image of every Sylow
subgroup for that prime.  Its commutator with the whole original group is
therefore contained in the kernel, but is nontrivial if the prime occurs in
the original class sizes.  Together with exclusion of the derived primes,
Frattini's argument proves that the selected minimal quotient has trivial
Frattini subgroup.
-/

namespace Huppert.MinimalStructure

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {q : ℕ}

local instance quotientFintype (D : Subgroup G) : Fintype (G ⧸ D) :=
  Fintype.ofFinite _

/-- A Sylow subgroup for a prime missing from the class primes is central. -/
theorem sylow_le_center_of_not_mem_classPrimes (hq : q.Prime) (P : Sylow q G)
    (hnot : q ∉ classPrimes G) : (P : Subgroup G) ≤ Subgroup.center G := by
  apply sylow_le_center_of_no_class_divisibility hq P
  intro g hdiv
  exact hnot (mem_classPrimes.mpr ⟨g, mem_primeSupport.mpr ⟨hq, hdiv⟩⟩)

/-- A class prime cannot have a central Sylow subgroup. -/
theorem sylow_not_le_center_of_mem_classPrimes (hq : q.Prime) (P : Sylow q G)
    (hmem : q ∈ classPrimes G) : ¬(P : Subgroup G) ≤ Subgroup.center G := by
  intro hP
  have hnot := (not_dvd_index_iff_exists_sylow_le hq (Subgroup.center G)).mpr ⟨P, hP⟩
  exact hnot ((mem_classPrimes_iff_dvd_center_index hq).mp hmem)

/-- Occurrence as a class prime makes the Sylow commutator nontrivial. -/
theorem sylow_commutator_ne_bot (hq : q.Prime) (P : Sylow q G)
    (hmem : q ∈ classPrimes G) : ⁅(P : Subgroup G), (⊤ : Subgroup G)⁆ ≠ ⊥ := by
  intro hbot
  apply sylow_not_le_center_of_mem_classPrimes hq P hmem
  have hcentral := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hcentral

/-- When a normal quotient loses q from its class primes, the image of a
Sylow q-subgroup is central in the actual quotient group. -/
theorem sylow_image_le_center (hq : q.Prime) (P : Sylow q G)
    (D : Subgroup G) [D.Normal] (hnot : q ∉ classPrimes (G ⧸ D)) :
    (P : Subgroup G).map (QuotientGroup.mk' D) ≤ Subgroup.center (G ⧸ D) := by
  letI : Fact q.Prime := ⟨hq⟩
  exact sylow_le_center_of_not_mem_classPrimes hq
    (P.mapSurjective (QuotientGroup.mk'_surjective D)) hnot

/-- The Sylow commutator lies in the kernel of a quotient that loses q. -/
theorem sylow_commutator_le_of_quotient_loss (hq : q.Prime) (P : Sylow q G)
    (D : Subgroup G) [D.Normal] (hnot : q ∉ classPrimes (G ⧸ D)) :
    ⁅(P : Subgroup G), (⊤ : Subgroup G)⁆ ≤ D := by
  have hcentral := sylow_image_le_center hq P D hnot
  have hmap : (⁅(P : Subgroup G), (⊤ : Subgroup G)⁆).map
      (QuotientGroup.mk' D) = ⊥ := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _
      (QuotientGroup.mk'_surjective D)]
    apply Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
    simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hcentral
  intro x hx
  have hxmap : QuotientGroup.mk' D x ∈
      (⁅(P : Subgroup G), (⊤ : Subgroup G)⁆).map (QuotientGroup.mk' D) :=
    Subgroup.mem_map_of_mem _ hx
  rw [hmap] at hxmap
  exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hxmap)

omit [Fintype G] in
/-- A central image modulo a normal subgroup has a normal full preimage. -/
theorem sup_normal_of_image_le_center (D R : Subgroup G) [D.Normal]
    (hcentral : R.map (QuotientGroup.mk' D) ≤ Subgroup.center (G ⧸ D)) :
    (D ⊔ R).Normal := by
  have hnormal : (R.map (QuotientGroup.mk' D)).Normal := by
    constructor
    intro x hx g
    have hc := Subgroup.mem_center_iff.mp (hcentral hx) g
    simpa only [hc, mul_assoc, mul_inv_cancel, mul_one] using hx
  have hpre := hnormal.comap (QuotientGroup.mk' D)
  simpa only [QuotientGroup.comap_map_mk'] using hpre

/-- Every nontrivial normal subgroup of the minimal quotient contains a
nontrivial Sylow commutator for some prescribed prime. -/
theorem exists_nontrivial_sylow_commutator_le {tau : Finset ℕ}
    {N : MinimalQuotient.NormalKernel G} (hN : MinimalQuotient.IsMinimal tau N)
    (D : Subgroup (G ⧸ N.subgroup)) [D.Normal] (hD : D ≠ ⊥) :
    ∃ q ∈ tau, q.Prime ∧ ∀ P : Sylow q (G ⧸ N.subgroup),
      ⁅(P : Subgroup (G ⧸ N.subgroup)), (⊤ : Subgroup (G ⧸ N.subgroup))⁆ ≠ ⊥ ∧
        ⁅(P : Subgroup (G ⧸ N.subgroup)), (⊤ : Subgroup (G ⧸ N.subgroup))⁆ ≤ D := by
  obtain ⟨q, hq, hprime, hclass, hlost⟩ :=
    MinimalQuotient.exists_prime_lost_by_normal_quotient hN D hD
  refine ⟨q, hq, hprime, ?_⟩
  intro P
  exact ⟨sylow_commutator_ne_bot hprime P hclass,
    sylow_commutator_le_of_quotient_loss hprime P D hlost⟩

/-- Excluding the prescribed primes from the original derived subgroup
centralizes each normal q-subgroup of the selected quotient. -/
theorem normal_pSubgroup_le_center_in_quotient {tau : Finset ℕ}
    (N : MinimalQuotient.NormalKernel G)
    (hdis : Disjoint tau (derivedPrimes G)) (hq : q.Prime) (hqtau : q ∈ tau)
    (R : Subgroup (G ⧸ N.subgroup)) [R.Normal] (hR : IsPGroup q R) :
    R ≤ Subgroup.center (G ⧸ N.subgroup) := by
  apply normal_pSubgroup_le_center_of_not_mem_derivedPrimes hq R hR
  exact fun h => Finset.disjoint_left.mp
    (MinimalQuotient.disjoint_derivedPrimes tau N hdis) hqtau h

/-- The selected least-order quotient has trivial Frattini subgroup.
This follows from its proved prime-loss property, Frattini's argument, and
the centrality of normal prime-power subgroups outside the derived primes. -/
theorem frattini_eq_bot {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) :
    frattini (G ⧸ N.subgroup) = ⊥ := by
  classical
  let X := G ⧸ N.subgroup
  change frattini X = ⊥
  by_contra hfrat
  obtain ⟨q, hqtau, hq, hclass, hlost⟩ :=
    MinimalQuotient.exists_prime_lost_by_normal_quotient hN (frattini X) hfrat
  letI : Fact q.Prime := ⟨hq⟩
  let P : Sylow q X := chosenSylow q X
  have hcentral := sylow_image_le_center hq P (frattini X) hlost
  letI : (frattini X ⊔ (P : Subgroup X)).Normal :=
    sup_normal_of_image_le_center (frattini X) (P : Subgroup X) hcentral
  have hargument := Sylow.normalizer_sup_eq_top'
    (N := frattini X ⊔ (P : Subgroup X)) P le_sup_right
  have hPN : (P : Subgroup X) ≤ Subgroup.normalizer (P : Set X) :=
    Subgroup.le_normalizer
  have hsup : Subgroup.normalizer (P : Set X) ⊔ frattini X = ⊤ := by
    rw [sup_comm (frattini X) (P : Subgroup X), ← sup_assoc] at hargument
    rw [sup_eq_left.mpr hPN] at hargument
    exact hargument
  have hnormalizer := frattini_nongenerating hsup
  letI : (P : Subgroup X).Normal := Subgroup.normalizer_eq_top_iff.mp hnormalizer
  have hP := normal_pSubgroup_le_center_in_quotient N hdis hq hqtau
    (P : Subgroup X) P.isPGroup'
  exact sylow_not_le_center_of_mem_classPrimes hq P hclass hP

end

end Huppert.MinimalStructure
