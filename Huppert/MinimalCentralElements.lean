import Huppert.MinimalPrimeAvoidance
import Huppert.SocleComplement

/-!
# Central prime-order elements separating minimal normal factors

The prime lost on quotienting by a minimal normal factor yields a Sylow
subgroup inside the actual socle complement. Its commutators lie in that
factor. It is therefore central in the complement and centralizes every
other minimal normal subgroup. Cauchy's theorem selects a prime-order
element; faithfulness on the socle proves that its action on the selected
factor is nontrivial.
-/

namespace Huppert.MinimalCentralElements

variable {G : Type*} [Group G]

/-- If all commutators with P lie in D, and the commutators with K also
lie in K, disjointness of D and K makes P centralize K. -/
theorem le_centralizer_of_commutator_le_disjoint
    (P D K : Subgroup G)
    (hPD : ⁅P, (⊤ : Subgroup G)⁆ ≤ D)
    (hPK : ⁅P, K⁆ ≤ K) (hdis : Disjoint K D) :
    P ≤ Subgroup.centralizer (K : Set G) := by
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  apply le_bot_iff.mp
  have hD : ⁅P, K⁆ ≤ D :=
    (Subgroup.commutator_mono le_rfl le_top).trans hPD
  exact (le_inf hPK hD).trans (le_of_eq hdis.eq_bot)

/-- The preceding criterion for a second normal subgroup. -/
theorem le_centralizer_normal_of_commutator_le_disjoint
    (P D K : Subgroup G) [K.Normal]
    (hPD : ⁅P, (⊤ : Subgroup G)⁆ ≤ D) (hdis : Disjoint K D) :
    P ≤ Subgroup.centralizer (K : Set G) :=
  le_centralizer_of_commutator_le_disjoint P D K hPD
    (Subgroup.commutator_le_right P K) hdis

/-- A Sylow subgroup inside a complement becomes central in that complement
when its ambient commutators lie in a disjoint normal factor. -/
theorem le_centralizer_complement_of_commutator_le
    (P D V H : Subgroup G) (hcomp : V.IsComplement' H)
    (hPH : P ≤ H) (hDV : D ≤ V)
    (hPD : ⁅P, (⊤ : Subgroup G)⁆ ≤ D) :
    P ≤ Subgroup.centralizer (H : Set G) := by
  apply le_centralizer_of_commutator_le_disjoint P D H hPD
  · exact (Subgroup.commutator_le_sup P H).trans (sup_le hPH le_rfl)
  · exact hcomp.disjoint.symm.mono le_rfl hDV

end Huppert.MinimalCentralElements

namespace Huppert.MinimalStructure

noncomputable section

variable {G : Type*} [Group G] [Fintype G] [IsSolvable G]

local instance centralElementsQuotientFintype (D : Subgroup G) : Fintype (G ⧸ D) :=
  Fintype.ofFinite _

/-- For each actual minimal normal subgroup of the selected quotient, an
actual prime-order central element of its socle complement centralizes
every other minimal normal subgroup and acts nontrivially on this one. -/
theorem exists_central_prime_order_element
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (H : Subgroup (G ⧸ N.subgroup))
    (hcomp : (socle (G ⧸ N.subgroup)).IsComplement' H)
    (D : Subgroup (G ⧸ N.subgroup)) (hD : IsMinimalNormal D) :
    ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
      orderOf z = b ∧ z ∈ Subgroup.center H ∧
      (∀ E : Subgroup (G ⧸ N.subgroup), IsMinimalNormal E → E ≠ D →
        (z : G ⧸ N.subgroup) ∈ Subgroup.centralizer (E : Set (G ⧸ N.subgroup))) ∧
      (z : G ⧸ N.subgroup) ∉ Subgroup.centralizer (D : Set (G ⧸ N.subgroup)) := by
  classical
  let X := G ⧸ N.subgroup
  letI : D.Normal := hD.normal
  obtain ⟨b, hbtau, hb, hbclass, hblost⟩ :=
    MinimalQuotient.exists_prime_lost_by_normal_quotient hN D hD.ne_bot
  letI : Fact b.Prime := ⟨hb⟩
  have hbV : ¬ b ∣ Nat.card (socle X) := not_dvd_card_socle hN hdis hb hbtau
  have hbindex : ¬ b ∣ H.index := by
    rw [hcomp.index_eq_card]
    exact hbV
  obtain ⟨P, hPH⟩ := (not_dvd_index_iff_exists_sylow_le hb H).mp hbindex
  have hPD : ⁅(P : Subgroup X), (⊤ : Subgroup X)⁆ ≤ D :=
    sylow_commutator_le_of_quotient_loss hb P D hblost
  have hPHcent : (P : Subgroup X) ≤ Subgroup.centralizer (H : Set X) :=
    MinimalCentralElements.le_centralizer_complement_of_commutator_le
      (P : Subgroup X) D (socle X) H hcomp hPH hD.le_socle hPD
  have hother (E : Subgroup X) (hE : IsMinimalNormal E) (hne : E ≠ D) :
      (P : Subgroup X) ≤ Subgroup.centralizer (E : Set X) := by
    letI : E.Normal := hE.normal
    exact MinimalCentralElements.le_centralizer_normal_of_commutator_le_disjoint
      (P : Subgroup X) D E hPD (hE.disjoint_of_ne hD hne)
  have hbcard : b ∣ Nat.card X :=
    ((mem_classPrimes_iff_dvd_center_index hb).mp hbclass).trans
      (Subgroup.center X).index_dvd_card
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := P) b
    (P.dvd_card_of_dvd_card hbcard)
  let z : H := ⟨(u : X), hPH u.property⟩
  have hzorder : orderOf z = b := by
    calc
      orderOf z = orderOf (z : X) :=
        (orderOf_injective H.subtype H.subtype_injective z).symm
      _ = orderOf u :=
        orderOf_injective (P : Subgroup X).subtype (P : Subgroup X).subtype_injective u
      _ = b := hu
  have hzcenter : z ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro h
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp (hPHcent u.property) (h : X) h.property
  have hzother (E : Subgroup X) (hE : IsMinimalNormal E) (hne : E ≠ D) :
      (z : X) ∈ Subgroup.centralizer (E : Set X) := hother E hE hne u.property
  refine ⟨b, hbtau, hb, z, hzorder, hzcenter, hzother, ?_⟩
  intro hzD
  have hzV : (z : X) ∈ Subgroup.centralizer (socle X : Set X) := by
    apply (le_centralizer_singleton_iff_mem_centralizer (socle X) (z : X)).mp
    apply sSup_le
    intro E hE
    apply (le_centralizer_singleton_iff_mem_centralizer E (z : X)).mpr
    by_cases hED : E = D
    · simpa only [hED] using hzD
    · exact hzother E hE hED
  have hzbot : (z : X) ∈ (⊥ : Subgroup X) := by
    rw [← complement_inf_centralizer_eq_bot (socle X) H le_rfl hcomp]
    exact ⟨z.property, hzV⟩
  have hzone : z = 1 := Subtype.ext (Subgroup.mem_bot.mp hzbot)
  rw [hzone, orderOf_one] at hzorder
  exact hb.ne_one hzorder.symm

end

end Huppert.MinimalStructure
