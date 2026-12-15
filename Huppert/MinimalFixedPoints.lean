import Huppert.MinimalCentralElements
import Huppert.ConjugationRepresentation

/-!
# Fixed-point-free action on the selected factor

For a central element of a complement, the fixed subgroup in an abelian
minimal normal factor is normal in the whole group. Minimal normality and
the previously proved nontrivial action force that fixed subgroup to be
trivial. The statement is expressed using actual ambient centralizers.
-/

namespace Huppert.IsMinimalNormal

variable {G : Type*} [Group G] {D : Subgroup G}

/-- A central element of a supplement makes its fixed subgroup in D normal
in the whole group, when an abelian subgroup containing D completes the
supplement to the whole group. -/
theorem inf_centralizer_normal (hD : Huppert.IsMinimalNormal D)
    (V H : Subgroup G) [IsMulCommutative V]
    (hDV : D ≤ V) (hVH : V ⊔ H = ⊤)
    (z : H) (hz : z ∈ Subgroup.center H) :
    (D ⊓ Subgroup.centralizer ({(z : G)} : Set G)).Normal := by
  let C := D ⊓ Subgroup.centralizer ({(z : G)} : Set G)
  have hHC : H ≤ Subgroup.centralizer ({(z : G)} : Set G) := by
    intro h hh
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨h, hh⟩)
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hVH]
  apply sup_le
  · have hVC : V ≤ Subgroup.centralizer (C : Set G) := by
      intro v hv
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      exact setLike_mul_comm (hDV hx.1) hv
    exact hVC.trans (Subgroup.centralizer_le_normalizer _)
  · apply Subgroup.le_normalizer_iff.mpr
    intro h hh x hx
    refine ⟨hD.normal.conj_mem x hx.1 h, ?_⟩
    exact (Subgroup.centralizer ({(z : G)} : Set G)).mul_mem
      ((Subgroup.centralizer ({(z : G)} : Set G)).mul_mem (hHC hh) hx.2)
      ((Subgroup.centralizer ({(z : G)} : Set G)).inv_mem (hHC hh))

/-- A nontrivial action by a central complement element has no nonidentity
fixed point on the actual minimal normal subgroup. -/
theorem inf_centralizer_eq_bot (hD : Huppert.IsMinimalNormal D)
    (V H : Subgroup G) [IsMulCommutative V]
    (hDV : D ≤ V) (hVH : V ⊔ H = ⊤)
    (z : H) (hz : z ∈ Subgroup.center H)
    (hnontriv : (z : G) ∉ Subgroup.centralizer (D : Set G)) :
    D ⊓ Subgroup.centralizer ({(z : G)} : Set G) = ⊥ := by
  rcases hD.eq_bot_or_eq (D ⊓ Subgroup.centralizer ({(z : G)} : Set G))
    (hD.inf_centralizer_normal V H hDV hVH z hz) inf_le_left with hbot | hwhole
  · exact hbot
  · apply False.elim
    apply hnontriv
    apply (le_centralizer_singleton_iff_mem_centralizer D (z : G)).mp
    rw [← hwhole]
    exact inf_le_right

/-- The preceding ambient-centralizer statement in elementwise form. -/
theorem eq_one_of_commute_central_complement
    (hD : Huppert.IsMinimalNormal D)
    (V H : Subgroup G) [IsMulCommutative V]
    (hDV : D ≤ V) (hVH : V ⊔ H = ⊤)
    (z : H) (hz : z ∈ Subgroup.center H)
    (hnontriv : (z : G) ∉ Subgroup.centralizer (D : Set G))
    (d : D) (hd : Commute (d : G) (z : G)) : d = 1 := by
  have hmem : (d : G) ∈ D ⊓ Subgroup.centralizer ({(z : G)} : Set G) :=
    ⟨d.property, Subgroup.mem_centralizer_singleton_iff.mpr hd.eq⟩
  rw [hD.inf_centralizer_eq_bot V H hDV hVH z hz hnontriv] at hmem
  exact Subtype.ext (Subgroup.mem_bot.mp hmem)

end Huppert.IsMinimalNormal

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G] [IsSolvable G]

/-- The complete central-element conclusion for a minimal normal factor:
the chosen prime-order central element fixes only the identity in that
factor and fixes every element in each other minimal normal subgroup. -/
theorem exists_central_prime_order_element_fixedPointFree
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (H : Subgroup (G ⧸ N.subgroup))
    (hcomp : (socle (G ⧸ N.subgroup)).IsComplement' H)
    (D : Subgroup (G ⧸ N.subgroup)) (hD : IsMinimalNormal D) :
    ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
      orderOf z = b ∧ z ∈ Subgroup.center H ∧
      D ⊓ Subgroup.centralizer ({(z : G ⧸ N.subgroup)} : Set (G ⧸ N.subgroup)) = ⊥ ∧
      ∀ E : Subgroup (G ⧸ N.subgroup), IsMinimalNormal E → E ≠ D →
        E ⊓ Subgroup.centralizer ({(z : G ⧸ N.subgroup)} : Set (G ⧸ N.subgroup)) = E := by
  obtain ⟨b, hb, hbprime, z, hzorder, hzcenter, hzother, hznontriv⟩ :=
    exists_central_prime_order_element hN hdis H hcomp D hD
  refine ⟨b, hb, hbprime, z, hzorder, hzcenter, ?_, ?_⟩
  · exact hD.inf_centralizer_eq_bot (socle (G ⧸ N.subgroup)) H
      hD.le_socle hcomp.sup_eq_top z hzcenter hznontriv
  · intro E hE hne
    apply inf_eq_left.mpr
    exact (le_centralizer_singleton_iff_mem_centralizer E (z : G ⧸ N.subgroup)).mpr
      (hzother E hE hne)

end Huppert.MinimalStructure
