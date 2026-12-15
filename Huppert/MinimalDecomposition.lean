import Huppert.SocleFitting
import Huppert.SocleDirectProduct
import Huppert.MinimalFixedPoints

/-!
# The actual decomposition of the selected minimal quotient

This theorem assembles the proved Fitting identification, independent
minimal normal factors, faithful complement, prime exclusion, and the
central prime-order elements with the required fixed subgroups.
The normal Hall subgroup of the complement is not asserted here.
-/

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G] [IsSolvable G]

/-- Structural data proved for the minimal quotient, including actual
semidirect/direct-product equivalences and all central elements. -/
theorem decomposition {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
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
      (∀ D : Subgroup X, IsMinimalNormal D →
        ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
          orderOf z = b ∧ z ∈ Subgroup.center H ∧
          D ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥ ∧
          ∀ E : Subgroup X, IsMinimalNormal E → E ≠ D →
            E ⊓ Subgroup.centralizer ({(z : X)} : Set X) = E) := by
  classical
  letI : Fintype (G ⧸ N.subgroup) := Fintype.ofFinite _
  let X := G ⧸ N.subgroup
  have hf : frattini X = ⊥ := frattini_eq_bot hN hdis
  refine ⟨fitting_eq_socle hf, ?_, ?_⟩
  · intro q hq
    exact not_dvd_card_socle hN hdis (prime_of_mem_classPrimes (hN.1 hq)) hq
  · obtain ⟨H, hcomp, hfaithful, hequiv⟩ := exists_faithful_socle_complement hf
    refine ⟨H, hcomp, hfaithful, hequiv, exists_socle_directProduct (G := X), ?_⟩
    intro D hD
    exact exists_central_prime_order_element_fixedPointFree hN hdis H hcomp D hD

end Huppert.MinimalStructure
