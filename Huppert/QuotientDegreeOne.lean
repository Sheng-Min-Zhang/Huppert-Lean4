import Huppert.QuotientEqualityExclusion
import Huppert.CoprimeActionUniqueNeighbor

/-!
# A degree-one vertex excludes the extremal derived-prime equality

This joins the actual Hall-complement and commutator construction to the
quotient argument. The normal p-subgroup and the noncentral element with
central quotient image are derived here from the unique-neighbour input.
-/

namespace Huppert.CoprimeAction

variable {G : Type*} [Group G] [Fintype G] {p q : ℕ}

/-- The actual unique-neighbour configuration contradicts the extremal
derived-prime equality when sigma is at least two. -/
theorem derivedPrimes_extremal_eq_impossible_of_unique_neighbor
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (A : Subgroup G) [IsMulCommutative A]
    (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) (hp : p.Prime)
    (hunique : ∀ r ∈ derivedPrimes G, q ∣ sylowNormalizerIndex r G → r = p)
    (hsigma : 2 ≤ sigma G) :
    (derivedPrimes G).card + 1 ≠ 2 * sigma G := by
  let N := normalHallSubgroup (G := G) tau hprime
  let M : Subgroup G := ⁅N, (Q : Subgroup G)⁆
  have hdata := normalHall_commutator_data_of_unique_neighbor
    tau hprime hdis hqtau A hcomp Q hQA hqclass hp hunique
  change M.Normal ∧ M ≠ ⊥ ∧ IsPGroup p M ∧
    (∃ a ∈ (Q : Subgroup G), a ∉ Subgroup.centralizer (M : Set G)) at hdata
  letI : M.Normal := hdata.1
  obtain ⟨a, haQ, hanontrivial⟩ := hdata.2.2.2
  have hQcenter : (Q : Subgroup G).map (QuotientGroup.mk' M) ≤
      Subgroup.center (G ⧸ M) :=
    quotient_map_le_center_of_commutator_le N A (Q : Subgroup G) M
      hcomp.sup_eq_top hQA le_rfl
  have hacentral : QuotientGroup.mk' M a ∈ Subgroup.center (G ⧸ M) :=
    hQcenter (Subgroup.mem_map_of_mem (QuotientGroup.mk' M) haQ)
  exact derivedPrimes_extremal_eq_impossible_of_normal_p_kernel hp M hdata.2.2.1
    a hacentral hanontrivial hsigma

end Huppert.CoprimeAction
