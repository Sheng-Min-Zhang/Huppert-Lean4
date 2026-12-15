import Huppert.MinimalStructure
import Huppert.CenterFrattini

/-! The selected minimal quotient has trivial center. -/

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G]

/-- The least quotient retaining the prescribed class primes is centerless
when those primes avoid the original derived group. The central Frattini
lemma replaces the element-order calculation in the manuscript. -/
theorem center_eq_bot {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G)) :
    Subgroup.center (G ⧸ N.subgroup) = ⊥ := by
  classical
  let X := G ⧸ N.subgroup
  change Subgroup.center X = ⊥
  by_contra hZ
  obtain ⟨q, _, hq, hcomm⟩ := exists_nontrivial_sylow_commutator_le hN
    (Subgroup.center X) hZ
  let P := chosenSylow q X
  obtain ⟨hne, hle⟩ := hcomm P
  apply hne
  apply le_bot_iff.mp
  have hderived : ⁅(P : Subgroup X), (⊤ : Subgroup X)⁆ ≤ commutator X :=
    Subgroup.commutator_mono le_top le_top
  have htriv : Subgroup.center X ⊓ commutator X = ⊥ :=
    center_inf_commutator_eq_bot_of_frattini_eq_bot (frattini_eq_bot hN hdis)
  exact (le_inf hle hderived).trans (le_of_eq htriv)

end Huppert.MinimalStructure
