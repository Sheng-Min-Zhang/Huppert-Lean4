import Huppert.Divisibility
import Huppert.QuotientBridge
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Choosing a quotient of least order

The choice is made by the well-ordering of the natural numbers, applied to
the orders of normal quotients retaining the prescribed class primes.
No list of subgroups or concrete finite groups is constructed or evaluated.
The first isomorphism theorem makes the resulting minimality apply to every
surjective image, including a further normal quotient of the selected group.
-/

namespace Huppert.MinimalQuotient

noncomputable section

/-- A normal subgroup bundled with its normality proof. -/
structure NormalKernel (G : Type*) [Group G] where
  subgroup : Subgroup G
  normal : subgroup.Normal

attribute [instance] NormalKernel.normal

variable {G : Type*} [Group G] [Fintype G]

local instance quotientFintype (N : Subgroup G) : Fintype (G ⧸ N) :=
  Fintype.ofFinite _

/-- The selected normal quotient retains every prescribed prime, and has
least cardinality among all normal quotients with that property. -/
def IsMinimal (tau : Finset ℕ) (N : NormalKernel G) : Prop :=
  tau ⊆ classPrimes (G ⧸ N.subgroup) ∧
    ∀ M : NormalKernel G, tau ⊆ classPrimes (G ⧸ M.subgroup) →
      Nat.card (G ⧸ N.subgroup) ≤ Nat.card (G ⧸ M.subgroup)

/-- Well-ordering supplies a normal quotient of least order preserving a
prescribed collection of class primes. -/
theorem exists_minimal (tau : Finset ℕ) (htau : tau ⊆ classPrimes G) :
    ∃ N : NormalKernel G, IsMinimal tau N := by
  classical
  let B : NormalKernel G := ⟨⊥, inferInstance⟩
  have hB : tau ⊆ classPrimes (G ⧸ B.subgroup) := by
    exact htau.trans (classPrimes_surjective_subset
      (QuotientGroup.quotientBot.toMonoidHom : G ⧸ (⊥ : Subgroup G) →* G)
      QuotientGroup.quotientBot.surjective)
  let P : ℕ → Prop := fun n =>
    ∃ N : NormalKernel G, tau ⊆ classPrimes (G ⧸ N.subgroup) ∧
      Nat.card (G ⧸ N.subgroup) = n
  have hex : ∃ n, P n := ⟨Nat.card (G ⧸ B.subgroup), B, hB, rfl⟩
  obtain ⟨N, hN, hcard⟩ := Nat.find_spec hex
  refine ⟨N, hN, ?_⟩
  intro M hM
  rw [hcard]
  exact Nat.find_min' hex ⟨M, hM, rfl⟩

/-- Retention of the prescribed primes is part of the minimality conclusion. -/
theorem retains {tau : Finset ℕ} {N : NormalKernel G} (hN : IsMinimal tau N) :
    tau ⊆ classPrimes (G ⧸ N.subgroup) := hN.1

/-- The first isomorphism theorem extends minimality from named normal
quotients to arbitrary surjective images retaining the prescribed primes. -/
theorem card_le_of_surjective {tau : Finset ℕ} {N : NormalKernel G}
    (hN : IsMinimal tau N) {H : Type*} [Group H] [Fintype H]
    (phi : G →* H) (hphi : Function.Surjective phi)
    (htau : tau ⊆ classPrimes H) : Nat.card (G ⧸ N.subgroup) ≤ Nat.card H := by
  let M : NormalKernel G := ⟨phi.ker, inferInstance⟩
  let e : G ⧸ phi.ker ≃* H := QuotientGroup.quotientKerEquivOfSurjective phi hphi
  have hM : tau ⊆ classPrimes (G ⧸ M.subgroup) :=
    htau.trans (classPrimes_surjective_subset e.toMonoidHom e.surjective)
  have hle := hN.2 M hM
  have heq : Nat.card (G ⧸ M.subgroup) = Nat.card H := Nat.card_congr e.toEquiv
  exact heq ▸ hle

/-- Every nontrivial normal subgroup of the selected quotient loses at least
one prescribed class prime when factored out. -/
theorem exists_missing_prime {tau : Finset ℕ} {N : NormalKernel G}
    (hN : IsMinimal tau N) (D : Subgroup (G ⧸ N.subgroup)) [D.Normal]
    (hD : D ≠ ⊥) :
    ∃ q ∈ tau, q ∉ classPrimes ((G ⧸ N.subgroup) ⧸ D) := by
  classical
  by_contra hmissing
  have hkeep : tau ⊆ classPrimes ((G ⧸ N.subgroup) ⧸ D) := by
    intro q hq
    by_contra hq'
    exact hmissing ⟨q, hq, hq'⟩
  let phi : G →* ((G ⧸ N.subgroup) ⧸ D) :=
    (QuotientGroup.mk' D).comp (QuotientGroup.mk' N.subgroup)
  have hphi : Function.Surjective phi :=
    (QuotientGroup.mk'_surjective D).comp
      (QuotientGroup.mk'_surjective N.subgroup)
  have hle := card_le_of_surjective hN phi hphi hkeep
  have hlt := Huppert.quotient_card_lt_of_ne_bot D hD
  omega

/-- The prime lost by a further quotient is a genuine prime already present
among the selected group's class primes. -/
theorem exists_prime_lost_by_normal_quotient {tau : Finset ℕ} {N : NormalKernel G}
    (hN : IsMinimal tau N) (D : Subgroup (G ⧸ N.subgroup)) [D.Normal]
    (hD : D ≠ ⊥) :
    ∃ q ∈ tau, q.Prime ∧ q ∈ classPrimes (G ⧸ N.subgroup) ∧
      q ∉ classPrimes ((G ⧸ N.subgroup) ⧸ D) := by
  obtain ⟨q, hq, hlost⟩ := exists_missing_prime hN D hD
  have hclass := hN.1 hq
  exact ⟨q, hq, prime_of_mem_classPrimes hclass, hclass, hlost⟩

/-- Exclusion of derived-group primes descends from the original group to
every normal quotient, in particular to the chosen minimal quotient. -/
theorem disjoint_derivedPrimes (tau : Finset ℕ) (N : NormalKernel G)
    (hdis : Disjoint tau (Huppert.derivedPrimes G)) :
    Disjoint tau (Huppert.derivedPrimes (G ⧸ N.subgroup)) :=
  Huppert.disjoint_derivedPrimes_quotient N.subgroup tau hdis

/-- The normal quotient required at the start of the manuscript's minimal
quotient argument, together with its actual inherited derived-prime exclusion. -/
theorem exists_minimal_with_derived_exclusion (tau : Finset ℕ)
    (htau : tau ⊆ classPrimes G) (hdis : Disjoint tau (Huppert.derivedPrimes G)) :
    ∃ N : NormalKernel G, IsMinimal tau N ∧
      Disjoint tau (Huppert.derivedPrimes (G ⧸ N.subgroup)) := by
  obtain ⟨N, hN⟩ := exists_minimal tau htau
  exact ⟨N, hN, disjoint_derivedPrimes tau N hdis⟩

end

end Huppert.MinimalQuotient
