import Huppert.NormalHallComplement
import Huppert.NormalSylow
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# An abelian Hall complement and ambient Sylow choices

The normal Hall subgroup already constructed from the abelianization has
order coprime to its index. Schur-Zassenhaus supplies an actual complement,
and the abelian quotient identifies that complement as abelian. Sylow
subgroups for the prescribed primes can then be chosen in this complement
while retaining their ambient Sylow type.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- A complement to a normal subgroup with abelian quotient is abelian. -/
theorem complement_isMulCommutative_of_quotient
    (N A : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (hcomp : N.IsComplement' A) : IsMulCommutative A := by
  let e : G ⧸ N ≃* A := hcomp.symm.QuotientMulEquiv
  refine ⟨⟨fun a b => ?_⟩⟩
  apply e.symm.injective
  simp only [map_mul]
  exact mul_comm _ _

variable [Fintype G]

/-- The constructed normal Hall subgroup has coprime order and index. -/
theorem normalHallSubgroup_card_coprime_index
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) :
    (Nat.card (normalHallSubgroup (G := G) tau hprime)).Coprime
      (normalHallSubgroup (G := G) tau hprime).index := by
  apply Nat.coprime_of_dvd
  intro q hq hqcard hqindex
  have hqtau := prime_mem_of_dvd_normalHallSubgroup_index tau hprime hq hqindex
  exact not_dvd_card_normalHallSubgroup tau hprime hdis hqtau hqcard

/-- Schur-Zassenhaus and the already proved abelian quotient supply an
actual abelian Hall complement. No additional Hall-theorem input is used. -/
theorem exists_abelian_normalHall_complement
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) :
    ∃ A : Subgroup G,
      (normalHallSubgroup (G := G) tau hprime).IsComplement' A ∧
      IsMulCommutative A := by
  obtain ⟨A, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime
    (normalHallSubgroup_card_coprime_index tau hprime hdis)
  letI : IsMulCommutative (G ⧸ normalHallSubgroup (G := G) tau hprime) :=
    normalHallSubgroup_quotient_isMulCommutative tau hprime
  exact ⟨A, hcomp, complement_isMulCommutative_of_quotient _ A hcomp⟩

/-- Every prime divisor of the complement order belongs to tau. -/
theorem prime_mem_of_dvd_normalHall_complement_card
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (A : Subgroup G) (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    {q : ℕ} (hq : q.Prime) (hdiv : q ∣ Nat.card A) : q ∈ tau := by
  apply prime_mem_of_dvd_normalHallSubgroup_index (G := G) tau hprime hq
  rw [hcomp.symm.index_eq_card]
  exact hdiv

/-- For a prescribed prime, a Sylow subgroup of the ambient group can be
chosen inside any complement to the constructed normal Hall subgroup. -/
theorem exists_ambient_sylow_le_normalHall_complement
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (hdis : Disjoint tau (derivedPrimes G))
    (A : Subgroup G) (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    {q : ℕ} (hqtau : q ∈ tau) :
    ∃ Q : Sylow q G, (Q : Subgroup G) ≤ A := by
  apply (not_dvd_index_iff_exists_sylow_le (hprime q hqtau) A).mp
  rw [hcomp.index_eq_card]
  exact not_dvd_card_normalHallSubgroup tau hprime hdis hqtau

/-- A prime outside tau does not divide the normal Hall subgroup index. -/
theorem not_dvd_normalHallSubgroup_index_of_not_mem
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpnot : p ∉ tau) :
    ¬ p ∣ (normalHallSubgroup (G := G) tau hprime).index :=
  fun h => hpnot (prime_mem_of_dvd_normalHallSubgroup_index tau hprime hp h)

omit [Fintype G] in
/-- Every ambient Sylow subgroup for a prime outside tau is contained in
the constructed normal Hall subgroup. -/
theorem ambient_sylow_le_normalHallSubgroup
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpnot : p ∉ tau) (P : Sylow p G) :
    (P : Subgroup G) ≤ normalHallSubgroup tau hprime :=
  pSubgroup_le_normalHallSubgroup tau hprime hp hpnot (P : Subgroup G) P.isPGroup'

end Huppert
