import Huppert.CoprimeActionDegreeOne
import Huppert.CoprimeActionNontrivial
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# The subgroup construction attached to a unique neighbour

Every prime divisor of [N:C_N(Q)] gives a genuine neighbour of q.
Uniqueness forces this nontrivial index to be a positive power of p;
the previous coprime-action lemmas then produce the actual commutator
subgroup and an element of Q acting nontrivially on it.
-/

namespace Huppert.CoprimeAction

/-- A natural number different from one whose prime divisors all equal
p is a positive power of p. -/
theorem eq_pos_prime_power_of_unique_prime_divisors
    {n p : ℕ} (hp : p.Prime) (hne : n ≠ 1)
    (hunique : ∀ r, r.Prime → r ∣ n → r = p) :
    ∃ k > 0, n = p ^ k := by
  obtain ⟨r, hr, hrdiv⟩ := Nat.exists_prime_and_dvd hne
  have hpdiv : p ∣ n := hunique r hr hrdiv ▸ hrdiv
  have hprimepow : IsPrimePow n := isPrimePow_iff_unique_prime_dvd.mpr
    ⟨p, ⟨hp, hpdiv⟩, fun r hr => hunique r hr.1 hr.2⟩
  obtain ⟨r, k, hr, hk, hpow⟩ := (isPrimePow_nat_iff n).mp hprimepow
  have hrdiv : r ∣ n := by
    rw [← hpow]
    exact dvd_pow_self r hk.ne'
  have hrp := hunique r hr hrdiv
  exact ⟨k, hk, by simpa only [hrp] using hpow.symm⟩

variable {G : Type*} [Group G] [Fintype G] {p q : ℕ}

/-- The unique-neighbour condition in the actual normalizer-index graph
forces a positive p-power centralizer index. -/
theorem normalHall_centralizer_index_eq_prime_power_of_unique_neighbor
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (A : Subgroup G) [IsMulCommutative A]
    (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) (hp : p.Prime)
    (hunique : ∀ r ∈ derivedPrimes G, q ∣ sylowNormalizerIndex r G → r = p) :
    ∃ k > 0, ((Subgroup.centralizer (Q : Set G)).comap
      (normalHallSubgroup (G := G) tau hprime).subtype).index = p ^ k := by
  have hne := centralizer_index_ne_one_of_class_prime
    (normalHallSubgroup (G := G) tau hprime) A hcomp.sup_eq_top
    (hprime q hqtau) Q hQA hqclass
  apply eq_pos_prime_power_of_unique_prime_divisors hp hne
  intro r hr hrdiv
  have hedge := normalHall_centralizer_index_gives_edge tau hprime hdis hqtau
    (Q : Subgroup G) Q.isPGroup' hr hrdiv
  exact hunique r hedge.1 hedge.2

/-- All the non-quotient data at a degree-one vertex, with the carrier
specified to be [N,Q] rather than postulated as an existence hypothesis.
Its quotient-centrality follows from `quotient_map_le_center_of_commutator_le`. -/
theorem normalHall_commutator_data_of_unique_neighbor
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (A : Subgroup G) [IsMulCommutative A]
    (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) (hp : p.Prime)
    (hunique : ∀ r ∈ derivedPrimes G, q ∣ sylowNormalizerIndex r G → r = p) :
    let M : Subgroup G := ⁅normalHallSubgroup (G := G) tau hprime, (Q : Subgroup G)⁆
    M.Normal ∧ M ≠ ⊥ ∧ IsPGroup p M ∧
      ∃ a ∈ (Q : Subgroup G), a ∉ Subgroup.centralizer (M : Set G) := by
  let N := normalHallSubgroup (G := G) tau hprime
  let M : Subgroup G := ⁅N, (Q : Subgroup G)⁆
  change M.Normal ∧ M ≠ ⊥ ∧ IsPGroup p M ∧
    ∃ a ∈ (Q : Subgroup G), a ∉ Subgroup.centralizer (M : Set G)
  obtain ⟨k, hk, hindex⟩ :=
    normalHall_centralizer_index_eq_prime_power_of_unique_neighbor
      tau hprime hdis hqtau A hcomp Q hQA hqclass hp hunique
  have hne := centralizer_index_ne_one_of_class_prime
    N A hcomp.sup_eq_top (hprime q hqtau) Q hQA hqclass
  have hnot : ¬ q ∣ Nat.card N :=
    not_dvd_card_normalHallSubgroup tau hprime hdis hqtau
  have hdata := normal_nontrivial_p_commutator_of_prime_power_centralizer_index
    hp (hprime q hqtau) N A (Q : Subgroup G) hcomp.sup_eq_top hQA Q.isPGroup'
    hnot k hindex hne
  have hpdiv : p ∣ Nat.card N := by
    apply dvd_trans _ ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index_dvd_card
    rw [hindex]
    exact dvd_pow_self p hk.ne'
  have hqcopN : q.Coprime (Nat.card N) :=
    (hprime q hqtau).coprime_iff_not_dvd.mpr hnot
  have hcop : p.Coprime q := (hqcopN.coprime_dvd_right hpdiv).symm
  exact ⟨hdata.1, hdata.2.1, hdata.2.2,
    exists_not_centralizing_commutator_of_coprime N (Q : Subgroup G)
      hcop Q.isPGroup' hdata.2.2 hdata.2.1⟩

end Huppert.CoprimeAction
