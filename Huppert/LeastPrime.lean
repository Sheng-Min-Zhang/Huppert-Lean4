import Huppert.CentralSylow
import Mathlib.Data.Finset.Max

/-!
# The least class prime bounds local normalizer indices

For an arbitrary subgroup K of G, every normalizer-to-centralizer index in K
divides [G : Z(G)].  If such an index is greater than one, one of its prime
divisors is therefore a class prime of G.  This is the index estimate used
in the weighted proof of the manuscript.
-/

namespace Huppert

variable {G : Type*} [Group G] {p : ℕ}

/-- Restricting the global center to a subgroup gives elements centralizing
every local Sylow subgroup. -/
theorem center_comap_le_sylow_centralizer (K : Subgroup G) (P : Sylow p K) :
    (Subgroup.center G).comap K.subtype ≤ Subgroup.centralizer (P : Set K) := by
  intro a ha
  apply Subgroup.mem_centralizer_iff.mpr
  intro b _
  apply Subtype.ext
  have ha' : (a : G) ∈ Subgroup.center G := ha
  exact Subgroup.mem_center_iff.mp ha' (b : G)

/-- The local normalizer-to-centralizer index divides the global center
index. Neither normality of K nor primality of p is needed for this step. -/
theorem normalizerCentralizerIndex_dvd_center_index
    (K : Subgroup G) (P : Sylow p K) :
    normalizerCentralizerIndex P ∣ (Subgroup.center G).index := by
  have hlocal : normalizerCentralizerIndex P ∣
      (Subgroup.centralizer (P : Set K)).index :=
    Subgroup.relIndex_dvd_index_of_le (Subgroup.centralizer_le_normalizer (P : Set K))
  have hcenter : (Subgroup.centralizer (P : Set K)).index ∣
      ((Subgroup.center G).comap K.subtype).index :=
    Subgroup.index_dvd_of_le (center_comap_le_sylow_centralizer K P)
  have hglobal : ((Subgroup.center G).comap K.subtype).index ∣
      (Subgroup.center G).index := by
    rw [(Subgroup.center G).index_comap K.subtype, K.range_subtype]
    exact (Subgroup.center G).relIndex_dvd_index_of_normal K
  exact hlocal.trans (hcenter.trans hglobal)

section FiniteGroup

variable [Fintype G]

/-- The least prime dividing a conjugacy class size. -/
noncomputable def leastClassPrime (G : Type*) [Group G] [Fintype G]
    (hne : (classPrimes G).Nonempty) : ℕ :=
  (classPrimes G).min' hne

theorem leastClassPrime_mem (hne : (classPrimes G).Nonempty) :
    leastClassPrime G hne ∈ classPrimes G :=
  Finset.min'_mem (classPrimes G) hne

theorem leastClassPrime_prime (hne : (classPrimes G).Nonempty) :
    (leastClassPrime G hne).Prime :=
  prime_of_mem_classPrimes (leastClassPrime_mem hne)

theorem two_le_leastClassPrime (hne : (classPrimes G).Nonempty) :
    2 ≤ leastClassPrime G hne :=
  (leastClassPrime_prime hne).two_le

theorem leastClassPrime_le (hne : (classPrimes G).Nonempty)
    {q : ℕ} (hq : q ∈ classPrimes G) :
    leastClassPrime G hne ≤ q :=
  Finset.min'_le (classPrimes G) q hq

theorem leastClassPrime_dvd_center_index (hne : (classPrimes G).Nonempty) :
    leastClassPrime G hne ∣ (Subgroup.center G).index :=
  (mem_classPrimes_iff_dvd_center_index (leastClassPrime_prime hne)).mp
    (leastClassPrime_mem hne)

/-- Every divisor greater than one of the center index is at least the least
class prime. The minimum prime factor is used symbolically, without evaluation. -/
theorem leastClassPrime_le_of_dvd_center_index
    (hne : (classPrimes G).Nonempty) {n : ℕ}
    (hn : 1 < n) (hdiv : n ∣ (Subgroup.center G).index) :
    leastClassPrime G hne ≤ n := by
  have hprime : n.minFac.Prime := Nat.minFac_prime (ne_of_gt hn)
  have hmem : n.minFac ∈ classPrimes G :=
    (mem_classPrimes_iff_dvd_center_index hprime).mpr ((Nat.minFac_dvd n).trans hdiv)
  exact (leastClassPrime_le hne hmem).trans
    (Nat.le_of_dvd (lt_trans Nat.zero_lt_one hn) (Nat.minFac_dvd n))

/-- The exact local-index estimate used in the weighted probability argument. -/
theorem leastClassPrime_le_normalizerCentralizerIndex
    (hne : (classPrimes G).Nonempty) (K : Subgroup G) (P : Sylow p K)
    (hindex : 1 < normalizerCentralizerIndex P) :
    leastClassPrime G hne ≤ normalizerCentralizerIndex P :=
  leastClassPrime_le_of_dvd_center_index hne hindex
    (normalizerCentralizerIndex_dvd_center_index K P)

/-- Canonical-index form of the same estimate. -/
theorem leastClassPrime_le_sylowNormalizerIndex
    (hne : (classPrimes G).Nonempty) (K : Subgroup G)
    (hindex : 1 < sylowNormalizerIndex p K) :
    leastClassPrime G hne ≤ sylowNormalizerIndex p K :=
  leastClassPrime_le_normalizerCentralizerIndex hne K (chosenSylow p K) hindex

end FiniteGroup

end Huppert
