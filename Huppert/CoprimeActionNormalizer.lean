import Huppert.NormalizerAction
import Huppert.DerivedPrimes
import Huppert.CosetLemma

/-!
# Detecting nontrivial prime-group actions in normalizer indices

If a q-group normalizes P and q does not divide [N(P):C(P)], taking that
index-th power is a bijection on the q-group. Every such power centralizes
P, so the whole q-group does. Its contrapositive supplies the graph edge
used in the sharper class-prime bound.
-/

namespace Huppert

variable {G : Type*} [Group G] {q p : ℕ}

/-- A q-subgroup normalizing P centralizes P when q does not divide the
normalizer-to-centralizer index. No finiteness assumption is needed. -/
theorem pSubgroup_le_centralizer_of_not_dvd_normalizer_index
    (hq : q.Prime) (Q P : Subgroup G) (hQ : IsPGroup q Q)
    (hnorm : Q ≤ Subgroup.normalizer (P : Set G))
    (hnot : ¬ q ∣ (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G))) :
    Q ≤ Subgroup.centralizer (P : Set G) := by
  intro a ha
  let n := (Subgroup.centralizer (P : Set G)).relIndex
    (Subgroup.normalizer (P : Set G))
  have hcop : q.Coprime n := hq.coprime_iff_not_dvd.mpr hnot
  obtain ⟨b, hb⟩ := (hQ.powEquiv hcop).surjective ⟨a, ha⟩
  have hbpow : (b : G) ^ n = a := congrArg Subtype.val hb
  have hcent := pow_normalizer_centralizer_index_mem P (hnorm b.property)
  rw [hbpow] at hcent
  exact hcent

/-- Nontrivial action of a q-subgroup on a normalized subgroup forces q
to divide the corresponding normalizer-to-centralizer index. -/
theorem dvd_normalizer_index_of_pSubgroup_not_centralizing
    (hq : q.Prime) (Q P : Subgroup G) (hQ : IsPGroup q Q)
    (hnorm : Q ≤ Subgroup.normalizer (P : Set G))
    (hnontriv : ¬ Q ≤ Subgroup.centralizer (P : Set G)) :
    q ∣ (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G)) := by
  by_contra hnot
  exact hnontriv (pSubgroup_le_centralizer_of_not_dvd_normalizer_index hq Q P hQ hnorm hnot)

/-- The same divisibility conclusion for the canonical Sylow invariant
n_p(G), independent of the particular normalized Sylow subgroup. -/
theorem dvd_sylowNormalizerIndex_of_pSubgroup_not_centralizing [Finite G]
    (hp : p.Prime) (hq : q.Prime) (Q : Subgroup G) (hQ : IsPGroup q Q)
    (P : Sylow p G) (hnorm : Q ≤ Subgroup.normalizer (P : Set G))
    (hnontriv : ¬ Q ≤ Subgroup.centralizer (P : Set G)) :
    q ∣ sylowNormalizerIndex p G := by
  have hdiv := dvd_normalizer_index_of_pSubgroup_not_centralizing hq Q
    (P : Subgroup G) hQ hnorm hnontriv
  change q ∣ normalizerCentralizerIndex P at hdiv
  rw [normalizerCentralizerIndex_eq_sylowNormalizerIndex hp P] at hdiv
  exact hdiv

/-- A nontrivially normalized Sylow p-subgroup detects p in the order of
the ambient derived subgroup. -/
theorem mem_derivedPrimes_of_pSubgroup_not_centralizing [Finite G]
    (hp : p.Prime) (hq : q.Prime) (Q : Subgroup G) (hQ : IsPGroup q Q)
    (P : Sylow p G) (hnorm : Q ≤ Subgroup.normalizer (P : Set G))
    (hnontriv : ¬ Q ≤ Subgroup.centralizer (P : Set G)) :
    p ∈ derivedPrimes G := by
  have hdiv := dvd_normalizer_index_of_pSubgroup_not_centralizing hq Q
    (P : Subgroup G) hQ hnorm hnontriv
  have hge : q ≤ normalizerCentralizerIndex P :=
    Nat.le_of_dvd (normalizerCentralizerIndex_pos P) hdiv
  have hpdiv : p ∣ Nat.card (commutator G) :=
    (dvd_card_commutator_iff_one_lt_normalizerCentralizerIndex hp P).mpr
      (hq.one_lt.trans_le hge)
  exact (Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := commutator G)).ne').mpr
    ⟨hp, hpdiv⟩

end Huppert
