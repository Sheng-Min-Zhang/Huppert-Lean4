import Huppert.CoprimeActionNormalizer
import Huppert.CoprimeActionSylow
import Huppert.NormalHallSplit
import Huppert.CentralSylow

/-!
# Actual edges in the normalizer-index prime graph

A prime dividing the index of C_N(Q) supplies a Sylow subgroup of N that
Q normalizes but does not centralize. The previously proved coprime-action
criterion detects q in its normalizer index. The normal Hall decomposition
then ensures that every prescribed class prime has an actual neighbour.
-/

namespace Huppert.CoprimeAction

variable {G : Type*} [Group G]

/-- A subgroup in an abelian supplement that centralizes the other
generating factor is central in the whole group. -/
theorem le_center_of_centralizes_generating_factor
    (N A Q : Subgroup G) [IsMulCommutative A]
    (hcover : N ⊔ A = ⊤) (hQA : Q ≤ A)
    (hNQ : N ≤ Subgroup.centralizer (Q : Set G)) : Q ≤ Subgroup.center G := by
  have hAQ : A ≤ Subgroup.centralizer (Q : Set G) := by
    intro a ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro q hq
    exact setLike_mul_comm (hQA hq) ha
  have htop : (⊤ : Subgroup G) ≤ Subgroup.centralizer (Q : Set G) := by
    rw [← hcover]
    exact sup_le hNQ hAQ
  have hQtop := Subgroup.le_centralizer_iff.mpr htop
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hQtop

variable [Fintype G] {p q : ℕ}

/-- A prime divisor of [N:C_N(Q)] produces a genuine nontrivial action
on an ambient Sylow subgroup, hence an edge q | n_p(G) and p in pi(G'). -/
theorem prime_divisor_centralizer_index_gives_edge
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hqcard : ¬ q ∣ Nat.card N) (hpindex : ¬ p ∣ N.index)
    (hdiv : p ∣ ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index) :
    p ∈ derivedPrimes G ∧ q ∣ sylowNormalizerIndex p G := by
  letI : Fintype N := Fintype.ofFinite _
  obtain ⟨P, hnorm⟩ := exists_sylow_normalized_by_pSubgroup hp hq N Q hQ hqcard
  have hnontriv : ¬ Q ≤ Subgroup.centralizer (P.toSubgroup.map N.subtype : Set G) := by
    intro hcent
    have hPC : P.toSubgroup ≤ (Subgroup.centralizer (Q : Set G)).comap N.subtype := by
      intro n hn
      apply Subgroup.mem_centralizer_iff.mpr
      intro a ha
      exact (Subgroup.mem_centralizer_iff.mp (hcent ha) (n : G)
        (Subgroup.mem_map_of_mem N.subtype hn)).symm
    exact ((not_dvd_index_iff_exists_sylow_le hp
      ((Subgroup.centralizer (Q : Set G)).comap N.subtype)).mpr ⟨P, hPC⟩) hdiv
  let Pambient := sylowMapOfNotDvdIndex hp N hpindex P
  have hnormAmbient : Q ≤ Subgroup.normalizer (Pambient : Set G) := hnorm
  have hnontrivAmbient : ¬ Q ≤ Subgroup.centralizer (Pambient : Set G) := hnontriv
  exact ⟨mem_derivedPrimes_of_pSubgroup_not_centralizing hp hq Q hQ Pambient
      hnormAmbient hnontrivAmbient,
    dvd_sylowNormalizerIndex_of_pSubgroup_not_centralizing hp hq Q hQ Pambient
      hnormAmbient hnontrivAmbient⟩

/-- For the actual normal Hall subgroup, every prime divisor of its
centralizer index gives an edge to the prescribed prime q. -/
theorem normalHall_centralizer_index_gives_edge
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (Q : Subgroup G) (hQ : IsPGroup q Q) (hp : p.Prime)
    (hdiv : p ∣ ((Subgroup.centralizer (Q : Set G)).comap
      (normalHallSubgroup (G := G) tau hprime).subtype).index) :
    p ∈ derivedPrimes G ∧ q ∣ sylowNormalizerIndex p G := by
  let N := normalHallSubgroup (G := G) tau hprime
  have hpnot : p ∉ tau := by
    intro hptau
    exact not_dvd_card_normalHallSubgroup tau hprime hdis hptau
      (hdiv.trans ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index_dvd_card)
  exact prime_divisor_centralizer_index_gives_edge hp (hprime q hqtau) N Q hQ
    (not_dvd_card_normalHallSubgroup tau hprime hdis hqtau)
    (not_dvd_normalHallSubgroup_index_of_not_mem tau hprime hp hpnot) hdiv

/-- If q is a class prime and its ambient Sylow subgroup lies in an
abelian complement, C_N(Q) is proper and its index is not one. -/
theorem centralizer_index_ne_one_of_class_prime
    (N A : Subgroup G) [IsMulCommutative A] (hcover : N ⊔ A = ⊤)
    (hq : q.Prime) (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) :
    ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index ≠ 1 := by
  intro hindex
  have htop : (Subgroup.centralizer (Q : Set G)).comap N.subtype = ⊤ :=
    Subgroup.index_eq_one.mp hindex
  have hNQ : N ≤ Subgroup.centralizer (Q : Set G) := by
    intro n hn
    have hmem : (⟨n, hn⟩ : N) ∈
        (Subgroup.centralizer (Q : Set G)).comap N.subtype := by
      rw [htop]
      exact Subgroup.mem_top _
    exact hmem
  have hcenter : (Q : Subgroup G) ≤ Subgroup.center G :=
    le_center_of_centralizes_generating_factor N A (Q : Subgroup G) hcover hQA hNQ
  have hnot := (not_dvd_index_iff_exists_sylow_le hq (Subgroup.center G)).mpr ⟨Q, hcenter⟩
  exact hnot ((mem_classPrimes_iff_dvd_center_index hq).mp hqclass)

/-- Each prescribed class prime has an actual neighbour in the
normalizer-index bipartite graph. -/
theorem exists_neighbor_of_normalHall_complement
    (tau : Finset ℕ) (hprime : ∀ r ∈ tau, r.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) (hqtau : q ∈ tau)
    (A : Subgroup G) [IsMulCommutative A]
    (hcomp : (normalHallSubgroup (G := G) tau hprime).IsComplement' A)
    (Q : Sylow q G) (hQA : (Q : Subgroup G) ≤ A)
    (hqclass : q ∈ classPrimes G) :
    ∃ p ∈ derivedPrimes G, q ∣ sylowNormalizerIndex p G := by
  have hne := centralizer_index_ne_one_of_class_prime
    (normalHallSubgroup (G := G) tau hprime) A hcomp.sup_eq_top
    (hprime q hqtau) Q hQA hqclass
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd hne
  have hedge := normalHall_centralizer_index_gives_edge tau hprime hdis hqtau
    (Q : Subgroup G) Q.isPGroup' hp hdiv
  exact ⟨p, hedge.1, hedge.2⟩

end Huppert.CoprimeAction
