import Huppert.Bipartite
import Huppert.NormalizerWeightBounds
import Huppert.QuotientDegreeOne

/-!
# The actual normalizer-index prime graph at the extremal cardinalities

Adjacency is q | n_p(G), on the specified prime set and the derived primes.
The real uniform estimate excludes the all-degrees-at-least-two case.
The actual Hall-complement construction then excludes degree one as well.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G]

/-- At the proposed cardinalities, the normalizer-index graph has a
vertex with a unique neighbour, whenever every left vertex has a neighbour. -/
theorem normalizer_graph_exists_unique_neighbor
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (htau : tau.card = sigma G)
    (hdelta : (derivedPrimes G).card + 1 = 2 * sigma G)
    (hsigma : 0 < sigma G)
    (hneighbors : ∀ q ∈ tau, ∃ p ∈ derivedPrimes G, q ∣ sylowNormalizerIndex p G) :
    ∃ q ∈ tau, ∃ p ∈ derivedPrimes G, q ∣ sylowNormalizerIndex p G ∧
      ∀ r ∈ derivedPrimes G, q ∣ sylowNormalizerIndex r G → r = p := by
  classical
  let adj : ↥tau → ↥(derivedPrimes G) → Prop :=
    fun q p => q.val ∣ sylowNormalizerIndex p.val G
  by_contra hnone
  have hleft : ∀ q : ↥tau, 2 ≤ Bipartite.leftDegree adj q := by
    intro q
    by_contra hdegree
    have hle : (Finset.univ.filter (adj q)).card ≤ 1 := by
      have hleDegree : Bipartite.leftDegree adj q ≤ 1 := by omega
      have hcardEq : (Finset.univ.filter (adj q)).card = Bipartite.leftDegree adj q := by
        unfold Bipartite.leftDegree
        congr 1
        ext p
        simp only [Finset.mem_filter]
      rw [hcardEq]
      exact hleDegree
    obtain ⟨p, hpD, hqp⟩ := hneighbors q.val q.property
    let pD : ↥(derivedPrimes G) := ⟨p, hpD⟩
    have hpfilter : pD ∈ Finset.univ.filter (adj q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩
    apply hnone
    refine ⟨q.val, q.property, p, hpD, hqp, ?_⟩
    intro r hrD hqr
    have hrfilter : (⟨r, hrD⟩ : ↥(derivedPrimes G)) ∈
        Finset.univ.filter (adj q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr⟩
    exact congrArg Subtype.val (Finset.card_le_one.mp hle _ hrfilter _ hpfilter)
  have hcard : Fintype.card ↥(derivedPrimes G) < 2 * Fintype.card ↥tau := by
    simp only [Fintype.card_coe]
    omega
  obtain ⟨p₁, qA, qB, hAB, hA, hB⟩ :=
    Bipartite.exists_right_with_two_left_neighbors adj hleft hcard
  have hcollision : ∀ q₁ q₂ : ↥tau, q₁ ≠ q₂ → adj q₁ p₁ → adj q₂ p₁ →
      3 ≤ q₁.val → False := by
    intro q₁ q₂ hne h₁ h₂ hthreeQ
    obtain ⟨p₂, hqp₂, hp₂ne⟩ :=
      Bipartite.exists_other_right_neighbor adj q₁ p₁ (hleft q₁)
    have hvalne : q₁.val ≠ q₂.val := fun h => hne (Subtype.ext h)
    have hcop : q₁.val.Coprime q₂.val :=
      (Nat.coprime_primes (hprime _ q₁.property) (hprime _ q₂.property)).mpr hvalne
    have hprod : q₁.val * q₂.val ∣ sylowNormalizerIndex p₁.val G :=
      hcop.mul_dvd_of_dvd_of_dvd h₁ h₂
    have hsix : 6 ≤ sylowNormalizerIndex p₁.val G := by
      calc
        6 ≤ q₁.val * q₂.val := by
          simpa using Nat.mul_le_mul hthreeQ (hprime _ q₂.property).two_le
        _ ≤ sylowNormalizerIndex p₁.val G :=
          Nat.le_of_dvd (sylowNormalizerIndex_pos p₁.val G) hprod
    have hthree : 3 ≤ sylowNormalizerIndex p₂.val G :=
      hthreeQ.trans (Nat.le_of_dvd (sylowNormalizerIndex_pos p₂.val G) hqp₂)
    have hpne : p₁.val ≠ p₂.val := fun h => hp₂ne (Subtype.ext h.symm)
    exact derivedPrimes_extremal_eq_impossible_of_six_three p₁.val p₂.val
      p₁.property p₂.property hpne hsix hthree hsigma hdelta
  by_cases hthreeA : 3 ≤ qA.val
  · exact hcollision qA qB hAB hA hB hthreeA
  · have hvalne : qA.val ≠ qB.val := fun h => hAB (Subtype.ext h)
    have htwoA := (hprime _ qA.property).two_le
    have htwoB := (hprime _ qB.property).two_le
    have hthreeB : 3 ≤ qB.val := by omega
    exact hcollision qB qA hAB.symm hB hA hthreeB

/-- The actual graph and Hall-complement construction rule out the joint
cardinalities |tau| = sigma and |pi(G')| + 1 = 2 sigma, for sigma at least two. -/
theorem normalizer_graph_extremal_cardinalities_impossible
    (tau : Finset ℕ) (hclass : tau ⊆ classPrimes G)
    (hdis : Disjoint tau (derivedPrimes G)) (htau : tau.card = sigma G)
    (hsigma : 2 ≤ sigma G) :
    (derivedPrimes G).card + 1 ≠ 2 * sigma G := by
  intro hdelta
  have hprime : ∀ q ∈ tau, q.Prime := fun _ hq => prime_of_mem_classPrimes (hclass hq)
  obtain ⟨A, hcomp, hA⟩ := exists_abelian_normalHall_complement tau hprime hdis
  letI : IsMulCommutative A := hA
  have hneighbors : ∀ q ∈ tau, ∃ p ∈ derivedPrimes G,
      q ∣ sylowNormalizerIndex p G := by
    intro q hq
    obtain ⟨Q, hQA⟩ := exists_ambient_sylow_le_normalHall_complement tau hprime hdis A hcomp hq
    exact CoprimeAction.exists_neighbor_of_normalHall_complement
      tau hprime hdis hq A hcomp Q hQA (hclass hq)
  obtain ⟨q, hqtau, p, hpD, _, hunique⟩ :=
    normalizer_graph_exists_unique_neighbor tau hprime htau hdelta (by omega) hneighbors
  obtain ⟨Q, hQA⟩ :=
    exists_ambient_sylow_le_normalHall_complement tau hprime hdis A hcomp hqtau
  exact CoprimeAction.derivedPrimes_extremal_eq_impossible_of_unique_neighbor
    tau hprime hdis hqtau A hcomp Q hQA (hclass hqtau)
    (Nat.prime_of_mem_primeFactors hpD) hunique hsigma hdelta

end Huppert
