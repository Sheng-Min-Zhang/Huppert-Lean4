import Huppert.Uniform
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace Huppert
open Finset

/-- Equality in the finite union bound forces pairwise disjointness. -/
theorem pairwiseDisjoint_of_card_biUnion_eq {I X : Type*} [DecidableEq X]
    (s : Finset I) (A : I → Finset X)
    (heq : (s.biUnion A).card = ∑ i ∈ s, (A i).card) :
    (s : Set I).PairwiseDisjoint A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha] at heq
    have hU := Finset.card_biUnion_le (s := s) (t := A)
    have hle := Finset.card_union_le (A a) (s.biUnion A)
    have heqU : (s.biUnion A).card = ∑ i ∈ s, (A i).card := by omega
    have hd : Disjoint (A a) (s.biUnion A) :=
      Finset.card_union_eq_card_add_card.mp (by omega)
    have hs := ih heqU
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact (hij rfl).elim
      · apply Finset.disjoint_left.mpr
        intro z hzi hzj
        exact Finset.disjoint_left.mp hd hzi
          (Finset.mem_biUnion.mpr ⟨j, hjS, hzj⟩)
    · rcases Finset.mem_insert.mp hj with rfl | hjS
      · apply Finset.disjoint_left.mpr
        intro z hzi hzj
        exact Finset.disjoint_left.mp hd hzj
          (Finset.mem_biUnion.mpr ⟨i, hiS, hzi⟩)
      · exact hs hiS hjS hij

/-- If every set has size at most c and the union reaches the total upper
bound, all individual bounds are equalities and the sets are disjoint. -/
theorem equality_in_finite_cover {I X : Type*} [DecidableEq X]
    (s : Finset I) (A : I → Finset X) (c : ℕ)
    (hbound : ∀ i ∈ s, (A i).card ≤ c)
    (heq : (s.biUnion A).card = s.card * c) :
    (∀ i ∈ s, (A i).card = c) ∧ (s : Set I).PairwiseDisjoint A := by
  have hU := Finset.card_biUnion_le (s := s) (t := A)
  have hsum : (∑ i ∈ s, (A i).card) ≤ s.card * c := by
    calc
      _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum hbound
      _ = _ := by simp
  have heqsum : (∑ i ∈ s, (A i).card) = s.card * c := by omega
  refine ⟨?_, pairwiseDisjoint_of_card_biUnion_eq s A (by omega)⟩
  apply (Finset.sum_eq_sum_iff_of_le hbound).mp
  simpa using heqsum

namespace Distribution
variable {X : Type*} [Fintype X]

/-- Complementary finite event probabilities sum to one. -/
theorem event_not (μ : Huppert.Distribution X) (E : X → Prop) :
    μ.event (fun x => ¬ E x) = 1 - μ.event E := by
  classical
  have h : μ.event E + μ.event (fun x => ¬ E x) = 1 := by
    calc
      _ = ∑ x, μ.mass x := by
        simp only [event, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : E x <;> simp [hx]
      _ = 1 := μ.total
  linarith

/-- A finite union bound with the exact denominator identity gives the
uniform event bound used in the normal-coset counting lemma. -/
theorem uniform_event_ge_of_finite_cover {I : Type*} [Fintype I] [Nonempty X]
    (A : I → Finset X) (E : X → Prop) (c n : ℕ) (hn : 0 < n)
    (hbad : ∀ x, ¬ E x ↔ ∃ i, x ∈ A i)
    (hbound : ∀ i, (A i).card ≤ c)
    (hvolume : Fintype.card X = n * (Fintype.card I * c)) :
    1 - 1 / (n : ℝ) ≤ (uniform : Huppert.Distribution X).event E := by
  classical
  let U := Finset.univ.biUnion A
  have hfilter : Finset.univ.filter (fun x => ¬ E x) = U := by
    ext x
    simp [U, hbad]
  have hU : U.card ≤ Fintype.card I * c := by
    exact Finset.card_biUnion_le_card_mul Finset.univ A c (fun i _ => hbound i)
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : (U.card : ℝ) * n ≤ Fintype.card X := by
    have hnat : U.card * n ≤ Fintype.card X := by
      rw [hvolume, mul_comm n]
      exact Nat.mul_le_mul_right n hU
    exact_mod_cast hnat
  have hprob : (uniform : Huppert.Distribution X).event (fun x => ¬ E x) ≤
      1 / (n : ℝ) := by
    rw [uniform_event, hfilter]
    apply (div_le_div_iff₀ hX hnR).mpr
    simpa only [one_mul] using hnum
  rw [event_not] at hprob
  linarith

/-- Equality in the probability bound forces every covering set to be full
size and pairwise disjoint, the equality case needed for mass transfer. -/
theorem equality_of_uniform_finite_cover {I : Type*} [Fintype I] [Nonempty X]
    (A : I → Finset X) (E : X → Prop) (c n : ℕ) (hn : 0 < n)
    (hbad : ∀ x, ¬ E x ↔ ∃ i, x ∈ A i)
    (hbound : ∀ i, (A i).card ≤ c)
    (hvolume : Fintype.card X = n * (Fintype.card I * c))
    (heq : (uniform : Huppert.Distribution X).event E = 1 - 1 / (n : ℝ)) :
    (∀ i, (A i).card = c) ∧ Pairwise (fun i j => Disjoint (A i) (A j)) := by
  classical
  let U := Finset.univ.biUnion A
  have hfilter : Finset.univ.filter (fun x => ¬ E x) = U := by
    ext x
    simp [U, hbad]
  have hprob : (uniform : Huppert.Distribution X).event (fun x => ¬ E x) =
      1 / (n : ℝ) := by rw [event_not, heq]; ring
  rw [uniform_event, hfilter] at hprob
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmulR : (U.card : ℝ) * n = Fintype.card X := by
    simpa only [one_mul] using (div_eq_div_iff hX hnR).mp hprob
  have hmul : U.card * n = Fintype.card X := by exact_mod_cast hmulR
  have hU : U.card = Fintype.card I * c := by
    apply Nat.eq_of_mul_eq_mul_right hn
    rw [hmul, hvolume, mul_comm n]
  obtain ⟨hsizes, hdisjoint⟩ := equality_in_finite_cover Finset.univ A c
    (fun i _ => hbound i) (by simpa using hU)
  exact ⟨fun i => hsizes i (Finset.mem_univ i),
    fun i j hij => hdisjoint (Finset.mem_univ i) (Finset.mem_univ j) hij⟩

end Distribution
end Huppert
