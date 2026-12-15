import Huppert.Weighted
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-!
# Symbolic counting in a finite bipartite graph

This module formalizes the graph-counting step used in the proof of
Theorem 1.1, after the boundary cardinalities have been determined. The finite types and adjacency relation are arbitrary.
The group-theoretic construction of the graph and its degree hypotheses
are not asserted here. No concrete graph or finite group is enumerated.
-/

namespace Huppert.Bipartite

open Finset

variable {L R : Type*} [Fintype L] [Fintype R]

noncomputable def leftDegree (adj : L → R → Prop) (l : L) : ℕ := by
  classical
  exact (Finset.univ.filter (adj l)).card

noncomputable def rightDegree (adj : L → R → Prop) (r : R) : ℕ := by
  classical
  exact (Finset.univ.filter (fun l => adj l r)).card

/-- Double-count the edge set, once from each part. -/
theorem sum_leftDegree_eq_sum_rightDegree (adj : L → R → Prop) :
    (∑ l, leftDegree adj l) = ∑ r, rightDegree adj r := by
  classical
  simp only [leftDegree, rightDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- If every left vertex has at least two neighbours, there are at least
twice as many edges as left vertices. -/
theorem twice_card_left_le_sum_degree (adj : L → R → Prop)
    (hleft : ∀ l, 2 ≤ leftDegree adj l) :
    2 * Fintype.card L ≤ ∑ l, leftDegree adj l := by
  calc
    2 * Fintype.card L = ∑ _l : L, 2 := by simp [mul_comm]
    _ ≤ ∑ l, leftDegree adj l :=
      Finset.sum_le_sum (fun l _ => hleft l)

/-- If the right part has fewer than twice as many vertices as the left
part and all left degrees are at least two, a right degree is at least two. -/
theorem exists_right_degree_ge_two (adj : L → R → Prop)
    (hleft : ∀ l, 2 ≤ leftDegree adj l)
    (hcard : Fintype.card R < 2 * Fintype.card L) :
    ∃ r, 2 ≤ rightDegree adj r := by
  by_contra hn
  have hsmall (r : R) : rightDegree adj r ≤ 1 := by
    have hnot : ¬ 2 ≤ rightDegree adj r := fun hr => hn ⟨r, hr⟩
    omega
  have hupper : (∑ r, rightDegree adj r) ≤ Fintype.card R := by
    calc
      (∑ r, rightDegree adj r) ≤ ∑ _r : R, 1 :=
        Finset.sum_le_sum (fun r _ => hsmall r)
      _ = Fintype.card R := by simp
  have hlower := twice_card_left_le_sum_degree adj hleft
  rw [sum_leftDegree_eq_sum_rightDegree] at hlower
  exact (not_le_of_gt hcard) (hlower.trans hupper)

omit [Fintype R] in
/-- A right degree of at least two yields two distinct left neighbours. -/
theorem exists_two_left_neighbors_of_degree (adj : L → R → Prop) (r : R)
    (hdegree : 2 ≤ rightDegree adj r) :
    ∃ l₁ l₂, l₁ ≠ l₂ ∧ adj l₁ r ∧ adj l₂ r := by
  classical
  have hc : 1 < (Finset.univ.filter (fun l => adj l r)).card := by
    change 1 < rightDegree adj r
    omega
  obtain ⟨l₁, h₁, l₂, h₂, hne⟩ := Finset.one_lt_card.mp hc
  exact ⟨l₁, l₂, hne, (Finset.mem_filter.mp h₁).2,
    (Finset.mem_filter.mp h₂).2⟩

/-- The collision supplied by the edge count, stated directly as two
different left vertices adjacent to the same right vertex. -/
theorem exists_right_with_two_left_neighbors (adj : L → R → Prop)
    (hleft : ∀ l, 2 ≤ leftDegree adj l)
    (hcard : Fintype.card R < 2 * Fintype.card L) :
    ∃ r l₁ l₂, l₁ ≠ l₂ ∧ adj l₁ r ∧ adj l₂ r := by
  obtain ⟨r, hr⟩ := exists_right_degree_ge_two adj hleft hcard
  obtain ⟨l₁, l₂, hne, h₁, h₂⟩ := exists_two_left_neighbors_of_degree adj r hr
  exact ⟨r, l₁, l₂, hne, h₁, h₂⟩

omit [Fintype L] in
/-- A left degree of at least two supplies a neighbour different from any
prescribed right vertex. This is the subsequent choice of `p₂ ≠ p₁`. -/
theorem exists_other_right_neighbor (adj : L → R → Prop) (l : L) (r : R)
    (hdegree : 2 ≤ leftDegree adj l) :
    ∃ r', adj l r' ∧ r' ≠ r := by
  classical
  have hc : 1 < (Finset.univ.filter (adj l)).card := by
    change 1 < leftDegree adj l
    omega
  obtain ⟨r', hr', hne⟩ := Finset.exists_mem_ne hc r
  exact ⟨r', (Finset.mem_filter.mp hr').2, hne⟩

end Huppert.Bipartite
