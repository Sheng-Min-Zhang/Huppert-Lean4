import Huppert.Weighted

/-!
# Moving mass between two points

This is the probability argument of Lemma 2.1. Given the transfer pairs,
we use induction on a finite set of events to obtain strict bounds.
-/

namespace Huppert.Distribution

open Finset
attribute [local instance] Classical.propDecidable

variable {X : Type*} [Fintype X]

/-- Move `ε` mass from `v` to `u`. The donor has enough mass, and the two
points are distinct. -/
noncomputable def transfer (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v) :
    Huppert.Distribution X := by
  classical
  exact {
    mass := fun x => μ.mass x + (if x = u then ε else 0) -
      (if x = v then ε else 0)
    nonneg := by
      intro x
      by_cases hxv : x = v
      · subst x
        simpa [Ne.symm huv] using sub_nonneg.mpr hbudget
      · by_cases hxu : x = u
        · simp only [if_pos hxu, if_neg hxv, sub_zero]
          exact add_nonneg (μ.nonneg x) hε
        · simpa [hxu, hxv] using μ.nonneg x
    total := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [μ.total]
  }

theorem transfer_mass (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v) (x : X) :
    (μ.transfer u v ε hε hbudget huv).mass x =
      μ.mass x + (if x = u then ε else 0) - (if x = v then ε else 0) := by
  classical
  rfl

/-- The probability of an event changes only at the donor and recipient. -/
theorem transfer_event (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v)
    (E : X → Prop) :
    (μ.transfer u v ε hε hbudget huv).event E =
      μ.event E + (if E u then ε else 0) - (if E v then ε else 0) := by
  classical
  have hpoint (x : X) :
      (if E x then (μ.transfer u v ε hε hbudget huv).mass x else 0) =
        (if E x then μ.mass x else 0) +
        (if x = u then (if E u then ε else 0) else 0) -
        (if x = v then (if E v then ε else 0) else 0) := by
    by_cases hx : E x <;> by_cases hu : x = u <;> by_cases hv : x = v <;>
      simp_all [transfer]
  unfold event
  simp_rw [hpoint]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

/-- If membership at the donor implies membership at the recipient, this
transfer cannot decrease the probability of the event. -/
theorem event_le_transfer_event (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v)
    (E : X → Prop) (hmonotone : E v → E u) :
    μ.event E ≤ (μ.transfer u v ε hε hbudget huv).event E := by
  rw [transfer_event]
  by_cases hu : E u <;> by_cases hv : E v <;> simp_all

/-- A positive transfer strictly improves an event that contains the
recipient and excludes the donor. -/
theorem event_lt_transfer_event (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v)
    (E : X → Prop) (hpositive : 0 < ε) (hu : E u) (hv : ¬ E v) :
    μ.event E < (μ.transfer u v ε hε hbudget huv).event E := by
  rw [transfer_event]
  simp only [if_pos hu, if_neg hv, sub_zero]
  exact lt_add_of_pos_right _ hpositive

/-- A transfer strictly smaller than the donor's mass preserves positive
mass at every point. -/
theorem transfer_mass_pos (μ : Huppert.Distribution X) (u v : X)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : ε ≤ μ.mass v) (huv : u ≠ v)
    (hfull : ∀ x, 0 < μ.mass x) (hless : ε < μ.mass v) :
    ∀ x, 0 < (μ.transfer u v ε hε hbudget huv).mass x := by
  intro x
  rw [transfer_mass]
  by_cases hxv : x = v
  · subst x
    simpa [Ne.symm huv] using sub_pos.mpr hless
  · by_cases hxu : x = u
    · simp only [if_pos hxu, if_neg hxv, sub_zero]
      exact add_pos_of_pos_of_nonneg (hfull x) hε
    · simpa [hxu, hxv] using hfull x

/-- Simultaneously improve a finite collection of events. Each transfer pair
must preserve membership in every event in the family, including events
outside the target set. Previously achieved strict improvements survive all
subsequent transfers. -/
theorem exists_simultaneous_transfer {P : Type*}
    (μ : Huppert.Distribution X) (E : P → X → Prop) (s : Finset P)
    (hfull : ∀ x, 0 < μ.mass x)
    (hpairs : ∀ p ∈ s, ∃ u v, E p u ∧ ¬ E p v ∧
      ∀ q, E q v → E q u) :
    ∃ ν : Huppert.Distribution X,
      (∀ x, 0 < ν.mass x) ∧
      (∀ q, μ.event (E q) ≤ ν.event (E q)) ∧
      (∀ p ∈ s, μ.event (E p) < ν.event (E p)) := by
  classical
  revert hpairs
  induction s using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨μ, hfull, fun _ => le_rfl, ?_⟩
      simp
  | @insert p s hp ih =>
      intro hpairs
      obtain ⟨ν, hνfull, hνmono, hνstrict⟩ :=
        ih (fun q hq => hpairs q (Finset.mem_insert_of_mem hq))
      obtain ⟨u, v, hu, hv, hmonotone⟩ :=
        hpairs p (Finset.mem_insert_self p s)
      have huv : u ≠ v := by
        intro heq
        exact hv (heq ▸ hu)
      have hε : 0 < ν.mass v / 2 := by linarith [hνfull v]
      have hbudget : ν.mass v / 2 < ν.mass v := by linarith [hνfull v]
      let ξ := ν.transfer u v (ν.mass v / 2) hε.le hbudget.le huv
      have hξfull : ∀ x, 0 < ξ.mass x :=
        transfer_mass_pos ν u v (ν.mass v / 2) hε.le hbudget.le huv
          hνfull hbudget
      have hνξ : ∀ q, ν.event (E q) ≤ ξ.event (E q) := by
        intro q
        exact event_le_transfer_event ν u v (ν.mass v / 2) hε.le hbudget.le
          huv (E q) (hmonotone q)
      have hpξ : ν.event (E p) < ξ.event (E p) :=
        event_lt_transfer_event ν u v (ν.mass v / 2) hε.le hbudget.le huv
          (E p) hε hu hv
      refine ⟨ξ, hξfull, fun q => (hνmono q).trans (hνξ q), ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact lt_of_le_of_lt (hνmono q) hpξ
      · exact lt_of_lt_of_le (hνstrict q hq) (hνξ q)

/-- Weak lower bounds become simultaneous strict lower bounds when every
event at equality has a suitable transfer pair. This abstracts the final
probability step of Lemma 2.1(2). -/
theorem exists_strict_event_distribution {P : Type*}
    (μ : Huppert.Distribution X) (E : P → X → Prop) (s : Finset P)
    (c : P → ℝ) (hfull : ∀ x, 0 < μ.mass x)
    (hbound : ∀ p ∈ s, c p ≤ μ.event (E p))
    (hpairs : ∀ p ∈ s, μ.event (E p) = c p →
      ∃ u v, E p u ∧ ¬ E p v ∧ ∀ q, E q v → E q u) :
    ∃ ν : Huppert.Distribution X,
      (∀ x, 0 < ν.mass x) ∧
      (∀ q, μ.event (E q) ≤ ν.event (E q)) ∧
      (∀ p ∈ s, c p < ν.event (E p)) := by
  classical
  let t := s.filter (fun p => μ.event (E p) = c p)
  have ht : ∀ p ∈ t, ∃ u v, E p u ∧ ¬ E p v ∧
      ∀ q, E q v → E q u := by
    intro p hp
    obtain ⟨hps, hpeq⟩ := Finset.mem_filter.mp hp
    exact hpairs p hps hpeq
  obtain ⟨ν, hνfull, hνmono, hνstrict⟩ :=
    exists_simultaneous_transfer μ E t hfull ht
  refine ⟨ν, hνfull, hνmono, ?_⟩
  intro p hp
  by_cases heq : μ.event (E p) = c p
  · rw [← heq]
    exact hνstrict p (Finset.mem_filter.mpr ⟨hp, heq⟩)
  · have hlt : c p < μ.event (E p) := by
      have hle := hbound p hp
      exact lt_of_le_of_ne hle (Ne.symm heq)
    exact hlt.trans_le (hνmono p)

end Huppert.Distribution
