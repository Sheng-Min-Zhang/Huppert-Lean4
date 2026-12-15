import Huppert.Weighted

namespace Huppert.Distribution
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Push a finite distribution along a function, summing the masses of each
fiber. In particular this embeds a coset distribution into its ambient group. -/
noncomputable def map (μ : Huppert.Distribution X) (f : X → Y) :
    Huppert.Distribution Y := by
  classical
  exact {
    mass := fun y => ∑ x, if f x = y then μ.mass x else 0
    nonneg := fun y => Finset.sum_nonneg (fun x _ => by
      split_ifs
      · exact μ.nonneg x
      · exact le_rfl)
    total := by rw [Finset.sum_comm]; simpa using μ.total
  }

/-- Event probabilities under a pushforward are the probabilities of the
preimage events. No injectivity of the function is required. -/
theorem event_map (μ : Huppert.Distribution X) (f : X → Y) (E : Y → Prop) :
    (μ.map f).event E = μ.event (fun x => E (f x)) := by
  classical
  have hterm (y : Y) :
      (if E y then (∑ x, if f x = y then μ.mass x else 0) else 0) =
        ∑ x, if f x = y then (if E (f x) then μ.mass x else 0) else 0 := by
    by_cases hy : E y
    · simp only [if_pos hy]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxy : f x = y <;> simp [hxy, hy]
    · simp only [if_neg hy]
      symm
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxy : f x = y <;> simp [hxy, hy]
  calc
    (μ.map f).event E =
        ∑ y, ∑ x, if f x = y then (if E (f x) then μ.mass x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      exact hterm y
    _ = ∑ x, ∑ y, if f x = y then (if E (f x) then μ.mass x else 0) else 0 :=
      Finset.sum_comm
    _ = μ.event (fun x => E (f x)) := by simp [event]

end Huppert.Distribution
