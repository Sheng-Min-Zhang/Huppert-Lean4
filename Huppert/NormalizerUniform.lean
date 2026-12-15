import Huppert.CentralSylow
import Huppert.DerivedStrict

/-!
# Uniform normalizer-index bounds on the actual finite group

The Sylow centralizer cover gives the lower bound 1 - 1/n_p(G) directly
on G. Summing over any finite set of primes is strictly below sigma(G)
when sigma is positive, because the identity contributes zero.
-/

namespace Huppert

open Finset

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- The uniform class-prime probability on G has the precise local
normalizer-index lower bound. -/
theorem uniform_primeSupport_event_ge (hp : p.Prime) :
    1 - 1 / (sylowNormalizerIndex p G : ℝ) ≤
      (Distribution.uniform : Distribution G).event (fun g => p ∈ primeSupport g) := by
  classical
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  let P := chosenSylow p G
  let c := Nat.card ↥(Subgroup.centralizer (P : Set G))
  have hvolume : Fintype.card G = sylowNormalizerIndex p G *
      (Fintype.card (Sylow p G) * c) := by
    have h := sylow_centralizer_volume hp P
    rw [Nat.card_eq_fintype_card (α := G),
      Nat.card_eq_fintype_card (α := Sylow p G)] at h
    rw [normalizerCentralizerIndex_eq_sylowNormalizerIndex hp P] at h
    simpa only [c, mul_comm (sylowNormalizerIndex p G)] using h.symm
  have hbad (g : G) : ¬ p ∣ classSize g ↔
      ∃ Q : Sylow p G, g ∈ sylowCentralizerCell Q := by
    simp only [mem_sylowCentralizerCell]
    exact not_dvd_classSize_iff_exists_sylow_centralized hp g
  have hcell (Q : Sylow p G) : (sylowCentralizerCell Q).card ≤ c := by
    rw [sylowCentralizerCell_card]
    exact (sylow_centralizer_card_eq hp Q P).le
  have hbound := Distribution.uniform_event_ge_of_finite_cover
    sylowCentralizerCell (fun g : G => p ∣ classSize g) c (sylowNormalizerIndex p G)
    (sylowNormalizerIndex_pos p G) hbad hcell hvolume
  simpa only [mem_primeSupport, hp, true_and] using hbound

/-- The sum of normalizer-index lower bounds over a finite prime set is
strictly below sigma. The identity supplies the strictness. -/
theorem sum_normalizer_weights_lt_sigma
    (eta : Finset ℕ) (hprime : ∀ p ∈ eta, p.Prime) (hsigma : 0 < sigma G) :
    (∑ p ∈ eta, (1 - 1 / (sylowNormalizerIndex p G : ℝ))) < (sigma G : ℝ) := by
  classical
  let E : ↥eta → G → Prop := fun p g => p.val ∈ primeSupport g
  let μ : Distribution G := Distribution.uniform
  have hstrict : μ.expectation (Distribution.score E (fun _ => (1 : ℝ))) <
      (sigma G : ℝ) := by
    apply Distribution.uniform_expectation_lt
    · intro g
      rw [score_one_eq_intersection_card eta (fun g : G => g) g]
      exact Nat.cast_le.mpr
        ((Finset.card_le_card Finset.inter_subset_left).trans (primeSupport_card_le_sigma g))
    · refine ⟨1, ?_⟩
      rw [score_one_eq_intersection_card eta (fun g : G => g) 1]
      simpa only [primeSupport_one, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
        using (Nat.cast_pos.mpr hsigma : (0 : ℝ) < (sigma G : ℝ))
  calc
    (∑ p ∈ eta, (1 - 1 / (sylowNormalizerIndex p G : ℝ))) =
        ∑ p : ↥eta, (1 - 1 / (sylowNormalizerIndex p.val G : ℝ)) :=
      (Finset.sum_coe_sort eta _).symm
    _ ≤ ∑ p : ↥eta, (1 : ℝ) * μ.event (E p) := by
      apply Finset.sum_le_sum
      intro p _
      simpa only [one_mul] using uniform_primeSupport_event_ge (hprime p.val p.property)
    _ = μ.expectation (Distribution.score E (fun _ => (1 : ℝ))) :=
      Distribution.weighted_sum_identity μ E (fun _ => (1 : ℝ))
    _ < (sigma G : ℝ) := hstrict

end Huppert
