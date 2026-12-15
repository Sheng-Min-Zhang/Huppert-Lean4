import Huppert.Weighted
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

namespace Huppert
open Finset

/-- A positive common margin for finitely many strict inequalities.
The induction is on a symbolic finite set, not an enumeration of groups. -/
theorem exists_common_margin {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε < f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    obtain ⟨ε, hε, hbound⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min (f a / 2) ε, lt_min (by linarith) hε, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (hbound i hi)

/-- The common mixing parameter used for all exceptional primes at once. -/
theorem exists_common_mixing_parameter {I : Type*} (s : Finset I)
    (v : I → ℝ) (c : ℝ) (hc : c < 1 / 2)
    (hv : ∀ i ∈ s, v i ≤ 1)
    (hgap : ∀ i ∈ s, c < (1 - c) * v i) :
    ∃ l : ℝ, c < l ∧ l < 1 - c ∧ ∀ i ∈ s, c < (1 - l) * v i := by
  obtain ⟨ε, hε, hεbound⟩ := exists_common_margin s
    (fun i => (1 - c) * v i - c) (fun i hi => sub_pos.mpr (hgap i hi))
  let d : ℝ := min ε ((1 - 2 * c) / 2)
  have hd : 0 < d := lt_min hε (by linarith)
  have hdε : d ≤ ε := min_le_left _ _
  have hdc : d ≤ (1 - 2 * c) / 2 := min_le_right _ _
  refine ⟨c + d, by linarith, by linarith, ?_⟩
  intro i hi
  have hgap' := hεbound i hi
  have hv' := hv i hi
  have hmul : d * v i ≤ d := by nlinarith
  nlinarith

namespace Distribution
variable {X : Type*} [Fintype X]
attribute [local instance] Classical.propDecidable

noncomputable def point (x : X) : Huppert.Distribution X := by
  classical
  exact ⟨fun y => if y = x then 1 else 0,
    fun y => by split_ifs <;> norm_num, by simp⟩

noncomputable def mixture (μ ν : Huppert.Distribution X) (l : ℝ)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) : Huppert.Distribution X where
  mass x := l * μ.mass x + (1 - l) * ν.mass x
  nonneg x := add_nonneg (mul_nonneg hl (μ.nonneg x))
    (mul_nonneg (sub_nonneg.mpr hl1) (ν.nonneg x))
  total := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    μ.total, ν.total]; ring

theorem event_point (x : X) (E : X → Prop) :
    (point x).event E = (if E x then 1 else 0) := by
  classical
  simp only [event, point]
  by_cases hx : E x
  · simp only [hx, if_true]
    have h : (fun y => if E y then (if y = x then (1 : ℝ) else 0) else 0) =
        (fun y => if y = x then (1 : ℝ) else 0) := by
      funext y
      by_cases hy : y = x <;> simp_all
    rw [h]
    simp
  · have h : (fun y => if E y then (if y = x then (1 : ℝ) else 0) else 0) =
        (fun _ => (0 : ℝ)) := by
      funext y
      by_cases hy : y = x <;> simp_all
    rw [h]
    simp [hx]

theorem event_mixture (μ ν : Huppert.Distribution X) (l : ℝ)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (E : X → Prop) :
    (mixture μ ν l hl hl1).event E = l * μ.event E + (1 - l) * ν.event E := by
  classical
  simp only [event, mixture, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x <;> simp [hx]

/-- The probabilistic conclusion of the partition construction, conditional
only on the explicitly stated event coverage and strict coset margins. -/
theorem exists_mixture_cover {P : Type*} (primes a b g : Finset P)
    (E : P → X → Prop) (x : X) (ν : Huppert.Distribution X) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c < 1 / 2)
    (hcover : ∀ p ∈ primes, p ∈ a ∨ p ∈ b ∨ p ∈ g)
    (ha : ∀ p ∈ a, E p x)
    (hb : ∀ p ∈ b, ν.event (E p) = 1)
    (hg : ∀ p ∈ g, c < (1 - c) * ν.event (E p)) :
    ∃ μ : Huppert.Distribution X, ∀ p ∈ primes, c < μ.event (E p) := by
  classical
  obtain ⟨l, hcl, hlc, hlg⟩ := exists_common_mixing_parameter g
    (fun p => ν.event (E p)) c hc (fun p _ => ν.event_le_one (E p)) hg
  have hl0 : 0 ≤ l := by linarith
  have hl1 : l ≤ 1 := by linarith
  refine ⟨mixture (point x) ν l hl0 hl1, ?_⟩
  intro p hp
  rw [event_mixture]
  rcases hcover p hp with hpa | hpb | hpg
  · have hx := ha p hpa
    rw [event_point, if_pos hx, mul_one]
    have hn := mul_nonneg (sub_nonneg.mpr hl1) (ν.event_nonneg (E p))
    linarith
  · rw [hb p hpb, mul_one]
    have hn := mul_nonneg hl0 ((point x).event_nonneg (E p))
    linarith
  · have hstrict := hlg p hpg
    have hn := mul_nonneg hl0 ((point x).event_nonneg (E p))
    linarith

end Distribution

/-- Numerical identities behind the least-prime mixing threshold. -/
theorem threshold_properties (r : ℝ) (hr : 2 ≤ r) :
    0 ≤ (r - 1) / (2 * r - 1) ∧
    (r - 1) / (2 * r - 1) < 1 / 2 ∧
    (1 - (r - 1) / (2 * r - 1)) * (1 - 1 / r) =
      (r - 1) / (2 * r - 1) := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < 2 * r - 1 := by linarith
  refine ⟨div_nonneg (by linarith) hd.le, (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
  have hc : ((r - 1) / (2 * r - 1)) * (2 * r - 1) = r - 1 :=
    div_mul_cancel₀ _ hd.ne'
  have ht : (1 / r) * r = 1 := one_div_mul_cancel hr0.ne'
  apply mul_right_cancel₀ hd.ne'
  calc
    ((1 - (r - 1) / (2 * r - 1)) * (1 - 1 / r)) * (2 * r - 1) =
        ((2 * r - 1) - ((r - 1) / (2 * r - 1)) * (2 * r - 1)) *
          (1 - 1 / r) := by ring
    _ = r * (1 - 1 / r) := by rw [hc]; ring
    _ = r - 1 := by nlinarith [ht]
    _ = ((r - 1) / (2 * r - 1)) * (2 * r - 1) := hc.symm

/-- The minimum in Theorem 1.2. Inserting 1 makes the definition valid
even if the exceptional prime set is empty. -/
noncomputable def cosetMinimum {P : Type*} (g : Finset P) (v : P → ℝ) : ℝ :=
  (insert 1 (g.image v)).min' ⟨1, mem_insert_self ..⟩

@[simp] theorem cosetMinimum_empty {P : Type*} (v : P → ℝ) :
    cosetMinimum ∅ v = 1 := by
  simp [cosetMinimum]

theorem cosetMinimum_bounds {P : Type*} (g : Finset P) (v : P → ℝ)
    (t : ℝ) (ht : t < 1) (hg : ∀ p ∈ g, t < v p) :
    t < cosetMinimum g v ∧ cosetMinimum g v ≤ 1 ∧
      ∀ p ∈ g, cosetMinimum g v ≤ v p := by
  have hm : cosetMinimum g v ∈ insert 1 (g.image v) := Finset.min'_mem _ _
  refine ⟨?_, Finset.min'_le _ 1 (mem_insert_self ..), ?_⟩
  · rcases mem_insert.mp hm with he | he
    · exact he.symm ▸ ht
    · obtain ⟨p, hp, he⟩ := mem_image.mp he
      rw [← he]
      exact hg p hp
  · intro p hp
    exact Finset.min'_le _ _ (mem_insert_of_mem (mem_image_of_mem v hp))

/-- The precise distribution used in the paper. The mass at every point
is (m times the point mass at x plus the coset mass) divided by 1 + m.
The probability of every class-prime event is at least m / (1 + m). -/
theorem explicit_mixture {X P : Type*} [Fintype X]
    (primes a b g : Finset P) (E : P → X → Prop) (x : X)
    (ν : Huppert.Distribution X) (r : ℝ) (hr : 2 ≤ r)
    (hcover : ∀ p ∈ primes, p ∈ a ∨ p ∈ b ∨ p ∈ g)
    (ha : ∀ p ∈ a, E p x)
    (hb : ∀ p ∈ b, ν.event (E p) = 1)
    (hg : ∀ p ∈ g, 1 - 1 / r < ν.event (E p)) :
    let m := cosetMinimum g (fun p => ν.event (E p))
    ∃ μ : Huppert.Distribution X,
      (∀ y, μ.mass y = (m * (Distribution.point x).mass y + ν.mass y) / (1 + m)) ∧
      (r - 1) / (2 * r - 1) < m / (1 + m) ∧
      ∀ p ∈ primes, m / (1 + m) ≤ μ.event (E p) := by
  classical
  let m := cosetMinimum g (fun p => ν.event (E p))
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < 2 * r - 1 := by linarith
  obtain ⟨hmt, hm1, hmg⟩ := cosetMinimum_bounds g (fun p => ν.event (E p))
    (1 - 1 / r) (sub_lt_self _ (one_div_pos.mpr hr0)) hg
  change 1 - 1 / r < m at hmt
  change m ≤ 1 at hm1
  have hmr : r - 1 < m * r := by
    have h := mul_lt_mul_of_pos_right hmt hr0
    rw [sub_mul, one_mul, one_div_mul_cancel hr0.ne'] at h
    exact h
  have hm0 : 0 < m := pos_of_mul_pos_left (lt_trans (by linarith) hmr) hr0.le
  have hd : 0 < 1 + m := by linarith
  have hl : 0 ≤ m / (1 + m) := div_nonneg hm0.le hd.le
  have hu : m / (1 + m) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : 1 - m / (1 + m) = 1 / (1 + m) := by
    apply mul_right_cancel₀ hd.ne'
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne', one_div_mul_cancel hd.ne']
    ring
  refine ⟨Distribution.mixture (Distribution.point x) ν _ hl hu, ?_, ?_, ?_⟩
  · intro y
    change m / (1 + m) * _ + (1 - m / (1 + m)) * _ = (_ + _) / (1 + m)
    rw [he, add_div, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  · exact (div_lt_div_iff₀ hr1 hd).mpr (by nlinarith only [hmr])
  · intro p hp
    rw [Distribution.event_mixture, he]
    rcases hcover p hp with hpa | hrest
    · rw [Distribution.event_point, if_pos (ha p hpa), mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (one_div_pos.mpr hd).le (ν.event_nonneg _))
    · have hpν : m ≤ ν.event (E p) := by
        rcases hrest with hpb | hpg
        · rw [hb p hpb]
          exact hm1
        · exact hmg p hpg
      apply le_add_of_nonneg_of_le (mul_nonneg hl ((Distribution.point x).event_nonneg _))
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right hpν hd.le

/-- Theorem 1.2, probability estimate before choosing weights. -/
theorem distribution_from_partition {X P : Type*} [Fintype X]
    (primes a b g : Finset P) (E : P → X → Prop) (x : X)
    (ν : Huppert.Distribution X) (r : ℝ) (hr : 2 ≤ r)
    (hcover : ∀ p ∈ primes, p ∈ a ∨ p ∈ b ∨ p ∈ g)
    (ha : ∀ p ∈ a, E p x)
    (hb : ∀ p ∈ b, ν.event (E p) = 1)
    (hg : ∀ p ∈ g, 1 - 1 / r < ν.event (E p)) :
    ∃ μ : Huppert.Distribution X,
      ∀ p ∈ primes, (r - 1) / (2 * r - 1) < μ.event (E p) := by
  obtain ⟨μ, _, hstrict, hall⟩ := explicit_mixture primes a b g E x ν r hr hcover ha hb hg
  exact ⟨μ, fun p hp => hstrict.trans_le (hall p hp)⟩

end Huppert
