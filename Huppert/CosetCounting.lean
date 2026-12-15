import Huppert.CosetIntersection
import Huppert.NormalSylow
import Huppert.SylowCentralizerCount
import Huppert.FiniteCover

/-!
# Uniform class-prime probabilities on a normal coset

This is the actual group-theoretic count in part (1) of the manuscript's
coset lemma, together with the equality case of that count.  The only
group hypotheses are finiteness, normality, primality, and prime-to-p index.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The sample space of the left coset xK. -/
def CosetSample (K : Subgroup G) (x : G) := {g : G // x⁻¹ * g ∈ K}

instance cosetSampleNonempty (K : Subgroup G) (x : G) :
    Nonempty (CosetSample K x) :=
  ⟨⟨x, by simp⟩⟩

/-- Left multiplication identifies K with its left coset. -/
def cosetSampleEquiv (K : Subgroup G) (x : G) : K ≃ CosetSample K x where
  toFun k := ⟨x * (k : G), by simp⟩
  invFun g := ⟨x⁻¹ * g.val, g.property⟩
  left_inv k := by
    apply Subtype.ext
    simp
  right_inv g := by
    apply Subtype.ext
    simp

section FiniteGroup

variable [Fintype G] {p : ℕ}

/-- A fixed global finite-type instance keeps all coset distributions on the
same sample space and the same symbolic finite sum. -/
noncomputable instance cosetSampleFintype (K : Subgroup G) (x : G) :
    Fintype (CosetSample K x) := by
  classical
  unfold CosetSample
  infer_instance

theorem cosetSample_card (K : Subgroup G) (x : G) :
    Fintype.card (CosetSample K x) = Nat.card K := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (cosetSampleEquiv K x)).symm

/-- The cell of coset elements centralizing one included Sylow subgroup. -/
noncomputable def sylowCosetCell (K : Subgroup G) (x : G) (P : Sylow p K) :
    Finset (CosetSample K x) := by
  classical
  exact Finset.univ.filter (fun g =>
    g.val ∈ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G))

@[simp] theorem mem_sylowCosetCell (K : Subgroup G) (x : G) (P : Sylow p K)
    (g : CosetSample K x) :
    g ∈ sylowCosetCell K x P ↔
      g.val ∈ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) := by
  classical
  simp [sylowCosetCell]

/-- The finite cell is the same intersection as the ambient coset-intersection
set; this equivalence only rearranges subtype witnesses. -/
noncomputable def sylowCosetCellEquiv (K : Subgroup G) (x : G) (P : Sylow p K) :
    ↥(sylowCosetCell K x P) ≃
      ↥(cosetIntersection K
        (Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G)) x) where
  toFun g := ⟨g.val.val,
    ⟨g.val.property, (mem_sylowCosetCell K x P g.val).mp g.property⟩⟩
  invFun g := ⟨⟨g.val, g.property.1⟩,
    (mem_sylowCosetCell K x P ⟨g.val, g.property.1⟩).mpr g.property.2⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv g := by
    apply Subtype.ext
    rfl

theorem sylowCosetCell_card_eq_ncard (K : Subgroup G) (x : G) (P : Sylow p K) :
    (sylowCosetCell K x P).card =
      (cosetIntersection K
        (Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G)) x).ncard := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (sylowCosetCellEquiv K x P)

/-- Every cell has size at most the order of the centralizer inside K. -/
theorem sylowCosetCell_card_le (K : Subgroup G) (x : G) (P : Sylow p K) :
    (sylowCosetCell K x P).card ≤
      Nat.card ↥(Subgroup.centralizer (P : Set K)) := by
  rw [sylowCosetCell_card_eq_ncard]
  have hcard :
      Nat.card ↥(K ⊓ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G)) =
        Nat.card ↥(Subgroup.centralizer (P : Set K)) := by
    rw [inf_comm, ← map_centralizer_subtype_eq_inf K P.toSubgroup]
    exact Subgroup.card_map_of_injective K.subtype_injective
  exact (cosetIntersection_ncard_le K
    (Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G)) x).trans_eq hcard

/-- Sylow conjugacy gives a common cell-size bound using any fixed Sylow P. -/
theorem sylowCosetCell_card_le_fixed (hp : p.Prime)
    (K : Subgroup G) (x : G) (P Q : Sylow p K) :
    (sylowCosetCell K x Q).card ≤
      Nat.card ↥(Subgroup.centralizer (P : Set K)) := by
  exact (sylowCosetCell_card_le K x Q).trans_eq (sylow_centralizer_card_eq hp Q P)

/-- The complement of the desired divisibility event is exactly the union
of the Sylow centralizer cells. -/
theorem coset_bad_event_iff (hp : p.Prime) (K : Subgroup G) [K.Normal]
    (hK : ¬ p ∣ K.index) (x : G) (g : CosetSample K x) :
    ¬ p ∣ classSize g.val ↔ ∃ P : Sylow p K, g ∈ sylowCosetCell K x P := by
  simp only [mem_sylowCosetCell]
  exact not_dvd_classSize_iff_exists_sylow_normal_centralized hp K hK g.val

/-- The exact denominator identity for the finite probability cover. -/
theorem coset_counting_volume (hp : p.Prime) (K : Subgroup G) (x : G)
    [Fintype (Sylow p K)] (P : Sylow p K) :
    Fintype.card (CosetSample K x) = normalizerCentralizerIndex P *
      (Fintype.card (Sylow p K) * Nat.card ↥(Subgroup.centralizer (P : Set K))) := by
  rw [cosetSample_card]
  have hvolume := sylow_centralizer_volume hp P
  rw [Nat.card_eq_fintype_card (α := Sylow p K)] at hvolume
  calc
    Nat.card K = Fintype.card (Sylow p K) *
        Nat.card ↥(Subgroup.centralizer (P : Set K)) * normalizerCentralizerIndex P :=
      hvolume.symm
    _ = normalizerCentralizerIndex P *
        (Fintype.card (Sylow p K) * Nat.card ↥(Subgroup.centralizer (P : Set K))) := by
      ac_rfl

/-- Part (1) of the manuscript's coset lemma, with the exact normalizer index.
No counting estimate is an assumption: it follows from the cells above. -/
theorem uniform_coset_classSize_bound (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K) :
    1 - 1 / (normalizerCentralizerIndex P : ℝ) ≤
      (Distribution.uniform : Distribution (CosetSample K x)).event
        (fun g => p ∣ classSize g.val) := by
  classical
  letI : Fintype (Sylow p K) := Fintype.ofFinite _
  exact Distribution.uniform_event_ge_of_finite_cover
    (fun Q : Sylow p K => sylowCosetCell K x Q)
    (fun g : CosetSample K x => p ∣ classSize g.val)
    (Nat.card ↥(Subgroup.centralizer (P : Set K))) (normalizerCentralizerIndex P)
    (normalizerCentralizerIndex_pos P)
    (coset_bad_event_iff hp K hK x)
    (sylowCosetCell_card_le_fixed hp K x P)
    (coset_counting_volume hp K x P)

/-- Equality in the uniform bound forces every Sylow centralizer cell to
have full size, and distinct Sylow cells to be disjoint. -/
theorem uniform_coset_bound_equality (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K)
    (heq : (Distribution.uniform : Distribution (CosetSample K x)).event
      (fun g => p ∣ classSize g.val) = 1 - 1 / (normalizerCentralizerIndex P : ℝ)) :
    (∀ Q : Sylow p K, (sylowCosetCell K x Q).card =
      Nat.card ↥(Subgroup.centralizer (P : Set K))) ∧
    Pairwise (fun Q R : Sylow p K =>
      Disjoint (sylowCosetCell K x Q) (sylowCosetCell K x R)) := by
  classical
  letI : Fintype (Sylow p K) := Fintype.ofFinite _
  exact Distribution.equality_of_uniform_finite_cover
    (fun Q : Sylow p K => sylowCosetCell K x Q)
    (fun g : CosetSample K x => p ∣ classSize g.val)
    (Nat.card ↥(Subgroup.centralizer (P : Set K))) (normalizerCentralizerIndex P)
    (normalizerCentralizerIndex_pos P)
    (coset_bad_event_iff hp K hK x)
    (sylowCosetCell_card_le_fixed hp K x P)
    (coset_counting_volume hp K x P) heq

end FiniteGroup

end Huppert
