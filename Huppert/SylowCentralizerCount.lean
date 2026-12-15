import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Sylow centralizer volumes

The index used in the manuscript is [N_K(P) : C_K(P)].  This file proves
its positivity, the associated volume identity, and independence of the
centralizer cardinality from the choice of Sylow subgroup.

No relationship with the derived subgroup, and no Burnside theorem, is
assumed or asserted here.
-/

namespace Huppert

variable {K : Type*} [Group K] {p : ℕ}

/-- The normalizer-to-centralizer index attached to a Sylow subgroup. -/
noncomputable def normalizerCentralizerIndex (P : Sylow p K) : ℕ :=
  (Subgroup.centralizer (P : Set K)).relIndex
    (Subgroup.normalizer (P : Set K))

/-- A fixed choice of a Sylow subgroup, used only to give the invariant
a canonical definition.  Subsequent theorems remove dependence on this choice. -/
noncomputable def chosenSylow (p : ℕ) (K : Type*) [Group K] : Sylow p K :=
  Classical.choice (inferInstance : Nonempty (Sylow p K))

/-- The canonical value n_p(K) of the normalizer-to-centralizer index. -/
noncomputable def sylowNormalizerIndex (p : ℕ) (K : Type*) [Group K] : ℕ :=
  normalizerCentralizerIndex (chosenSylow p K)

/-- Transporting a set by a group automorphism transports its centralizer
bijectively. -/
def centralizerImageEquiv (e : K ≃* K) (s : Set K) :
    ↥(Subgroup.centralizer s) ≃ ↥(Subgroup.centralizer (e '' s)) where
  toFun a := ⟨e a, by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨z, hz, rfl⟩
    simpa only [map_mul] using
      congrArg e (Subgroup.mem_centralizer_iff.mp a.property z hz)⟩
  invFun a := ⟨e.symm a, by
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using
      (Subgroup.mem_centralizer_iff.mp a.property (e z) ⟨z, hz, rfl⟩)⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_apply a
  right_inv a := by
    apply Subtype.ext
    exact e.apply_symm_apply a

/-- Conjugating a Sylow subgroup preserves its centralizer cardinality. -/
theorem sylow_centralizer_card_smul (P : Sylow p K) (g : K) :
    Nat.card ↥(Subgroup.centralizer (P : Set K)) =
      Nat.card ↥(Subgroup.centralizer ((g • P : Sylow p K) : Set K)) := by
  change Nat.card ↥(Subgroup.centralizer (P : Set K)) =
    Nat.card ↥(Subgroup.centralizer ((MulAut.conj g) '' (P : Set K)))
  exact Nat.card_congr (centralizerImageEquiv (MulAut.conj g) (P : Set K))

section FiniteGroup

variable [Finite K]

/-- The normalizer-to-centralizer index is a positive integer. -/
theorem normalizerCentralizerIndex_pos (P : Sylow p K) :
    0 < normalizerCentralizerIndex P := by
  exact Nat.pos_of_ne_zero
    ((Subgroup.centralizer (P : Set K)).subgroupOf
      (Subgroup.normalizer (P : Set K))).index_ne_zero_of_finite

/-- The volume identity behind the uniform coset probability estimate. -/
theorem sylow_centralizer_volume (hp : p.Prime) (P : Sylow p K) :
    Nat.card (Sylow p K) * Nat.card ↥(Subgroup.centralizer (P : Set K)) *
      normalizerCentralizerIndex P = Nat.card K := by
  letI : Fact p.Prime := ⟨hp⟩
  let C : Subgroup K := Subgroup.centralizer (P : Set K)
  let N : Subgroup K := Subgroup.normalizer (P : Set K)
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer (P : Set K)
  have hSylow : Nat.card (Sylow p K) = N.index := P.card_eq_index_normalizer
  change Nat.card (Sylow p K) * Nat.card C * C.relIndex N = Nat.card K
  rw [hSylow]
  calc
    N.index * Nat.card C * C.relIndex N =
        Nat.card C * (C.relIndex N * N.index) := by ac_rfl
    _ = Nat.card C * C.index := by rw [Subgroup.relIndex_mul_index hCN]
    _ = Nat.card K := C.card_mul_index

/-- All Sylow subgroups for a fixed prime have centralizers of the same size. -/
theorem sylow_centralizer_card_eq (hp : p.Prime) (P Q : Sylow p K) :
    Nat.card ↥(Subgroup.centralizer (P : Set K)) =
      Nat.card ↥(Subgroup.centralizer (Q : Set K)) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K P Q
  rw [← hg]
  exact sylow_centralizer_card_smul P g

/-- The index itself is independent of the choice of Sylow subgroup. -/
theorem normalizerCentralizerIndex_eq (hp : p.Prime) (P Q : Sylow p K) :
    normalizerCentralizerIndex P = normalizerCentralizerIndex Q := by
  have hcentralizers := sylow_centralizer_card_eq hp P Q
  have hP := sylow_centralizer_volume hp P
  have hQ := sylow_centralizer_volume hp Q
  rw [← hcentralizers] at hQ
  have hpositive : 0 < Nat.card (Sylow p K) *
      Nat.card ↥(Subgroup.centralizer (P : Set K)) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpositive (hP.trans hQ.symm)

/-- Any Sylow subgroup computes the canonical index n_p(K). -/
theorem normalizerCentralizerIndex_eq_sylowNormalizerIndex
    (hp : p.Prime) (P : Sylow p K) :
    normalizerCentralizerIndex P = sylowNormalizerIndex p K :=
  normalizerCentralizerIndex_eq hp P (chosenSylow p K)

end FiniteGroup

/-- The canonical index is positive for every finite group. -/
theorem sylowNormalizerIndex_pos (p : ℕ) (K : Type*) [Group K] [Finite K] :
    0 < sylowNormalizerIndex p K :=
  normalizerCentralizerIndex_pos (chosenSylow p K)

end Huppert
