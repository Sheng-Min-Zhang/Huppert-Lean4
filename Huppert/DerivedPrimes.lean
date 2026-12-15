import Huppert.SylowCentralizerCount
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Abelianization.Defs
import Lean.Elab.Tactic.Omega

/-!
# Derived-subgroup primes and normalizer-centralizer indices

The preliminary equivalence in the manuscript is proved using mathlib's
Burnside normal p-complement theorem. No external theorem parameter or
new axiom is introduced. The transfer kernel has order prime to p, and
the derived subgroup lies in that kernel when N(P) centralizes P.
-/

namespace Huppert

variable {G : Type*} [Group G] {p : ℕ}

/-- Relative index one is exactly containment of the normalizer in the
centralizer. -/
theorem normalizerCentralizerIndex_eq_one_iff (P : Sylow p G) :
    normalizerCentralizerIndex P = 1 ↔
      Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) :=
  Subgroup.relIndex_eq_one

section FiniteGroup

variable [Finite G]

open scoped IsMulCommutative in
/-- Burnside's transfer kernel contains G' and has order prime to p when
the Sylow normalizer centralizes the Sylow subgroup. -/
theorem not_dvd_card_commutator_of_normalizer_le_centralizer
    (hp : p.Prime) (P : Sylow p G)
    (hNC : Subgroup.normalizer (P : Set G) ≤
      Subgroup.centralizer (P : Set G)) :
    ¬ p ∣ Nat.card (commutator G) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsMulCommutative P :=
    ⟨⟨fun a b => Subtype.ext (hNC (Subgroup.le_normalizer b.2) a a.2)⟩⟩
  have hderived : commutator G ≤ (MonoidHom.transferSylow P hNC).ker :=
    Abelianization.commutator_subset_ker (MonoidHom.transferSylow P hNC)
  intro hdiv
  exact MonoidHom.not_dvd_card_ker_transferSylow P hNC
    (hdiv.trans (Subgroup.card_dvd_of_le hderived))

/-- A prime dividing the order of G' gives an index strictly greater than
one, for every Sylow subgroup for that prime. -/
theorem one_lt_normalizerCentralizerIndex_of_dvd_commutator
    (hp : p.Prime) (P : Sylow p G) (hdiv : p ∣ Nat.card (commutator G)) :
    1 < normalizerCentralizerIndex P := by
  have hne : normalizerCentralizerIndex P ≠ 1 := by
    intro heq
    exact not_dvd_card_commutator_of_normalizer_le_centralizer hp P
      ((normalizerCentralizerIndex_eq_one_iff P).mp heq) hdiv
  have hpos := normalizerCentralizerIndex_pos P
  omega

/-- The integer lower bound needed for the r=2 coset estimate. -/
theorem two_le_normalizerCentralizerIndex_of_dvd_commutator
    (hp : p.Prime) (P : Sylow p G) (hdiv : p ∣ Nat.card (commutator G)) :
    2 ≤ normalizerCentralizerIndex P :=
  one_lt_normalizerCentralizerIndex_of_dvd_commutator hp P hdiv

omit [Finite G] in
/-- Conversely, if p does not divide |G'| then [N(P),P] is contained in
P intersect G', which is trivial, so N(P) centralizes P. -/
theorem normalizer_le_centralizer_of_not_dvd_commutator
    (hp : p.Prime) (P : Sylow p G) (hnot : ¬ p ∣ Nat.card (commutator G)) :
    Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpinf : IsPGroup p ↥(P.toSubgroup ⊓ commutator G) :=
    P.isPGroup'.to_le inf_le_left
  have hcard : Nat.card ↥(P.toSubgroup ⊓ commutator G) = 1 :=
    hpinf.card_eq_or_dvd.resolve_right (fun h =>
      hnot (h.trans (Subgroup.card_dvd_of_le inf_le_right)))
  have hbot : P.toSubgroup ⊓ commutator G = ⊥ := Subgroup.card_eq_one.mp hcard
  have hcommP : ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤ P.toSubgroup :=
    Subgroup.le_normalizer_iff_commutator_le_right.mp le_rfl
  have hcommD : ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤ commutator G :=
    Subgroup.commutator_mono le_top le_top
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  apply le_bot_iff.mp
  calc
    ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤
        P.toSubgroup ⊓ commutator G := le_inf hcommP hcommD
    _ = ⊥ := hbot

/-- The equivalence used in the preliminary lemmas of the manuscript. -/
theorem dvd_card_commutator_iff_one_lt_normalizerCentralizerIndex
    (hp : p.Prime) (P : Sylow p G) :
    p ∣ Nat.card (commutator G) ↔ 1 < normalizerCentralizerIndex P := by
  constructor
  · exact one_lt_normalizerCentralizerIndex_of_dvd_commutator hp P
  · intro hindex
    by_contra hnot
    have heq : normalizerCentralizerIndex P = 1 :=
      (normalizerCentralizerIndex_eq_one_iff P).mpr
        (normalizer_le_centralizer_of_not_dvd_commutator hp P hnot)
    exact (ne_of_gt hindex) heq

end FiniteGroup
end Huppert
