import Huppert.InvariantSylowAmbient
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Product decompositions from a prime-power subgroup index

If C has p-power index and an ambient Sylow p-subgroup P contains a Sylow
p-subgroup of C, its intersection with C has the full p-part of |C|.
Counting the cosets then proves that every group element is a product pc.
No normality of C and no enumeration are required.
-/

namespace Huppert.CoprimeAction

variable {G : Type*} [Group G]

/-- Inclusion of a subgroup induces an injection between the corresponding
coset types, without any normality assumption. -/
def subgroupCosetEmbedding (C P : Subgroup G) :
    (P ⧸ C.subgroupOf P) ↪ (G ⧸ C) where
  toFun := Quotient.map' P.subtype (by
    intro a b h
    apply QuotientGroup.leftRel_apply.mpr
    have hrel := (QuotientGroup.leftRel_apply (s := C.subgroupOf P)
      (x := a) (y := b)).mp h
    exact hrel)
  inj' := Quotient.ind₂' fun a b h => by
    apply Quotient.sound'
    apply QuotientGroup.leftRel_apply.mpr
    have hrel := (QuotientGroup.leftRel_apply (s := C)
      (x := (a : G)) (y := (b : G))).mp (Quotient.exact' h)
    exact hrel

/-- Equality of the relative and ambient indices makes every group
element a product of an element of P followed by an element of C. -/
theorem exists_mul_of_relIndex_eq_index [Finite G]
    (C P : Subgroup G) (hindex : C.relIndex P = C.index) (g : G) :
    ∃ u : P, ∃ c : C, g = (u : G) * (c : G) := by
  let f := subgroupCosetEmbedding C P
  have hcard : Nat.card (P ⧸ C.subgroupOf P) = Nat.card (G ⧸ C) := by
    rw [← (C.subgroupOf P).index_eq_card, ← C.index_eq_card]
    exact hindex
  have hsurj : Function.Surjective f :=
    (f.injective.bijective_of_nat_card_le hcard.ge).2
  obtain ⟨u, hu⟩ := hsurj (QuotientGroup.mk g)
  induction u using Quotient.inductionOn' with
  | h u =>
    change (QuotientGroup.mk (u : G) : G ⧸ C) = QuotientGroup.mk g at hu
    have hc : (u : G)⁻¹ * g ∈ C := QuotientGroup.eq.mp hu
    exact ⟨u, ⟨(u : G)⁻¹ * g, hc⟩, by simp⟩

variable [Finite G] {p : ℕ}

omit [Finite G] in
/-- A Sylow subgroup containing the included Sylow subgroup of C has
intersection with C equal to that included Sylow subgroup. -/
theorem sylow_subgroupOf_eq_of_contains
    (C : Subgroup G) (P : Sylow p G) (P0 : Sylow p C)
    (hP0P : P0.toSubgroup.map C.subtype ≤ P.toSubgroup) :
    P.toSubgroup.subgroupOf C = P0.toSubgroup := by
  apply P0.is_maximal' P.isPGroup'.comap_subtype
  intro c hc
  exact hP0P (Subgroup.mem_map_of_mem C.subtype hc)

/-- Under p-power index, the index of C within P equals the full index
of C, provided P contains a Sylow subgroup of C. -/
theorem sylow_relIndex_eq_of_prime_power_index
    (hp : p.Prime) (C : Subgroup G) (P : Sylow p G) (P0 : Sylow p C)
    (hP0P : P0.toSubgroup.map C.subtype ≤ P.toSubgroup)
    (k : ℕ) (hindex : C.index = p ^ k) :
    C.relIndex P.toSubgroup = C.index := by
  letI : Fact p.Prime := ⟨hp⟩
  have hsub := sylow_subgroupOf_eq_of_contains C P P0 hP0P
  have hinfcard : Nat.card (C.subgroupOf P.toSubgroup) = Nat.card P0 := by
    calc
      Nat.card (C.subgroupOf P.toSubgroup) =
          Nat.card ((C.subgroupOf P.toSubgroup).map P.toSubgroup.subtype) :=
        (Subgroup.card_subtype P.toSubgroup (C.subgroupOf P.toSubgroup)).symm
      _ = Nat.card ↥(C ⊓ P.toSubgroup) := by rw [Subgroup.subgroupOf_map_subtype]
      _ = Nat.card ↥(P.toSubgroup ⊓ C) := by rw [inf_comm]
      _ = Nat.card ((P.toSubgroup.subgroupOf C).map C.subtype) := by
        rw [Subgroup.subgroupOf_map_subtype]
      _ = Nat.card (P.toSubgroup.subgroupOf C) := Subgroup.card_subtype C _
      _ = Nat.card P0 := by rw [hsub]
  have hfactor : (Nat.card G).factorization p = k + (Nat.card C).factorization p := by
    rw [← C.index_mul_card, hindex,
      Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (Nat.card_pos (α := C)).ne']
    simp only [Finsupp.add_apply, Nat.factorization_pow_self hp]
  have hPcard : Nat.card P = C.index * Nat.card P0 := by
    rw [P.card_eq_multiplicity, hfactor, pow_add, ← P0.card_eq_multiplicity, ← hindex]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C.subgroupOf P.toSubgroup))
  change (C.subgroupOf P.toSubgroup).index * Nat.card (C.subgroupOf P.toSubgroup) = _
  rw [(C.subgroupOf P.toSubgroup).index_mul_card, hinfcard]
  exact hPcard

/-- An actual product decomposition for a subgroup of p-power index and
a Sylow p-subgroup containing one of its Sylow p-subgroups. -/
theorem exists_mul_sylow_of_prime_power_index
    (hp : p.Prime) (C : Subgroup G) (P : Sylow p G) (P0 : Sylow p C)
    (hP0P : P0.toSubgroup.map C.subtype ≤ P.toSubgroup)
    (k : ℕ) (hindex : C.index = p ^ k) (g : G) :
    ∃ u : P, ∃ c : C, g = (u : G) * (c : G) :=
  exists_mul_of_relIndex_eq_index C P.toSubgroup
    (sylow_relIndex_eq_of_prime_power_index hp C P P0 hP0P k hindex) g

end Huppert.CoprimeAction
