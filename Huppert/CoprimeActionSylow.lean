import Huppert.NormalSylow
import Huppert.SylowCentralizerCount
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.GroupWithZero.Action.End

/-!
# Invariant Sylow subgroups under a coprime prime-group action

A q-group acting by automorphisms on a finite q'-group fixes a Sylow
p-subgroup. The proof counts the Sylow set symbolically and applies the
prime-group fixed-point theorem. A separate interface converts an actual
ambient conjugation action into containment in the ambient normalizer.
-/

namespace Huppert

open scoped Pointwise

variable {A N : Type*} [Group A] [Group N] [Finite N]
variable [MulDistribMulAction A N] {p q : ℕ}

/-- A prime-group action of coprime order fixes a Sylow subgroup. This is
an existence argument on the Sylow set, without enumeration. -/
theorem exists_invariant_sylow_of_prime_not_dvd_card
    (hp : p.Prime) (hq : q.Prime) (hA : IsPGroup q A)
    (hnot : ¬ q ∣ Nat.card N) :
    ∃ P : Sylow p N, ∀ a : A, a • P = P := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hcount : Nat.card (Sylow p N) ∣ Nat.card N :=
    (chosenSylow p N).card_dvd_index.trans (chosenSylow p N).toSubgroup.index_dvd_card
  have hnotSylow : ¬ q ∣ Nat.card (Sylow p N) := fun h => hnot (h.trans hcount)
  obtain ⟨P, hP⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p N) hnotSylow
  exact ⟨P, hP⟩

end Huppert

namespace Huppert

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

/-- In a normal q'-subgroup, an ambient q-subgroup normalizes some Sylow
p-subgroup after its actual inclusion into the ambient group. -/
theorem exists_sylow_normalized_by_pSubgroup
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N) :
    ∃ P : Sylow p N,
      Q ≤ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) := by
  let phi : Q →* MulAut N := (MulAut.conjNormal (H := N)).comp Q.subtype
  letI : MulDistribMulAction Q N := MulDistribMulAction.compHom N phi
  obtain ⟨P, hP⟩ := exists_invariant_sylow_of_prime_not_dvd_card hp hq hQ hnot
  refine ⟨P, Subgroup.le_normalizer_iff.mpr ?_⟩
  intro a ha x hx
  obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
  have hsmul : (⟨a, ha⟩ : Q) • P.toSubgroup = P.toSubgroup :=
    congrArg Sylow.toSubgroup (hP ⟨a, ha⟩)
  have hnsmul : (⟨a, ha⟩ : Q) • n ∈ P.toSubgroup := by
    rw [← hsmul]
    exact Subgroup.smul_mem_pointwise_smul n (⟨a, ha⟩ : Q) P.toSubgroup hn
  have hmem := Subgroup.mem_map_of_mem N.subtype hnsmul
  change a * (n : G) * a⁻¹ ∈ P.toSubgroup.map N.subtype at hmem
  exact hmem

end Huppert
