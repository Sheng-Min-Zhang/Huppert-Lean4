import Huppert.CoprimeActionCommutator

/-!
# The coprime acting subgroup acts nontrivially on its commutator

If [N,Q] is a nontrivial p-group and Q is a q-group with (p,q)=1, then
some element of Q fails to centralize [N,Q]. The proof uses powers of one
commutator and the bijectivity of prime-to-p power maps; no enumeration
or stronger coprime-action theorem is assumed.
-/

namespace Huppert.CoprimeAction

open scoped commutatorElement

variable {G : Type*} [Group G] {p q : ℕ}

/-- If a commutator commutes with its second entry, a power killing that
entry also kills the commutator. -/
theorem commutator_pow_eq_one_of_commute
    (n a : G) (r : ℕ) (hcomm : Commute ⁅n, a⁆ a) (ha : a ^ r = 1) :
    ⁅n, a⁆ ^ r = 1 := by
  have hmul : ⁅n, a⁆ * a = MulAut.conj n a := by
    simp [commutatorElement_def, MulAut.conj_apply, mul_assoc]
  calc
    ⁅n, a⁆ ^ r = ⁅n, a⁆ ^ r * a ^ r := by rw [ha, mul_one]
    _ = (⁅n, a⁆ * a) ^ r := (hcomm.mul_pow r).symm
    _ = (MulAut.conj n a) ^ r := by rw [hmul]
    _ = MulAut.conj n (a ^ r) := (map_pow (MulAut.conj n) a r).symm
    _ = 1 := by rw [ha, map_one]

/-- A coprimely acting q-group cannot centralize its nontrivial p-group
commutator with N. -/
theorem not_le_centralizer_commutator_of_coprime
    (N Q : Subgroup G) (hcop : p.Coprime q) (hQ : IsPGroup q Q)
    (hM : IsPGroup p (⁅N, Q⁆ : Subgroup G))
    (hne : (⁅N, Q⁆ : Subgroup G) ≠ ⊥) :
    ¬ Q ≤ Subgroup.centralizer ((⁅N, Q⁆ : Subgroup G) : Set G) := by
  intro hcentral
  apply hne
  apply le_bot_iff.mp
  apply Subgroup.commutator_le.mpr
  intro n hn a ha
  have hm : ⁅n, a⁆ ∈ (⁅N, Q⁆ : Subgroup G) :=
    Subgroup.commutator_mem_commutator hn ha
  have hma : Commute ⁅n, a⁆ a :=
    Subgroup.mem_centralizer_iff.mp (hcentral ha) ⁅n, a⁆ hm
  obtain ⟨k, hak⟩ := hQ (⟨a, ha⟩ : Q)
  have haPow : a ^ q ^ k = 1 := congrArg Subtype.val hak
  have hmPow : (⟨⁅n, a⁆, hm⟩ : (⁅N, Q⁆ : Subgroup G)) ^ q ^ k = 1 := by
    apply Subtype.ext
    exact commutator_pow_eq_one_of_commute n a (q ^ k) hma haPow
  have hmOne : (⟨⁅n, a⁆, hm⟩ : (⁅N, Q⁆ : Subgroup G)) = 1 := by
    apply (hM.powEquiv (hcop.pow_right k)).injective
    change (⟨⁅n, a⁆, hm⟩ : (⁅N, Q⁆ : Subgroup G)) ^ q ^ k = 1 ^ q ^ k
    rw [hmPow, one_pow]
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmOne)

/-- An actual element witnessing nontrivial action on [N,Q]. -/
theorem exists_not_centralizing_commutator_of_coprime
    (N Q : Subgroup G) (hcop : p.Coprime q) (hQ : IsPGroup q Q)
    (hM : IsPGroup p (⁅N, Q⁆ : Subgroup G))
    (hne : (⁅N, Q⁆ : Subgroup G) ≠ ⊥) :
    ∃ a ∈ Q, a ∉ Subgroup.centralizer ((⁅N, Q⁆ : Subgroup G) : Set G) := by
  classical
  by_contra h
  apply not_le_centralizer_commutator_of_coprime N Q hcop hQ hM hne
  intro a ha
  by_contra hnot
  exact h ⟨a, ha, hnot⟩

end Huppert.CoprimeAction
