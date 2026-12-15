import Huppert.NormalHallSplit
import Huppert.RepresentationBlocks

/-!
# The normal q-complement needed by the linear block argument

Only the singleton `{q}` is passed to `normalHallSubgroup`. The prescribed
prime set tau may therefore be an arbitrary set. Normality of Y and an
abelian quotient give derived-prime avoidance from `q ∤ |Y|`. Every Sylow
q-subgroup supplements the constructed normal subgroup. If that Sylow
fixes the blocks, the normal subgroup inherits transitivity on them.
-/

namespace Huppert.LinearHallPrimes

open scoped Pointwise

variable {H : Type*} [Group H]

/-- Primality data for the singleton used in the actual construction. -/
def singletonPrimes (q : ℕ) (hq : q.Prime) : ∀ p ∈ ({q} : Finset ℕ), p.Prime := by
  intro p hp
  have he : p = q := Finset.mem_singleton.mp hp
  exact he.symm ▸ hq

/-- The actual normal q-complement, constructed in the abelianization. -/
def primeComplement (q : ℕ) (hq : q.Prime) : Subgroup H :=
  normalHallSubgroup {q} (singletonPrimes q hq)

instance primeComplement_normal (q : ℕ) (hq : q.Prime) :
    (primeComplement (H := H) q hq).Normal := by
  unfold primeComplement
  infer_instance

/-- Every p-subgroup for p distinct from q lies in J_q. -/
theorem pSubgroup_le_primeComplement (q : ℕ) (hq : q.Prime)
    {p : ℕ} (hp : p.Prime) (hpq : p ≠ q) (P : Subgroup H) (hP : IsPGroup p P) :
    P ≤ primeComplement q hq :=
  pSubgroup_le_normalHallSubgroup {q} (singletonPrimes q hq) hp
    (fun h => hpq (Finset.mem_singleton.mp h)) P hP

/-- In particular, all ambient p-Sylows for p distinct from q lie in J_q. -/
theorem sylow_le_primeComplement (q : ℕ) (hq : q.Prime)
    {p : ℕ} (hp : p.Prime) (hpq : p ≠ q) (P : Sylow p H) :
    P.toSubgroup ≤ primeComplement q hq :=
  pSubgroup_le_primeComplement q hq hp hpq P.toSubgroup P.isPGroup'

section Finite

variable [Fintype H]

omit [Fintype H] in
/-- The hypotheses on Y imply the singleton derived-prime exclusion. -/
theorem singleton_disjoint_derived (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] (q : ℕ) (hY : ¬ q ∣ Nat.card Y) :
    Disjoint ({q} : Finset ℕ) (derivedPrimes H) := by
  apply Finset.disjoint_left.mpr
  intro p hp hpd
  have he : p = q := Finset.mem_singleton.mp hp
  subst p
  have hle : commutator H ≤ Y :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  exact hY ((Nat.dvd_of_mem_primeFactors hpd).trans (Subgroup.card_dvd_of_le hle))

/-- The constructed J_q has order prime to q. -/
theorem not_dvd_card_primeComplement (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] (q : ℕ) (hq : q.Prime) (hY : ¬ q ∣ Nat.card Y) :
    ¬ q ∣ Nat.card (primeComplement (H := H) q hq) :=
  not_dvd_card_normalHallSubgroup {q} (singletonPrimes q hq)
    (singleton_disjoint_derived Y q hY) (Finset.mem_singleton_self q)

/-- Every Sylow q-subgroup supplements J_q. The proof uses only index
divisibility and the singleton prime support of the J_q index. -/
theorem primeComplement_sup_sylow (q : ℕ) (hq : q.Prime) (Q : Sylow q H) :
    primeComplement q hq ⊔ Q.toSubgroup = ⊤ := by
  letI : Fact q.Prime := ⟨hq⟩
  apply Subgroup.index_eq_one.mp
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hpdiv
  have hpJ : p ∣ (primeComplement (H := H) q hq).index :=
    hpdiv.trans (Subgroup.index_dvd_of_le le_sup_left)
  have hpq : p = q := Finset.mem_singleton.mp
    (prime_mem_of_dvd_normalHallSubgroup_index {q} (singletonPrimes q hq) hp hpJ)
  subst p
  exact Q.not_dvd_index (hpdiv.trans (Subgroup.index_dvd_of_le le_sup_right))

/-- Actual element-by-element decomposition H = J_q Q, for every Sylow Q. -/
theorem exists_primeComplement_mul_sylow (q : ℕ) (hq : q.Prime)
    (Q : Sylow q H) (h : H) :
    ∃ j : primeComplement (H := H) q hq, ∃ x : Q, (j : H) * (x : H) = h := by
  have hh : h ∈ (primeComplement (H := H) q hq : Set H) * (Q.toSubgroup : Set H) := by
    rw [← Subgroup.normal_mul, primeComplement_sup_sylow q hq Q]
    trivial
  obtain ⟨j, hj, x, hx, hjx⟩ := hh
  exact ⟨⟨j, hj⟩, ⟨x, hx⟩, hjx⟩

/-- Under the Y hypothesis, each Sylow Q is an actual complement of J_q. -/
theorem primeComplement_isComplement (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] (q : ℕ) (hq : q.Prime) (hY : ¬ q ∣ Nat.card Y)
    (Q : Sylow q H) : (primeComplement (H := H) q hq).IsComplement' Q.toSubgroup := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨n, hn⟩ := Q.isPGroup'.exists_card_eq
  have hcop : (Nat.card (primeComplement (H := H) q hq)).Coprime (Nat.card Q) := by
    rw [hn]
    exact hq.coprime_pow_of_not_dvd (not_dvd_card_primeComplement Y q hq hY)
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    (Subgroup.disjoint_of_coprime_natCard hcop)
  rw [← Subgroup.normal_mul, primeComplement_sup_sylow q hq Q]
  rfl

/-- A set-indexed version makes explicit that no finiteness of tau is
required to obtain the q-complement and every non-q Sylow containment. -/
theorem exists_primeComplement_for_set (tau : Set ℕ)
    (hprime : ∀ p ∈ tau, p.Prime) (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] (hY : ∀ p ∈ tau, ¬ p ∣ Nat.card Y)
    (q : ℕ) (hqtau : q ∈ tau) :
    ∃ J : Subgroup H, J.Normal ∧ ¬ q ∣ Nat.card J ∧
      (∀ p, p.Prime → p ≠ q → ∀ P : Sylow p H, P.toSubgroup ≤ J) ∧
      (∀ Q : Sylow q H, J.IsComplement' Q.toSubgroup) := by
  refine ⟨primeComplement q (hprime q hqtau), inferInstance,
    not_dvd_card_primeComplement Y q (hprime q hqtau) (hY q hqtau), ?_, ?_⟩
  · intro p hp hpq P
    exact sylow_le_primeComplement q (hprime q hqtau) hp hpq P
  · intro Q
    exact primeComplement_isComplement Y q (hprime q hqtau) (hY q hqtau) Q

section Action

variable {Ω : Type*} [MulAction H Ω] [MulAction.IsPretransitive H Ω]

/-- If Q fixes the index set pointwise, J_q inherits transitivity from H. -/
theorem primeComplement_isPretransitive (q : ℕ) (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ h ∈ Q, ∀ a : Ω, h • a = a) :
    MulAction.IsPretransitive (primeComplement (H := H) q hq) Ω := by
  constructor
  intro a b
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H a b
  obtain ⟨j, x, hjx⟩ := exists_primeComplement_mul_sylow q hq Q h
  refine ⟨j, ?_⟩
  change (j : H) • a = b
  rw [← hjx, mul_smul, hQ (x : H) x.property a] at hh
  exact hh

end Action

end Finite

section Blocks

open RepresentationBlocks

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [Fintype H]
  (rho : Representation k H W) [Representation.IsIrreducible rho]

/-- The actual block action of the normal q-complement is transitive
when the q-Sylow fixes every block. -/
theorem primeComplement_transitive_on_blocks (S : System rho)
    (q : ℕ) (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ h ∈ Q, ∀ U : S.blocks, translate rho h (U : Submodule k W) = U) :
    letI := S.indexAction
    MulAction.IsPretransitive (primeComplement (H := H) q hq) S.blocks := by
  letI := S.indexAction
  letI := S.isPretransitive
  apply primeComplement_isPretransitive q hq Q
  intro h hh U
  exact Subtype.ext (hQ h hh U)

end Blocks

end Huppert.LinearHallPrimes
