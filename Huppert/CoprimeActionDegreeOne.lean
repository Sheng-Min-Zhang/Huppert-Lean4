import Huppert.CoprimeActionPrimeIndex
import Huppert.CoprimeActionCommutator

/-!
# A prime-power centralizer index produces a normal p-subgroup

The coprime action gives an invariant Sylow subgroup containing a Sylow
subgroup of the centralizer. The exact index calculation gives N = PC_N(Q),
and hence [N,Q] lies in P. With an abelian supplement, this commutator is
normal, and the image of Q becomes central after factoring it out.
-/

namespace Huppert.CoprimeAction

open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

/-- A p-power centralizer index puts the commutator with a coprimely
acting q-subgroup inside a Q-normalized Sylow p-subgroup of N. -/
theorem commutator_le_sylow_of_prime_power_centralizer_index
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N)
    (k : ℕ)
    (hindex : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index = p ^ k) :
    ∃ P : Sylow p N,
      Q ≤ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) ∧
      ⁅N, Q⁆ ≤ P.toSubgroup.map N.subtype := by
  let C : Subgroup N := (Subgroup.centralizer (Q : Set G)).comap N.subtype
  let P0 : Sylow p C := chosenSylow p C
  have hcentral : Q ≤ Subgroup.centralizer
      ((P0.toSubgroup.map C.subtype).map N.subtype : Set G) := by
    intro a ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨c, _, rfl⟩ := Subgroup.mem_map.mp hn
    have hcQ : ((c : N) : G) ∈ Subgroup.centralizer (Q : Set G) := c.property
    exact (Subgroup.mem_centralizer_iff.mp hcQ a ha).symm
  obtain ⟨P, hP0P, hnorm⟩ :=
    exists_normalized_sylow_containing_centralized_pSubgroup hp hq N Q hQ hnot
      (P0.toSubgroup.map C.subtype) (P0.isPGroup'.map C.subtype) hcentral
  refine ⟨P, hnorm, Subgroup.commutator_le.mpr ?_⟩
  intro n hn a ha
  obtain ⟨u, c, huc⟩ := exists_mul_sylow_of_prime_power_index
    hp C P P0 hP0P k hindex (⟨n, hn⟩ : N)
  have hnuc : n = ((u : N) : G) * ((c : N) : G) :=
    congrArg (fun x : N => (x : G)) huc
  have hcQ : ((c : N) : G) ∈ Subgroup.centralizer (Q : Set G) := c.property
  have hca : Commute ((c : N) : G) a :=
    (Subgroup.mem_centralizer_iff.mp hcQ a ha).symm
  have hu : ((u : N) : G) ∈ P.toSubgroup.map N.subtype :=
    Subgroup.mem_map_of_mem N.subtype u.property
  have hcomm : ⁅((u : N) : G), a⁆ ∈ P.toSubgroup.map N.subtype := by
    have hconj : a * (((u : N) : G)⁻¹) * a⁻¹ ∈ P.toSubgroup.map N.subtype :=
      Subgroup.le_normalizer_iff.mp hnorm a ha _
        ((P.toSubgroup.map N.subtype).inv_mem hu)
    simpa only [commutatorElement_def, mul_assoc] using
      (P.toSubgroup.map N.subtype).mul_mem hu hconj
  rw [hnuc, commutatorElement_mul_left_eq_conj_mul, hca.commutator_eq]
  simpa only [mul_one, mul_inv_cancel, one_mul] using hcomm

/-- The coprime-action commutator is a p-group when the centralizer
index is a power of p. -/
theorem isPGroup_commutator_of_prime_power_centralizer_index
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N)
    (k : ℕ)
    (hindex : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index = p ^ k) :
    IsPGroup p (⁅N, Q⁆ : Subgroup G) := by
  obtain ⟨P, _, hP⟩ := commutator_le_sylow_of_prime_power_centralizer_index
    hp hq N Q hQ hnot k hindex
  exact (P.isPGroup'.map N.subtype).to_le hP

/-- The subgroup used to remove a degree-one vertex is the actual
nontrivial normal p-subgroup [N,Q]. -/
theorem normal_nontrivial_p_commutator_of_prime_power_centralizer_index
    (hp : p.Prime) (hq : q.Prime) (N A Q : Subgroup G)
    [N.Normal] [IsMulCommutative A]
    (hcover : N ⊔ A = ⊤) (hQA : Q ≤ A)
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N)
    (k : ℕ)
    (hindex : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index = p ^ k)
    (hne : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index ≠ 1) :
    (⁅N, Q⁆ : Subgroup G).Normal ∧
      (⁅N, Q⁆ : Subgroup G) ≠ ⊥ ∧ IsPGroup p (⁅N, Q⁆ : Subgroup G) := by
  exact ⟨commutator_normal_of_abelian_supplement N A Q hcover hQA,
    commutator_ne_bot_of_centralizer_index_ne_one N Q hne,
    isPGroup_commutator_of_prime_power_centralizer_index hp hq N Q hQ hnot k hindex⟩

end Huppert.CoprimeAction
