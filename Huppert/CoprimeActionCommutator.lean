import Huppert.CoprimeActionAdjacency

/-!
# Commutators with subgroups of an abelian supplement

For G = NA with N normal and A abelian, [N,Q] is normal whenever Q is a
subgroup of A. Modulo any normal subgroup containing [N,Q], the image of Q
is central. A proper centralizer in N ensures that [N,Q] is nontrivial.
-/

namespace Huppert.CoprimeAction

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- A subgroup of an abelian supplement gives a normal commutator subgroup. -/
theorem commutator_normal_of_abelian_supplement
    (N A Q : Subgroup G) [N.Normal] [IsMulCommutative A]
    (hcover : N ⊔ A = ⊤) (hQA : Q ≤ A) : (⁅N, Q⁆ : Subgroup G).Normal := by
  have hAQ : A ≤ Subgroup.normalizer (Q : Set G) := by
    apply Subgroup.le_normalizer_iff.mpr
    intro a ha q hq
    have hcomm : a * q = q * a := setLike_mul_comm ha (hQA hq)
    simpa only [hcomm, mul_inv_cancel_right] using hq
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_le_iff.mp
  rw [← hcover]
  refine sup_le (Subgroup.normalizer_commutator_ge_left N Q) ?_
  intro a ha
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  rw [Subgroup.map_commutator, Subgroup.Normal.map_conj_eq N a,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hAQ ha)]

/-- A proper centralizer in N means that its commutator with Q is nontrivial. -/
theorem commutator_ne_bot_of_centralizer_index_ne_one
    (N Q : Subgroup G)
    (hindex : ((Subgroup.centralizer (Q : Set G)).comap N.subtype).index ≠ 1) :
    (⁅N, Q⁆ : Subgroup G) ≠ ⊥ := by
  intro hbot
  apply hindex
  apply Subgroup.index_eq_one.mpr
  apply top_le_iff.mp
  intro n _
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot n.property

/-- Killing [N,Q] makes the image of Q central when N and an abelian
supplement containing Q generate G. -/
theorem quotient_map_le_center_of_commutator_le
    (N A Q M : Subgroup G) [IsMulCommutative A] [M.Normal]
    (hcover : N ⊔ A = ⊤) (hQA : Q ≤ A) (hcomm : ⁅N, Q⁆ ≤ M) :
    Q.map (QuotientGroup.mk' M) ≤ Subgroup.center (G ⧸ M) := by
  let f := QuotientGroup.mk' M
  have hNcent : N.map f ≤ Subgroup.centralizer (Q.map f : Set (G ⧸ M)) := by
    apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    rw [← Subgroup.map_commutator]
    apply (Subgroup.map_eq_bot_iff (⁅N, Q⁆ : Subgroup G)).mpr
    simpa only [f, QuotientGroup.ker_mk'] using hcomm
  have hAcent : A.map f ≤ Subgroup.centralizer (Q.map f : Set (G ⧸ M)) := by
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := Subgroup.mem_map.mp ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := Subgroup.mem_map.mp hq
    simpa only [map_mul] using congrArg f (setLike_mul_comm (hQA hq0) ha0)
  have hsup : N.map f ⊔ A.map f = ⊤ := by
    rw [← Subgroup.map_sup, hcover]
    exact Subgroup.map_top_of_surjective f (QuotientGroup.mk'_surjective M)
  have htop : (⊤ : Subgroup (G ⧸ M)) ≤
      Subgroup.centralizer (Q.map f : Set (G ⧸ M)) := by
    rw [← hsup]
    exact sup_le hNcent hAcent
  have hQtop := Subgroup.le_centralizer_iff.mpr htop
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hQtop

end Huppert.CoprimeAction
