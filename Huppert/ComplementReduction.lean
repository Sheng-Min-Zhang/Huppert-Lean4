import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Nat.Find

/-!
# Complementing an abelian normal subgroup in a Frattini-free finite group

Among the subgroups supplementing the given abelian normal subgroup, choose
one of least cardinality.  A nontrivial intersection is normal in the whole
group.  Since the Frattini subgroup is trivial, a maximal subgroup avoids
that intersection and yields a smaller supplement, a contradiction.

The proof uses well-ordering and subgroup identities.  It does not enumerate
subgroups.  The final theorem supplies an actual semidirect-product group
isomorphism using the conjugation action of the complement.
-/

namespace Huppert.ComplementReduction

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Natural-number well-ordering chooses a supplement of least cardinality. -/
theorem exists_least_supplement (V : Subgroup G) :
    ∃ H : Subgroup G, V ⊔ H = ⊤ ∧
      ∀ K : Subgroup G, V ⊔ K = ⊤ → Nat.card H ≤ Nat.card K := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ H : Subgroup G, V ⊔ H = ⊤ ∧ Nat.card H = n
  have hex : ∃ n, P n := ⟨Nat.card (⊤ : Subgroup G), ⊤, by simp, rfl⟩
  obtain ⟨H, hH, hcard⟩ := Nat.find_spec hex
  refine ⟨H, hH, ?_⟩
  intro K hK
  rw [hcard]
  exact Nat.find_min' hex ⟨K, hK, rfl⟩

/-- The intersection of an abelian normal subgroup with a supplement is
normal in the ambient group. -/
theorem inf_normal_of_abelian_supplement (V H : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hVH : V ⊔ H = ⊤) :
    (V ⊓ H).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hVH]
  apply sup_le
  · have hcent : V ≤ Subgroup.centralizer ((V ⊓ H : Subgroup G) : Set G) := by
      intro v hv
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      exact setLike_mul_comm hx.1 hv
    exact hcent.trans (Subgroup.centralizer_le_normalizer _)
  · have hHV : H ≤ Subgroup.normalizer (V : Set G) :=
      Subgroup.le_normalizer_of_normal
    have hHH : H ≤ Subgroup.normalizer (H : Set G) := Subgroup.le_normalizer
    exact (le_inf hHV hHH).trans Subgroup.inf_normalizer_le_normalizer_inf

/-- A nontrivial subgroup in a Frattini-free group is avoided by some maximal
subgroup. This is the defining intersection property of the Frattini group. -/
theorem exists_coatom_not_containing (hfrat : frattini G = ⊥)
    (R : Subgroup G) (hR : R ≠ ⊥) :
    ∃ M : Subgroup G, IsCoatom M ∧ ¬R ≤ M := by
  classical
  by_contra hnone
  have hle : R ≤ frattini G := by
    rw [frattini, Order.radical, le_iInf_iff]
    intro M
    rw [le_iInf_iff]
    intro hM
    by_contra hRM
    exact hnone ⟨M, hM, hRM⟩
  exact hR (le_bot_iff.mp (hfrat ▸ hle))

/-- Dedekind's subgroup identity in the form used to reduce a supplement. -/
theorem eq_sup_inf_of_normal_sup_top (R H M : Subgroup G) [R.Normal]
    (hRH : R ≤ H) (hRM : R ⊔ M = ⊤) : H = R ⊔ (H ⊓ M) := by
  apply SetLike.coe_injective
  calc
    (H : Set G) = (↑(R ⊔ M) : Set G) ∩ H := by
      rw [hRM, Subgroup.coe_top, Set.univ_inter]
    _ = (R : Set G) * (M : Set G) ∩ H := by rw [Subgroup.normal_mul]
    _ = (R : Set G) * ↑(M ⊓ H) := (Subgroup.mul_inf_assoc R M H hRH).symm
    _ = (↑(R ⊔ (M ⊓ H)) : Set G) := (Subgroup.normal_mul R (M ⊓ H)).symm
    _ = (↑(R ⊔ (H ⊓ M)) : Set G) := by rw [inf_comm M H]

/-- A least-order supplement to an abelian normal subgroup is disjoint from
it when the ambient Frattini subgroup is trivial. -/
theorem least_supplement_disjoint [Finite G] (V H : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hfrat : frattini G = ⊥)
    (hVH : V ⊔ H = ⊤)
    (hmin : ∀ K : Subgroup G, V ⊔ K = ⊤ → Nat.card H ≤ Nat.card K) :
    Disjoint V H := by
  classical
  apply disjoint_iff.mpr
  by_contra hne
  let R : Subgroup G := V ⊓ H
  letI : R.Normal := inf_normal_of_abelian_supplement V H hVH
  obtain ⟨M, hM, hnot⟩ := exists_coatom_not_containing hfrat R hne
  have hRM : R ⊔ M = ⊤ := by
    rw [sup_comm]
    exact codisjoint_iff.mp (hM.not_le_iff_codisjoint.mp hnot)
  have hdecomp : H = R ⊔ (H ⊓ M) :=
    eq_sup_inf_of_normal_sup_top R H M inf_le_right hRM
  have hnew : V ⊔ (H ⊓ M) = ⊤ := by
    calc
      V ⊔ (H ⊓ M) = (V ⊔ R) ⊔ (H ⊓ M) := by
        rw [sup_eq_left.mpr (show R ≤ V from inf_le_left)]
      _ = V ⊔ (R ⊔ (H ⊓ M)) := sup_assoc _ _ _
      _ = V ⊔ H := by rw [← hdecomp]
      _ = ⊤ := hVH
  have hEq : H ⊓ M = H := Subgroup.eq_of_le_of_card_ge inf_le_left
    (hmin (H ⊓ M) hnew)
  have hHM : H ≤ M := by rw [← hEq]; exact inf_le_right
  exact hnot ((show R ≤ H from inf_le_right).trans hHM)

/-- Every abelian normal subgroup of a finite group with trivial Frattini
subgroup has an actual complement, with unique product decomposition. -/
theorem exists_complement_of_frattini_eq_bot [Finite G] (V : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hfrat : frattini G = ⊥) :
    ∃ H : Subgroup G, V.IsComplement' H := by
  obtain ⟨H, hVH, hmin⟩ := exists_least_supplement V
  have hdis := least_supplement_disjoint V H hfrat hVH hmin
  refine ⟨H, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdis ?_⟩
  rw [← Subgroup.normal_mul, hVH, Subgroup.coe_top]

/-- The complement-existence conclusion expressed by lattice conditions. -/
theorem exists_disjoint_supplement_of_frattini_eq_bot [Finite G] (V : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hfrat : frattini G = ⊥) :
    ∃ H : Subgroup G, Disjoint V H ∧ V ⊔ H = ⊤ := by
  obtain ⟨H, hH⟩ := exists_complement_of_frattini_eq_bot V hfrat
  exact ⟨H, hH.disjoint, hH.sup_eq_top⟩

/-- The actual conjugation action of a subgroup on a normal subgroup. -/
noncomputable def complementAction (V H : Subgroup G) [V.Normal] : H →* MulAut V :=
  (V.normalizerMonoidHom).comp
    (Subgroup.inclusion (V.normalizer_eq_top ▸ le_top))

/-- The complement constructed above identifies the ambient group with
the corresponding semidirect product, with its genuine conjugation action. -/
theorem exists_complement_and_semidirect [Finite G] (V : Subgroup G)
    [V.Normal] [IsMulCommutative V] (hfrat : frattini G = ⊥) :
    ∃ H : Subgroup G, V.IsComplement' H ∧
      Nonempty (V ⋊[complementAction V H] H ≃* G) := by
  obtain ⟨H, hH⟩ := exists_complement_of_frattini_eq_bot V hfrat
  exact ⟨H, hH, ⟨SemidirectProduct.mulEquivSubgroup hH⟩⟩

end Huppert.ComplementReduction
