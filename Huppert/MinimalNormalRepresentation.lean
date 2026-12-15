import Huppert.MinimalNormalPrime
import Huppert.ConjugationRepresentation
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Irreducibility of the actual conjugation representation

An invariant submodule of the additive form of a minimal normal subgroup
defines an actual subgroup of the ambient group.  The abelian supplement
factor centralizes this subgroup, while invariance makes the complement
normalize it.  Since these two factors generate the ambient group, the
subgroup is normal.  Minimal normality then proves that the submodule is
zero or the whole space.
-/

namespace Huppert.MinimalNormalRepresentation

open scoped IsMulCommutative

variable {G : Type*} [Group G]
variable (N : Subgroup G) [IsMulCommutative N]
variable (p : ℕ) [Module (ZMod p) (Additive N)]

/-- The multiplicative subgroup underlying an additive submodule. -/
def subgroupOfSubmodule (S : Submodule (ZMod p) (Additive N)) : Subgroup N where
  carrier := {n | Additive.ofMul n ∈ S}
  one_mem' := S.zero_mem
  mul_mem' := fun ha hb => S.add_mem ha hb
  inv_mem' := fun ha => S.neg_mem ha

/-- The underlying subgroup embedded in the original ambient group. -/
def ambientSubgroup (S : Submodule (ZMod p) (Additive N)) : Subgroup G :=
  (subgroupOfSubmodule N p S).map N.subtype

/-- Submodule membership is exactly membership in the embedded subgroup. -/
@[simp] theorem mem_ambientSubgroup (S : Submodule (ZMod p) (Additive N)) (n : N) :
    (n : G) ∈ ambientSubgroup N p S ↔ Additive.ofMul n ∈ S :=
  Subgroup.mem_map_iff_mem N.subtype_injective

/-- The embedded subgroup lies in the minimal normal subgroup. -/
theorem ambientSubgroup_le (S : Submodule (ZMod p) (Additive N)) :
    ambientSubgroup N p S ≤ N :=
  Subgroup.map_subtype_le (subgroupOfSubmodule N p S)

/-- A trivial embedded subgroup gives the zero submodule. -/
theorem submodule_eq_bot_of_ambient_eq_bot (S : Submodule (ZMod p) (Additive N))
    (hbot : ambientSubgroup N p S = ⊥) : S = ⊥ := by
  apply le_bot_iff.mp
  intro w hw
  have hm : (w.toMul : G) ∈ ambientSubgroup N p S :=
    (mem_ambientSubgroup N p S w.toMul).mpr hw
  rw [hbot] at hm
  have hgone : (w.toMul : G) = 1 := Subgroup.mem_bot.mp hm
  have hone : w.toMul = 1 := Subtype.ext hgone
  exact (Submodule.mem_bot (ZMod p)).mpr (congrArg Additive.ofMul hone)

/-- An embedded subgroup equal to N gives the whole submodule. -/
theorem submodule_eq_top_of_ambient_eq (S : Submodule (ZMod p) (Additive N))
    (htop : ambientSubgroup N p S = N) : S = ⊤ := by
  apply top_unique
  intro w _
  have hm : (w.toMul : G) ∈ ambientSubgroup N p S := by
    rw [htop]
    exact w.toMul.property
  exact (mem_ambientSubgroup N p S w.toMul).mp hm

variable [N.Normal]

/-- Stability under the complement's genuine conjugation, together with
centralization by an abelian generating factor, gives ambient normality. -/
theorem ambientSubgroup_normal_of_conjugation_invariant
    (V H : Subgroup G) [IsMulCommutative V]
    (hNV : N ≤ V) (hVH : V ⊔ H = ⊤)
    (S : Submodule (ZMod p) (Additive N))
    (hstable : ∀ h : H, ∀ n : N, Additive.ofMul n ∈ S →
      Additive.ofMul (MulAut.conjNormal (H := N) (h : G) n) ∈ S) :
    (ambientSubgroup N p S).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hVH]
  apply sup_le
  · have hcent : V ≤ Subgroup.centralizer (ambientSubgroup N p S : Set G) := by
      intro v hv
      apply Subgroup.mem_centralizer_iff.mpr
      intro x hx
      exact setLike_mul_comm (hNV (ambientSubgroup_le N p S hx)) hv
    exact hcent.trans (Subgroup.centralizer_le_normalizer _)
  · apply Subgroup.le_normalizer_iff.mpr
    intro h hh x hx
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
    have hsn : Additive.ofMul n ∈ S := hn
    have hconj := hstable ⟨h, hh⟩ n hsn
    have hmem : (MulAut.conjNormal (H := N) h n : G) ∈ ambientSubgroup N p S :=
      (mem_ambientSubgroup N p S _).mpr hconj
    change h * (n : G) * h⁻¹ ∈ ambientSubgroup N p S
    exact hmem

/-- The actual linear conjugation representation has no proper nonzero
invariant submodule when N is minimal normal and V is an abelian supplement
factor. This is the invariant-subspace formulation of irreducibility. -/
theorem invariant_submodule_eq_bot_or_top (hN : Huppert.IsMinimalNormal N)
    (V H : Subgroup G) [IsMulCommutative V]
    (hNV : N ≤ V) (hVH : V ⊔ H = ⊤)
    (S : Submodule (ZMod p) (Additive N))
    (hstable : ∀ h : H, ∀ w ∈ S, conjugationRepresentation N p H h w ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have hraw : ∀ h : H, ∀ n : N, Additive.ofMul n ∈ S →
      Additive.ofMul (MulAut.conjNormal (H := N) (h : G) n) ∈ S := by
    intro h n hn
    simpa only [conjugationRepresentation_apply_ofMul] using
      hstable h (Additive.ofMul n) hn
  have hnormal := ambientSubgroup_normal_of_conjugation_invariant N p V H hNV hVH S hraw
  rcases hN.eq_bot_or_eq (ambientSubgroup N p S) hnormal (ambientSubgroup_le N p S) with
    hbot | htop
  · exact Or.inl (submodule_eq_bot_of_ambient_eq_bot N p S hbot)
  · exact Or.inr (submodule_eq_top_of_ambient_eq N p S htop)

end Huppert.MinimalNormalRepresentation

namespace Huppert.IsMinimalNormal

open scoped IsMulCommutative

variable {G : Type*} [Group G] {N : Subgroup G}

/-- The additive space associated to a minimal normal subgroup is nontrivial. -/
theorem additive_nontrivial (hN : Huppert.IsMinimalNormal N) : Nontrivial (Additive N) := by
  classical
  letI : Nontrivial N := by
    apply (Subgroup.nontrivial_iff_exists_ne_one N).mpr
    by_contra hnone
    apply hN.ne_bot
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    by_contra hne
    exact hnone ⟨x, hx, hne⟩
  infer_instance

variable [Finite G] [IsSolvable G]

/-- The actual prime-field conjugation representation attached to the
minimal normal subgroup. Its prime and module structure are the constructions
already proved in `MinimalNormalPrime`. -/
noncomputable abbrev linearRepresentation (hN : Huppert.IsMinimalNormal N) (H : Subgroup G) :
    letI : N.Normal := hN.normal
    letI : IsMulCommutative N := hN.isMulCommutative
    letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
    Representation (ZMod hN.elementaryPrime) H (Additive N) := by
  letI : N.Normal := hN.normal
  letI : IsMulCommutative N := hN.isMulCommutative
  letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
  exact conjugationRepresentation N hN.elementaryPrime H

end Huppert.IsMinimalNormal
