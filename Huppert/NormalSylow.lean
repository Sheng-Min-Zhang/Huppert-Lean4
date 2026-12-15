import Huppert.SylowCriterion

/-!
# Sylow subgroups of a normal subgroup of prime-to-p index

This module proves the identification used at the start of Lemma 2.1.
Containment follows symbolically from relative-index divisibility and
coprimality; no group elements or Sylow subgroups are enumerated.
-/

namespace Huppert

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- Every p-subgroup lies in a normal subgroup whose index is not divisible
by p. -/
theorem isPGroup_le_normal_of_not_dvd_index (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index)
    {P : Subgroup G} (hP : IsPGroup p P) : P ≤ K := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  have hcop : K.index.Coprime (Nat.card P) := by
    rw [hn]
    exact hp.coprime_pow_of_not_dvd hK
  apply Subgroup.relIndex_eq_one.mp
  exact Nat.eq_one_of_dvd_coprimes hcop
    (K.relIndex_dvd_index_of_normal P) (Subgroup.relIndex_dvd_card K P)

/-- In particular, every ambient Sylow p-subgroup is contained in K. -/
theorem sylow_le_normal_of_not_dvd_index (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (P : Sylow p G) :
    (P : Subgroup G) ≤ K :=
  isPGroup_le_normal_of_not_dvd_index hp K hK P.isPGroup'

/-- A Sylow subgroup of a subgroup of prime-to-p index is an ambient Sylow
subgroup after applying the inclusion. Normality is not needed here. -/
noncomputable def sylowMapOfNotDvdIndex (hp : p.Prime)
    (K : Subgroup G) (hK : ¬ p ∣ K.index) (P : Sylow p K) : Sylow p G := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  exact (P.isPGroup'.map K.subtype).toSylow (by
    rw [Subgroup.index_map_subtype P.toSubgroup]
    exact hp.not_dvd_mul P.not_dvd_index hK)

@[simp]
theorem coe_sylowMapOfNotDvdIndex (hp : p.Prime)
    (K : Subgroup G) (hK : ¬ p ∣ K.index) (P : Sylow p K) :
    (sylowMapOfNotDvdIndex hp K hK P : Subgroup G) = P.toSubgroup.map K.subtype :=
  rfl

/-- Restricting an ambient Sylow subgroup to a normal prime-to-p-index
subgroup and then including it recovers the original subgroup. -/
theorem map_sylow_subtype_of_not_dvd_index (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (P : Sylow p G) :
    ((P.subtype (sylow_le_normal_of_not_dvd_index hp K hK P)).toSubgroup.map
      K.subtype) = P.toSubgroup := by
  change (P.toSubgroup.subgroupOf K).map K.subtype = P.toSubgroup
  exact Subgroup.map_subgroupOf_eq_of_le
    (sylow_le_normal_of_not_dvd_index hp K hK P)

/-- The Sylow p-subgroups of K and G correspond exactly when K is normal
and its index is prime to p. -/
noncomputable def sylowEquivNormalOfNotDvdIndex (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) :
    Sylow p K ≃ Sylow p G where
  toFun := sylowMapOfNotDvdIndex hp K hK
  invFun P := P.subtype (sylow_le_normal_of_not_dvd_index hp K hK P)
  left_inv P := by
    apply Sylow.ext
    change (P.toSubgroup.map K.subtype).comap K.subtype = P.toSubgroup
    exact Subgroup.comap_map_eq_self_of_injective K.subtype_injective P.toSubgroup
  right_inv P := by
    apply Sylow.ext
    exact map_sylow_subtype_of_not_dvd_index hp K hK P

theorem card_sylow_normal_of_not_dvd_index (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) :
    Nat.card (Sylow p K) = Nat.card (Sylow p G) :=
  Nat.card_congr (sylowEquivNormalOfNotDvdIndex hp K hK)

omit [Fintype G] in
/-- The centralizer inside K is the inverse image under inclusion of the
ambient centralizer of the included subgroup. -/
theorem centralizer_subtype_eq_comap (K : Subgroup G) (P : Subgroup K) :
    Subgroup.centralizer (P : Set K) =
      (Subgroup.centralizer (P.map K.subtype : Set G)).comap K.subtype := by
  ext y
  change y ∈ Subgroup.centralizer (P : Set K) ↔
    (y : G) ∈ Subgroup.centralizer (P.map K.subtype : Set G)
  constructor
  · intro hy
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hg
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hy z hz)
  · intro hy
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp hy z
      (Subgroup.mem_map.mpr ⟨z, hz, rfl⟩)

omit [Fintype G] in
/-- Including the local centralizer gives the intersection of K with the
ambient centralizer. -/
theorem map_centralizer_subtype_eq_inf (K : Subgroup G) (P : Subgroup K) :
    (Subgroup.centralizer (P : Set K)).map K.subtype =
      Subgroup.centralizer (P.map K.subtype : Set G) ⊓ K := by
  rw [centralizer_subtype_eq_comap K P]
  exact Subgroup.subgroupOf_map_subtype
    (Subgroup.centralizer (P.map K.subtype : Set G)) K

/-- The bad class-size event may be indexed by the Sylow subgroups of K,
as required by the normal-coset counting argument. -/
theorem not_dvd_classSize_iff_exists_sylow_normal_centralized
    (hp : p.Prime) (K : Subgroup G) [K.Normal]
    (hK : ¬ p ∣ K.index) (x : G) :
    ¬ p ∣ classSize x ↔ ∃ P : Sylow p K,
      x ∈ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) := by
  rw [not_dvd_classSize_iff_exists_sylow_centralized hp x]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P.subtype (sylow_le_normal_of_not_dvd_index hp K hK P), ?_⟩
    rw [map_sylow_subtype_of_not_dvd_index hp K hK P]
    exact hP
  · rintro ⟨P, hP⟩
    exact ⟨sylowMapOfNotDvdIndex hp K hK P, hP⟩

end Huppert
