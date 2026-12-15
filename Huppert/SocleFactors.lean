import Huppert.SolvableSocle
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.SupIndep
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Independent minimal normal factors of the solvable socle

A finite independent family of minimal normal subgroups is enlarged whenever
its supremum is smaller than the socle. Maximizing the order of its supremum
therefore gives the whole socle. The selection is symbolic and does not
enumerate subgroups of a concrete group.
-/

namespace Huppert

open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] [IsSolvable G]

/-- The ambient image of a subgroup of the socle. -/
def socleImage (A : Subgroup (socle G)) : Subgroup G := A.map (socle G).subtype

omit [Finite G] [IsSolvable G] in
theorem socleImage_top : socleImage (⊤ : Subgroup (socle G)) = socle G := by
  rw [socleImage, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

omit [Finite G] [IsSolvable G] in
theorem socleImage_injective : Function.Injective (socleImage (G := G)) :=
  Subgroup.map_injective (socle G).subtype_injective

omit [Finite G] [IsSolvable G] in
/-- A finite supremum of factors whose ambient images are normal is normal. -/
theorem socleImage_sup_normal (s : Finset (Subgroup (socle G)))
    (hs : ∀ A ∈ s, (socleImage A).Normal) : (socleImage (s.sup id)).Normal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [socleImage]
  | @insert A s hA ih =>
    have hAn : (socleImage A).Normal := hs A (Finset.mem_insert_self _ _)
    have hsn : (socleImage (s.sup id)).Normal :=
      ih (fun B hB => hs B (Finset.mem_insert_of_mem hB))
    letI := hAn
    letI := hsn
    simpa [socleImage, Finset.sup_insert, Subgroup.map_sup] using
      (inferInstance : (socleImage A ⊔ socleImage (s.sup id)).Normal)

/-- Independent actual subgroups of the socle, with minimal-normal ambient
images, generate the entire socle. -/
theorem exists_independent_socle_factors :
    ∃ s : Finset (Subgroup (socle G)),
      (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧
      s.SupIndep id ∧ s.sup id = ⊤ := by
  classical
  letI : Finite (Subgroup (socle G)) :=
    Finite.of_injective (fun A : Subgroup (socle G) => (A : Set (socle G)))
      SetLike.coe_injective
  letI : Fintype (Subgroup (socle G)) := Fintype.ofFinite _
  let good : Set (Finset (Subgroup (socle G))) :=
    {s | (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧ s.SupIndep id}
  have hnonempty : good.Nonempty := by
    refine ⟨∅, ?_⟩
    change (∀ A ∈ (∅ : Finset (Subgroup (socle G))), IsMinimalNormal (socleImage A)) ∧
      (∅ : Finset (Subgroup (socle G))).SupIndep id
    constructor
    · simp
    · intro t ht A hA
      exact False.elim (Finset.notMem_empty A hA)
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image good
    (fun s : Finset (Subgroup (socle G)) => Nat.card ↥(s.sup id))
    (Set.toFinite good) hnonempty
  refine ⟨s, hs.1, hs.2, ?_⟩
  by_contra htop
  let T : Subgroup (socle G) := s.sup id
  letI : (socleImage T).Normal := socleImage_sup_normal s (fun A hA => (hs.1 A hA).normal)
  have hex : ∃ N : Subgroup G, IsMinimalNormal N ∧ ¬ N ≤ socleImage T := by
    by_contra hn
    have hle : socle G ≤ socleImage T := by
      apply sSup_le
      intro N hN
      by_contra h
      exact hn ⟨N, hN, h⟩
    have hrev : socleImage T ≤ socle G := by
      rintro x ⟨y, _, rfl⟩
      exact y.property
    apply htop
    apply socleImage_injective
    rw [socleImage_top]
    exact le_antisymm hrev hle
  obtain ⟨N, hN, hNT⟩ := hex
  let A : Subgroup (socle G) := N.subgroupOf (socle G)
  have hAN : socleImage A = N := by
    change (N.subgroupOf (socle G)).map (socle G).subtype = N
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hN.le_socle]
  letI : N.Normal := hN.normal
  have hdisN : Disjoint N (socleImage T) := by
    apply disjoint_iff.mpr
    rcases hN.eq_bot_or_eq (N ⊓ socleImage T) inferInstance inf_le_left with h | h
    · exact h
    · exact False.elim (hNT (by rw [← h]; exact inf_le_right))
  have hdis : Disjoint A T := by
    apply disjoint_iff.mpr
    apply socleImage_injective
    change (A ⊓ T).map (socle G).subtype = (⊥ : Subgroup (socle G)).map _
    rw [Subgroup.map_inf _ _ _ (socle G).subtype_injective, Subgroup.map_bot]
    change socleImage A ⊓ socleImage T = ⊥
    rw [hAN]
    exact hdisN.eq_bot
  have hins : insert A s ∈ good := by
    constructor
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact hAN ▸ hN
      · exact hs.1 B hB
    · exact hs.2.insert hdis
  have hcard := hmax (insert A s) hins
  have hST : s.sup id ≤ (insert A s).sup id := Finset.sup_mono (Finset.subset_insert _ _)
  have heq : s.sup id = (insert A s).sup id :=
    Subgroup.eq_of_le_of_card_ge hST hcard
  have hAT : A ≤ T := by
    change A ≤ s.sup id
    rw [heq, Finset.sup_insert]
    exact le_sup_left
  apply hNT
  rw [← hAN]
  exact Subgroup.map_mono hAT

end Huppert
