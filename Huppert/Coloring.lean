import Huppert.DerivedPrimes
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Action.End

/-!
# Coloring stabilizers and the internal argument of Lemma 2.4

`GluckRegularSubsetInput` and `SabatiniThreeColourInput` are explicit named
literature-input propositions. They are parameters, never axioms. Gluck's
odd-order condition is written as `2 ∤ Nat.card H`. Sabatini's elementary
abelian 2-group conclusion is expressed by commutativity and exponent two.

All other results in this file are deductions about actual group actions,
colorings, subgroup quotients, and Sylow images. `Bool` supplies two colors;
`Option Bool` supplies three. No concrete group or coloring is enumerated.
-/

namespace Huppert.Coloring

variable {H Ω C : Type*} [Group H] [MulAction H Ω]

/-- The subgroup preserving every color class. -/
def colorStabilizer (c : Ω → C) : Subgroup H where
  carrier := {g | ∀ ω, c (g • ω) = c ω}
  one_mem' := by intro ω; simp
  mul_mem' := by
    intro a b ha hb ω
    rw [mul_smul, ha, hb]
  inv_mem' := by
    intro a ha ω
    simpa only [smul_inv_smul] using (ha (a⁻¹ • ω)).symm

@[simp] theorem mem_colorStabilizer (c : Ω → C) (g : H) :
    g ∈ colorStabilizer (H := H) c ↔ ∀ ω, c (g • ω) = c ω := Iff.rfl

/-- A concrete definition of the elementary abelian 2-group property. -/
def ElementaryAbelianTwo (S : Subgroup H) : Prop :=
  IsMulCommutative S ∧ ∀ s : S, s ^ 2 = 1

theorem ElementaryAbelianTwo.isPGroup {S : Subgroup H}
    (hS : ElementaryAbelianTwo S) : IsPGroup 2 S := by
  intro s
  exact ⟨1, by simpa using hS.2 s⟩

/-- Literature input: Gluck, Corollary 1, in its regular-subset form for a
finite solvable faithful permutation action of odd order. -/
def GluckRegularSubsetInput (H Ω : Type*) [Group H] [MulAction H Ω] : Prop :=
  Finite H → Finite Ω → IsSolvable H → FaithfulSMul H Ω →
    (¬ 2 ∣ Nat.card H) →
    ∃ A : Set Ω, ∀ g : H, (∀ ω, g • ω ∈ A ↔ ω ∈ A) → g = 1

/-- Literature input: Sabatini, Corollary 2.14, in exactly the
three-color elementary-abelian-stabilizer form used by the manuscript. -/
def SabatiniThreeColourInput (H Ω : Type*) [Group H] [MulAction H Ω] : Prop :=
  Finite H → Finite Ω → IsSolvable H → FaithfulSMul H Ω →
    ∃ c : Ω → Option Bool, ElementaryAbelianTwo (colorStabilizer (H := H) c)

noncomputable def binaryColor (A : Set Ω) (ω : Ω) : Bool := by
  classical
  exact if ω ∈ A then true else false

theorem binaryColor_eq_iff (A : Set Ω) (ω ω' : Ω) :
    binaryColor A ω = binaryColor A ω' ↔ (ω ∈ A ↔ ω' ∈ A) := by
  classical
  by_cases h : ω ∈ A <;> by_cases h' : ω' ∈ A <;> simp [binaryColor, h, h']

/-- Conversion of the accepted Gluck result into a binary coloring. -/
theorem binary_coloring_of_gluck [Finite H] [Finite Ω] [IsSolvable H]
    [FaithfulSMul H Ω] (hGluck : GluckRegularSubsetInput H Ω)
    (hodd : ¬ 2 ∣ Nat.card H) :
    ∃ c : Ω → Bool, colorStabilizer (H := H) c = ⊥ := by
  obtain ⟨A, hA⟩ := hGluck inferInstance inferInstance inferInstance inferInstance hodd
  refine ⟨binaryColor A, bot_unique ?_⟩
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply hA g
  intro ω
  exact (binaryColor_eq_iff A (g • ω) ω).mp (hg ω)

/-- Giving one point a new color turns the stabilizer into the intersection
of the old color stabilizer with the point stabilizer. -/
noncomputable def singletonRefinement (c : Ω → C) (ω₀ ω : Ω) : Option C := by
  classical
  exact if ω = ω₀ then none else some (c ω)

theorem singletonRefinement_stabilizer (c : Ω → C) (ω₀ : Ω) :
    colorStabilizer (H := H) (singletonRefinement c ω₀) =
      colorStabilizer (H := H) c ⊓ MulAction.stabilizer H ω₀ := by
  classical
  apply Subgroup.ext
  intro g
  constructor
  · intro hg
    have hfix : g • ω₀ = ω₀ := by
      have h := hg ω₀
      by_contra hn
      simp [singletonRefinement, hn] at h
    refine ⟨?_, hfix⟩
    intro ω
    by_cases hω : ω = ω₀
    · subst ω
      rw [hfix]
    · have hgω : g • ω ≠ ω₀ := by
        intro heq
        exact hω (MulAction.injective g (heq.trans hfix.symm))
      have h := hg ω
      simpa [singletonRefinement, hω, hgω] using h
  · rintro ⟨hc, hfix⟩
    change g • ω₀ = ω₀ at hfix
    intro ω
    by_cases hω : ω = ω₀
    · subst ω
      simp [singletonRefinement, hfix]
    · have hgω : g • ω ≠ ω₀ := by
        intro heq
        exact hω (MulAction.injective g (heq.trans hfix.symm))
      simp [singletonRefinement, hω, hgω, hc ω]

theorem singletonRefinement_stabilizer_lt (c : Ω → C) (ω₀ : Ω)
    (g : H) (hg : g ∈ colorStabilizer (H := H) c) (hmove : g • ω₀ ≠ ω₀) :
    colorStabilizer (H := H) (singletonRefinement c ω₀) <
      colorStabilizer (H := H) c := by
  rw [singletonRefinement_stabilizer]
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  have hmem : g ∈ colorStabilizer (H := H) c ⊓ MulAction.stabilizer H ω₀ := by
    rw [heq]
    exact hg
  exact hmove hmem.2

/-- Re-encoding all old colors by `some` changes no stabilizer. -/
theorem some_color_stabilizer (c : Ω → C) :
    colorStabilizer (H := H) (fun ω => some (c ω)) = colorStabilizer (H := H) c := by
  ext g
  simp only [mem_colorStabilizer, Option.some.injEq]

theorem exists_moved_point [FaithfulSMul H Ω] {g : H} (hg : g ≠ 1) :
    ∃ ω : Ω, g • ω ≠ ω := by
  by_contra hn
  apply hg
  apply eq_of_smul_eq_smul (α := Ω)
  intro ω
  have hfix : g • ω = ω := by
    by_contra h
    exact hn ⟨ω, h⟩
  simpa only [one_smul] using hfix

/-- A q-Sylow subgroup contained in a 2-group is trivial when q is an
odd prime. This does not assume that the group action is faithful. -/
theorem sylow_eq_bot_of_le_twoGroup {q : ℕ} (hq : q.Prime) (hne : q ≠ 2)
    (S : Subgroup H) (hS : IsPGroup 2 S) (Q : Sylow q H)
    (hQ : Q.toSubgroup ≤ S) : Q.toSubgroup = ⊥ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hd : Disjoint S Q.toSubgroup :=
    IsPGroup.disjoint_of_ne 2 q (Ne.symm hne) S Q.toSubgroup hS Q.isPGroup'
  apply le_bot_iff.mp
  calc
    Q.toSubgroup ≤ S ⊓ Q.toSubgroup := le_inf hQ le_rfl
    _ = ⊥ := hd.eq_bot

/-- A proper subgroup of a p-group cannot contain any ambient Sylow
p-subgroup: maximality of that Sylow subgroup would force equality. -/
theorem no_sylow_le_of_lt_pGroup {p : ℕ} {T S : Subgroup H}
    (hS : IsPGroup p S) (hlt : T < S) (Q : Sylow p H) :
    ¬ Q.toSubgroup ≤ T := by
  intro hQ
  have heq : S = Q.toSubgroup := Q.is_maximal' hS (hQ.trans hlt.le)
  apply (not_le_of_gt hlt)
  rw [heq]
  exact hQ

/-- The single-point third-color argument from the manuscript. It preserves
all odd-prime exclusions and also excludes nontrivial Sylow 2-subgroups. -/
theorem three_coloring_of_binary_twoGroup [FaithfulSMul H Ω]
    (c : Ω → Bool) (hc : IsPGroup 2 (colorStabilizer (H := H) c)) :
    ∃ d : Ω → Option Bool, ∀ q : ℕ, q.Prime → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) d → Q.toSubgroup = ⊥ := by
  classical
  by_cases hcase : ∃ Q : Sylow 2 H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c ∧ Q.toSubgroup ≠ ⊥
  · obtain ⟨Q, hQ, hQne⟩ := hcase
    obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hQne
    have hg' : (g : H) ≠ 1 := fun h => hg (Subtype.ext h)
    obtain ⟨ω₀, hmove⟩ := exists_moved_point (Ω := Ω) hg'
    have hlt := singletonRefinement_stabilizer_lt c ω₀ (g : H) (hQ g.property) hmove
    refine ⟨singletonRefinement c ω₀, ?_⟩
    intro q hq R hR
    by_cases hq2 : q = 2
    · subst q
      exact False.elim (no_sylow_le_of_lt_pGroup hc hlt R hR)
    · exact sylow_eq_bot_of_le_twoGroup hq hq2 _ hc R (hR.trans hlt.le)
  · refine ⟨fun ω => some (c ω), ?_⟩
    intro q hq Q hQ
    rw [some_color_stabilizer] at hQ
    by_cases hq2 : q = 2
    · subst q
      by_contra hne
      exact hcase ⟨Q, hQ, hne⟩
    · exact sylow_eq_bot_of_le_twoGroup hq hq2 _ hc Q hQ

/-- A binary coloring regular for the normal odd subgroup has a 2-group
stabilizer, by its injection into the 2-group quotient. -/
theorem binary_twoGroup_of_gluck_normal_odd [Finite H] [Finite Ω]
    [IsSolvable H] [FaithfulSMul H Ω]
    (N : Subgroup H) [N.Normal] (hodd : ¬ 2 ∣ Nat.card N)
    (hquot : IsPGroup 2 (H ⧸ N)) (hGluck : GluckRegularSubsetInput N Ω) :
    ∃ c : Ω → Bool, IsPGroup 2 (colorStabilizer (H := H) c) := by
  obtain ⟨c, hc⟩ := binary_coloring_of_gluck hGluck hodd
  let S := colorStabilizer (H := H) c
  have hdis : Disjoint N S := by
    apply disjoint_iff.mpr
    apply bot_unique
    intro a ha
    have hlocal : (⟨a, ha.1⟩ : N) ∈ colorStabilizer (H := N) c := ha.2
    rw [hc] at hlocal
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hlocal))
  let f : S →* H ⧸ N := (QuotientGroup.mk' N).restrict S
  have hf : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    change ((QuotientGroup.mk' N).restrict S).ker = ⊥
    rw [MonoidHom.ker_restrict, QuotientGroup.ker_mk']
    exact Subgroup.subgroupOf_eq_bot.mpr hdis
  exact ⟨c, hquot.of_injective f hf⟩

/-- The normal odd subgroup used in the coloring proof can be constructed
by mathlib's Burnside transfer theorem. This is an internal deduction, not
an additional literature input. -/
theorem binary_twoGroup_of_derived_odd [Finite H] [Finite Ω]
    [IsSolvable H] [FaithfulSMul H Ω]
    (hodd : ¬ 2 ∣ Nat.card (commutator H))
    (hGluck : ∀ N : Subgroup H, GluckRegularSubsetInput N Ω) :
    ∃ c : Ω → Bool, IsPGroup 2 (colorStabilizer (H := H) c) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := Huppert.chosenSylow 2 H
  have hNC := Huppert.normalizer_le_centralizer_of_not_dvd_commutator
    Nat.prime_two P hodd
  let f := MonoidHom.transferSylow P hNC
  have hNodd : ¬ 2 ∣ Nat.card f.ker :=
    MonoidHom.not_dvd_card_ker_transferSylow P hNC
  have hquot : IsPGroup 2 (H ⧸ f.ker) :=
    (P.isPGroup'.to_subgroup f.range).of_equiv
      (QuotientGroup.quotientKerEquivRange f).symm
  exact binary_twoGroup_of_gluck_normal_odd f.ker hNodd hquot (hGluck f.ker)

/-- In a faithful action, the accepted literature and the single-point
refinement exclude every nontrivial Sylow subgroup for primes in tau. -/
theorem three_coloring_faithful [Finite H] [Finite Ω]
    [IsSolvable H] [FaithfulSMul H Ω]
    (τ : Set ℕ) (hodd : 2 ∈ τ → ¬ 2 ∣ Nat.card (commutator H))
    (hGluck : ∀ N : Subgroup H, GluckRegularSubsetInput N Ω)
    (hSabatini : SabatiniThreeColourInput H Ω) :
    ∃ c : Ω → Option Bool, ∀ q ∈ τ, q.Prime → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c → Q.toSubgroup = ⊥ := by
  classical
  by_cases htwo : 2 ∈ τ
  · obtain ⟨c, hc⟩ := binary_twoGroup_of_derived_odd (hodd htwo) hGluck
    obtain ⟨d, hd⟩ := three_coloring_of_binary_twoGroup c hc
    exact ⟨d, fun q _ hq Q hQ => hd q hq Q hQ⟩
  · obtain ⟨c, hc⟩ :=
      hSabatini inferInstance inferInstance inferInstance inferInstance
    refine ⟨c, ?_⟩
    intro q hqτ hq Q hQ
    have hqne : q ≠ 2 := fun h => htwo (h ▸ hqτ)
    exact sylow_eq_bot_of_le_twoGroup hq hqne _ hc.isPGroup Q hQ

/-- The two-color conclusion needed when the distinguished prime is 2. -/
theorem two_coloring_faithful [Finite H] [Finite Ω]
    [IsSolvable H] [FaithfulSMul H Ω]
    (hodd : ¬ 2 ∣ Nat.card (commutator H))
    (hGluck : ∀ N : Subgroup H, GluckRegularSubsetInput N Ω) :
    ∃ c : Ω → Bool, ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c → Q.toSubgroup = ⊥ := by
  obtain ⟨c, hc⟩ := binary_twoGroup_of_derived_odd hodd hGluck
  exact ⟨c, fun q hq hqne Q hQ =>
    sylow_eq_bot_of_le_twoGroup hq hqne _ hc Q hQ⟩

/-- The manuscript's initial reduction through a surjective equivariant
map. An excluded nontrivial Sylow image means the original Sylow subgroup
fixes every point of the action. -/
theorem sylow_fixes_points_of_surjective_image
    {P : Type*} [Group P] [MulAction P Ω] [Finite H]
    (f : H →* P) (hf : Function.Surjective f)
    (hequiv : ∀ h : H, ∀ ω : Ω, f h • ω = h • ω)
    (c : Ω → C) {q : ℕ} (hq : q.Prime)
    (hexclude : ∀ R : Sylow q P,
      R.toSubgroup ≤ colorStabilizer (H := P) c → R.toSubgroup = ⊥)
    (Q : Sylow q H) (hQ : Q.toSubgroup ≤ colorStabilizer (H := H) c) :
    ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω := by
  letI : Fact q.Prime := ⟨hq⟩
  let R : Sylow q P := Q.mapSurjective hf
  have hR : R.toSubgroup ≤ colorStabilizer (H := P) c := by
    intro g hg
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg
    intro ω
    rw [hequiv]
    exact hQ hh ω
  have hbot := hexclude R hR
  intro h hh ω
  have hmem : f h ∈ R.toSubgroup := Subgroup.mem_map.mpr ⟨h, hh, rfl⟩
  rw [hbot] at hmem
  rw [← hequiv, Subgroup.mem_bot.mp hmem, one_smul]

/-- The actual permutation group induced by the given action. -/
abbrev PermutationImage (H Ω : Type*) [Group H] [MulAction H Ω] :=
  ↥(MulAction.toPermHom H Ω).range

/-- The canonical epimorphism onto the induced permutation group. -/
abbrev permutationImageHom (H Ω : Type*) [Group H] [MulAction H Ω] :
    H →* PermutationImage H Ω :=
  (MulAction.toPermHom H Ω).rangeRestrict

theorem permutationImageHom_surjective :
    Function.Surjective (permutationImageHom H Ω) :=
  (MulAction.toPermHom H Ω).rangeRestrict_surjective

@[simp] theorem permutationImageHom_smul (h : H) (ω : Ω) :
    permutationImageHom H Ω h • ω = h • ω := rfl

/-- Derived-subgroup order in an epimorphic image divides the original
derived-subgroup order. In particular, oddness passes to the image. -/
theorem derived_card_dvd_of_surjective {P : Type*} [Group P]
    (f : H →* P) (hf : Function.Surjective f) :
    Nat.card (commutator P) ∣ Nat.card (commutator H) := by
  have heq : (commutator H).map f = commutator P := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf]
    rfl
  rw [← heq]
  exact (commutator H).card_map_dvd f

/-- This is the part of the normal Hall tau-complement hypothesis used
in the coloring lemma: the abelian quotient puts H' inside Y. -/
theorem not_dvd_derived_of_abelian_quotient (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)] {p : ℕ} (hnot : ¬ p ∣ Nat.card Y) :
    ¬ p ∣ Nat.card (commutator H) := by
  have hle : commutator H ≤ Y :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  exact fun h => hnot (h.trans (Subgroup.card_dvd_of_le hle))

/-- Three colors for the original, possibly nonfaithful, action. The
conclusion is stronger than the manuscript's three-color clause because
it excludes all tau-primes, without omitting its distinguished prime.

`havoid` is precisely the prime-avoidance part of saying that Y is a
Hall tau-complement; its index condition is not needed in this proof. The
literature inputs concern only the actual induced permutation group and
its subgroups. -/
theorem three_coloring [Finite H] [Finite Ω] [IsSolvable H]
    (τ : Set ℕ) (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hGluck : ∀ N : Subgroup (PermutationImage H Ω), GluckRegularSubsetInput N Ω)
    (hSabatini : SabatiniThreeColourInput (PermutationImage H Ω) Ω) :
    ∃ c : Ω → Option Bool, ∀ q ∈ τ, q.Prime → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω := by
  let f := permutationImageHom H Ω
  have hf : Function.Surjective f := permutationImageHom_surjective
  letI : IsSolvable (PermutationImage H Ω) := solvable_of_surjective hf
  have hodd : 2 ∈ τ → ¬ 2 ∣ Nat.card (commutator (PermutationImage H Ω)) := by
    intro htwo hdiv
    exact not_dvd_derived_of_abelian_quotient Y (havoid 2 htwo)
      (hdiv.trans (derived_card_dvd_of_surjective f hf))
  obtain ⟨c, hc⟩ := three_coloring_faithful τ hodd hGluck hSabatini
  refine ⟨c, ?_⟩
  intro q hqτ hq Q hQ
  exact sylow_fixes_points_of_surjective_image f hf
    (fun _ _ => rfl) c hq (hc q hqτ hq) Q hQ

/-- The manuscript's sharper two-color conclusion when b = 2. -/
theorem two_coloring [Finite H] [Finite Ω] [IsSolvable H]
    (τ : Set ℕ) (htwo : 2 ∈ τ) (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hGluck : ∀ N : Subgroup (PermutationImage H Ω), GluckRegularSubsetInput N Ω) :
    ∃ c : Ω → Bool, ∀ q ∈ τ, q.Prime → q ≠ 2 → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω := by
  let f := permutationImageHom H Ω
  have hf : Function.Surjective f := permutationImageHom_surjective
  letI : IsSolvable (PermutationImage H Ω) := solvable_of_surjective hf
  have hodd : ¬ 2 ∣ Nat.card (commutator (PermutationImage H Ω)) := by
    intro hdiv
    exact not_dvd_derived_of_abelian_quotient Y (havoid 2 htwo)
      (hdiv.trans (derived_card_dvd_of_surjective f hf))
  obtain ⟨c, hc⟩ := two_coloring_faithful hodd hGluck
  refine ⟨c, ?_⟩
  intro q _ hq hqne Q hQ
  exact sylow_fixes_points_of_surjective_image f hf
    (fun _ _ => rfl) c hq (hc q hq hqne) Q hQ

/-- Lemma Lemma 2.4, including its b = 2 specialization, with every
literature result kept as an explicit parameter. -/
theorem coloring_lemma [Finite H] [Finite Ω] [IsSolvable H]
    (τ : Set ℕ) (b : ℕ) (hb : b ∈ τ) (Y : Subgroup H) [Y.Normal]
    [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hGluck : ∀ N : Subgroup (PermutationImage H Ω), GluckRegularSubsetInput N Ω)
    (hSabatini : SabatiniThreeColourInput (PermutationImage H Ω) Ω) :
    (∃ c : Ω → Option Bool, ∀ q ∈ τ, q.Prime → q ≠ b → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω) ∧
    (b = 2 → ∃ c : Ω → Bool, ∀ q ∈ τ, q.Prime → q ≠ b → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ h ∈ Q, ∀ ω : Ω, h • ω = ω) := by
  constructor
  · obtain ⟨c, hc⟩ := three_coloring τ Y havoid hGluck hSabatini
    exact ⟨c, fun q hqτ hq _ Q hQ => hc q hqτ hq Q hQ⟩
  · intro hb2
    subst b
    exact two_coloring τ hb Y havoid hGluck

end Huppert.Coloring
