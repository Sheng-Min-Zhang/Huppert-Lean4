import Huppert.SemilinearActualColor
import Huppert.Coloring
import Mathlib.Data.Fintype.Option

/-!
# The actual residue color constraint and its Sylow consequence

The accepted coloring inputs produce a two-color or three-color action
coloring. Cardinality embeddings place those colors in ZMod b without
enumeration. The central-prime residue labels give its actual vector
realization condition, expressed in the same transporter coordinates as
the checked simultaneous-residue construction.
-/

namespace Huppert.Coloring

variable {H Ω : Type*} [Group H] [MulAction H Ω]
  [Finite H] [Finite Ω] [IsSolvable H]

/-- The accepted coloring conclusions encoded in the actual prime
residue ring. Only cardinality embeddings of the color types are used. -/
theorem exists_prime_residue_coloring (τ : Set ℕ) (b : ℕ) (hb : b.Prime) (hbτ : b ∈ τ)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hGluck : ∀ N : Subgroup (PermutationImage H Ω), GluckRegularSubsetInput N Ω)
    (hSabatini : SabatiniThreeColourInput (PermutationImage H Ω) Ω) :
    ∃ c : Ω → ZMod b, ∀ q ∈ τ, q.Prime → q ≠ b → ∀ Q : Sylow q H,
      Q.toSubgroup ≤ colorStabilizer (H := H) c →
        ∀ g ∈ Q, ∀ ω : Ω, g • ω = ω := by
  letI : NeZero b := ⟨hb.ne_zero⟩
  obtain ⟨hthree, htwo⟩ := coloring_lemma τ b hbτ Y havoid hGluck hSabatini
  by_cases hb2 : b = 2
  · obtain ⟨c, hc⟩ := htwo hb2
    have hle : Fintype.card Bool ≤ Fintype.card (ZMod b) := by
      simpa only [Fintype.card_bool, ZMod.card] using hb.two_le
    obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun ω => encode (c ω), ?_⟩
    intro q hqτ hq hqb Q hQ
    apply hc q hqτ hq hqb Q
    intro g hg ω
    exact encode.injective (hQ hg ω)
  · obtain ⟨c, hc⟩ := hthree
    have hb3 : 3 ≤ b := by have h := hb.two_le; omega
    have hle : Fintype.card (Option Bool) ≤ Fintype.card (ZMod b) := by
      simpa only [Fintype.card_option, Fintype.card_bool, ZMod.card] using hb3
    obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun ω => encode (c ω), ?_⟩
    intro q hqτ hq hqb Q hQ
    apply hc q hqτ hq hqb Q
    intro g hg ω
    exact encode.injective (hQ hg ω)

end Huppert.Coloring

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Fintype k] [Group H] [Finite H] [IsSolvable H]
  [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)
variable (E : Type*) [Field E] [Algebra k E] [Finite E] (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)

/-- The complete color constraint for the actual semilinear block model.
Any vector satisfying this actual transporter-residue prescription has
the required fixed-block consequence for every relevant fixing Sylow.
The local residue invariance is derived, not assumed. -/
theorem System.exists_prime_residue_color_constraint
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (τ : Set ℕ) (hbτ : b ∈ τ)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (havoid : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (_hGluck : ∀ N : Subgroup (Coloring.PermutationImage H S.blocks),
      Coloring.GluckRegularSubsetInput N S.blocks)
      (_hSabatini : Coloring.SabatiniThreeColourInput
        (Coloring.PermutationImage H S.blocks) S.blocks),
    ∃ hm : b ∣ Nat.card E - 1, ∃ color : S.blocks → ZMod b,
      let V := fun B : S.blocks => (B : Submodule k W)
      let hV := assemble_bijective V S.internal
      ∀ w : fullSupport V hV S.permutes,
        (∀ B, blockFieldResidue V
          (S.fieldCoordinates E B0 base (S.orbitTransporters t J)
            (S.orbitTransporters_spec B0 t ht J)) xi hxi hm B
          (nonzeroCoordinate V S.permutes hV w B) = color B) →
        ∀ q ∈ τ, q.Prime → q ≠ b → ∀ Q : Sylow q H, Q.toSubgroup ≤ J →
          (∀ g ∈ Q, rho g w.val = w.val) →
          ∀ g ∈ Q, ∀ B : S.blocks, translate rho g (B : Submodule k W) = (B : Submodule k W) := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro hGluck hSabatini
  let V := fun B : S.blocks => (B : Submodule k W)
  let hV := assemble_bijective V S.internal
  have hm : b ∣ Nat.card E - 1 :=
    S.central_prime_dvd_model_field E B0 base z b hb hz hcentral hfixed
  obtain ⟨color, hcolor⟩ := Coloring.exists_prime_residue_coloring
    (H := H) (Ω := S.blocks) τ b hb hbτ Y havoid hGluck hSabatini
  refine ⟨hm, color, ?_⟩
  dsimp only
  intro w hw q hqτ hq hqb Q hQJ hQfix
  let F := S.orbitResidue B0 t ht E base xi hxi hm J
  have hFinv : ∀ g : H, g ∈ J → ∀ B u,
      F (g • B) (transport V S.permutes g B u) = F B u :=
    S.prime_orbitResidue_transport E B0 base t ht xi hxi
      z b hb hz hcentral hfixed hm J hJ
  have hlabels : ∀ B, F B (nonzeroCoordinate V S.permutes hV w B) = color B := by
    intro B
    dsimp only [F]
    rw [S.orbitResidue_eq_fieldResidue B0 t ht E base xi hxi hm J B]
    exact hw B
  have hQcolor : Q.toSubgroup ≤ Coloring.colorStabilizer (H := H) color := by
    intro g hg
    exact fixed_fullSupport_preserves_color V S.permutes hV J F hFinv
      id Function.injective_id color w hlabels g (hQJ hg) (hQfix g hg)
  intro g hg B
  exact congrArg Subtype.val (hcolor q hqτ hq hqb Q hQcolor g hg B)

end Huppert.RepresentationBlocks
