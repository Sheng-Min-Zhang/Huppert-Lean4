import Huppert.RepresentationBlocks
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Symbolic selection of a smallest block system

The trivial system provides a candidate. The least cardinality of a block
is then selected by well-ordering. Transitivity ensures that every block
of the selected system has this same minimum cardinality. Nothing is
enumerated or executed on a concrete vector space.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

theorem translate_top (g : H) : translate rho g ⊤ = ⊤ :=
  (Submodule.orderIsoMapComap (linearEquiv rho g)).map_top

theorem card_translate (g : H) (U : Submodule k W) :
    Nat.card (translate rho g U) = Nat.card U :=
  (Nat.card_congr ((linearEquiv rho g).submoduleMap U).toEquiv).symm

/-- The system consisting of the whole nonzero representation. -/
noncomputable def trivialSystem [Nontrivial W] : System rho := by
  classical
  exact {
    blocks := {⊤}
    nonzero := by intro U hU; simpa using (Finset.mem_singleton.mp hU ▸ top_ne_bot)
    independent := Finset.supIndep_singleton ⊤ id
    spans := by simp
    stable := by
      intro g U hU
      rw [Finset.mem_singleton] at hU ⊢
      rw [hU, translate_top]
  }

namespace System

variable {rho} (S : System rho)

theorem blocks_nonempty [Nontrivial W] : S.blocks.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro h
  have heq := S.spans
  rw [h, Finset.sup_empty] at heq
  exact bot_ne_top heq

/-- All blocks of an irreducible representation have the same cardinality. -/
theorem card_eq [Representation.IsIrreducible rho] (U V : S.blocks) :
    Nat.card (U : Submodule k W) = Nat.card (V : Submodule k W) := by
  letI := S.indexAction
  letI := S.isPretransitive
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H U V
  have heq : translate rho g U = (V : Submodule k W) := congrArg Subtype.val hg
  rw [← heq, card_translate]

/-- Minimality is compared against every actual block of every actual
block system for this representation. -/
def IsMinimal : Prop :=
  ∀ (T : System rho) (U : S.blocks) (V : T.blocks),
    Nat.card (U : Submodule k W) ≤ Nat.card (V : Submodule k W)

end System

/-- The least natural-number cardinality supplies a genuinely minimal
block system, with transitivity proving minimality of all its blocks. -/
theorem exists_minimal_system [Nontrivial W] [Representation.IsIrreducible rho] :
    ∃ S : System rho, S.IsMinimal := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ S : System rho, ∃ U : S.blocks, Nat.card (U : Submodule k W) = n
  have hex : ∃ n, P n := by
    let T := trivialSystem rho
    obtain ⟨U, hU⟩ := T.blocks_nonempty
    exact ⟨Nat.card U, T, ⟨U, hU⟩, rfl⟩
  obtain ⟨S, U, hcard⟩ := Nat.find_spec hex
  refine ⟨S, ?_⟩
  intro T V B
  rw [S.card_eq V U, hcard]
  exact Nat.find_min' hex ⟨T, B, rfl⟩

end Huppert.RepresentationBlocks
