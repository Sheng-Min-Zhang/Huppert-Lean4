import Huppert.SolvableSocle
import Huppert.ComplementReduction
import Huppert.NormalizerAction

/-!
# A faithful complement to the socle

The centralizer inside a complement is normal in the ambient group. Since
every nontrivial normal subgroup meets the socle, that centralizer is trivial.
The result includes injectivity of the actual conjugation homomorphism.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The elements of a supplement centralizing a normal subgroup form a
normal subgroup of the ambient group. -/
theorem supplement_inf_centralizer_normal (V H : Subgroup G) [V.Normal]
    (hcover : V ⊔ H = ⊤) : (H ⊓ Subgroup.centralizer (V : Set G)).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← hcover]
  apply sup_le
  · have hc : V ≤ Subgroup.centralizer
        ((H ⊓ Subgroup.centralizer (V : Set G) : Subgroup G) : Set G) :=
      Subgroup.le_centralizer_iff.mpr inf_le_right
    exact hc.trans (Subgroup.centralizer_le_normalizer _)
  · exact (le_inf Subgroup.le_normalizer
      (show H ≤ Subgroup.normalizer
        (Subgroup.centralizer (V : Set G) : Set G) from Subgroup.le_normalizer_of_normal)).trans
      Subgroup.inf_normalizer_le_normalizer_inf

/-- A complement to a normal subgroup containing the socle has trivial
centralizer on that normal subgroup. -/
theorem complement_inf_centralizer_eq_bot [Finite G]
    (V H : Subgroup G) [V.Normal] (hsocle : socle G ≤ V)
    (hcomp : V.IsComplement' H) : H ⊓ Subgroup.centralizer (V : Set G) = ⊥ := by
  let D := H ⊓ Subgroup.centralizer (V : Set G)
  letI : D.Normal := supplement_inf_centralizer_normal V H hcomp.sup_eq_top
  apply normal_eq_bot_of_disjoint_socle D
  exact hcomp.disjoint.symm.mono inf_le_left hsocle

/-- The conjugation action of the complement is faithful as an actual
homomorphism to automorphisms of the normal subgroup. -/
theorem complementAction_injective [Finite G]
    (V H : Subgroup G) [V.Normal] (hsocle : socle G ≤ V)
    (hcomp : V.IsComplement' H) :
    Function.Injective (ComplementReduction.complementAction V H) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro h hh
  have hcent : (h : G) ∈ Subgroup.centralizer (V : Set G) := by
    apply (normalizer_action_eq_one_iff V
      ⟨(h : G), Subgroup.le_normalizer_of_normal (show (h : G) ∈ (⊤ : Subgroup G) from trivial)⟩).mp
    exact hh
  have hmem : (h : G) ∈ H ⊓ Subgroup.centralizer (V : Set G) := ⟨h.property, hcent⟩
  rw [complement_inf_centralizer_eq_bot V H hsocle hcomp] at hmem
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hmem))

/-- A finite solvable Frattini-free group is an actual semidirect product
of its abelian socle and a complement acting faithfully on that socle. -/
theorem exists_faithful_socle_complement [Finite G] [IsSolvable G]
    (hfrat : frattini G = ⊥) :
    ∃ H : Subgroup G, (socle G).IsComplement' H ∧
      Function.Injective (ComplementReduction.complementAction (socle G) H) ∧
      Nonempty ((socle G) ⋊[ComplementReduction.complementAction (socle G) H] H ≃* G) := by
  obtain ⟨H, hcomp, hequiv⟩ :=
    ComplementReduction.exists_complement_and_semidirect (socle G) hfrat
  exact ⟨H, hcomp, complementAction_injective (socle G) H le_rfl hcomp, hequiv⟩

end Huppert
