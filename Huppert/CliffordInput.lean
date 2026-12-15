import Huppert.LiuYangInput
import Huppert.PrimitiveBlocks

/-!
# Clifford's standard decomposition and the internal primitive bridge

`CliffordHomogeneousDecompositionInput` is the standard Clifford theorem
explicitly invoked by the manuscript: a normal-subgroup restriction of a
finite irreducible representation splits into homogeneous semisimple
components permuted by the acting group. The components are actual
subrepresentations of the restriction, and their underlying subspaces
form an actual block system of the original representation.

The deduction from primitivity to quasi-primitivity is proved below. It is
not included in the Liu--Yang literature input.
-/

namespace Huppert.LinearClassification

open RepresentationBlocks

variable {K M V : Type*} [Field K] [Group M] [AddCommGroup V] [Module K V]
variable (rho : Representation K M V)

/-- Standard Clifford decomposition, kept separate from the classification
input and from the manuscript's use of primitivity. -/
def CliffordHomogeneousDecompositionInput : Prop :=
  Finite M → Finite V → Representation.IsIrreducible rho →
    ∀ N : Subgroup M, N.Normal → ∃ S : System rho,
      ∀ U : S.blocks, ∃ T : Subrepresentation (rho.comp N.subtype),
        T.toSubmodule = (U : Submodule K V) ∧
          IsSemisimpleModule (MonoidAlgebra K N) T.asSubmodule ∧
          IsIsotypic (MonoidAlgebra K N) T.asSubmodule

/-- Primitivity makes every actual Clifford component the whole module,
so each normal-subgroup restriction is semisimple and isotypic. -/
theorem quasiPrimitive_of_primitive [Finite M] [Finite V] [Nontrivial V]
    [Representation.IsIrreducible rho]
    (hClifford : CliffordHomogeneousDecompositionInput rho)
    (hprimitive : IsPrimitive rho) : IsQuasiPrimitive rho := by
  intro N hN
  obtain ⟨S, hS⟩ := hClifford inferInstance inferInstance inferInstance N hN
  have hnonempty : S.blocks.Nonempty := by
    by_contra h
    have hempty : S.blocks = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hspan := S.spans
    rw [hempty, Finset.sup_empty] at hspan
    exact bot_ne_top hspan
  obtain ⟨U, hU⟩ := hnonempty
  obtain ⟨T, hTU, hsemi, hiso⟩ := hS ⟨U, hU⟩
  have htop : T = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    exact hTU.trans (hprimitive S ⟨U, hU⟩)
  subst T
  have hmodule : (⊤ : Subrepresentation (rho.comp N.subtype)).asSubmodule = ⊤ :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.map_top
  rw [hmodule] at hsemi hiso
  let e : (⊤ : Submodule (MonoidAlgebra K N)
      (Representation.asModule (rho.comp N.subtype : Representation K N V))) ≃ₗ[
      MonoidAlgebra K N]
      (Representation.asModule (rho.comp N.subtype : Representation K N V)) := Submodule.topEquiv
  exact ⟨e.isSemisimpleModule_iff.mp hsemi, e.isIsotypic_iff.mp hiso⟩

end Huppert.LinearClassification
