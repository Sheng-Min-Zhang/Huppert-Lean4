import Huppert.MinimalNormalRepresentation
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Algebra.Field.ZMod

/-!
# Irreducibility and simple group-algebra module of a minimal normal factor

The constructed conjugation representation is irreducible in mathlib's
native sense.  The proof uses the previously established normal-subgroup
argument for invariant submodules and the nontriviality of the minimal
normal subgroup.  The corresponding module over the group algebra is then
simple by the standard representation/submodule correspondence.
-/

namespace Huppert.IsMinimalNormal

open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] [IsSolvable G] {N : Subgroup G}

/-- The actual prime-field conjugation representation, with irreducibility
expressed by mathlib's native `Representation.IsIrreducible` proposition. -/
theorem linearRepresentation_isIrreducible (hN : Huppert.IsMinimalNormal N)
    (V H : Subgroup G) [IsMulCommutative V]
    (hNV : N ≤ V) (hVH : V ⊔ H = ⊤) :
    letI : N.Normal := hN.normal
    letI : IsMulCommutative N := hN.isMulCommutative
    letI : Fact hN.elementaryPrime.Prime := ⟨hN.elementaryPrime_prime⟩
    letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
    Representation.IsIrreducible (k := ZMod hN.elementaryPrime) (G := H)
      (V := Additive N) (hN.linearRepresentation H) := by
  letI : N.Normal := hN.normal
  letI : IsMulCommutative N := hN.isMulCommutative
  letI : Fact hN.elementaryPrime.Prime := ⟨hN.elementaryPrime_prime⟩
  letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
  letI : Nontrivial (Additive N) := hN.additive_nontrivial
  let rho := hN.linearRepresentation H
  have hne : (⊥ : Subrepresentation rho) ≠ ⊤ := by
    intro heq
    have hmod := congrArg (fun T : Subrepresentation rho => T.toSubmodule) heq
    exact bot_ne_top hmod
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := ?_ }
  intro S
  have hcases := MinimalNormalRepresentation.invariant_submodule_eq_bot_or_top
    N hN.elementaryPrime hN V H hNV hVH S.toSubmodule
    (fun h _ hw => S.apply_mem_toSubmodule h hw)
  rcases hcases with hbot | htop
  · exact Or.inl (Subrepresentation.toSubmodule_injective hbot)
  · exact Or.inr (Subrepresentation.toSubmodule_injective htop)

/-- The corresponding actual module over the prime-field group algebra of
the complement is simple. No irreducibility assumption is supplied. -/
theorem linearRepresentation_isSimpleModule (hN : Huppert.IsMinimalNormal N)
    (V H : Subgroup G) [IsMulCommutative V]
    (hNV : N ≤ V) (hVH : V ⊔ H = ⊤) :
    letI : N.Normal := hN.normal
    letI : IsMulCommutative N := hN.isMulCommutative
    letI : Fact hN.elementaryPrime.Prime := ⟨hN.elementaryPrime_prime⟩
    letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
    IsSimpleModule (MonoidAlgebra (ZMod hN.elementaryPrime) H)
      (hN.linearRepresentation H).asModule := by
  letI : N.Normal := hN.normal
  letI : IsMulCommutative N := hN.isMulCommutative
  letI : Fact hN.elementaryPrime.Prime := ⟨hN.elementaryPrime_prime⟩
  letI : Module (ZMod hN.elementaryPrime) (Additive N) := hN.elementaryModule
  exact (Representation.irreducible_iff_isSimpleModule_asModule
    (k := ZMod hN.elementaryPrime) (G := H) (V := Additive N)
    (hN.linearRepresentation H)).mp (hN.linearRepresentation_isIrreducible V H hNV hVH)

end Huppert.IsMinimalNormal
