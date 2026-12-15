import Huppert.SemilinearActionModel
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow

/-!
# Explicit Liu--Yang literature input

This is the nonsemilinear specialization of Liu--Yang, Theorem 2.4
(DOI 10.1007/s00605-021-01577-x), used in the proof of Proposition 3.1.
The classification is an explicit hypothesis. Its consequences for the
orbit of the chosen vector are proved in this project.

Semilinearity concerns the current representation through an actual
base-field-linear model. Quasi-primitivity includes both semisimplicity
and isotypy of every normal-subgroup restriction. The exceptional-group
exclusion and the full-support conclusion are not part of the input.
-/

namespace Huppert.LinearClassification

abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
abbrev GL23 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

variable {K M V : Type*} [Field K] [Group M] [AddCommGroup V] [Module K V]

/-- Every restriction to a normal subgroup is a direct sum of copies of
one simple module. Semisimplicity is stated explicitly. -/
def IsQuasiPrimitive (rho : Representation K M V) : Prop :=
  ∀ N : Subgroup M, N.Normal →
    IsSemisimpleModule (MonoidAlgebra K N)
      (Representation.asModule (rho.comp N.subtype : Representation K N V)) ∧
      IsIsotypic (MonoidAlgebra K N)
        (Representation.asModule (rho.comp N.subtype : Representation K N V))

/-- The vector is fixed by some nontrivial Sylow subgroup; the prime and
the subgroup may depend on the vector. -/
def FixedBySomeNontrivialSylow (rho : Representation K M V) (v : V) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p M,
    P.toSubgroup ≠ ⊥ ∧ ∀ g : M, g ∈ P → rho g v = v

variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) V]
variable (rho : Representation (ZMod r) M V)

/-- The canonical field has the same dimension as the current module;
the model includes the actual linear identification and intertwining law. -/
def IsSemilinear : Prop :=
  Nonempty (SemilinearAction.Model (ZMod r)
    (GaloisField r (Module.finrank (ZMod r) V)) rho)

/-- Literature input for the nonsemilinear case of Proposition 3.1.
No central element, Hall condition, orbit-existence conclusion, or
exceptional-group exclusion is included in this input. -/
def LiuYangQuotedInput : Prop :=
  Finite M → Finite V → IsSolvable M → Function.Injective rho →
    Representation.IsIrreducible rho → IsQuasiPrimitive rho →
    (∀ v : V, FixedBySomeNontrivialSylow rho v) → ¬ IsSemilinear r rho →
    Nonempty (M ≃* SL23) ∨ Nonempty (M ≃* GL23)

end Huppert.LinearClassification
