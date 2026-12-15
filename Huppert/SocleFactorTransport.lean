import Huppert.SocleFactorEquivariance
import Huppert.ConjugationRepresentation

/-!
# Canonical transport from nested factors to their ambient images

The factor `B : Subgroup V` and its ambient image `B.map V.subtype` have
different Lean carrier types. The map used here is the canonical injective
image equivalence. It intertwines the actual conjugation actions and the
prime-field representations. In particular, stabilizer indices can be
transferred without a new mathematical assumption.
-/

namespace Huppert.FactorCoordinates

open scoped IsMulCommutative

section Ambient

variable {X : Type*} [Group X] (V H : Subgroup X) (B : Subgroup V)

/-- The canonical inclusion-image equivalence for an actual factor. -/
noncomputable def ambientFactorEquiv : B ≃* B.map V.subtype :=
  B.equivMapOfInjective V.subtype V.subtype_injective

@[simp]
theorem ambientFactorEquiv_coe (x : B) :
    (ambientFactorEquiv V B x : X) = (x : V) := rfl

variable [IsMulCommutative V] (p : ℕ) [Module (ZMod p) (Additive B)]
  [Module (ZMod p) (Additive (B.map V.subtype))]

/-- The same canonical carrier map is linear over the prime field (or
over ZMod n generally) for the actual installed module structures. -/
noncomputable def ambientFactorLinearEquiv :
    Additive B ≃ₗ[ZMod p] Additive (B.map V.subtype) := by
  apply LinearEquiv.ofBijective
    ((ambientFactorEquiv V B).toMonoidHom.toAdditive.toZModLinearMap p)
  constructor
  · intro x y hxy
    exact (ambientFactorEquiv V B).injective hxy
  · intro y
    exact ⟨Additive.ofMul ((ambientFactorEquiv V B).symm y.toMul),
      (ambientFactorEquiv V B).apply_symm_apply y.toMul⟩

@[simp]
theorem ambientFactorLinearEquiv_apply (w : Additive B) :
    ambientFactorLinearEquiv V B p w =
      Additive.ofMul (ambientFactorEquiv V B w.toMul) := rfl

variable [V.Normal] [(B.map V.subtype).Normal]

/-- The genuine H-conjugation action on the nested factor. -/
noncomputable def nestedFactorAction : H →* MulAut B :=
  restrictedAction (ComplementReduction.complementAction V H) B
    (complement_preserves_factor V H B inferInstance)

@[simp]
theorem nestedFactorAction_coe (h : H) (x : B) :
    ((nestedFactorAction V H B h x : B) : V) =
      ComplementReduction.complementAction V H h (x : V) := rfl

/-- The canonical image equivalence intertwines the two actual actions. -/
theorem ambientFactorEquiv_equivariant (h : H) (x : B) :
    ambientFactorEquiv V B (nestedFactorAction V H B h x) =
      ComplementReduction.complementAction (B.map V.subtype) H h
        (ambientFactorEquiv V B x) := by
  apply Subtype.ext
  rfl

/-- The actual ambient conjugation representation agrees with the nested
factor action under the canonical linear carrier equivalence. -/
theorem ambientFactorLinearEquiv_intertwines (h : H) (w : Additive B) :
    ambientFactorLinearEquiv V B p
        (Additive.ofMul (nestedFactorAction V H B h w.toMul)) =
      conjugationRepresentation (B.map V.subtype) p H h
        (ambientFactorLinearEquiv V B p w) := by
  change ambientFactorEquiv V B (nestedFactorAction V H B h w.toMul) = _
  apply Subtype.ext
  rfl

theorem ambientFactorLinearEquiv_fixed_iff (h : H) (w : Additive B) :
    conjugationRepresentation (B.map V.subtype) p H h
        (ambientFactorLinearEquiv V B p w) = ambientFactorLinearEquiv V B p w ↔
      nestedFactorAction V H B h w.toMul = w.toMul := by
  rw [← ambientFactorLinearEquiv_intertwines]
  constructor
  · intro hw
    exact (ambientFactorLinearEquiv V B p).injective hw
  · intro hw
    exact congrArg (ambientFactorLinearEquiv V B p) hw

end Ambient

section Stabilizers

variable {A M H : Type*} [CommGroup A] [CommGroup M] [Group H]

/-- An equivariant injective coordinate equivalence identifies the actual
complement centralizers, not only their cardinalities. -/
theorem complementCentralizer_eq_of_equivariant_equiv
    (act : H →* MulAut A) (other : H →* MulAut M) (e : A ≃* M)
    (heq : ∀ h x, e (act h x) = other h (e x)) (w : A) :
    SemidirectPartition.complementCentralizer act w =
      SemidirectPartition.complementCentralizer other (e w) := by
  ext h
  rw [SemidirectPartition.mem_complementCentralizer_iff,
    SemidirectPartition.mem_complementCentralizer_iff]
  constructor
  · intro hw
    rw [← heq, hw]
  · intro hw
    apply e.injective
    rw [heq, hw]

theorem classSize_eq_of_equivariant_equiv
    (act : H →* MulAut A) (other : H →* MulAut M) (e : A ≃* M)
    (heq : ∀ h x, e (act h x) = other h (e x)) (w : A) :
    classSize (SemidirectProduct.inl w : A ⋊[act] H) =
      classSize (SemidirectProduct.inl (e w) : M ⋊[other] H) := by
  rw [SemidirectPartition.classSize_inl_eq_index,
    SemidirectPartition.classSize_inl_eq_index,
    complementCentralizer_eq_of_equivariant_equiv act other e heq]

theorem primeSupport_eq_of_equivariant_equiv
    (act : H →* MulAut A) (other : H →* MulAut M) (e : A ≃* M)
    (heq : ∀ h x, e (act h x) = other h (e x)) (w : A) :
    primeSupport (SemidirectProduct.inl w : A ⋊[act] H) =
      primeSupport (SemidirectProduct.inl (e w) : M ⋊[other] H) := by
  rw [primeSupport, primeSupport,
    classSize_eq_of_equivariant_equiv act other e heq]

end Stabilizers

section AmbientStabilizers

variable {X : Type*} [Group X] (V H : Subgroup X) [V.Normal]
  [IsMulCommutative V] (B : Subgroup V) [(B.map V.subtype).Normal]

/-- Exact transport of the local orbit index between the nested and
ambient subgroup carriers used by the socle and linear arguments. -/
theorem ambientFactor_complementCentralizer_eq (w : B) :
    SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w =
      SemidirectPartition.complementCentralizer
        (ComplementReduction.complementAction (B.map V.subtype) H)
        (ambientFactorEquiv V B w) :=
  complementCentralizer_eq_of_equivariant_equiv
    (nestedFactorAction V H B)
    (ComplementReduction.complementAction (B.map V.subtype) H)
    (ambientFactorEquiv V B) (ambientFactorEquiv_equivariant V H B) w

end AmbientStabilizers

end Huppert.FactorCoordinates
