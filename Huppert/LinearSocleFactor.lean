import Huppert.LinearInput
import Huppert.SocleFactorTransport
import Huppert.MinimalNormalIrreducible
import Huppert.MinimalLinearFixedPoints

/-!
# Applying the full linear proposition to one actual socle factor

The characteristic, module structure, nontriviality and irreducibility
are derived from the actual minimal normal ambient image. The canonical
image equivalence transfers the selected vector and its exact stabilizer
back to the nested factor. `LinearInput` is the intermediate interface;
its proof is supplied by `ClosedMainTheorems.linearInput_of_four_literature`.
-/

namespace Huppert.FactorCoordinates

open scoped IsMulCommutative
open LinearClassification

universe u

section Stabilizer

variable {X : Type u} [Group X] (V H : Subgroup X) [V.Normal]
  [IsMulCommutative V] (B : Subgroup V) [(B.map V.subtype).Normal]
  (p : ℕ) [Module (ZMod p) (Additive (B.map V.subtype))]

/-- Exact fixed-vector correspondence with no extra module structure on
the nested carrier. Both sides are genuine conjugation actions. -/
theorem ambient_fixed_iff_nested (h : H) (w : B) :
    conjugationRepresentation (B.map V.subtype) p H h
        (Additive.ofMul (ambientFactorEquiv V B w)) =
      Additive.ofMul (ambientFactorEquiv V B w) ↔
    nestedFactorAction V H B h w = w := by
  constructor
  · intro hf
    apply (ambientFactorEquiv V B).injective
    apply Subtype.ext
    exact congrArg (fun t : Additive (B.map V.subtype) => (t.toMul : X)) hf
  · intro hf
    change (conjugationRepresentation (B.map V.subtype) p H h
      (Additive.ofMul (ambientFactorEquiv V B w))).toMul = ambientFactorEquiv V B w
    apply Subtype.ext
    exact congrArg (fun t : B => ((t : V) : X)) hf

/-- The representation stabilizer is the exact nested complement
centralizer, so orbit divisibility transports by equality. -/
theorem ambient_vectorStabilizer_eq_nested [Fact p.Prime] (w : B) :
    vectorStabilizer (conjugationRepresentation (B.map V.subtype) p H)
        (Additive.ofMul (ambientFactorEquiv V B w)) =
      SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w := by
  ext h
  rw [SemidirectPartition.mem_complementCentralizer_iff]
  exact ambient_fixed_iff_nested V H B p h w

end Stabilizer

section Factor

variable {X : Type u} [Group X]
  (V H : Subgroup X) [V.Normal] [IsMulCommutative V]
  (B : Subgroup V) [(B.map V.subtype).Normal]

/-- The conclusion of Proposition 3.1 on the nested factor carrier. -/
def NestedLinearConclusion (tau : Set ℕ) (w : B) : Prop :=
  w ≠ 1 ∧ ∀ q ∈ tau, ∀ Q : Sylow q H,
    (∃ h ∈ Q, ∃ v : B, nestedFactorAction V H B h v ≠ v) →
    ¬ q ∣ (SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w).index →
    ∃ F : FrobeniusData H q,
      F.ell ∣ (SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w).index

variable [Finite X] [IsSolvable X]

/-- A minimal normal ambient factor supplies every hypothesis needed for
Proposition 3.1. Only that exact proposition is a parameter. -/
theorem exists_nested_factor_vector (hlinear : LinearInput.{u, u})
    (hB : IsMinimalNormal (B.map V.subtype)) (hcover : V ⊔ H = ⊤)
    (tau : Set ℕ) (hprime : ∀ p ∈ tau, p.Prime)
    (havoid : ∀ p ∈ tau, ¬ p ∣ Nat.card V)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hYcard : ∀ p ∈ tau, ¬ p ∣ Nat.card Y)
    (hYindex : ∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ tau)
    (z : H) (b : ℕ) (hb : b.Prime) (hbtau : b ∈ tau)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (hfixed : (B.map V.subtype) ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥) :
    ∃ w : B, NestedLinearConclusion V H B tau w := by
  classical
  let D := B.map V.subtype
  let r := hB.elementaryPrime
  letI : Fintype H := Fintype.ofFinite _
  letI : IsMulCommutative D := hB.isMulCommutative
  letI : Fact r.Prime := ⟨hB.elementaryPrime_prime⟩
  letI : Module (ZMod r) (Additive D) := hB.elementaryModule
  letI : Nontrivial (Additive D) := hB.additive_nontrivial
  let rho := hB.linearRepresentation H
  have hDV : D ≤ V := Subgroup.map_subtype_le B
  letI : Representation.IsIrreducible rho :=
    hB.linearRepresentation_isIrreducible V H hDV hcover
  have hrnot : r ∉ tau := by
    intro hrtau
    have hP : IsPGroup r D := fun x => ⟨1, by
      simpa only [pow_one] using hB.pow_elementaryPrime x⟩
    have hd : r ∣ Nat.card D := hP.card_eq_or_dvd.resolve_left
      (fun hc => hB.ne_bot (Subgroup.card_eq_one.mp hc))
    exact havoid r hrtau (hd.trans (Subgroup.card_dvd_of_le hDV))
  have hfixlinear : ∀ u : Additive D, rho z u = u → u = 0 := by
    intro u hu
    have hc : Commute (u.toMul : X) (z : X) :=
      (conjugation_fixed_iff_commute D r H z u).mp hu
    have hmem : (u.toMul : X) ∈ D ⊓ Subgroup.centralizer ({(z : X)} : Set X) :=
      ⟨u.toMul.property, Subgroup.mem_centralizer_singleton_iff.mpr hc.eq⟩
    rw [hfixed] at hmem
    have hone : u.toMul = 1 := Subtype.ext (Subgroup.mem_bot.mp hmem)
    exact congrArg Additive.ofMul hone
  obtain ⟨u, hu⟩ := hlinear H (Additive D) r rho tau hprime hrnot
    Y hYcard hYindex z b hb hbtau hz hcentral hfixlinear
  let e := ambientFactorEquiv V B
  let w : B := e.symm u.toMul
  have hwu : Additive.ofMul (e w) = u := e.apply_symm_apply u.toMul
  have hstab : vectorStabilizer rho u =
      SemidirectPartition.complementCentralizer (nestedFactorAction V H B) w := by
    rw [← hwu]
    exact ambient_vectorStabilizer_eq_nested V H B r w
  refine ⟨w, ?_, ?_⟩
  · intro hw
    apply hu.1
    rw [← hwu, hw, map_one]
    rfl
  · intro q hqtau Q hnontrivial hnot
    have hnonlinear : ∃ h ∈ Q, ∃ v : Additive D, rho h v ≠ v := by
      obtain ⟨h, hh, x, hx⟩ := hnontrivial
      refine ⟨h, hh, Additive.ofMul (e x), ?_⟩
      intro hf
      exact hx ((ambient_fixed_iff_nested V H B r h x).mp hf)
    obtain ⟨F, hF⟩ := hu.2 q hqtau Q hnonlinear (by rwa [hstab])
    exact ⟨F, by rwa [hstab] at hF⟩

end Factor

end Huppert.FactorCoordinates
