import Huppert.LinearSocleFactor
import Huppert.SocleFactorSupport
import Huppert.SocleFactorDetection

/-!
# All local linear vectors assembled in the actual socle

The individual module characteristics and representations are derived by
`LinearSocleFactor`. The vectors selected by the one explicit manuscript
linear dependency are assembled using the canonical internal product.
Every prime missing from this vector detects an actual factor, to which
the local conclusion gives a genuine Frobenius epimorphism of H.
-/

namespace Huppert.FactorCoordinates

open scoped IsMulCommutative
open LinearClassification

universe u

variable {X : Type u} [Group X] [Fintype X] [IsSolvable X]
  (H : Subgroup X) (s : Finset (Subgroup (socle X)))
  (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B))

/-- The local conclusion on the canonical restricted socle-factor action. -/
def SocleLinearConclusion (i : s) (tau : Set ℕ) (w : (i : Subgroup (socle X))) : Prop :=
  w ≠ 1 ∧ ∀ q ∈ tau, ∀ Q : Sylow q H,
    (∃ h ∈ Q, ∃ v : (i : Subgroup (socle X)), socleFactorAction H s hmin i h v ≠ v) →
    ¬ q ∣ (SemidirectPartition.complementCentralizer (socleFactorAction H s hmin i) w).index →
    ∃ F : FrobeniusData H q,
      F.ell ∣ (SemidirectPartition.complementCentralizer (socleFactorAction H s hmin i) w).index

/-- Apply Proposition 3.1 to each factor to obtain the required vectors. -/
theorem exists_socle_linear_tuple (hlinear : LinearInput.{u, u})
    (hcomp : (socle X).IsComplement' H)
    (tau : Set ℕ) (hprime : ∀ p ∈ tau, p.Prime)
    (havoid : ∀ p ∈ tau, ¬ p ∣ Nat.card (socle X))
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hYcard : ∀ p ∈ tau, ¬ p ∣ Nat.card Y)
    (hYindex : ∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ tau)
    (hcentral : ∀ D : Subgroup X, IsMinimalNormal D →
      ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
        orderOf z = b ∧ z ∈ Subgroup.center H ∧
        D ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥) :
    ∃ v : (i : s) → (i : Subgroup (socle X)),
      ∀ i : s, SocleLinearConclusion H s hmin i tau (v i) := by
  classical
  have hex : ∀ i : s, ∃ w : (i : Subgroup (socle X)),
      SocleLinearConclusion H s hmin i tau w := by
    intro i
    letI : ((i : Subgroup (socle X)).map (socle X).subtype).Normal :=
      (hmin i.val i.property).normal
    obtain ⟨b, hbtau, hb, z, hz, hzc, hfix⟩ :=
      hcentral (socleImage (i : Subgroup (socle X))) (hmin i.val i.property)
    exact exists_nested_factor_vector (socle X) H (i : Subgroup (socle X))
      hlinear (hmin i.val i.property) hcomp.sup_eq_top tau hprime havoid
      Y hYcard hYindex z b hb hbtau hz hzc hfix
  choose v hv using hex
  exact ⟨v, hv⟩

variable (hind : s.SupIndep id) (hcover : s.sup id = ⊤)
  (v : (i : s) → (i : Subgroup (socle X)))

omit [IsSolvable X] in
/-- A prime retained in X and absent from the socle order must divide
the actual complement order. -/
theorem dvd_complement_card_of_classPrime (hcomp : (socle X).IsComplement' H)
    {q : ℕ} (hq : q ∈ classPrimes X) (havoid : ¬ q ∣ Nat.card (socle X)) :
    q ∣ Nat.card H := by
  obtain ⟨x, hx⟩ := mem_classPrimes.mp hq
  obtain ⟨hqp, hqd⟩ := mem_primeSupport.mp hx
  have hd := hqd.trans (classSize_dvd_card x)
  rw [← hcomp.card_mul] at hd
  exact (hqp.dvd_mul.mp hd).resolve_left havoid

/-- A prime absent from the single assembled vector yields an actual
Frobenius quotient of the whole complement, with its translation prime
already in that same vector's class support. -/
theorem exists_frobenius_data_of_missing_socle_prime
    (hcomp : (socle X).IsComplement' H) (tau : Set ℕ)
    (hprime : ∀ p ∈ tau, p.Prime)
    (hv : ∀ i : s, SocleLinearConclusion H s hmin i tau (v i))
    {q : ℕ} (hqtau : q ∈ tau) (hqclass : q ∈ classPrimes X)
    (havoid : ¬ q ∣ Nat.card (socle X))
    (hmissing : q ∉ primeSupport
      (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
        (socle X) ⋊[ComplementReduction.complementAction (socle X) H] H)) :
    ∃ F : FrobeniusData H q,
      F.ell ∈ primeSupport
        (SemidirectProduct.inl (independentProductEquiv s hind hcover v) :
          (socle X) ⋊[ComplementReduction.complementAction (socle X) H] H) := by
  classical
  letI : Fintype H := Fintype.ofFinite _
  have hq := hprime q hqtau
  let Q : Sylow q H := chosenSylow q H
  have hdH := dvd_complement_card_of_classPrime H hcomp hqclass havoid
  obtain ⟨i, h, hh, x, hx⟩ :=
    exists_socle_factor_moved_by_sylow H hcomp s hmin hind hcover hq Q hdH
  have hlocal : ¬ q ∣ (SemidirectPartition.complementCentralizer
      (socleFactorAction H s hmin i) (v i)).index := by
    intro hd
    apply hmissing
    exact orbit_prime_mem_assembled s hind hcover
      (ComplementReduction.complementAction (socle X) H)
      (socle_factors_stable H s hmin) v i hq hd
  obtain ⟨F, hF⟩ := (hv i).2 q hqtau Q ⟨h, hh, x, hx⟩ hlocal
  exact ⟨F, orbit_prime_mem_assembled s hind hcover
    (ComplementReduction.complementAction (socle X) H)
    (socle_factors_stable H s hmin) v i F.ell_prime hF⟩

end Huppert.FactorCoordinates
