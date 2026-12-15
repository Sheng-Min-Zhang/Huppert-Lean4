import Huppert.SocleFactorEquivariance
import Huppert.SocleComplement
import Mathlib.GroupTheory.Sylow

/-!
# A faithful socle action is detected by an actual factor

If an element fixed every factor pointwise, equivariance of the canonical
product would make it fix the entire socle. Faithfulness therefore detects
every nonidentity element, and in particular every nontrivial Sylow subgroup,
on at least one actual factor. No group or element enumeration is used.
-/

namespace Huppert.FactorCoordinates

section General

variable {A H : Type*} [CommGroup A] [Group H]
  (s : Finset (Subgroup A)) (hind : s.SupIndep id) (hcover : s.sup id = ⊤)
  (act : H →* MulAut A)
  (hstable : ∀ i : s, ∀ h x, x ∈ (i : Subgroup A) → act h x ∈ (i : Subgroup A))
  (hfaithful : Function.Injective act)

include hind hcover hfaithful

/-- Every nonidentity acting element moves a vector in an actual factor. -/
theorem exists_moved_factor {h : H} (hh : h ≠ 1) :
    ∃ i : s, ∃ x : (i : Subgroup A),
      restrictedAction act (i : Subgroup A) (hstable i) h x ≠ x := by
  classical
  by_contra hnone
  push Not at hnone
  apply hh
  apply hfaithful
  rw [map_one]
  apply MulEquiv.ext
  intro x
  let e := independentProductEquiv s hind hcover
  have he := independentProductEquiv_equivariant s hind hcover act hstable h (e.symm x)
  have htuple :
      (fun i : s => restrictedAction act (i : Subgroup A) (hstable i) h (e.symm x i)) =
        e.symm x := funext (fun i => hnone i (e.symm x i))
  rw [htuple, e.apply_symm_apply] at he
  exact he.symm

/-- A nontrivial subgroup has a nontrivial action on some actual factor. -/
theorem exists_moved_factor_of_subgroup_ne_bot (P : Subgroup H) (hP : P ≠ ⊥) :
    ∃ i : s, ∃ h ∈ P, ∃ x : (i : Subgroup A),
      restrictedAction act (i : Subgroup A) (hstable i) h x ≠ x := by
  classical
  have hex : ∃ h ∈ P, h ≠ 1 := by
    by_contra hnone
    push Not at hnone
    apply hP
    apply bot_unique
    intro h hhP
    exact Subgroup.mem_bot.mpr (hnone h hhP)
  obtain ⟨h, hhP, hh⟩ := hex
  obtain ⟨i, x, hx⟩ := exists_moved_factor s hind hcover act hstable hfaithful hh
  exact ⟨i, h, hhP, x, hx⟩

/-- Each Sylow for a prime dividing the complement order is detected on
some factor. This is the real nontriviality premise for the local theorem. -/
theorem exists_moved_factor_of_sylow [Finite H] {p : ℕ} (hp : p.Prime)
    (P : Sylow p H) (hpd : p ∣ Nat.card H) :
    ∃ i : s, ∃ h ∈ P, ∃ x : (i : Subgroup A),
      restrictedAction act (i : Subgroup A) (hstable i) h x ≠ x := by
  letI : Fact p.Prime := ⟨hp⟩
  exact exists_moved_factor_of_subgroup_ne_bot s hind hcover act hstable hfaithful
    P.toSubgroup (P.ne_bot_of_dvd_card hpd)

end General

section Socle

open scoped IsMulCommutative

variable {X : Type*} [Group X] [Finite X] [IsSolvable X]
  (H : Subgroup X) (hcomp : (socle X).IsComplement' H)
  (s : Finset (Subgroup (socle X)))
  (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B))
  (hind : s.SupIndep id) (hcover : s.sup id = ⊤)

include hcomp hind hcover

/-- An actual Sylow subgroup of the socle complement acts nontrivially on
at least one selected minimal-normal socle factor. -/
theorem exists_socle_factor_moved_by_sylow {p : ℕ} (hp : p.Prime)
    (P : Sylow p H) (hpd : p ∣ Nat.card H) :
    ∃ i : s, ∃ h ∈ P, ∃ x : (i : Subgroup (socle X)),
      socleFactorAction H s hmin i h x ≠ x :=
  exists_moved_factor_of_sylow s hind hcover
    (ComplementReduction.complementAction (socle X) H)
    (socle_factors_stable H s hmin)
    (complementAction_injective (socle X) H le_rfl hcomp) hp P hpd

end Socle

end Huppert.FactorCoordinates
