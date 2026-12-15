import Huppert.CentralOrbitSeparation
import Huppert.BlockColorRepresentatives

/-!
# Zero and two separated nonzero color representatives

The three colors are the same Option Bool type used by the coloring
lemma. Structural cases on these three constructors express the proof;
no group, subgroup, or orbit is enumerated.
-/

namespace Huppert

section GeneralAction

variable {H W : Type*} [Group H] [MulAction H W]

/-- A central prime-order fixed-point-free element separates u from zu
under a subgroup whose order avoids that prime. -/
theorem central_prime_action_orbit_separation [Finite H] [Zero W]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, z • w = w → w = 0)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) (u : W) (hu : u ≠ 0) (g : J) :
    (g : H) • u ≠ z • u := by
  intro heq
  have horder : orderOf (g : H) ∣ Nat.card J := by
    have hd := orderOf_dvd_natCard g
    rwa [← orderOf_injective J.subtype Subtype.val_injective g] at hd
  have hcop : (orderOf z).Coprime (orderOf (g : H)) := by
    rw [hz]
    exact hb.coprime_iff_not_dvd.mpr (fun h => hJ (h.trans horder))
  have hcomm : Commute z (g : H) := (Subgroup.mem_center_iff.mp hcentral g).symm
  exact hu (hfixed u (fixed_of_commute_coprime_same_action z g hcomm hcop u heq))

/-- Central translation preserves the exact set of elements fixing a point. -/
theorem central_translate_fixed_iff (z g : H) (hz : z ∈ Subgroup.center H) (u : W) :
    g • (z • u) = z • u ↔ g • u = u := by
  have hcomm : g * z = z * g := Subgroup.mem_center_iff.mp hz g
  have hsmul : g • (z • u) = z • (g • u) := by
    rw [← mul_smul, hcomm, mul_smul]
  rw [hsmul]
  exact (MulAction.toPerm z).injective.eq_iff

/-- Actual movement is preserved when both the point and acting element
are transported by the same group element. -/
theorem conjugate_moves_smul_iff (t g : H) (u : W) :
    (t * g * t⁻¹) • (t • u) ≠ t • u ↔ g • u ≠ u := by
  simp only [mul_smul, inv_smul_smul]
  exact not_congr (MulAction.toPerm t).injective.eq_iff

end GeneralAction

section Representatives

variable {W : Type*} [Zero W]

/-- The representatives of none, some false, and some true are 0, u, and v. -/
def threeRepresentative (u v : W) : Option Bool → W
  | none => 0
  | some false => u
  | some true => v

end Representatives

section ThreeColorAction

variable {H W : Type*} [Group H] [AddCommGroup W] [DistribMulAction H W]

/-- Two nonzero points in distinct J-orbits, together with zero, represent
three distinct colors under the actual J-action. -/
theorem threeRepresentative_orbit_separated (J : Subgroup H) (u v : W)
    (hu : u ≠ 0) (hv : v ≠ 0) (hsep : ∀ g : J, (g : H) • u ≠ v)
    (g : J) (c d : Option Bool)
    (heq : (g : H) • threeRepresentative u v c = threeRepresentative u v d) : c = d := by
  cases c with
  | none =>
    cases d with
    | none => rfl
    | some d =>
      cases d
      · change (g : H) • (0 : W) = u at heq
        exact False.elim (hu (by simpa only [smul_zero] using heq.symm))
      · change (g : H) • (0 : W) = v at heq
        exact False.elim (hv (by simpa only [smul_zero] using heq.symm))
  | some c =>
    cases d with
    | none =>
      cases c
      · change (g : H) • u = 0 at heq
        exact False.elim ((smul_ne_zero_iff_ne (g : H)).mpr hu heq)
      · change (g : H) • v = 0 at heq
        exact False.elim ((smul_ne_zero_iff_ne (g : H)).mpr hv heq)
    | some d =>
      cases c <;> cases d
      · rfl
      · exact False.elim (hsep g heq)
      · have h := congrArg (fun w : W => (g : H)⁻¹ • w) heq
        apply False.elim
        apply hsep g⁻¹
        simpa only [Subgroup.coe_inv, threeRepresentative, inv_smul_smul] using h.symm
      · rfl

end ThreeColorAction

section RepresentativeProperty

variable {W : Type*} [Zero W]

/-- The two nonzero color representatives retain any property shared by u and v. -/
theorem threeRepresentative_property (u v : W) (P : W → Prop) (hu : P u) (hv : P v)
    (c : Option Bool) (hc : c ≠ none) : P (threeRepresentative u v c) := by
  cases c with
  | none => exact False.elim (hc rfl)
  | some b => cases b <;> assumption

end RepresentativeProperty

section CentralThreeColors

variable {H W : Type*} [Group H] [AddCommGroup W] [DistribMulAction H W]

/-- The special representatives 0, u, zu have distinct J-orbits under
the actual central-prime hypotheses. -/
theorem central_threeRepresentative_separated [Finite H]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H) (hfixed : ∀ w : W, z • w = w → w = 0)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) (u : W) (hu : u ≠ 0)
    (g : J) (c d : Option Bool)
    (heq : (g : H) • threeRepresentative u (z • u) c = threeRepresentative u (z • u) d) :
    c = d :=
  threeRepresentative_orbit_separated J u (z • u) hu ((smul_ne_zero_iff_ne z).mpr hu)
    (central_prime_action_orbit_separation z b hb hz hcentral hfixed J hJ u hu) g c d heq

end CentralThreeColors

/-- A permutation of the three colors can ensure a nonzero color occurs.
Injectivity of this re-encoding preserves every color-stabilizer conclusion. -/
theorem exists_threeColor_reencoding {Ω : Type*} [Nonempty Ω] (color : Ω → Option Bool) :
    ∃ e : Equiv.Perm (Option Bool), ∃ j, e (color j) ≠ none := by
  classical
  let j := Classical.choice (inferInstance : Nonempty Ω)
  by_cases hj : color j = none
  · refine ⟨Equiv.swap none (some false), j, ?_⟩
    simp [hj]
  · exact ⟨Equiv.refl _, j, hj⟩

end Huppert
