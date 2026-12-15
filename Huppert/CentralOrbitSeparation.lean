import Huppert.CommutingProductSupport
import Huppert.RepresentationBlocks

/-!
# Separating the two nonzero colour representatives

Commuting elements of coprime orders cannot have the same nontrivial
effect on a point. Applied to a central fixed-point-free prime-order
element, this separates u from z u under every prime-to-b subgroup.
-/

namespace Huppert

variable {H Ω : Type*} [Group H] [Finite H] [MulAction H Ω]

theorem fixed_of_commute_coprime_same_action (z g : H) (hcomm : Commute z g)
    (hcop : (orderOf z).Coprime (orderOf g)) (u : Ω) (h : g • u = z • u) :
    z • u = u := by
  obtain ⟨n, _, hn⟩ := exists_pos_pow_mul_eq_left z⁻¹ g hcomm.inv_left
    (by simpa only [orderOf_inv] using hcop)
  have hfix : (z⁻¹ * g) • u = u := by rw [mul_smul, h, inv_smul_smul]
  have hpow : ∀ m : ℕ, (z⁻¹ * g) ^ m • u = u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, hfix, ih]
  have hi := hpow n
  rw [hn] at hi
  have hz := congrArg (fun v : Ω => z • v) hi
  simpa only [smul_inv_smul] using hz.symm

namespace RepresentationBlocks

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- The action on vectors provided by the actual representation. -/
abbrev vectorAction : MulAction H W where
  smul g w := rho g w
  one_smul w := by change rho 1 w = w; rw [map_one]; rfl
  mul_smul g h w := by change rho (g * h) w = rho g (rho h w); rw [map_mul]; rfl

/-- The two nonzero representatives lie in different prime-to-b orbits. -/
theorem central_prime_orbit_separation (z : H) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) (u : W) (hu : u ≠ 0)
    (g : J) : rho (g : H) u ≠ rho z u := by
  letI := vectorAction rho
  intro heq
  have horder : orderOf (g : H) ∣ Nat.card J := by
    have hd := orderOf_dvd_natCard g
    rwa [← orderOf_injective J.subtype Subtype.val_injective g] at hd
  have hcop : (orderOf z).Coprime (orderOf (g : H)) := by
    rw [hz]
    exact hb.coprime_iff_not_dvd.mpr (fun h => hJ (h.trans horder))
  have hcomm : Commute z (g : H) :=
    (commute_iff_eq z (g : H)).mpr (Subgroup.mem_center_iff.mp hcentral g).symm
  exact hu (hfixed u (fixed_of_commute_coprime_same_action z g hcomm hcop u heq))

end RepresentationBlocks
end Huppert
