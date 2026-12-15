import Huppert.LiuYangFullSupport
import Huppert.CentralOrbitSeparation

/-!
# A central prime-order element divides every nonzero orbit

The cyclic subgroup of a central element is normal. Its prime-power order
places it in every Sylow subgroup for that prime. Hence a vector moved by
the central element cannot have a stabilizer containing such a Sylow.
This proves the orbit-prime conclusion from fixed-point-freeness.
-/

namespace Huppert

variable {H : Type*} [Group H]

/-- A central element of order b lies in every b-Sylow subgroup. -/
theorem central_mem_sylow_of_order_eq (z : H) (b : ℕ) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H) (Q : Sylow b H) : z ∈ Q := by
  let C := Subgroup.zpowers z
  have hle : C ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hcentral
  letI : C.Normal := by
    constructor
    intro x hx g
    have hc : g * x = x * g := Subgroup.mem_center_iff.mp (hle hx) g
    have he : g * x * g⁻¹ = x := by rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    rw [he]
    exact hx
  have hC : IsPGroup b C := IsPGroup.of_card (n := 1) (by
    change Nat.card (Subgroup.zpowers z) = b ^ 1
    rw [Nat.card_zpowers, hz, pow_one])
  exact hC.le_sylow_of_normal Q (Subgroup.mem_zpowers z)

section Action

variable [Fintype H] {Ω : Type*} [MulAction H Ω]

/-- A point moved by the central prime-order element has orbit index
divisible by that prime. -/
theorem central_prime_dvd_stabilizer_index (z : H) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (w : Ω) (hw : z • w ≠ w) : b ∣ (MulAction.stabilizer H w).index := by
  classical
  by_contra hnot
  obtain ⟨Q, hQ⟩ := (not_dvd_index_iff_exists_sylow_le hb
    (MulAction.stabilizer H w)).mp hnot
  exact hw (hQ (central_mem_sylow_of_order_eq z b hz hcentral Q))

theorem central_prime_dvd_orbit_ncard (z : H) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (w : Ω) (hw : z • w ≠ w) : b ∣ (MulAction.orbit H w).ncard := by
  rw [← MulAction.index_stabilizer H w]
  exact central_prime_dvd_stabilizer_index z b hb hz hcentral w hw

/-- Fixed-point-freeness gives the central prime in every nonzero orbit. -/
theorem central_prime_dvd_nonzero_orbit [Zero Ω]
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : Ω, z • w = w → w = 0) (w : Ω) (hw : w ≠ 0) :
    b ∣ (MulAction.orbit H w).ncard :=
  central_prime_dvd_orbit_ncard z b hb hz hcentral w (fun hf => hw (hfixed w hf))

end Action

namespace LinearClassification

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [Fintype H]

/-- The same divisibility with the actual representation stabilizer used
throughout the local linear theorem. -/
theorem central_prime_dvd_vectorStabilizer_index
    (rho : Representation k H W) (z : H) (b : ℕ) (hb : b.Prime)
    (hz : orderOf z = b) (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0) (w : W) (hw : w ≠ 0) :
    b ∣ (vectorStabilizer rho w).index := by
  classical
  by_contra hnot
  obtain ⟨Q, hQ⟩ := (not_dvd_index_iff_exists_sylow_le hb
    (vectorStabilizer rho w)).mp hnot
  exact hw (hfixed w (hQ (central_mem_sylow_of_order_eq z b hz hcentral Q)))

end LinearClassification

end Huppert
