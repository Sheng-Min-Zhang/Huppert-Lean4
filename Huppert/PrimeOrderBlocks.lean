import Huppert.PrimitiveBlocks
import Mathlib.GroupTheory.GroupAction.Period

/-!
# A fixed-point-free prime-order element preserves every block

If a prime-order element moved a block, its orbit sum of a nonzero vector
would be fixed and nonzero, by independence of the blocks. The proof is
uniform in the prime and the representation.
-/

namespace Huppert.RepresentationBlocks

open Finset

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- The sum over a full finite power orbit is fixed. -/
theorem power_sum_fixed (z : H) (b : ℕ) (hz : z ^ b = 1) (u : W) :
    rho z (∑ i ∈ range b, rho (z ^ i) u) = ∑ i ∈ range b, rho (z ^ i) u := by
  rw [map_sum]
  have hshift : (∑ i ∈ range b, rho z (rho (z ^ i) u)) =
      ∑ i ∈ range b, rho (z ^ (i + 1)) u := by
    apply sum_congr rfl
    intro i _
    rw [pow_succ', map_mul]
    rfl
  rw [hshift]
  apply add_right_cancel (b := u)
  have h := sum_range_succ' (fun i => rho (z ^ i) u) b
  rw [sum_range_succ] at h
  simpa only [hz, pow_zero, map_one, Module.End.one_apply] using h.symm

/-- A fixed-point-free prime-order group element stabilizes each member
of every actual block system. Centrality is not required for this step. -/
theorem prime_order_stabilizes_blocks (S : System rho) (z : H) (b : ℕ)
    (hb : b.Prime) (hz : orderOf z = b)
    (hfixed : ∀ w : W, rho z w = w → w = 0) (U : S.blocks) :
    translate rho z (U : Submodule k W) = U := by
  classical
  letI := S.indexAction
  by_contra hmove
  have hmove' : z • U ≠ U := fun he => hmove (congrArg Subtype.val he)
  have hperiod : MulAction.period z U = b := by
    have hd : MulAction.period z U ∣ b := hz ▸ MulAction.period_dvd_orderOf z U
    rcases (Nat.dvd_prime hb).mp hd with h | h
    · exact False.elim (hmove' (MulAction.period_eq_one_iff.mp h))
    · exact h
  letI : Nontrivial (U : Submodule k W) :=
    Submodule.nontrivial_iff_ne_bot.mpr (S.nonzero U U.property)
  obtain ⟨u, hu⟩ := exists_ne (0 : (U : Submodule k W))
  let O : Submodule k W := ⨆ (V : S.blocks) (_ : V ≠ U), (V : Submodule k W)
  have hdis : Disjoint (U : Submodule k W) O := S.independent.independent U
  have hother : (∑ i ∈ (range b).erase 0, rho (z ^ i) (u : W)) ∈ O := by
    apply Submodule.sum_mem
    intro i hi
    obtain ⟨hi0, hib⟩ := mem_erase.mp hi
    have hne : (z ^ i) • U ≠ U :=
      MulAction.pow_smul_ne_of_lt_period (Nat.pos_of_ne_zero hi0)
        (hperiod ▸ mem_range.mp hib)
    have hle : (((z ^ i) • U : S.blocks) : Submodule k W) ≤ O :=
      le_iSup_of_le ((z ^ i) • U) (le_iSup_of_le hne le_rfl)
    exact hle ⟨u, u.property, rfl⟩
  have hzero : (∑ i ∈ range b, rho (z ^ i) (u : W)) = 0 :=
    hfixed _ (power_sum_fixed rho z b (hz ▸ pow_orderOf_eq_one z) u)
  have hsplit : (u : W) + (∑ i ∈ (range b).erase 0, rho (z ^ i) (u : W)) = 0 := by
    have h := add_sum_erase (range b) (fun i => rho (z ^ i) (u : W))
      (mem_range.mpr hb.pos)
    simpa only [pow_zero, map_one, Module.End.one_apply, hzero] using h
  have huO : (u : W) ∈ O := by
    rw [eq_neg_of_add_eq_zero_left hsplit]
    exact O.neg_mem hother
  have hu0 : (u : W) = 0 := by
    have hm : (u : W) ∈ (U : Submodule k W) ⊓ O := ⟨u.property, huO⟩
    rw [hdis.eq_bot] at hm
    exact hm
  exact hu (Subtype.ext hu0)

/-- A fixed-point-free prime-order element keeps its order in the actual
endomorphism representation. -/
theorem prime_order_representation_image [Nontrivial W] (z : H) (b : ℕ)
    (hb : b.Prime) (hz : orderOf z = b)
    (hfixed : ∀ w : W, rho z w = w → w = 0) : orderOf (rho z) = b := by
  letI : Fact b.Prime := ⟨hb⟩
  apply orderOf_eq_prime
  · rw [← map_pow, show z ^ b = 1 from hz ▸ pow_orderOf_eq_one z, map_one]
  · intro heq
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    apply hw (hfixed w ?_)
    rw [heq]
    rfl

/-- Restriction to a preserved block retains the fixed-point-free property. -/
theorem block_fixedPointFree (U : Submodule k W) (z : H)
    (hz : translate rho z U = U)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    ∀ w : U, blockRepresentation rho U ⟨z, hz⟩ w = w → w = 0 := by
  intro w hw
  apply Subtype.ext
  exact hfixed w (congrArg Subtype.val hw)

/-- The prime-order element has exactly the same prime order on each block. -/
theorem block_prime_order_image (S : System rho) (U : S.blocks) (z : H) (b : ℕ)
    (hb : b.Prime) (hz : orderOf z = b)
    (hfixed : ∀ w : W, rho z w = w → w = 0) :
    orderOf (blockRepresentation rho (U : Submodule k W)
      ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed U⟩) = b := by
  letI : Nontrivial (U : Submodule k W) :=
    Submodule.nontrivial_iff_ne_bot.mpr (S.nonzero U U.property)
  let zU : stabilizer rho (U : Submodule k W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed U⟩
  have hzU : orderOf zU = b := by
    rw [← orderOf_injective (stabilizer rho (U : Submodule k W)).subtype
      Subtype.val_injective zU]
    exact hz
  exact prime_order_representation_image (blockRepresentation rho (U : Submodule k W))
    zU b hb hzU (block_fixedPointFree rho U z zU.property hfixed)

end Huppert.RepresentationBlocks
