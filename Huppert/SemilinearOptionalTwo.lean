import Huppert.SemilinearTwoBlock
import Huppert.SemilinearRelevantPrimes

/-!
# The optional two-primary constraint from the actual hypotheses

If the prime two can occur in the scalar-free missing-prime case, the
original characteristic exclusion makes the base field odd and the
proved two-primary theorem gives a common excluding residue. Otherwise
modulus one gives a harmless constraint in the uniform CRT interface.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue RepresentationImage

variable {H W : Type*} [Group H] [Fintype H]
  [AddCommGroup W]
variable (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
variable {rho : Representation (ZMod r) H W} [Representation.IsIrreducible rho]
variable (S : System rho) (E : Type*) [Field E] [Algebra (ZMod r) E] [Finite E]
variable (U : S.blocks)
variable (model : Model (ZMod r) E (RepresentationImage.representation
  (blockRepresentation rho (U : Submodule (ZMod r) W))))
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- The only inputs are the original characteristic exclusion and an
actual block model. No two-primary arithmetic condition is postulated. -/
theorem System.exists_optional_two_constraint (tau : Set ℕ) (hr : r ∉ tau) (b : ℕ) :
    ∃ k : ℕ, ∃ hm : 2 ^ k ∣ Nat.card E - 1, ∃ y : ZMod (2 ^ k),
      (k = 0 ∨ b ≠ 2) ∧
      (2 ∈ tau → b ≠ 2 → S.ScalarFreeAmbientPrime E U model 2 →
        ∀ u : NonzeroVector (U : Submodule (ZMod r) W),
          model.residue (ZMod r) E xi hxi hm u = y → ∀ Q : Sylow 2 H,
            (∀ g ∈ Q, ∀ V : S.blocks,
              translate rho g (V : Submodule (ZMod r) W) = V) →
            ∃ g ∈ Q, rho g (u.val : W) ≠ (u.val : W)) := by
  classical
  by_cases hneed : 2 ∈ tau ∧ b ≠ 2 ∧ S.ScalarFreeAmbientPrime E U model 2
  · have hr2 : r ≠ 2 := fun h => hr (h ▸ hneed.1)
    have hodd : Odd (Fintype.card (ZMod r)) := by
      rw [ZMod.card]
      exact (Fact.out : r.Prime).odd_of_ne_two hr2
    obtain ⟨_hq, Q, hQ, hact, hscalar⟩ := hneed.2.2
    obtain ⟨k, hm, y, hy, _hyfield⟩ :=
      S.exists_two_block_residue_of_ambient_scalar_free E U model xi hxi hodd
        Q hQ hact hscalar
    exact ⟨k + 1, hm, y, Or.inr hneed.2.1, fun _ _ _ => hy⟩
  · refine ⟨0, by simp, 0, Or.inl rfl, ?_⟩
    intro h2 hb2 hscalar
    exact False.elim (hneed ⟨h2, hb2, hscalar⟩)

end Huppert.RepresentationBlocks
