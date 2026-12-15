import Huppert.AffineOrbitAlternative
import Huppert.LinearInput

/-!
# Choosing the statistic for an odd prime

The actual affine image gives a single residue target. Every vector
realizing that target either has q in its orbit index or supplies the
required whole-group Frobenius quotient. This is an internal deduction
from the proved affine dichotomy, with no new external input.
-/

namespace Huppert.AffineOrbitAlternative

open AffineDichotomy LinearClassification

variable {H D : Type*} [Group H]

/-- A target can be prescribed even in the Frobenius branch. The same
target interface therefore applies uniformly to a finite CRT family. -/
theorem exists_statistic_target {ell q a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (hodd : Odd q) (ha : 0 < a)
    (phi : H →* affineGroup (ZMod ell))
    (horder : Nat.card (multiplierOn phi.range).range = q ^ a)
    (s : D → ZMod ell) (I : D → ℕ)
    (hdiv : ∀ w, (MulAction.stabilizer phi.range (s w)).index ∣ I w) :
    ∃ y : ZMod ell, ∀ w, s w = y → ¬ q ∣ I w →
      ∃ F : FrobeniusData H q, F.ell = ell ∧ F.ell ∣ I w := by
  letI : Fact ell.Prime := ⟨hell⟩
  rcases quotient_or_forbidden_value hell hq ha phi horder with hforbid | hquot
  · obtain ⟨y₀, hy₀⟩ := hforbid
    refine ⟨y₀ + 1, fun w hw hmissing => False.elim (hmissing ?_)⟩
    apply (hy₀ (s w) ?_).trans (hdiv w)
    rw [hw]
    exact fun h => one_ne_zero (add_left_cancel (show y₀ + 1 = y₀ + 0 by rw [add_zero]; exact h))
  · obtain ⟨action, hfaithful, psi, hsurj, hindex⟩ := hquot
    let F : FrobeniusData H q :=
      ⟨ell, a, hell, ha, hodd, action, hfaithful, psi, hsurj⟩
    exact ⟨0, fun w _ _ => ⟨F, rfl, (hindex (s w)).trans (hdiv w)⟩⟩

end Huppert.AffineOrbitAlternative
