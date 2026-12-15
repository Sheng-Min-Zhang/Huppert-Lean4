import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Algebra.Group.Semiconj.Basic

/-!
# A quaternion homomorphism from symbolic generator relations

The cyclic exponent map is descended from integer powers through ZMod 4.
The two normal forms of the quaternion group retain arbitrary exponents;
the construction does not enumerate its eight elements.
-/

namespace Huppert.QuaternionSymbolicHom

variable {G : Type*} [Group G] (a : G) (ha : a ^ 4 = 1)

private def integerPowers : ℤ →+ Additive G :=
  zmultiplesHom (Additive G) (Additive.ofMul a)

include ha in
private theorem integerPowers_four : integerPowers a 4 = 0 := by
  change a ^ (4 : ℤ) = 1
  simpa only [zpow_ofNat] using ha

def exponent (i : ZMod 4) : G :=
  (ZMod.lift 4 ⟨integerPowers a, integerPowers_four a ha⟩ i).toMul

@[simp] theorem exponent_zero : exponent a ha 0 = 1 := by
  exact congrArg Additive.toMul (map_zero (ZMod.lift 4
    ⟨integerPowers a, integerPowers_four a ha⟩))

theorem exponent_add (i j : ZMod 4) :
    exponent a ha (i + j) = exponent a ha i * exponent a ha j := by
  exact congrArg Additive.toMul (map_add (ZMod.lift 4
    ⟨integerPowers a, integerPowers_four a ha⟩) i j)

theorem exponent_neg (i : ZMod 4) : exponent a ha (-i) = (exponent a ha i)⁻¹ := by
  exact congrArg Additive.toMul (map_neg (ZMod.lift 4
    ⟨integerPowers a, integerPowers_four a ha⟩) i)

theorem exponent_intCast (i : ℤ) : exponent a ha (i : ZMod 4) = a ^ i := by
  unfold exponent
  rw [ZMod.lift_coe]
  rfl

@[simp] theorem exponent_one : exponent a ha 1 = a := by
  simpa only [Int.cast_one, zpow_one] using exponent_intCast a ha 1

theorem exponent_two : exponent a ha 2 = a ^ 2 := by
  simpa only [Int.cast_ofNat, zpow_ofNat] using exponent_intCast a ha 2

variable (b : G) (hrel : a * b = b * a⁻¹)

include hrel in
theorem exponent_mul_b (i : ZMod 4) :
    exponent a ha i * b = b * exponent a ha (-i) := by
  rw [exponent_neg]
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
  rw [exponent_intCast]
  have hsemi : SemiconjBy b a⁻¹ a := hrel.symm
  simpa only [inv_zpow] using (hsemi.zpow_right n).eq.symm

/-- The universal generator relations needed for Q8; injectivity is not
required to use its image as a two-subgroup. -/
def hom (hsquare : b ^ 2 = a ^ 2) : QuaternionGroup 2 →* G where
  toFun
    | .a i => exponent a ha i
    | .xa i => b * exponent a ha i
  map_one' := exponent_zero a ha
  map_mul' := by
    rintro (i | i) (j | j)
    · exact exponent_add a ha i j
    · change b * exponent a ha (j - i) =
        exponent a ha i * (b * exponent a ha j)
      symm
      calc
        exponent a ha i * (b * exponent a ha j) =
            (exponent a ha i * b) * exponent a ha j := (mul_assoc _ _ _).symm
        _ = (b * exponent a ha (-i)) * exponent a ha j := by
          rw [exponent_mul_b a ha b hrel]
        _ = b * exponent a ha (-i + j) := by rw [mul_assoc, ← exponent_add]
        _ = b * exponent a ha (j - i) := by rw [sub_eq_add_neg, add_comm j (-i)]
    · change b * exponent a ha (i + j) =
        (b * exponent a ha i) * exponent a ha j
      rw [exponent_add, mul_assoc]
    · change exponent a ha (2 + j - i) =
        (b * exponent a ha i) * (b * exponent a ha j)
      have hbb : b * b = exponent a ha 2 := by
        rw [← pow_two, hsquare, exponent_two]
      symm
      calc
        (b * exponent a ha i) * (b * exponent a ha j) =
            b * ((exponent a ha i * b) * exponent a ha j) := by simp only [mul_assoc]
        _ = b * ((b * exponent a ha (-i)) * exponent a ha j) := by
          rw [exponent_mul_b a ha b hrel]
        _ = (b * b) * (exponent a ha (-i) * exponent a ha j) := by
          simp only [mul_assoc]
        _ = exponent a ha (2 + (-i + j)) := by rw [hbb, ← exponent_add, ← exponent_add]
        _ = exponent a ha (2 + j - i) := by congr 1; ring

@[simp] theorem hom_a_one (hsquare : b ^ 2 = a ^ 2) :
    hom a ha b hrel hsquare (QuaternionGroup.a 1) = a := exponent_one a ha

@[simp] theorem hom_xa_zero (hsquare : b ^ 2 = a ^ 2) :
    hom a ha b hrel hsquare (QuaternionGroup.xa 0) = b := by
  change b * exponent a ha 0 = b
  rw [exponent_zero, mul_one]

end Huppert.QuaternionSymbolicHom
