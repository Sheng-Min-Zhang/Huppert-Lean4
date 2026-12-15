import Huppert.AffineSum
import Huppert.MultiplierExtension

/-!
# Transport between blocks and the global affine cocycle

Transports from a base block define transition elements in its stabilizer.
Their exact multiplication identity turns a local affine translation cocycle
into the blockwise cocycle required by `AffineSum`.
-/

namespace Huppert

variable {H Omega : Type*} [Group H] [MulAction H Omega]

/-- The transition element associated to chosen transports from the base block. -/
def blockTransition (j0 : Omega) (t : Omega → H)
    (ht : ∀ j, t j • j0 = j) (g : H) (j : Omega) : MulAction.stabilizer H j0 :=
  ⟨(t (g • j))⁻¹ * g * t j, by
    apply MulAction.mem_stabilizer_iff.mpr
    calc
      ((t (g • j))⁻¹ * g * t j) • j0 = (t (g • j))⁻¹ • (g • j) := by
        rw [mul_smul, mul_smul, ht j]
      _ = (t (g • j))⁻¹ • (t (g • j) • j0) :=
        congrArg (fun z => (t (g • j))⁻¹ • z) (ht (g • j)).symm
      _ = j0 := inv_smul_smul (t (g • j)) j0⟩

@[simp] theorem blockTransition_val (j0 : Omega) (t : Omega → H)
    (ht : ∀ j, t j • j0 = j) (g : H) (j : Omega) :
    (blockTransition j0 t ht g j : H) = (t (g • j))⁻¹ * g * t j :=
  rfl

/-- The transport cancellations give the exact transition multiplication law. -/
theorem blockTransition_mul (j0 : Omega) (t : Omega → H)
    (ht : ∀ j, t j • j0 = j) (g h : H) (j : Omega) :
    blockTransition j0 t ht (g * h) j =
      blockTransition j0 t ht g (h • j) * blockTransition j0 t ht h j := by
  apply Subtype.ext
  change (t ((g * h) • j))⁻¹ * (g * h) * t j =
    ((t (g • (h • j)))⁻¹ * g * t (h • j)) *
      ((t (h • j))⁻¹ * h * t j)
  simp only [mul_smul, mul_assoc, mul_inv_cancel_left]

/-- A global multiplier trivial on all transports evaluates every transition
over g to the same value chi(g), independently of the block. -/
theorem blockTransition_multiplier {A : Type*} [Group A]
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (chi : H →* A) (lambda : MulAction.stabilizer H j0 →* A)
    (hext : ∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1) (g : H) (j : Omega) :
    lambda (blockTransition j0 t ht g j) = chi g := by
  rw [← hext (blockTransition j0 t ht g j)]
  change chi ((t (g • j))⁻¹ * g * t j) = chi g
  simp only [map_mul, map_inv, htrans, inv_one, one_mul, mul_one]

section AffineTranslations

variable {R : Type*} [CommRing R]

/-- Local translations evaluated on the transition elements. -/
def blockTranslations (j0 : Omega) (t : Omega → H)
    (ht : ∀ j, t j • j0 = j)
    (c0 : MulAction.stabilizer H j0 → R) (g : H) (j : Omega) : R :=
  c0 (blockTransition j0 t ht g j)

/-- The lifted translations satisfy precisely the blockwise hypothesis of
`AffineSum.kappa_mul`. -/
theorem blockTranslations_mul
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (chi : H →* Rˣ) (lambda : MulAction.stabilizer H j0 →* Rˣ)
    (hext : ∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1)
    (c0 : MulAction.stabilizer H j0 → R)
    (hc0 : ∀ a b, c0 (a * b) = (lambda a : R) * c0 b + c0 a)
    (g h : H) (j : Omega) :
    blockTranslations j0 t ht c0 (g * h) j =
      (chi g : R) * blockTranslations j0 t ht c0 h j +
        blockTranslations j0 t ht c0 g (h • j) := by
  unfold blockTranslations
  rw [blockTransition_mul, hc0,
    blockTransition_multiplier j0 t ht chi lambda hext htrans g (h • j)]

variable [Fintype Omega]

/-- The actual affine permutation homomorphism on the entire acting group. -/
def blockAffinePermHom
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (chi : H →* Rˣ) (lambda : MulAction.stabilizer H j0 →* Rˣ)
    (hext : ∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1)
    (c0 : MulAction.stabilizer H j0 → R)
    (hc0 : ∀ a b, c0 (a * b) = (lambda a : R) * c0 b + c0 a) :
    H →* Equiv.Perm R :=
  AffineSum.permHom chi (blockTranslations j0 t ht c0)
    (blockTranslations_mul j0 t ht chi lambda hext htrans c0 hc0)

theorem blockAffinePermHom_apply
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (chi : H →* Rˣ) (lambda : MulAction.stabilizer H j0 →* Rˣ)
    (hext : ∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1)
    (c0 : MulAction.stabilizer H j0 → R)
    (hc0 : ∀ a b, c0 (a * b) = (lambda a : R) * c0 b + c0 a)
    (g : H) (y : R) :
    blockAffinePermHom j0 t ht chi lambda hext htrans c0 hc0 g y =
      (chi g : R) * y + ∑ j, c0 (blockTransition j0 t ht g j) :=
  rfl

/-- Combining multiplier extension and block transitions constructs both
the global multiplier and the global affine homomorphism from local data. -/
theorem exists_block_affine_hom_of_transitive_normal
    (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J Omega]
    (j0 : Omega) (t : Omega → H) (ht : ∀ j, t j • j0 = j)
    (htJ : ∀ j, t j ∈ J)
    (lambda : MulAction.stabilizer H j0 →* Rˣ)
    (hkill : ∀ s : MulAction.stabilizer H j0, (s : H) ∈ J → lambda s = 1)
    (c0 : MulAction.stabilizer H j0 → R)
    (hc0 : ∀ a b, c0 (a * b) = (lambda a : R) * c0 b + c0 a) :
    ∃ chi : H →* Rˣ,
      (∀ s : MulAction.stabilizer H j0, chi (s : H) = lambda s) ∧
      (∀ j ∈ J, chi j = 1) ∧
      ∃ phi : H →* Equiv.Perm R,
        ∀ g y, phi g y = (chi g : R) * y +
          ∑ j, c0 (blockTransition j0 t ht g j) := by
  obtain ⟨chi, hext, hJ⟩ :=
    exists_multiplier_extension_of_transitive_normal J j0 lambda hkill
  have htrans : ∀ j, chi (t j) = 1 := fun j => hJ (t j) (htJ j)
  exact ⟨chi, hext, hJ,
    blockAffinePermHom j0 t ht chi lambda hext htrans c0 hc0,
    blockAffinePermHom_apply j0 t ht chi lambda hext htrans c0 hc0⟩

end AffineTranslations

end Huppert
