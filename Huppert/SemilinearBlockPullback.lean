import Huppert.SemilinearBlockTransitions

/-!
# Actual block pullbacks and changes of transporter coordinates

The affine parameters below are evaluations of the fixed base model on
explicit elements of its actual stabilizer. In particular, changing a
transporter never introduces a freely chosen affine map.
-/

namespace Huppert.SemilinearAction

variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

def nonzeroLinearEquiv (e : U ≃ₗ[k] V) : NonzeroVector U ≃ NonzeroVector V where
  toFun u := ⟨e u.val, e.map_ne_zero_iff.mpr u.property⟩
  invFun v := ⟨e.symm v.val, e.symm.map_ne_zero_iff.mpr v.property⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)

end Huppert.SemilinearAction

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)

/-- The actual punctured-block equivalence from a specified transporter,
with both source and target fixed explicitly. -/
def System.nonzeroMove (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W)) :
    NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B ≃
      NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) C :=
  (nonzeroVectorEquiv (fun D : S.blocks => (D : Submodule k W)) B).symm.trans
    ((nonzeroLinearEquiv (blockLinearEquiv rho (B : Submodule k W)
      (C : Submodule k W) g hg)).trans
        (nonzeroVectorEquiv (fun D : S.blocks => (D : Submodule k W)) C))

@[simp] theorem System.nonzeroMove_val (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    (S.nonzeroMove B C g hg u).val = rho g u.val := rfl

@[simp] theorem System.nonzeroMove_symm_val (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) C) :
    ((S.nonzeroMove B C g hg).symm u).val = rho g⁻¹ u.val := rfl

theorem System.nonzeroMove_symm_apply (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) C) :
    (S.nonzeroMove B C g hg).symm u =
      S.nonzeroMove C B g⁻¹
        (inverse_translates_block rho (B : Submodule k W) (C : Submodule k W) g hg) u :=
  Subtype.ext rfl

variable (E : Type*) [Field E] [Algebra k E] (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))

/-- The same transition law when the target block is named independently,
which is convenient for orbit representatives and pullbacks. -/
theorem System.fieldVector_nonzeroMove (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    S.fieldVector E B0 base t ht C (S.nonzeroMove B C g hg u) =
      FiniteFieldCoordinates.semilinearImage
        (coefficient k E base.hom
          (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
            (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg))
        ((galoisPart k E base.hom)
          (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
            (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg)).toRingEquiv
        (S.fieldVector E B0 base t ht B u) := by
  apply Subtype.ext
  change (S.fieldCoordinates E B0 base t ht C).symm
      (blockLinearEquiv rho (B : Submodule k W) (C : Submodule k W) g hg
        ⟨u.val, u.property.1⟩) =
    linearAction k E (base.hom
      (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
        (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg))
      ((S.fieldCoordinates E B0 base t ht B).symm ⟨u.val, u.property.1⟩)
  exact transportedFieldCoordinate_action rho (B0 : Submodule k W)
    (B : Submodule k W) (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg E base
      ⟨u.val, u.property.1⟩

variable (t' : S.blocks → H)
variable (ht' : ∀ B, translate rho (t' B) (B0 : Submodule k W) = (B : Submodule k W))

/-- The actual base-stabilizer element changing the old coordinate to
the new coordinate on one fixed target block. -/
def System.coordinateChange (B : S.blocks) : stabilizer rho (B0 : Submodule k W) :=
  modelTransition rho (B0 : Submodule k W) (B : Submodule k W) (B : Submodule k W)
    (t B) (t' B) 1 (ht B) (ht' B) (translate_one rho (B : Submodule k W))

theorem System.coordinateChange_val (B : S.blocks) :
    (S.coordinateChange B0 t ht t' ht' B : H) = (t' B)⁻¹ * t B := by
  change (t' B)⁻¹ * 1 * t B = _
  rw [mul_one]

/-- Two actual transporter families differ by the fixed model's
semilinear action of their actual coordinate-change element. -/
theorem System.fieldVector_coordinateChange (B : S.blocks)
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    S.fieldVector E B0 base t' ht' B u =
      FiniteFieldCoordinates.semilinearImage
        (coefficient k E base.hom (S.coordinateChange B0 t ht t' ht' B))
        ((galoisPart k E base.hom) (S.coordinateChange B0 t ht t' ht' B)).toRingEquiv
        (S.fieldVector E B0 base t ht B u) := by
  apply Subtype.ext
  have h := transportedFieldCoordinate_action rho (B0 : Submodule k W)
    (B : Submodule k W) (B : Submodule k W) (t B) (t' B) 1
      (ht B) (ht' B) (translate_one rho (B : Submodule k W)) E base
      (⟨u.val, u.property.1⟩ : (B : Submodule k W))
  have hone : blockLinearEquiv rho (B : Submodule k W) (B : Submodule k W) 1
      (translate_one rho (B : Submodule k W)) ⟨u.val, u.property.1⟩ =
        (⟨u.val, u.property.1⟩ : (B : Submodule k W)) := by
    apply Subtype.ext
    change rho 1 u.val = u.val
    rw [map_one]
    rfl
  rw [hone] at h
  exact h

variable [Fintype k] [Finite E]
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

theorem System.blockFieldResidue_nonzeroMove (B C : S.blocks) (g : H)
    (hg : translate rho g (B : Submodule k W) = (C : Submodule k W))
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm C (S.nonzeroMove B C g hg u) =
    (multiplier k E hm base.hom
      (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
        (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg) : ZMod m) *
      blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B u +
      translation k E hm xi hxi base.hom
        (modelTransition rho (B0 : Submodule k W) (B : Submodule k W)
          (C : Submodule k W) (t B) (t C) g (ht B) (ht C) hg) := by
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (S.fieldVector E B0 base t ht C (S.nonzeroMove B C g hg u)) = _
  rw [S.fieldVector_nonzeroMove E B0 base t ht B C g hg u]
  exact fieldResidue_galois k E hm xi hxi _ _ _

/-- Coordinate changes give actual units and actual translations in
the finite residue ring, ready for simultaneous CRT prescriptions. -/
theorem System.blockFieldResidue_coordinateChange (B : S.blocks)
    (u : NonzeroBlock (fun D : S.blocks => (D : Submodule k W)) B) :
    blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
      (S.fieldCoordinates E B0 base t' ht') xi hxi hm B u =
    (multiplier k E hm base.hom (S.coordinateChange B0 t ht t' ht' B) : ZMod m) *
      blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B u +
      translation k E hm xi hxi base.hom (S.coordinateChange B0 t ht t' ht' B) := by
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
    (S.fieldVector E B0 base t' ht' B u) = _
  rw [S.fieldVector_coordinateChange E B0 base t ht t' ht' B u]
  exact fieldResidue_galois k E hm xi hxi _ _ _

end Huppert.RepresentationBlocks
