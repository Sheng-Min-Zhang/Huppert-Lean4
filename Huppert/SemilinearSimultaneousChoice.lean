import Huppert.SemilinearActionModel
import Huppert.SimultaneousResidues
import Huppert.BlockOrbitLabels

/-!
# Simultaneous residues realized by actual field and block vectors

The finite CRT is used once per block. The chosen exponents are turned
into actual nonzero field elements through the multiplicative generator
equivalence and then into actual vectors by linear coordinates. This is
a symbolic construction, without computing a discrete logarithm or
enumerating residues.
-/

namespace Huppert.FiniteFieldCoordinates

variable {E : Type*} [Field E]
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- An actual field unit with the prescribed natural exponent coordinate. -/
noncomputable def unitWithExponent (n : ℕ) : Eˣ :=
  (exponentEquiv xi hxi).symm (Multiplicative.ofAdd (n : ZMod (Nat.card E - 1)))

theorem residue_unitWithExponent {m : ℕ} (hm : m ∣ Nat.card E - 1) (n : ℕ) :
    residue xi hxi hm (unitWithExponent xi hxi n) = (n : ZMod m) := by
  change (ZMod.castHom hm (ZMod m))
    (((exponentEquiv xi hxi) ((exponentEquiv xi hxi).symm
      (Multiplicative.ofAdd (n : ZMod (Nat.card E - 1))))).toAdd) = _
  rw [MulEquiv.apply_symm_apply]
  exact map_natCast (ZMod.castHom hm (ZMod m)) n

/-- One nonzero field element realizes every prescribed affine residue. -/
theorem exists_field_with_affine_residues {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hdiv : ∀ i, m i ∣ Nat.card E - 1)
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ x : NonzeroField (E := E), ∀ i,
      (a i : ZMod (m i)) * fieldResidue xi hxi (hdiv i) x + b i = target i := by
  obtain ⟨n, hn⟩ := SimultaneousResidues.exists_nat_affine_eq m hm hcop a b target
  let u := unitWithExponent xi hxi n
  refine ⟨⟨(u : E), Units.ne_zero u⟩, ?_⟩
  intro i
  have hu : Units.mk0 (u : E) (Units.ne_zero u) = u := Units.ext rfl
  change (a i : ZMod (m i)) * residue xi hxi (hdiv i)
    (Units.mk0 (u : E) (Units.ne_zero u)) + b i = target i
  rw [hu, residue_unitWithExponent]
  exact hn i

end Huppert.FiniteFieldCoordinates

namespace Huppert.SemilinearAction

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
variable {H W : Type*} [Group H] [AddCommGroup W] [Module K W]
variable {rho : Representation K H W} (model : Model K E rho)
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- All finite pairwise-coprime prescriptions hold on one actual vector
of the current representation, after independent affine coordinate changes. -/
theorem Model.exists_vector_with_affine_residues {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hdiv : ∀ i, m i ∣ Nat.card E - 1)
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ w : NonzeroVector W, ∀ i,
      (a i : ZMod (m i)) * model.residue K E xi hxi (hdiv i) w + b i = target i := by
  obtain ⟨x, hx⟩ := FiniteFieldCoordinates.exists_field_with_affine_residues
    xi hxi m hm hdiv hcop a b target
  refine ⟨(model.nonzeroCoordinate K E).symm x, ?_⟩
  intro i
  simpa only [Model.residue, Equiv.apply_symm_apply] using hx i

end Huppert.SemilinearAction

namespace Huppert.BlockCoordinates

open SemilinearAction

variable {K E H W Ω : Type*} [Field K] [Field E] [Algebra K E]
  [Group H] [AddCommGroup W] [Module K W] [Fintype Ω] [DecidableEq Ω]
  [MulAction H Ω] [DistribMulAction H W]
variable (V : Ω → Submodule K W) (hV : Function.Bijective (assemble V))
variable (hperm : ∀ (g : H) (j : Ω) (w : W), w ∈ V j → g • w ∈ V (g • j))
variable (e : ∀ j, E ≃ₗ[K] V j)
variable (xi : Eˣ) (hxi : ∀ u : Eˣ, u ∈ Subgroup.zpowers xi)

/-- The field residue of a nonzero coordinate in its actual block. -/
noncomputable def blockFieldResidue {m : ℕ} (hm : m ∣ Nat.card E - 1)
    (j : Ω) (u : NonzeroBlock V j) : ZMod m :=
  FiniteFieldCoordinates.fieldResidue xi hxi hm
    ⟨(e j).symm ⟨u.val, u.property.1⟩, by
      apply (e j).symm.map_ne_zero_iff.mpr
      intro h
      exact u.property.2 (congrArg Subtype.val h)⟩

omit [DecidableEq Ω] in
/-- The same ambient vector satisfies all affine residue prescriptions
on all blocks. The result lies in the actual internal direct sum. -/
theorem exists_fullSupport_with_affine_residues {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hdiv : ∀ i, m i ∣ Nat.card E - 1)
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → Ω → (ZMod (m i))ˣ)
    (b target : (i : ι) → Ω → ZMod (m i)) :
    ∃ w : fullSupport V hV hperm, ∀ i j,
      (a i j : ZMod (m i)) * blockFieldResidue V e xi hxi (hdiv i) j
        (nonzeroCoordinate V hperm hV w j) + b i j = target i j := by
  classical
  have hex (j : Ω) := FiniteFieldCoordinates.exists_field_with_affine_residues
    xi hxi m hm hdiv hcop (fun i => a i j) (fun i => b i j) (fun i => target i j)
  choose x hx using hex
  let u : ∀ j, V j := fun j => e j (x j).val
  let w : fullSupport V hV hperm := ⟨assemble V u, by
    intro j
    rw [coordinates_assemble]
    intro hz
    have hu : e j (x j).val = 0 := Subtype.ext hz
    exact (x j).property ((e j).map_eq_zero_iff.mp hu)⟩
  refine ⟨w, ?_⟩
  intro i j
  have hcoord : (nonzeroCoordinate V hperm hV w j).val = (e j (x j).val : W) := by
    change (coordinates V hV (assemble V u) j : W) = _
    rw [coordinates_assemble]
  have hr : blockFieldResidue V e xi hxi (hdiv i) j
      (nonzeroCoordinate V hperm hV w j) =
      FiniteFieldCoordinates.fieldResidue xi hxi (hdiv i) (x j) := by
    unfold blockFieldResidue
    congr 1
    apply Subtype.ext
    have heq : (⟨(nonzeroCoordinate V hperm hV w j).val,
        (nonzeroCoordinate V hperm hV w j).property.1⟩ : V j) = e j (x j).val :=
      Subtype.ext hcoord
    exact (congrArg (e j).symm heq).trans ((e j).symm_apply_apply (x j).val)
  rw [hr]
  exact hx j i

end Huppert.BlockCoordinates
