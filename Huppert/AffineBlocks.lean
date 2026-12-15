import Huppert.BlockCoordinates
import Huppert.BlockTransitions
import Huppert.AffineEquivariance
import Huppert.AffineGroup

/-!
# The affine block lemma on actual vectors

This connects the manuscript's internal direct sum to the constructed affine
action. Coordinate equivariance and surjectivity are proved, not assumed.
-/

namespace Huppert.BlockCoordinates

open Finset
variable {k W Ω H R : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Fintype Ω] [DecidableEq Ω] [Group H] [MulAction H Ω] [DistribMulAction H W]
  [CommRing R]
variable (V : Ω → Submodule k W) (hV : Function.Bijective (assemble V))
  (hperm : ∀ (g : H) (j : Ω) (v : W), v ∈ V j → g • v ∈ V (g • j))
  (j₀ : Ω) (t : Ω → H) (ht : ∀ j, t j • j₀ = j)

omit [DecidableEq Ω] in
/-- The transported coordinate transforms by the actual transition
element in the base-block stabilizer. -/
theorem baseCoordinate_smul (g : H) (w : fullSupport V hV hperm) (j : Ω) :
    baseCoordinate V hV hperm j₀ t ht (g • w) (g • j) =
      stabilizerAct V hperm j₀ (blockTransition j₀ t ht g j)
        (baseCoordinate V hV hperm j₀ t ht w j) := by
  apply Subtype.ext
  change (t (g • j))⁻¹ • (coordinates V hV (g • w.val) (g • j) : W) =
    ((t (g • j))⁻¹ * g * t j) • ((t j)⁻¹ • (coordinates V hV w.val j : W))
  rw [coordinates_smul V hV hperm]
  simp only [mul_smul, smul_inv_smul]

/-- The sum in Lemma 3.3, evaluated on ambient vectors. -/
noncomputable def blockStatistic (f : NonzeroBlock V j₀ → R)
    (w : fullSupport V hV hperm) : R :=
  ∑ j, f (baseCoordinate V hV hperm j₀ t ht w j)

theorem blockStatistic_surjective (f : NonzeroBlock V j₀ → R)
    (hf : Function.Surjective f) :
    Function.Surjective (blockStatistic V hV hperm j₀ t ht f) :=
  sum_baseCoordinate_surjective V hV hperm j₀ t ht f hf

omit [DecidableEq Ω] in
theorem blockStatistic_smul
    (chi : H →* Rˣ) (lambda : MulAction.stabilizer H j₀ →* Rˣ)
    (hext : ∀ s : MulAction.stabilizer H j₀, chi (s : H) = lambda s)
    (htrans : ∀ j, chi (t j) = 1)
    (c₀ : MulAction.stabilizer H j₀ → R)
    (f : NonzeroBlock V j₀ → R)
    (hf : ∀ h u, f (stabilizerAct V hperm j₀ h u) =
      (lambda h : R) * f u + c₀ h)
    (g : H) (w : fullSupport V hV hperm) :
    blockStatistic V hV hperm j₀ t ht f (g • w) =
      (chi g : R) * blockStatistic V hV hperm j₀ t ht f w +
        ∑ j, c₀ (blockTransition j₀ t ht g j) := by
  apply AffineSum.statistic_smul chi (blockTranslations j₀ t ht c₀)
    (fun w j => f (baseCoordinate V hV hperm j₀ t ht w j))
  intro a v i
  rw [baseCoordinate_smul, hf,
    blockTransition_multiplier j₀ t ht chi lambda hext htrans]
  rfl

/-- The full affine lemma, including its image-group index divisibility.
The only hypotheses are the manuscript's decomposition, block permutation,
normal transitivity, local multiplier/cocycle, and local equivariant map.
Every image permutation has the displayed invertible affine formula. -/
theorem affine_block_lemma
    (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J Ω]
    (htJ : ∀ j, t j ∈ J)
    (lambda : MulAction.stabilizer H j₀ →* Rˣ)
    (hkill : ∀ s : MulAction.stabilizer H j₀, (s : H) ∈ J → lambda s = 1)
    (c₀ : MulAction.stabilizer H j₀ → R)
    (hc₀ : ∀ a b, c₀ (a * b) = (lambda a : R) * c₀ b + c₀ a)
    (f : NonzeroBlock V j₀ → R) (honto : Function.Surjective f)
    (hf : ∀ h u, f (stabilizerAct V hperm j₀ h u) =
      (lambda h : R) * f u + c₀ h) :
    ∃ (chi : H →* Rˣ) (phi : H →* Equiv.Perm R),
      (∀ s : MulAction.stabilizer H j₀, chi (s : H) = lambda s) ∧
      (∀ a ∈ J, chi a = 1) ∧
      (∀ g y, phi g y = (chi g : R) * y +
        ∑ j, c₀ (blockTransition j₀ t ht g j)) ∧
      (∀ g w, blockStatistic V hV hperm j₀ t ht f (g • w) =
        phi g (blockStatistic V hV hperm j₀ t ht f w)) ∧
      Function.Surjective (blockStatistic V hV hperm j₀ t ht f) ∧
      (∀ w : fullSupport V hV hperm,
        (MulAction.stabilizer phi.range (blockStatistic V hV hperm j₀ t ht f w)).index ∣
          (MulAction.stabilizer H w.val).index) := by
  obtain ⟨chi, hext, hJ⟩ :=
    exists_multiplier_extension_of_transitive_normal J j₀ lambda hkill
  have htrans : ∀ j, chi (t j) = 1 := fun j => hJ (t j) (htJ j)
  let phi := blockAffinePermHom j₀ t ht chi lambda hext htrans c₀ hc₀
  have hformula : ∀ g y, phi g y = (chi g : R) * y +
      ∑ j, c₀ (blockTransition j₀ t ht g j) := fun _ _ => rfl
  have heq : ∀ g w, blockStatistic V hV hperm j₀ t ht f (g • w) =
      phi g (blockStatistic V hV hperm j₀ t ht f w) := by
    intro g w
    exact blockStatistic_smul V hV hperm j₀ t ht chi lambda hext htrans c₀ f hf g w
  refine ⟨chi, phi, hext, hJ, hformula, heq,
    blockStatistic_surjective V hV hperm j₀ t ht f honto, ?_⟩
  intro w
  have hd := stabilizer_index_dvd_of_surjective_equivariant
    phi.rangeRestrict phi.rangeRestrict_surjective
    (blockStatistic V hV hperm j₀ t ht f) heq w
  have hstab : MulAction.stabilizer H w = MulAction.stabilizer H w.val := by
    ext g
    exact Subtype.ext_iff
  rw [hstab] at hd
  exact hd

/-- The internal direct sum formulation, with the homomorphism
landing in the actual one-dimensional affine group. Specialize R to
ZMod ell (ell prime) to obtain exactly the manuscript's AGL(1,ell). -/
theorem affine_block_lemma_of_internal
    (hd : DirectSum.IsInternal V)
    (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J Ω]
    (htJ : ∀ j, t j ∈ J)
    (lambda : MulAction.stabilizer H j₀ →* Rˣ)
    (hkill : ∀ s : MulAction.stabilizer H j₀, (s : H) ∈ J → lambda s = 1)
    (c₀ : MulAction.stabilizer H j₀ → R)
    (hc₀ : ∀ a b, c₀ (a * b) = (lambda a : R) * c₀ b + c₀ a)
    (f : NonzeroBlock V j₀ → R) (honto : Function.Surjective f)
    (hf : ∀ h u, f (stabilizerAct V hperm j₀ h u) =
      (lambda h : R) * f u + c₀ h) :
    let hs := assemble_bijective V hd
    ∃ (chi : H →* Rˣ) (phi : H →* affineGroup R),
      (∀ s : MulAction.stabilizer H j₀, chi (s : H) = lambda s) ∧
      (∀ a ∈ J, chi a = 1) ∧
      (∀ g y, (phi g : Equiv.Perm R) y = (chi g : R) * y +
        ∑ j, c₀ (blockTransition j₀ t ht g j)) ∧
      (∀ g w, blockStatistic V hs hperm j₀ t ht f (g • w) =
        (phi g : Equiv.Perm R) (blockStatistic V hs hperm j₀ t ht f w)) ∧
      Function.Surjective (blockStatistic V hs hperm j₀ t ht f) ∧
      (∀ w : fullSupport V hs hperm,
        (MulAction.stabilizer phi.range (blockStatistic V hs hperm j₀ t ht f w)).index ∣
          (MulAction.stabilizer H w.val).index) := by
  let hs := assemble_bijective V hd
  obtain ⟨chi, phi, hext, hJ, hformula, heq, hsurj, _⟩ :=
    affine_block_lemma V hs hperm j₀ t ht J htJ lambda hkill c₀ hc₀ f honto hf
  let psi : H →* affineGroup R := affineCodRestrict R phi
    (fun g => ⟨chi g, ∑ j, c₀ (blockTransition j₀ t ht g j), hformula g⟩)
  refine ⟨chi, psi, hext, hJ, hformula, heq, hsurj, ?_⟩
  intro w
  have hdiv := stabilizer_index_dvd_of_surjective_equivariant
    psi.rangeRestrict psi.rangeRestrict_surjective
    (blockStatistic V hs hperm j₀ t ht f) heq w
  have hstab : MulAction.stabilizer H w = MulAction.stabilizer H w.val := by
    ext g
    exact Subtype.ext_iff
  rw [hstab] at hdiv
  exact hdiv

end Huppert.BlockCoordinates
