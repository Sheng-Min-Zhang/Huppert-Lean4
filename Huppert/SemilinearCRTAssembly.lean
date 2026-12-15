import Huppert.SemilinearOrbitResidues
import Huppert.SemilinearModulusFamily

/-!
# One actual vector for the color, two-power, and odd affine constraints

The finite index type is split structurally into the two-power condition,
the color condition, and the indexed odd-prime conditions. Every coordinate
family comes from actual transporters. The reference two-power transporter
is internally normalized at the base block. An odd statistic target is
placed in that one block and zero in the others, without dividing by the
number of blocks.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates SemilinearModulusFamily

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho) (B0 : S.blocks)
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))

/-- Replace just the base-block transporter by the identity. -/
noncomputable def System.normalizedTransporters : S.blocks → H := by
  classical
  exact fun B => if B = B0 then 1 else t B

@[simp] theorem System.normalizedTransporters_base : S.normalizedTransporters B0 t B0 = 1 := by
  classical
  simp [System.normalizedTransporters]

include ht in
theorem System.normalizedTransporters_spec (B : S.blocks) :
    translate rho (S.normalizedTransporters B0 t B) (B0 : Submodule k W) = (B : Submodule k W) := by
  classical
  by_cases h : B = B0
  · subst B
    rw [S.normalizedTransporters_base]
    exact translate_one rho (B0 : Submodule k W)
  · simpa only [System.normalizedTransporters, if_neg h] using ht B

variable (E : Type*) [Field E] [Algebra k E]
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)

/-- A normalized base transporter gives precisely the original base
model residue, not a separately chosen field coordinate. -/
theorem System.blockFieldResidue_base_of_transporter_one
    (ht0 : t B0 = 1) {m : ℕ} (hm : m ∣ Nat.card E - 1)
    (u : NonzeroBlock (fun B : S.blocks => (B : Submodule k W)) B0) :
    blockFieldResidue (fun B : S.blocks => (B : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm B0 u =
      S.blockResidue E B0 base xi hxi hm u := by
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
      (S.fieldVector E B0 base t ht B0 u) =
    FiniteFieldCoordinates.fieldResidue xi hxi hm
      (base.nonzeroCoordinate k E
        ((nonzeroVectorEquiv (fun B : S.blocks => (B : Submodule k W)) B0).symm u))
  apply congrArg (FiniteFieldCoordinates.fieldResidue xi hxi hm)
  apply Subtype.ext
  change base.coordinate.symm _ = base.coordinate.symm _
  apply congrArg base.coordinate.symm
  apply Subtype.ext
  change rho (t B0)⁻¹ u.val = u.val
  rw [ht0, inv_one, map_one]
  rfl

variable [Fintype k] [Finite E]

/-- One full-support ambient vector satisfies the actual color labels,
the original base model's two-power residue, and all odd block statistics. -/
theorem System.exists_fullSupport_color_two_odd_statistics
    {ι : Type*} [Fintype ι] (q : ι → ℕ) (mods : SelectedModuli k E q)
    (b : ℕ) (hb : b.Prime) (hbdiv : b ∣ Nat.card E - 1)
    (hne : ∀ i, mods.ell i ≠ b)
    (Jb : Subgroup H) (color : S.blocks → ZMod b)
    (a2 : ℕ) (hallowed : a2 = 0 ∨ b ≠ 2)
    (hm2 : 2 ^ a2 ∣ Nat.card E - 1) (y2 : ZMod (2 ^ a2))
    (tOdd : ι → S.blocks → H)
    (htOdd : ∀ i B, translate rho (tOdd i B) (B0 : Submodule k W) = (B : Submodule k W))
    (yOdd : (i : ι) → ZMod (mods.ell i)) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule k W)
    let hV := assemble_bijective V S.internal
    ∃ w : fullSupport V hV S.permutes,
      (∀ B, blockFieldResidue V
        (S.fieldCoordinates E B0 base (S.orbitTransporters t Jb)
          (S.orbitTransporters_spec B0 t ht Jb)) xi hxi hbdiv B
        (nonzeroCoordinate V S.permutes hV w B) = color B) ∧
      S.blockResidue E B0 base xi hxi hm2
        (nonzeroCoordinate V S.permutes hV w B0) = y2 ∧
      ∀ i, blockStatistic V hV S.permutes B0 (tOdd i)
        (fun B => Subtype.ext (htOdd i B))
        (S.blockResidue E B0 base xi hxi (mods.ell_dvd_card_sub_one i)) w = yOdd i := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  let V := fun B : S.blocks => (B : Submodule k W)
  let hV := assemble_bijective V S.internal
  let m : Option (Option ι) → ℕ := prependModulus (2 ^ a2) (prependModulus b mods.ell)
  have hnonzero : ∀ j, m j ≠ 0 := by
    intro j
    cases j with
    | none => exact pow_ne_zero _ (by decide)
    | some j =>
      cases j with
      | none => exact hb.ne_zero
      | some i => exact (mods.ell_prime i).ne_zero
  have hdiv : ∀ j, m j ∣ Nat.card E - 1 := by
    intro j
    cases j with
    | none => exact hm2
    | some j =>
      cases j with
      | none => exact hbdiv
      | some i => exact mods.ell_dvd_card_sub_one i
  have hcop : Pairwise fun i j => (m i).Coprime (m j) := by
    simpa only [SelectedModuli.colorTwoModuli, SelectedModuli.colorModuli, pow_one] using
      mods.colorTwoModuli_pairwise_coprime b 1 a2 hb hne hallowed
  let s : Option (Option ι) → S.blocks → H
    | none => S.normalizedTransporters B0 t
    | some none => S.orbitTransporters t Jb
    | some (some i) => tOdd i
  have hs : ∀ j B, translate rho (s j B) (B0 : Submodule k W) = (B : Submodule k W) := by
    intro j
    cases j with
    | none => exact S.normalizedTransporters_spec B0 t ht
    | some j =>
      cases j with
      | none => exact S.orbitTransporters_spec B0 t ht Jb
      | some i => exact htOdd i
  let target : (j : Option (Option ι)) → S.blocks → ZMod (m j)
    | none => fun _ => y2
    | some none => color
    | some (some i) => fun B => if B = B0 then yOdd i else 0
  obtain ⟨w, hw⟩ := S.exists_fullSupport_for_transporter_residues E B0 base t ht xi hxi
    m hnonzero hdiv hcop s hs target
  refine ⟨w, ?_, ?_, ?_⟩
  · intro B
    exact hw (some none) B
  · have h : blockFieldResidue V
        (S.fieldCoordinates E B0 base (S.normalizedTransporters B0 t)
          (S.normalizedTransporters_spec B0 t ht)) xi hxi hm2 B0
        (nonzeroCoordinate V S.permutes hV w B0) = y2 := hw none B0
    rw [S.blockFieldResidue_base_of_transporter_one B0
      (S.normalizedTransporters B0 t) (S.normalizedTransporters_spec B0 t ht)
      E base xi hxi (S.normalizedTransporters_base B0 t) hm2] at h
    exact h
  · intro i
    rw [S.blockStatistic_eq_sum_fieldResidues B0 (tOdd i) (htOdd i)
      E base xi hxi (mods.ell_dvd_card_sub_one i) w]
    calc
      ∑ B, blockFieldResidue V (S.fieldCoordinates E B0 base (tOdd i) (htOdd i))
          xi hxi (mods.ell_dvd_card_sub_one i) B
          (nonzeroCoordinate V S.permutes hV w B) =
        ∑ B : S.blocks, if B = B0 then yOdd i else 0 := by
          apply Finset.sum_congr rfl
          intro B _
          exact hw (some (some i)) B
      _ = yOdd i := by simp

end Huppert.RepresentationBlocks
