import Huppert.SemilinearTransportedResidues

/-!
# Orbit labels and statistics in one coherent residue-coordinate family

An orbit label pulled back by a real subgroup transporter is exactly the
residue for the composite transporter from the fixed base block. Thus the
orbit labels used for coloring, and the local residues summed in the
whole-group affine statistic, enter the same actual-transporter CRT.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho) (B0 : S.blocks)
variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))

/-- Compose the original base transporter with a real transporter from
a possibly varying source block to its target block. -/
def System.viaTransporters (r : S.blocks → S.blocks) (a : S.blocks → H) : S.blocks → H :=
  fun B => a B * t (r B)

include ht in
theorem System.viaTransporters_spec (r : S.blocks → S.blocks) (a : S.blocks → H)
    (ha : ∀ B, translate rho (a B) (r B : Submodule k W) = (B : Submodule k W)) (B : S.blocks) :
    translate rho (S.viaTransporters t r a B) (B0 : Submodule k W) = (B : Submodule k W) := by
  change translate rho (a B * t (r B)) (B0 : Submodule k W) = (B : Submodule k W)
  rw [translate_mul, ht, ha]

variable (E : Type*) [Field E] [Algebra k E]
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- Pulling back the vector and then taking its source residue agrees
with taking the residue in the composite actual-transporter coordinate. -/
theorem System.pullbackResidue_eq_via (r : S.blocks → S.blocks) (a : S.blocks → H)
    (ha : ∀ B, translate rho (a B) (r B : Submodule k W) = (B : Submodule k W))
    (B : S.blocks) (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B) :
    blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm (r B)
      ((S.nonzeroMove (r B) B (a B) (ha B)).symm u) =
    blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base (S.viaTransporters t r a)
        (S.viaTransporters_spec B0 t ht r a ha)) xi hxi hm B u := by
  change FiniteFieldCoordinates.fieldResidue xi hxi hm
      (S.fieldVector E B0 base t ht (r B) ((S.nonzeroMove (r B) B (a B) (ha B)).symm u)) =
    FiniteFieldCoordinates.fieldResidue xi hxi hm
      (S.fieldVector E B0 base (S.viaTransporters t r a)
        (S.viaTransporters_spec B0 t ht r a ha) B u)
  apply congrArg (FiniteFieldCoordinates.fieldResidue xi hxi hm)
  apply Subtype.ext
  change base.coordinate.symm _ = base.coordinate.symm _
  apply congrArg base.coordinate.symm
  apply Subtype.ext
  change rho (t (r B))⁻¹ (rho (a B)⁻¹ u.val) = rho ((a B * t (r B))⁻¹) u.val
  rw [mul_inv_rev, map_mul]
  rfl

/-- The punctured fibres as sets, for the existing orbit-label machinery. -/
def System.puncturedFibres : S.blocks → Set W :=
  fun B => {w | w ∈ (B : Submodule k W) ∧ w ≠ 0}

theorem System.puncturedFibres_perm :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : H) (B : S.blocks) (w : W), w ∈ S.puncturedFibres B →
      g • w ∈ S.puncturedFibres (g • B) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro g B w hw
  exact ⟨S.permutes g B w hw.1, (smul_ne_zero_iff_ne g).mpr hw.2⟩

/-- The actual composite transporter underlying the orbit label. -/
noncomputable def System.orbitTransporters (J : Subgroup H) : S.blocks → H := by
  letI := S.indexAction
  exact S.viaTransporters t (OrbitLabels.representative J)
    (fun B => (OrbitLabels.transporter J B : H))

include ht in
theorem System.orbitTransporters_spec (J : Subgroup H) (B : S.blocks) :
    translate rho (S.orbitTransporters t J B) (B0 : Submodule k W) = (B : Submodule k W) := by
  letI := S.indexAction
  apply S.viaTransporters_spec B0 t ht
  intro C
  exact congrArg Subtype.val (OrbitLabels.transporter_spec J C)

/-- This is the previously proved invariant-label construction applied
to the actual residues in the coherently transported block models. -/
noncomputable def System.orbitResidue (J : Subgroup H) (B : S.blocks)
    (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B) : ZMod m := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  exact OrbitLabels.invariantLabel S.puncturedFibres
    (fun (g : J) C w hw => S.puncturedFibres_perm (g : H) C w hw)
    (fun C => blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm C) B u

/-- Every transported orbit label is exactly a residue in an actual
transporter family, and therefore is a valid input to the common CRT. -/
theorem System.orbitResidue_eq_fieldResidue (J : Subgroup H) (B : S.blocks)
    (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B) :
    S.orbitResidue B0 t ht E base xi hxi hm J B u =
    blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base (S.orbitTransporters t J)
        (S.orbitTransporters_spec B0 t ht J)) xi hxi hm B u := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  let r : S.blocks → S.blocks := OrbitLabels.representative J
  let a : S.blocks → H := fun C => (OrbitLabels.transporter J C : H)
  have ha : ∀ C, translate rho (a C) (r C : Submodule k W) = (C : Submodule k W) :=
    fun C => congrArg Subtype.val (OrbitLabels.transporter_spec J C)
  have heq : S.orbitResidue B0 t ht E base xi hxi hm J B u =
      blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm (r B)
        ((S.nonzeroMove (r B) B (a B) (ha B)).symm u) := by
    apply congrArg (blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm (r B))
    exact Subtype.ext rfl
  rw [heq]
  exact S.pullbackResidue_eq_via B0 t ht E base xi hxi hm r a ha B u

theorem System.blockFieldResidue_surjective (B : S.blocks) :
    Function.Surjective (blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm B) := by
  exact S.blockResidue_surjective E B
    (blockSemilinearModel rho (B0 : Submodule k W) (B : Submodule k W) (t B) (ht B) base)
    xi hxi hm

theorem System.orbitResidue_surjective (J : Subgroup H) (B : S.blocks) :
    Function.Surjective (S.orbitResidue B0 t ht E base xi hxi hm J B) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  exact OrbitLabels.invariantLabel_surjective S.puncturedFibres
    (fun (g : J) C w hw => S.puncturedFibres_perm (g : H) C w hw)
    (fun C => blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
      (S.fieldCoordinates E B0 base t ht) xi hxi hm C)
    (S.blockFieldResidue_surjective B0 t ht E base xi hxi hm) B

/-- Local stabilizer invariance gives the actual orbit-label invariance
used to force a vector stabilizer to preserve the block coloring. -/
theorem System.orbitResidue_transport (J : Subgroup H) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (_hstab : ∀ (B : S.blocks) (s : MulAction.stabilizer H B), (s : H) ∈ J →
      ∀ u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B,
        blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
          (S.fieldCoordinates E B0 base t ht) xi hxi hm B
          (stabilizerAct (fun C : S.blocks => (C : Submodule k W)) S.permutes B s u) =
        blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
          (S.fieldCoordinates E B0 base t ht) xi hxi hm B u),
    ∀ (g : H), g ∈ J → ∀ (B : S.blocks)
      (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B),
      S.orbitResidue B0 t ht E base xi hxi hm J (g • B)
        (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u) =
      S.orbitResidue B0 t ht E base xi hxi hm J B u := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro hstab g hg B u
  let hS := fun (a : J) C w hw => S.puncturedFibres_perm (a : H) C w hw
  let f := fun C => blockFieldResidue (fun D : S.blocks => (D : Submodule k W))
    (S.fieldCoordinates E B0 base t ht) xi hxi hm C
  have hlocal : OrbitLabels.StabilizerInvariant S.puncturedFibres hS f := by
    intro C a ha v
    let s : MulAction.stabilizer H C := ⟨(a : H), MulAction.mem_stabilizer_iff.mpr ha⟩
    exact hstab C s a.property v
  exact OrbitLabels.invariantLabel_smul S.puncturedFibres hS f hlocal (⟨g, hg⟩ : J) B u

/-- The original whole-group statistic is the sum of residues in its
actual transporter coordinates. This connects its target value to CRT. -/
theorem System.blockStatistic_eq_sum_fieldResidues :
    letI := S.indexAction
    letI := vectorDistribAction rho
    let V := fun B : S.blocks => (B : Submodule k W)
    let hV := assemble_bijective V S.internal
    let htIndex : ∀ B, t B • B0 = B := fun B => Subtype.ext (ht B)
    ∀ w : fullSupport V hV S.permutes,
      blockStatistic V hV S.permutes B0 t htIndex
        (S.blockResidue E B0 base xi hxi hm) w =
      ∑ B, blockFieldResidue V (S.fieldCoordinates E B0 base t ht) xi hxi hm B
        (nonzeroCoordinate V S.permutes hV w B) := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  dsimp only
  intro w
  apply Finset.sum_congr rfl
  intro B _
  rfl

end Huppert.RepresentationBlocks
