import Huppert.SocleDirectProduct
import Huppert.ComplementReduction
import Huppert.SemidirectPartitionCentralizer
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Equivariance of the canonical internal direct-product coordinates

The equivalence used here is exactly `independentProductEquiv`, whose
forward map multiplies the actual subgroup elements. It is not an
arbitrarily chosen equivalence from a `Nonempty` existence assertion.
Stable factors acquire actual restricted actions; inverse coordinates
are surjective homomorphisms and are proved equivariant. Normality of the
ambient socle-factor images proves the required stability under H.
-/

namespace Huppert.FactorCoordinates

open scoped BigOperators

section RestrictedAction

variable {A H : Type*} [CommGroup A] [Group H]

/-- Restrict an actual automorphism action to an invariant subgroup. -/
def restrictedAction (act : H →* MulAut A) (B : Subgroup A)
    (hstable : ∀ h x, x ∈ B → act h x ∈ B) : H →* MulAut B where
  toFun h :=
    { toFun := fun x => ⟨act h x, hstable h x x.property⟩
      invFun := fun x => ⟨act h⁻¹ x, hstable h⁻¹ x x.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change act h⁻¹ (act h (x : A)) = (x : A)
        simpa only [map_inv, MulAut.inv_apply] using (act h).symm_apply_apply (x : A)
      right_inv := by
        intro x
        apply Subtype.ext
        change act h (act h⁻¹ (x : A)) = (x : A)
        simpa only [map_inv, MulAut.inv_apply] using (act h).apply_symm_apply (x : A)
      map_mul' := by
        intro x y
        apply Subtype.ext
        exact map_mul (act h) (x : A) (y : A) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change act 1 (x : A) = (x : A)
    simp only [map_one, MulAut.one_apply]
  map_mul' h k := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (act.map_mul h k) (x : A)

@[simp]
theorem restrictedAction_coe (act : H →* MulAut A) (B : Subgroup A)
    (hstable : ∀ h x, x ∈ B → act h x ∈ B) (h : H) (x : B) :
    (restrictedAction act B hstable h x : A) = act h (x : A) := rfl

end RestrictedAction

section Coordinates

variable {A H : Type*} [CommGroup A] [Group H]
  (s : Finset (Subgroup A)) (hind : s.SupIndep id) (hcover : s.sup id = ⊤)

/-- The canonical equivalence is multiplication of the actual factors. -/
theorem independentProductEquiv_apply_eq_prod (v : (i : s) → (i : Subgroup A)) :
    independentProductEquiv s hind hcover v = ∏ i, (v i : A) := by
  classical
  change Finset.noncommProd Finset.univ (fun i : s => (v i : A))
    (fun _ _ _ _ _ => Commute.all _ _) = _
  exact Finset.noncommProd_eq_prod _ _

/-- The actual inverse-coordinate homomorphism. -/
noncomputable def coordinate (i : s) : A →* (i : Subgroup A) :=
  (Pi.evalMonoidHom (fun j : s => (j : Subgroup A)) i).comp
    (independentProductEquiv s hind hcover).symm.toMonoidHom

@[simp]
theorem coordinate_assemble (i : s) (v : (j : s) → (j : Subgroup A)) :
    coordinate s hind hcover i (independentProductEquiv s hind hcover v) = v i :=
  congrFun ((independentProductEquiv s hind hcover).symm_apply_apply v) i

theorem coordinate_surjective (i : s) : Function.Surjective (coordinate s hind hcover i) := by
  classical
  intro x
  refine ⟨independentProductEquiv s hind hcover (Pi.mulSingle i x), ?_⟩
  rw [coordinate_assemble]
  exact Pi.mulSingle_eq_same (M := fun j : s => (j : Subgroup A)) i x

variable (act : H →* MulAut A)
  (hstable : ∀ i : s, ∀ h x, x ∈ (i : Subgroup A) → act h x ∈ (i : Subgroup A))

/-- Conjugation/automorphisms commute with the canonical factor product. -/
theorem independentProductEquiv_equivariant
    (h : H) (v : (i : s) → (i : Subgroup A)) :
    independentProductEquiv s hind hcover
        (fun i => restrictedAction act (i : Subgroup A) (hstable i) h (v i)) =
      act h (independentProductEquiv s hind hcover v) := by
  classical
  rw [independentProductEquiv_apply_eq_prod, independentProductEquiv_apply_eq_prod, map_prod]
  rfl

/-- Every inverse-coordinate homomorphism is equivariant for the genuine
restricted action on its actual factor. -/
theorem coordinate_equivariant (i : s) (h : H) (x : A) :
    coordinate s hind hcover i (act h x) =
      restrictedAction act (i : Subgroup A) (hstable i) h
        (coordinate s hind hcover i x) := by
  let e := independentProductEquiv s hind hcover
  have he := independentProductEquiv_equivariant s hind hcover act hstable h (e.symm x)
  rw [e.apply_symm_apply] at he
  have hc := congrArg (coordinate s hind hcover i) he
  rw [coordinate_assemble] at hc
  exact hc.symm

end Coordinates

section Conjugation

variable {X : Type*} [Group X]

/-- Normality of the ambient image proves factor stability under the
actual complement conjugation action. -/
theorem complement_preserves_factor
    (V H : Subgroup X) [V.Normal] (B : Subgroup V)
    (hB : (B.map V.subtype).Normal) (h : H) (x : V) (hx : x ∈ B) :
    ComplementReduction.complementAction V H h x ∈ B := by
  have hximage : (x : X) ∈ B.map V.subtype := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
  have hconj := hB.conj_mem (x : X) hximage (h : X)
  obtain ⟨y, hy, hyeq⟩ := Subgroup.mem_map.mp hconj
  have heq : y = ComplementReduction.complementAction V H h x := Subtype.ext hyeq
  exact heq ▸ hy

theorem socle_factors_stable (H : Subgroup X) (s : Finset (Subgroup (socle X)))
    (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B)) :
    ∀ i : s, ∀ h x, x ∈ (i : Subgroup (socle X)) →
      ComplementReduction.complementAction (socle X) H h x ∈ (i : Subgroup (socle X)) := by
  intro i h x hx
  exact complement_preserves_factor (socle X) H (i : Subgroup (socle X))
    (hmin i.val i.property).normal h x hx

end Conjugation

section Socle

open scoped IsMulCommutative

variable {X : Type*} [Group X] [Finite X] [IsSolvable X]
  (H : Subgroup X) (s : Finset (Subgroup (socle X)))
  (hmin : ∀ B ∈ s, IsMinimalNormal (socleImage B))
  (hind : s.SupIndep id) (hcover : s.sup id = ⊤)

/-- The factor action of H supplied by actual ambient conjugation. -/
noncomputable def socleFactorAction (i : s) : H →* MulAut (i : Subgroup (socle X)) :=
  restrictedAction (ComplementReduction.complementAction (socle X) H)
    (i : Subgroup (socle X)) (socle_factors_stable H s hmin i)

omit [Finite X] in
/-- Canonical socle coordinates, with stability discharged by the
minimal-normal-factor data from `minimal_lemma`. -/
theorem socle_coordinate_equivariant (i : s) (h : H) (x : socle X) :
    coordinate s hind hcover i (ComplementReduction.complementAction (socle X) H h x) =
      socleFactorAction H s hmin i h (coordinate s hind hcover i x) :=
  coordinate_equivariant s hind hcover
    (ComplementReduction.complementAction (socle X) H)
    (socle_factors_stable H s hmin) i h x

omit [Finite X] in
theorem socle_assemble_equivariant (h : H) (v : (i : s) → (i : Subgroup (socle X))) :
    independentProductEquiv s hind hcover (fun i => socleFactorAction H s hmin i h (v i)) =
      ComplementReduction.complementAction (socle X) H h
        (independentProductEquiv s hind hcover v) :=
  independentProductEquiv_equivariant s hind hcover
    (ComplementReduction.complementAction (socle X) H)
    (socle_factors_stable H s hmin) h v

end Socle

end Huppert.FactorCoordinates
