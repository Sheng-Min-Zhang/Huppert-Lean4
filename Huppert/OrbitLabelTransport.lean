import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Transporting labels along actual group actions

A group acts on an index set and on an ambient set, permuting specified
fibres. Stabilizer-invariant labels on a fixed source fibre can be
transported to any fibre in its orbit independently of the transporter.
No finiteness or orbit enumeration is used.
-/

namespace Huppert.OrbitLabels

variable {J Ω X L : Type*} [Group J] [MulAction J Ω] [MulAction J X]
variable (S : Ω → Set X)
variable (hS : ∀ (g : J) (j : Ω) (x : X), x ∈ S j → g • x ∈ S (g • j))

/-- An actual action element gives an equivalence between the fibres
over its source and target. -/
def move (g : J) (i j : Ω) (hg : g • i = j) : S i ≃ S j where
  toFun u := ⟨g • u.val, by simpa only [hg] using hS g i u.val u.property⟩
  invFun u := ⟨g⁻¹ • u.val, by
    have hgi : g⁻¹ • j = i := by rw [← hg, inv_smul_smul]
    simpa only [hgi] using hS g⁻¹ j u.val u.property⟩
  left_inv u := Subtype.ext (inv_smul_smul g u.val)
  right_inv u := Subtype.ext (smul_inv_smul g u.val)

@[simp] theorem move_val (g : J) (i j : Ω) (hg : g • i = j) (u : S i) :
    (move S hS g i j hg u : X) = g • (u : X) := rfl

@[simp] theorem move_symm_val (g : J) (i j : Ω) (hg : g • i = j) (u : S j) :
    ((move S hS g i j hg).symm u : X) = g⁻¹ • (u : X) := rfl

/-- The exact local hypothesis: elements fixing an index preserve the
label on that fibre under their actual action. -/
def StabilizerInvariant (f : ∀ j, S j → L) : Prop :=
  ∀ (j : Ω) (g : J) (hg : g • j = j) (u : S j),
    f j (move S hS g j j hg u) = f j u

/-- Pull a target vector back to a labelled source fibre. -/
def labelAlong (f : ∀ j, S j → L) (i j : Ω) (g : J) (hg : g • i = j)
    (u : S j) : L := f i ((move S hS g i j hg).symm u)

/-- Stabilizer invariance removes all dependence on the transporter,
once the source fibre and its label have been fixed. -/
theorem labelAlong_independent (f : ∀ j, S j → L)
    (hf : StabilizerInvariant S hS f) (i j : Ω)
    (s t : J) (hs : s • i = j) (ht : t • i = j) (u : S j) :
    labelAlong S hS f i j s hs u = labelAlong S hS f i j t ht u := by
  let v : S i := (move S hS t i j ht).symm u
  have hfix : (s⁻¹ * t) • i = i := by
    rw [mul_smul, ht, ← hs, inv_smul_smul]
  have heq : move S hS (s⁻¹ * t) i i hfix v = (move S hS s i j hs).symm u := by
    apply Subtype.ext
    change (s⁻¹ * t) • (t⁻¹ • u.val) = s⁻¹ • u.val
    simp only [mul_smul, smul_inv_smul]
  exact (congrArg (f i) heq).symm.trans (hf i (s⁻¹ * t) hfix v)

/-- The label pulled along a composite transporter agrees with first
moving the target vector by the new group element. -/
theorem labelAlong_composite (f : ∀ j, S j → L)
    (i j : Ω) (t g : J) (ht : t • i = j) (u : S j) :
    labelAlong S hS f i (g • j) (g * t) (by rw [mul_smul, ht])
      (move S hS g j (g • j) rfl u) = labelAlong S hS f i j t ht u := by
  apply congrArg (f i)
  apply Subtype.ext
  change (g * t)⁻¹ • (g • u.val) = t⁻¹ • u.val
  simp only [mul_inv_rev, mul_smul, inv_smul_smul]

/-- Transported labels agree across an action step even when source
indices are presented by equal, separately chosen representatives. -/
theorem labelAlong_smul_of_source_eq (f : ∀ j, S j → L)
    (hf : StabilizerInvariant S hS f)
    (i₁ i₂ j : Ω) (hi : i₂ = i₁) (s t g : J)
    (hs : s • i₂ = g • j) (ht : t • i₁ = j) (u : S j) :
    labelAlong S hS f i₂ (g • j) s hs (move S hS g j (g • j) rfl u) =
      labelAlong S hS f i₁ j t ht u := by
  subst i₂
  calc
    labelAlong S hS f i₁ (g • j) s hs (move S hS g j (g • j) rfl u) =
        labelAlong S hS f i₁ (g • j) (g * t) (by rw [mul_smul, ht])
          (move S hS g j (g • j) rfl u) :=
      labelAlong_independent S hS f hf i₁ (g • j) s (g * t) hs
        (by rw [mul_smul, ht]) _
    _ = labelAlong S hS f i₁ j t ht u := labelAlong_composite S hS f i₁ j t g ht u

/-- Surjectivity is preserved by transport along a fibre equivalence. -/
theorem labelAlong_surjective (f : ∀ j, S j → L) (i j : Ω)
    (g : J) (hg : g • i = j) (hf : Function.Surjective (f i)) :
    Function.Surjective (labelAlong S hS f i j g hg) :=
  hf.comp (move S hS g i j hg).symm.surjective

end Huppert.OrbitLabels
