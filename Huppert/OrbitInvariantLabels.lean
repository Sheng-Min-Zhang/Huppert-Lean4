import Huppert.OrbitLabelTransport

/-!
# Orbitwise construction of surjective invariant fibre labels

One representative of each orbit is selected through the orbit quotient.
Its stabilizer-invariant label is transported to every fibre in that orbit.
The result is independent of transporters for these fixed representatives.
No invariance under replacing representatives with incompatibly labelled
ones is claimed or needed.
-/

namespace Huppert.OrbitLabels

section Representatives

variable (J : Type*) {Ω : Type*} [Group J] [MulAction J Ω]

/-- A representative chosen from the orbit quotient, without listing orbits. -/
noncomputable def representative (j : Ω) : Ω :=
  (Quotient.mk (MulAction.orbitRel J Ω) j).out

/-- The selected representative is constant on each actual group orbit. -/
theorem representative_smul (g : J) (j : Ω) :
    representative J (g • j) = representative J j := by
  unfold representative
  apply congrArg Quotient.out
  exact Quotient.sound (show MulAction.orbitRel J Ω (g • j) j from ⟨g, rfl⟩)

/-- Each point has an actual transporter from the selected representative. -/
theorem exists_transporter (j : Ω) : ∃ g : J, g • representative J j = j := by
  have hq : Quotient.mk (MulAction.orbitRel J Ω) (representative J j) =
      Quotient.mk (MulAction.orbitRel J Ω) j := Quotient.out_eq _
  have hrel : MulAction.orbitRel J Ω j (representative J j) := Quotient.exact hq.symm
  exact hrel

/-- A symbolic choice of one transporter per point. -/
noncomputable def transporter (j : Ω) : J := Classical.choose (exists_transporter J j)

theorem transporter_spec (j : Ω) : transporter J j • representative J j = j :=
  Classical.choose_spec (exists_transporter J j)

end Representatives

variable {J Ω X L : Type*} [Group J] [MulAction J Ω] [MulAction J X]
variable (S : Ω → Set X)
variable (hS : ∀ (g : J) (j : Ω) (x : X), x ∈ S j → g • x ∈ S (g • j))

/-- The new fibre label obtained from the selected orbit representative. -/
noncomputable def invariantLabel (f : ∀ j, S j → L) (j : Ω) (u : S j) : L :=
  labelAlong S hS f (representative J j) j (transporter J j) (transporter_spec J j) u

/-- Any transporter from the fixed representative computes the same label. -/
theorem invariantLabel_eq_labelAlong (f : ∀ j, S j → L)
    (hf : StabilizerInvariant S hS f) (j : Ω) (t : J)
    (ht : t • representative J j = j) (u : S j) :
    invariantLabel S hS f j u = labelAlong S hS f (representative J j) j t ht u :=
  labelAlong_independent S hS f hf _ _ (transporter J j) t (transporter_spec J j) ht u

/-- Surjectivity of the source labels gives surjectivity on every fibre. -/
theorem invariantLabel_surjective (f : ∀ j, S j → L)
    (hf : ∀ j, Function.Surjective (f j)) (j : Ω) :
    Function.Surjective (invariantLabel S hS f j) :=
  labelAlong_surjective S hS f _ _ _ (transporter_spec J j) (hf _)

/-- The orbitwise labels satisfy the full equivariance conclusion,
derived solely from invariance under the original fibre stabilizers. -/
theorem invariantLabel_smul (f : ∀ j, S j → L)
    (hf : StabilizerInvariant S hS f) (g : J) (j : Ω) (u : S j) :
    invariantLabel S hS f (g • j) (move S hS g j (g • j) rfl u) =
      invariantLabel S hS f j u :=
  labelAlong_smul_of_source_eq S hS f hf (representative J j) (representative J (g • j)) j
    (representative_smul J g j) (transporter J (g • j)) (transporter J j) g
    (transporter_spec J (g • j)) (transporter_spec J j) u

/-- Existence of surjective equivariant labels on the actual fibres. -/
theorem exists_surjective_invariant_labels (f : ∀ j, S j → L)
    (hsurj : ∀ j, Function.Surjective (f j)) (hstab : StabilizerInvariant S hS f) :
    ∃ F : ∀ j, S j → L, (∀ j, Function.Surjective (F j)) ∧
      ∀ (g : J) (j : Ω) (u : S j),
        F (g • j) (move S hS g j (g • j) rfl u) = F j u :=
  ⟨invariantLabel S hS f, invariantLabel_surjective S hS f hsurj,
    invariantLabel_smul S hS f hstab⟩

/-- Surjective labels realize any prescribed coloring through an encoding
into the common label type. This is a pointwise symbolic choice. -/
theorem exists_section_with_encoded_colors {C : Type*}
    (F : ∀ j, S j → L) (hF : ∀ j, Function.Surjective (F j))
    (encode : C → L) (color : Ω → C) :
    ∃ u : ∀ j, S j, ∀ j, F j (u j) = encode (color j) := by
  classical
  choose u hu using fun j => hF j (encode (color j))
  exact ⟨u, hu⟩

/-- An action element fixing a section of equivariant fibres preserves
its encoded colors whenever the encoding is injective. -/
theorem fixed_section_preserves_color {C : Type*}
    (F : ∀ j, S j → L)
    (hF : ∀ (g : J) (j : Ω) (u : S j),
      F (g • j) (move S hS g j (g • j) rfl u) = F j u)
    (encode : C → L) (hencode : Function.Injective encode)
    (color : Ω → C) (u : ∀ j, S j)
    (hu : ∀ j, F j (u j) = encode (color j)) (g : J)
    (hfix : ∀ j, (u (g • j) : X) = g • (u j : X)) :
    ∀ j, color (g • j) = color j := by
  intro j
  apply hencode
  rw [← hu (g • j), ← hu j]
  have heq : u (g • j) = move S hS g j (g • j) rfl (u j) := Subtype.ext (hfix j)
  rw [heq]
  exact hF g j (u j)

end Huppert.OrbitLabels
