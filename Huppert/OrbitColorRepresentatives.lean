import Huppert.OrbitInvariantLabels

/-!
# Transporting orbit-separated color representatives

Unlike invariant labels, representatives need not be fixed by local
stabilizers. Only different colors must lie in different stabilizer
orbits. Transport from the selected orbit representatives preserves this
separation across every actual action step.
-/

namespace Huppert.OrbitLabels

variable {J Ω X C : Type*} [Group J] [MulAction J Ω] [MulAction J X]
variable (S : Ω → Set X)
variable (hS : ∀ (g : J) (j : Ω) (x : X), x ∈ S j → g • x ∈ S (g • j))

/-- Local representatives of different colors have disjoint stabilizer orbits. -/
def StabilizerSeparated (u : ∀ j, C → S j) : Prop :=
  ∀ (j : Ω) (g : J) (hg : g • j = j) (c d : C),
    move S hS g j j hg (u j c) = u j d → c = d

/-- Representatives on a fibre are transported from its selected orbit source. -/
noncomputable def colorRepresentative (u : ∀ j, C → S j) (j : Ω) (c : C) : S j :=
  move S hS (transporter J j) (representative J j) j (transporter_spec J j)
    (u (representative J j) c)

/-- The transition transporter lies in the source stabilizer; hence any
action equality between transported representatives identifies their colors. -/
theorem color_eq_of_transport_eq (u : ∀ j, C → S j)
    (hsep : StabilizerSeparated S hS u)
    (i₁ i₂ j : Ω) (hi : i₂ = i₁) (s t g : J)
    (hs : s • i₂ = g • j) (ht : t • i₁ = j) (c d : C)
    (heq : move S hS g j (g • j) rfl (move S hS t i₁ j ht (u i₁ c)) =
      move S hS s i₂ (g • j) hs (u i₂ d)) : c = d := by
  subst i₂
  have hfix : (s⁻¹ * g * t) • i₁ = i₁ := by
    rw [mul_smul, mul_smul, ht, ← hs, inv_smul_smul]
  apply hsep i₁ (s⁻¹ * g * t) hfix c d
  apply Subtype.ext
  have hval : g • (t • (u i₁ c : X)) = s • (u i₁ d : X) :=
    congrArg Subtype.val heq
  have h := congrArg (fun x : X => s⁻¹ • x) hval
  simpa only [move_val, mul_smul, inv_smul_smul] using h

/-- The transported representatives distinguish colors across any J-action step. -/
theorem colorRepresentative_separated (u : ∀ j, C → S j)
    (hsep : StabilizerSeparated S hS u) (g : J) (j : Ω) (c d : C)
    (heq : move S hS g j (g • j) rfl (colorRepresentative S hS u j c) =
      colorRepresentative S hS u (g • j) d) : c = d :=
  color_eq_of_transport_eq S hS u hsep (representative J j) (representative J (g • j)) j
    (representative_smul J g j) (transporter J (g • j)) (transporter J j) g
    (transporter_spec J (g • j)) (transporter_spec J j) c d heq

/-- Any property preserved by actual transport passes from the chosen
local representatives to the transported ones. -/
theorem colorRepresentative_property (u : ∀ j, C → S j)
    (P : ∀ j, S j → Prop)
    (hP : ∀ (g : J) (i j : Ω) (hg : g • i = j) (v : S i),
      P i v → P j (move S hS g i j hg v))
    (c : C) (hu : ∀ i, P i (u i c)) (j : Ω) :
    P j (colorRepresentative S hS u j c) :=
  hP (transporter J j) (representative J j) j (transporter_spec J j) _ (hu _)

/-- A fixed section made from the transported representatives preserves
the colors, even though individual representatives need not be invariant. -/
theorem fixed_representative_section_preserves_color (u : ∀ j, C → S j)
    (hsep : StabilizerSeparated S hS u) (color : Ω → C) (g : J)
    (hfix : ∀ j, g • (colorRepresentative S hS u j (color j) : X) =
      (colorRepresentative S hS u (g • j) (color (g • j)) : X)) :
    ∀ j, color (g • j) = color j := by
  intro j
  exact (colorRepresentative_separated S hS u hsep g j (color j) (color (g • j))
    (Subtype.ext (hfix j))).symm

end Huppert.OrbitLabels
