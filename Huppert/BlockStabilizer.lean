import Huppert.RepresentationBlocks
import Mathlib.Order.ModularLattice

/-!
# Irreducibility of the actual block-stabilizer representation

The sum of all translates of a nonzero invariant subspace is the whole
irreducible ambient representation. Independence of the blocks then forces
that subspace to equal its block. No irreducibility of a block is assumed.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- Setwise stabilizer of one actual subspace. -/
def stabilizer (U : Submodule k W) : Subgroup H where
  carrier := {g | translate rho g U = U}
  one_mem' := translate_one rho U
  mul_mem' := by
    intro g h hg hh
    change translate rho (g * h) U = U
    change translate rho g U = U at hg
    change translate rho h U = U at hh
    rw [translate_mul, hh, hg]
  inv_mem' := by
    intro g hg
    have heq := congrArg (translate rho g⁻¹) hg
    rw [← translate_mul, inv_mul_cancel, translate_one] at heq
    exact heq.symm

/-- Restricting the original linear maps to the stabilized block. -/
def blockRepresentation (U : Submodule k W) : Representation k (stabilizer rho U) U where
  toFun g := (rho (g : H)).restrict (fun w hw => by
    have h : rho (g : H) w ∈ translate rho g U := ⟨w, hw, rfl⟩
    rwa [g.property] at h)
  map_one' := by
    ext w
    change rho 1 (w : W) = (w : W)
    rw [map_one]
    rfl
  map_mul' g h := by
    ext w
    change rho ((g : H) * h) (w : W) = rho g (rho h (w : W))
    rw [map_mul]
    rfl

/-- The ambient subspace of a subrepresentation of the block stabilizer. -/
def ambient {U : Submodule k W} (T : Subrepresentation (blockRepresentation rho U)) :
    Submodule k W := T.toSubmodule.map U.subtype

theorem ambient_le {U : Submodule k W}
    (T : Subrepresentation (blockRepresentation rho U)) : ambient rho T ≤ U := by
  rintro x ⟨u, _, rfl⟩
  exact u.property

theorem translate_ambient_le {U : Submodule k W}
    (T : Subrepresentation (blockRepresentation rho U)) (g : stabilizer rho U) :
    translate rho g (ambient rho T) ≤ ambient rho T := by
  rintro x ⟨y, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨blockRepresentation rho U g u, T.apply_mem_toSubmodule g hu, rfl⟩

theorem translate_ambient_eq {U : Submodule k W}
    (T : Subrepresentation (blockRepresentation rho U)) (g : stabilizer rho U) :
    translate rho g (ambient rho T) = ambient rho T := by
  apply le_antisymm (translate_ambient_le rho T g)
  have hle := Submodule.map_mono (f := rho (g : H)) (translate_ambient_le rho T g⁻¹)
  change translate rho g (translate rho (g⁻¹ : stabilizer rho U) (ambient rho T)) ≤
    translate rho g (ambient rho T) at hle
  rw [← translate_mul] at hle
  simpa only [Subgroup.coe_inv, mul_inv_cancel, translate_one] using hle

/-- The sum of all translates is an actual invariant subspace. -/
def spanOrbit (U : Submodule k W) : Subrepresentation rho where
  toSubmodule := ⨆ g : H, translate rho g U
  apply_mem_toSubmodule g := by
    intro w hw
    have hmap : (⨆ h : H, translate rho h U).map (rho g) ≤
        ⨆ h : H, translate rho h U := by
      rw [Submodule.map_iSup]
      apply iSup_le
      intro h
      change translate rho g (translate rho h U) ≤ _
      rw [← translate_mul]
      exact le_iSup (fun a => translate rho a U) (g * h)
    exact hmap ⟨w, hw, rfl⟩

/-- Every nonzero block in a system of an irreducible representation is
irreducible for its actual setwise stabilizer. -/
theorem blockRepresentation_isIrreducible [Representation.IsIrreducible rho]
    (S : System rho) (U : S.blocks) :
    Representation.IsIrreducible (blockRepresentation rho (U : Submodule k W)) := by
  classical
  letI : Nontrivial (U : Submodule k W) :=
    Submodule.nontrivial_iff_ne_bot.mpr (S.nonzero U U.property)
  have hne : (⊥ : Subrepresentation (blockRepresentation rho (U : Submodule k W))) ≠ ⊤ := by
    intro heq
    have hmod := congrArg (fun T : Subrepresentation (blockRepresentation rho
      (U : Submodule k W)) => T.toSubmodule) heq
    exact bot_ne_top hmod
  refine { exists_pair_ne := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := ?_ }
  intro T
  by_cases hT : T = ⊥
  · exact Or.inl hT
  right
  let A := ambient rho T
  let X := spanOrbit rho A
  have hXne : X ≠ ⊥ := by
    intro hx
    have hxb : X.toSubmodule = ⊥ := congrArg
      (fun B : Subrepresentation rho => B.toSubmodule) hx
    have hle : A ≤ X.toSubmodule := by
      change A ≤ ⨆ g : H, translate rho g A
      have h := le_iSup (fun g => translate rho g A) (1 : H)
      simpa only [translate_one] using h
    have hA : A = ⊥ := le_bot_iff.mp (hle.trans hxb.le)
    apply hT
    apply Subrepresentation.toSubmodule_injective
    apply Submodule.map_injective_of_injective (U : Submodule k W).subtype_injective
    change A = (⊥ : Submodule k (U : Submodule k W)).map (U : Submodule k W).subtype
    rw [Submodule.map_bot]
    exact hA
  have hXtop : X.toSubmodule = ⊤ := congrArg
    (fun B : Subrepresentation rho => B.toSubmodule)
    ((eq_bot_or_eq_top X).resolve_left hXne)
  let O : Submodule k W := ⨆ (V : S.blocks) (_ : V ≠ U), (V : Submodule k W)
  have hdis : Disjoint (U : Submodule k W) O := S.independent.independent U
  have hXle : X.toSubmodule ≤ A ⊔ O := by
    apply iSup_le
    intro g
    by_cases hg : translate rho g (U : Submodule k W) = U
    · rw [show translate rho g A = A from translate_ambient_eq rho T ⟨g, hg⟩]
      exact le_sup_left
    · let V : S.blocks := ⟨translate rho g U, S.stable g U U.property⟩
      have hVU : V ≠ U := fun he => hg (congrArg Subtype.val he)
      have hVO : (V : Submodule k W) ≤ O :=
        le_iSup_of_le V (le_iSup_of_le hVU le_rfl)
      exact (Submodule.map_mono (ambient_le rho T)).trans (hVO.trans le_sup_right)
  have hjoin : A ⊔ O = ⊤ := by rw [hXtop] at hXle; exact top_unique hXle
  have hUA : (U : Submodule k W) = A := by
    calc
      (U : Submodule k W) = (A ⊔ O) ⊓ U := by rw [hjoin, top_inf_eq]
      _ = A ⊔ (O ⊓ U) := sup_inf_assoc_of_le O (ambient_le rho T)
      _ = A := by rw [hdis.symm.eq_bot, sup_bot_eq]
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.map_injective_of_injective (U : Submodule k W).subtype_injective
  change A = (⊤ : Submodule k (U : Submodule k W)).map (U : Submodule k W).subtype
  rw [← hUA]
  ext w
  constructor
  · intro hw
    exact ⟨⟨w, hw⟩, trivial, rfl⟩
  · rintro ⟨u, _, rfl⟩
    exact u.property

end Huppert.RepresentationBlocks
