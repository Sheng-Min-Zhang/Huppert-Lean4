import Huppert.AffineDichotomy

/-!
# The trivial-translation-kernel branch of the affine argument

Over a field, any nontrivial affine subgroup with injective multiplier has
a unique common fixed point. Away from this point every stabilizer is
trivial, so every orbit has length equal to the order of the multiplier
image. The proof uses injectivity and uniqueness of an affine fixed point;
it does not enumerate powers of a cyclic generator.
-/

namespace Huppert.AffineDichotomy

variable {F : Type*} [Field F]

/-- The fixed point of an affine map with nonidentity multiplier. -/
noncomputable def affineFixedPoint (a : affineGroup F) : F :=
  (a : Equiv.Perm F) 0 / (1 - (multiplier a : F))

theorem fixed_iff_eq_affineFixedPoint (a : affineGroup F)
    (ha : multiplier a ≠ 1) (y : F) :
    (a : Equiv.Perm F) y = y ↔ y = affineFixedPoint a := by
  have hd : (multiplier a : F) ≠ 1 := fun h => ha (Units.ext h)
  have hden : 1 - (multiplier a : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  constructor
  · intro hy
    apply (eq_div_iff hden).mpr
    have heq : (multiplier a : F) * y + (a : Equiv.Perm F) 0 = y :=
      (formula a y).symm.trans hy
    calc
      y * (1 - (multiplier a : F)) = y - (multiplier a : F) * y := by ring
      _ = ((multiplier a : F) * y + (a : Equiv.Perm F) 0) -
          (multiplier a : F) * y :=
        congrArg (fun t : F => t - (multiplier a : F) * y) heq.symm
      _ = (a : Equiv.Perm F) 0 := by ring
  · intro hy
    rw [hy, formula]
    unfold affineFixedPoint
    field_simp [hden]
    ring

/-- Injectivity of the multiplier makes the affine subgroup commutative,
whether or not its multiplier image has already been shown cyclic. -/
theorem commute_of_trivial_kernel (L : Subgroup (affineGroup F))
    (hker : (multiplierOn L).ker = ⊥) (a b : L) : a * b = b * a := by
  apply ((MonoidHom.ker_eq_bot_iff (multiplierOn L)).mp hker)
  simp only [map_mul]
  exact mul_comm _ _

/-- A nontrivial affine subgroup with trivial translation kernel has one
common fixed point, and no other point has a nonidentity stabilizer. -/
theorem fixed_point_and_free_complement (L : Subgroup (affineGroup F))
    (hL : L ≠ ⊥) (hker : (multiplierOn L).ker = ⊥) :
    ∃ y₀ : F,
      (∀ y : F, (∀ a : L, a • y = y) ↔ y = y₀) ∧
      (∀ y : F, y ≠ y₀ → MulAction.stabilizer L y = ⊥) := by
  have hinj : Function.Injective (multiplierOn L) :=
    (MonoidHom.ker_eq_bot_iff (multiplierOn L)).mp hker
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hL
  have hgm : multiplier (g : affineGroup F) ≠ 1 := by
    intro h
    apply hg
    apply hinj
    change multiplier (g : affineGroup F) = multiplier (1 : affineGroup F)
    simpa only [map_one] using h
  let y₀ := affineFixedPoint (g : affineGroup F)
  have hgfix : ((g : affineGroup F) : Equiv.Perm F) y₀ = y₀ :=
    (fixed_iff_eq_affineFixedPoint (g : affineGroup F) hgm y₀).mpr rfl
  have hfix : ∀ a : L, a • y₀ = y₀ := by
    intro a
    apply (fixed_iff_eq_affineFixedPoint (g : affineGroup F) hgm (a • y₀)).mp
    have hcomm := congrArg (fun k : L => k • y₀)
      (commute_of_trivial_kernel L hker g a)
    calc
      ((g : affineGroup F) : Equiv.Perm F) (a • y₀) = a • (g • y₀) := hcomm
      _ = a • y₀ := by rw [show g • y₀ = y₀ from hgfix]
  refine ⟨y₀, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      exact (fixed_iff_eq_affineFixedPoint (g : affineGroup F) hgm y).mp (hy g)
    · intro hy
      simpa only [hy] using hfix
  · intro y hy
    apply bot_unique
    intro a ha
    apply Subgroup.mem_bot.mpr
    by_cases ham : multiplier (a : affineGroup F) = 1
    · apply hinj
      change multiplier (a : affineGroup F) = multiplier (1 : affineGroup F)
      simpa only [map_one] using ham
    · have hyfix :=
        (fixed_iff_eq_affineFixedPoint (a : affineGroup F) ham y).mp ha
      have h₀fix :=
        (fixed_iff_eq_affineFixedPoint (a : affineGroup F) ham y₀).mp (hfix a)
      exact False.elim (hy (hyfix.trans h₀fix.symm))

/-- Outside the unique common fixed point, the orbit length is the order
of the actual multiplier image. -/
theorem orbit_card_of_trivial_kernel (L : Subgroup (affineGroup F))
    (hL : L ≠ ⊥) (hker : (multiplierOn L).ker = ⊥) :
    ∃ y₀ : F,
      (∀ y : F, (∀ a : L, a • y = y) ↔ y = y₀) ∧
      (∀ y : F, y ≠ y₀ →
        (MulAction.orbit L y).ncard = Nat.card (multiplierOn L).range) ∧
      (∀ y : F, y ≠ y₀ →
        (MulAction.stabilizer L y).index = Nat.card (multiplierOn L).range) := by
  obtain ⟨y₀, hfix, hfree⟩ := fixed_point_and_free_complement L hL hker
  have hindex : ∀ y : F, y ≠ y₀ →
      (MulAction.stabilizer L y).index = Nat.card (multiplierOn L).range := by
    intro y hy
    rw [hfree y hy, Subgroup.index_bot, card_eq_multiplier_range L hker]
  refine ⟨y₀, hfix, ?_, hindex⟩
  intro y hy
  rw [← MulAction.index_stabilizer]
  exact hindex y hy

/-- The precise q^a orbit conclusion used in the manuscript. The
nontriviality condition `1 < q^a` follows from q prime and a positive. -/
theorem prime_power_orbits_of_trivial_kernel (L : Subgroup (affineGroup F))
    (hker : (multiplierOn L).ker = ⊥) (q a : ℕ)
    (horder : Nat.card (multiplierOn L).range = q ^ a) (hpos : 1 < q ^ a)
    [IsCyclic (multiplierOn L).range] :
    IsCyclic L ∧ Nat.card L = q ^ a ∧
      ∃ y₀ : F,
        (∀ y : F, (∀ g : L, g • y = y) ↔ y = y₀) ∧
        (∀ y : F, y ≠ y₀ → (MulAction.orbit L y).ncard = q ^ a) ∧
        (∀ y : F, y ≠ y₀ → (MulAction.stabilizer L y).index = q ^ a) := by
  have hcard : Nat.card L = q ^ a := (card_eq_multiplier_range L hker).trans horder
  have hL : L ≠ ⊥ := by
    intro hbot
    have hone : Nat.card L = 1 := by rw [hbot, Subgroup.card_bot]
    exact (ne_of_gt hpos) (hcard.symm.trans hone)
  refine ⟨isCyclic_of_trivial_kernel L hker, hcard, ?_⟩
  simpa only [horder] using orbit_card_of_trivial_kernel L hL hker

end Huppert.AffineDichotomy
