import Huppert.Example43Field
import Huppert.Example43Projection

/-!
# Example 4.3: normal subgroups avoiding the vector group

The nonzero translations form a single orbit under scalar conjugation.
Thus a normal subgroup which misses even one translation intersects the
translation subgroup trivially. Its elements then centralize the vector
group and have trivial semilinear component.
-/

noncomputable section
namespace Huppert.Example43

open SemidirectProduct SemilinearAction

def vector : V →* G := inl.comp (MonoidHom.inl V T)

theorem conj_vector (g : G) (v : V) :
    g * vector v * g⁻¹ = vector (onV g.right v) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change g.left * (onV g.right v, onT g.right.right 1) =
      (onV g.right v, 1) * action 1 g.left
    rw [map_one, map_one, MulAut.one_apply, mul_comm]
  · change g.right * 1 = 1 * g.right
    rw [one_mul, mul_one]

variable (D : Subgroup G) [hD : D.Normal]

theorem vector_trivial_of_not_le (hne : ¬ vector.range ≤ D)
    {v : V} (hv : vector v ∈ D) : v = 1 := by
  by_contra hv'
  apply hne
  rintro _ ⟨u, rfl⟩
  by_cases hu : u = 1
  · rw [hu, map_one]
    exact D.one_mem
  have hu0 : u.toAdd ≠ 0 := fun h => hu (Multiplicative.toAdd.injective h)
  have hv0 : v.toAdd ≠ 0 := fun h => hv' (Multiplicative.toAdd.injective h)
  let b := Units.mk0 (u.toAdd / v.toAdd) (div_ne_zero hu0 hv0)
  let g : G := inr (⟨b,1⟩ : H)
  have heq : onV g.right v = u := by
    apply Multiplicative.toAdd.injective
    exact div_mul_cancel₀ u.toAdd hv0
  have hc := hD.conj_mem _ hv g
  rw [conj_vector, heq] at hc
  exact hc

theorem right_eq_one_of_not_le (hne : ¬ vector.range ≤ D)
    {d : G} (hd : d ∈ D) : d.right = 1 := by
  have hfix (v : V) : onV d.right v = v := by
    have hc := D.mul_mem hd (hD.conj_mem _ (D.inv_mem hd) (vector v))
    rw [← mul_assoc, ← mul_assoc, conj_vector, ← map_inv, ← map_mul] at hc
    exact mul_inv_eq_one.mp (vector_trivial_of_not_le D hne hc)
  apply linearAction_injective k E
  rw [map_one]
  apply LinearEquiv.ext
  intro x
  exact congrArg Multiplicative.toAdd (hfix (Multiplicative.ofAdd x))

/-- The second branch of the minimal-quotient argument in Example 4.3.
The kernel here is exactly the cyclic factor of order seven, by
`projection_ker`. -/
theorem normal_le_projection_ker (hne : ¬ vector.range ≤ D) : D ≤ projection.ker := by
  let D₀ : Subgroup (V × T) := D.comap inl
  have hint : D₀ ⊓ (⊤ : Subgroup V).prod (⊥ : Subgroup T) = ⊥ := by
    apply bot_unique
    rintro ⟨v,t⟩ h
    have ht : t = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp h.2).2
    subst t
    exact Subgroup.mem_bot.mpr (Prod.ext (vector_trivial_of_not_le D hne
      (v := v) h.1) rfl)
  have hle := (projection_125_7 D₀ card_V card_T hint).2.2
  intro d hd
  have hr := right_eq_one_of_not_le D hne hd
  have hl : d.left ∈ D₀ := by
    apply Subgroup.mem_comap.mpr
    have heq : (inl d.left : G) = d := SemidirectProduct.ext rfl hr.symm
    exact heq.symm ▸ hd
  have hv : d.left.1 = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp (hle hl)).1
  exact (projection_ker d).mpr ⟨d.left.2, SemidirectProduct.ext (Prod.ext hv rfl) hr⟩

end Huppert.Example43
end
