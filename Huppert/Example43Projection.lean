import Mathlib.GroupTheory.OrderOfElement

/-!
# Example 4.3: the subgroup in the minimal quotient argument

Once the centralizer argument places D in V × T, the hypothesis D ∩ V = 1
makes projection onto T injective on D. The first projection is then
trivial because the two factors have coprime orders. This proves the
subgroup step independently of the construction of the ambient action.
-/

namespace Huppert.Example43

variable {V T : Type*} [Group V] [Group T]

/-- If D intersects V × 1 trivially, the second projection embeds D in T.
For coprime factor orders, D must itself lie in 1 × T. -/
theorem projection_of_coprime (D : Subgroup (V × T))
    (hD : D ⊓ (⊤ : Subgroup V).prod (⊥ : Subgroup T) = ⊥)
    (hcop : (Nat.card V).Coprime (Nat.card T)) :
    Function.Injective ((MonoidHom.snd V T).comp D.subtype) ∧
    Nat.card D ∣ Nat.card T ∧ D ≤ (⊥ : Subgroup V).prod (⊤ : Subgroup T) := by
  have hinj : Function.Injective ((MonoidHom.snd V T).comp D.subtype) := by
    apply (injective_iff_map_eq_one _).mpr
    intro d hd
    change d.val.2 = 1 at hd
    have hm : d.val ∈ D ⊓ (⊤ : Subgroup V).prod (⊥ : Subgroup T) :=
      ⟨d.property, Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr hd⟩⟩
    rw [hD] at hm
    exact Subtype.ext (Subgroup.mem_bot.mp hm)
  have hdvd : Nat.card D ∣ Nat.card T := Subgroup.card_dvd_of_injective _ hinj
  refine ⟨hinj, hdvd, ?_⟩
  intro x hx
  have hfst : orderOf x.1 ∣ Nat.card T :=
    (orderOf_map_dvd (MonoidHom.fst V T) x).trans ((D.orderOf_dvd_natCard hx).trans hdvd)
  have htriv : x.1 = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_natCard x.1) hfst)
  exact Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr htriv, Subgroup.mem_top _⟩

/-- The orders in Example 4.3 yield the divisibility by 7 and the inclusion
in the second factor without a separate Sylow uniqueness assumption. -/
theorem projection_125_7 (D : Subgroup (V × T))
    (hV : Nat.card V = 125) (hT : Nat.card T = 7)
    (hD : D ⊓ (⊤ : Subgroup V).prod (⊥ : Subgroup T) = ⊥) :
    Function.Injective ((MonoidHom.snd V T).comp D.subtype) ∧
    Nat.card D ∣ 7 ∧ D ≤ (⊥ : Subgroup V).prod (⊤ : Subgroup T) := by
  have hcop : (Nat.card V).Coprime (Nat.card T) := by
    rw [hV, hT]
    decide
  obtain ⟨hinj, hdvd, hle⟩ := projection_of_coprime D hD hcop
  exact ⟨hinj, hT ▸ hdvd, hle⟩

end Huppert.Example43
