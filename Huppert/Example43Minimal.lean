import Huppert.Example43Normal
import Huppert.Example43Coset
import Huppert.CentralSylow
import Huppert.MinimalQuotient

/-!
# Example 4.3. Minimality of the quotient retaining 2 and 3

The two cases for a normal subgroup D are complementary. If D contains
all translations from V, then the base-field scalars become central and
the index of the center is odd. Otherwise D lies in the kernel of G → X.
-/

noncomputable section
namespace Huppert.Example43

open SemidirectProduct SemilinearAction

local instance finiteG : Finite G :=
  Finite.of_equiv ((V × T) × H) SemidirectProduct.equivProd.symm
local instance finiteX : Finite X :=
  Finite.of_equiv (V × H) SemidirectProduct.equivProd.symm
local instance : Fintype G := Fintype.ofFinite _
local instance : Fintype X := Fintype.ofFinite _
local instance quotFinite (D : Subgroup G) : Fintype (G ⧸ D) := Fintype.ofFinite _

def baseUnits : kˣ →* G :=
  inr.comp (inl.comp (Units.map (algebraMap k E).toMonoidHom) : kˣ →* H)

theorem baseIndex : baseUnits.range.index = 81375 := by
  have hi : Function.Injective baseUnits :=
    inr_injective.comp (inl_injective.comp (Units.map_injective (algebraMap k E).injective))
  have hc : Nat.card baseUnits.range = 4 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv, Nat.card_units, Nat.card_zmod]
  have hm := baseUnits.range.index_mul_card
  rw [hc, example43.1] at hm
  omega

/-- The projection forgetting V identifies every pair needed to show
that base-field units commute with G modulo V. -/
def forgetV : G →* T ⋊[onT.comp (rightHom : H →* A)] H where
  toFun g := ⟨g.left.2, g.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem forgetV_ker_le : forgetV.ker ≤ vector.range := by
  intro g hg
  have he := MonoidHom.mem_ker.mp hg
  have ht : g.left.2 = 1 := congrArg SemidirectProduct.left he
  have hh : g.right = 1 := congrArg SemidirectProduct.right he
  exact ⟨g.left.1, SemidirectProduct.ext (Prod.ext rfl ht.symm) hh.symm⟩

theorem base_central_mod_vector (g : G) (b : kˣ) :
    forgetV (g * baseUnits b) = forgetV (baseUnits b * g) := by
  let c : Eˣ := Units.map (algebraMap k E).toMonoidHom b
  have hfix : unitAction k E g.right.right c = c :=
    Units.ext (g.right.right.commutes (b : k))
  apply SemidirectProduct.ext
  · change g.left.2 * onT g.right.right 1 = 1 * onT 1 g.left.2
    rw [map_one, map_one, MulAut.one_apply, mul_one, one_mul]
  · change g.right * inl c = inl c * g.right
    apply SemidirectProduct.ext
    · simp only [mul_left, left_inl, right_inl, hfix, map_one, MulAut.one_apply]
      exact mul_comm _ _
    · simp only [mul_right, right_inl, mul_one, one_mul]

theorem loses_two (D : Subgroup G) [D.Normal] (hd : vector.range ≤ D) :
    2 ∉ classPrimes (G ⧸ D) := by
  let f := QuotientGroup.mk' D
  have hle : baseUnits.range ≤ (Subgroup.center (G ⧸ D)).comap f := by
    rintro _ ⟨b,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D y
    change f g * f (baseUnits b) = f (baseUnits b) * f g
    rw [← map_mul, ← map_mul]
    apply QuotientGroup.eq.mpr
    exact hd (forgetV_ker_le ((forgetV.eq_iff).mp (base_central_mod_vector g b).symm))
  have hdiv := Subgroup.index_dvd_of_le hle
  rw [baseIndex, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)] at hdiv
  intro h
  exact (by decide : ¬ (2 : ℕ) ∣ 81375)
    (((mem_classPrimes_iff_dvd_center_index (by decide : Nat.Prime 2)).mp h).trans hdiv)

theorem retains_two_three : ({2, 3} : Finset ℕ) ⊆ classPrimes X := by
  have h₂ : 2 ∈ classPrimes X := by
    apply mem_classPrimes.mpr
    refine ⟨inl w, mem_primeSupport.mpr ⟨by decide, ?_⟩⟩
    rw [quotient_class.1]
    decide
  obtain ⟨_, u, hu, _⟩ := exists_example43_coset
  have hub : u ∉ B := by
    intro h
    have hd : orderOf u ∣ Nat.card kˣ :=
      (B.orderOf_dvd_natCard h).trans (Subgroup.card_range_dvd _)
    rw [hu, Nat.card_units, Nat.card_zmod] at hd
    exact (by decide : ¬ (31 : ℕ) ∣ 5 - 1) hd
  have h₃ : 3 ∈ classPrimes X := by
    apply mem_classPrimes.mpr
    let x : X := inr (inl u : H)
    refine ⟨x, mem_primeSupport.mpr ⟨by decide, ?_⟩⟩
    exact (dvd_of_eq (scalar_class u hub).symm).trans
      (classSize_map_dvd (rightHom : X →* H) rightHom_surjective x)
  exact Finset.insert_subset h₂ (Finset.singleton_subset_iff.mpr h₃)

/-- The specific quotient in the example satisfies the very same
minimality predicate as in Lemma 2.3. -/
theorem minimal_quotient : MinimalQuotient.IsMinimal ({2, 3} : Finset ℕ)
    (⟨projection.ker, inferInstance⟩ : MinimalQuotient.NormalKernel G) := by
  constructor
  · exact retains_two_three.trans
      (classPrimes_surjective_subset quotientEquiv.toMonoidHom quotientEquiv.surjective)
  · intro D hD
    have hn : ¬ vector.range ≤ D.subgroup :=
      fun h => loses_two D.subgroup h (hD (by simp))
    exact Subgroup.index_antitone (normal_le_projection_ker D.subgroup hn)

end Huppert.Example43
end
