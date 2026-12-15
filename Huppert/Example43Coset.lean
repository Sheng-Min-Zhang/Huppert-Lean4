import Huppert.Example43Field
import Mathlib.GroupTheory.Sylow

/-!
# Example 4.3: the full coset

We work over the same field of order 125 as in the class computation.
Inside H every scalar outside the base field has class size three.
Its entire inverse image under G → H therefore has class size divisible
by three pointwise. Multiplying the scalar by a base-field unit preserves
this property, which gives the assertion on the entire K-coset.
-/

noncomputable section
namespace Huppert.Example43

open SemilinearAction SemidirectProduct SemidirectPartition

/-- Base-field units inside the larger unit group. -/
def B : Subgroup Eˣ := (Units.map (algebraMap k E).toMonoidHom).range

/-- The inverse image of the base-field scalars under G → H. -/
def K : Subgroup G := (B.map (inl : Eˣ →* H)).comap rightHom

theorem mem_B (u : Eˣ) : u ∈ B ↔ (u : E) ∈ Set.range (algebraMap k E) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val, rfl⟩
  · rintro ⟨v,hv⟩
    have hn : v ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hv
      exact u.ne_zero hv.symm
    exact ⟨Units.mk0 v hn, Units.ext hv⟩

theorem K_normal : K.Normal := by
  have hnormal : (B.map (inl : Eˣ →* H)).Normal := by
    constructor
    rintro _ ⟨b, hb, rfl⟩ y
    have hfix : unitAction k E y.right b = b := by
      apply Units.ext
      rw [unitAction_apply]
      obtain ⟨v,hv⟩ := (mem_B b).mp hb
      rw [← hv, y.right.commutes]
    have hc : y * inl b = inl b * y := by
      apply SemidirectProduct.ext
      · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, hfix]
        exact mul_comm _ _
      · simp only [mul_right, right_inl, one_mul, mul_one]
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨b, hb, rfl⟩
  exact hnormal.comap rightHom

theorem scalar_class (u : Eˣ) (hu : u ∉ B) : classSize (inl u : H) = 3 := by
  rw [classSize_inl_eq_index]
  have hA : Nat.card A = 3 :=
    (IsGalois.card_aut_eq_finrank k E).trans (GaloisField.finrank 5 (by decide))
  have hd := (complementCentralizer (unitAction k E) u).index_dvd_card
  rw [hA] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
  · have hf : frob ∈ complementCentralizer (unitAction k E) u :=
      (Subgroup.index_eq_one.mp h).symm ▸ Subgroup.mem_top _
    have hfixed := (mem_complementCentralizer_iff _ _ _).mp hf
    exact (hu ((mem_B u).mpr ((fixed_frob _).mp (congrArg Units.val hfixed)))).elim
  · exact h

/-- In H the centralizer of such a scalar is the whole scalar group. -/
theorem scalar_centralizer (u : Eˣ) (hu : u ∉ B) :
    Subgroup.centralizer ({inl u} : Set H) = (inl : Eˣ →* H).range := by
  have hA : Nat.card A = 3 :=
    (IsGalois.card_aut_eq_finrank k E).trans (GaloisField.finrank 5 (by decide))
  have hi := scalar_class u hu
  rw [classSize_inl_eq_index] at hi
  have hc := (complementCentralizer (unitAction k E) u).index_mul_card
  rw [hi, hA] at hc
  have hbot : complementCentralizer (unitAction k E) u = ⊥ :=
    Subgroup.card_eq_one.mp (by omega)
  rw [centralizer_inl_eq_comap, hbot, MonoidHom.comap_bot, range_inl_eq_ker_rightHom]

theorem three_dvd_of_scalar (g : G) (u : Eˣ) (hu : u ∉ B)
    (hg : g.right = inl u) : 3 ∣ classSize g := by
  have h := classSize_map_dvd (rightHom : G →* H) rightHom_surjective g
  change classSize g.right ∣ classSize g at h
  rwa [hg, scalar_class u hu] at h

/-- Every class on the same coset of K carries the missing prime. -/
theorem three_dvd_on_coset (u : Eˣ) (hu : u ∉ B) (g : G)
    (hg : (inr (inl u : H) : G)⁻¹ * g ∈ K) : 3 ∣ classSize g := by
  change rightHom ((inr (inl u : H) : G)⁻¹ * g) ∈ B.map (inl : Eˣ →* H) at hg
  rw [map_mul, map_inv] at hg
  obtain ⟨b, hb, he⟩ := hg
  change (inl b : H) = (inl u)⁻¹ * g.right at he
  have hub : u * b ∉ B := by
    intro hh
    exact hu (by simpa using B.mul_mem hh (B.inv_mem hb))
  apply three_dvd_of_scalar g (u * b) hub
  rw [map_mul, he, mul_inv_cancel_left]

/-- A nonidentity element of any subgroup of order 31 gives such a coset. -/
theorem example43_coset (U : Subgroup Eˣ) (hU : Nat.card U = 31)
    (u : Eˣ) (hu : u ∈ U) (hne : u ≠ 1) :
    ∀ g : G, (inr (inl u : H) : G)⁻¹ * g ∈ K → 3 ∣ classSize g := by
  apply three_dvd_on_coset u
  intro hb
  have hd : Nat.card B ∣ Nat.card kˣ :=
    Subgroup.card_range_dvd (Units.map (algebraMap k E).toMonoidHom)
  have hcard : Nat.card kˣ = 4 := by rw [Nat.card_units, Nat.card_zmod]
  rw [hcard] at hd
  have h31 := U.orderOf_dvd_natCard hu
  rw [hU] at h31
  exact hne (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 31 4) h31
      ((B.orderOf_dvd_natCard hb).trans hd)))

/-- The example supplies a nonidentity scalar of order 31 and the asserted
coset, with no additional hypotheses on the field or the group action. -/
theorem exists_example43_coset :
    K.Normal ∧ ∃ u : Eˣ, orderOf u = 31 ∧
      ∀ g : G, (inr (inl u : H) : G)⁻¹ * g ∈ K → 3 ∣ classSize g := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hd : 31 ∣ Nat.card Eˣ := by rw [Nat.card_units, card_E]; decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 31 hd
  have hne : u ≠ 1 := fun h => by rw [h, orderOf_one] at hu; contradiction
  exact ⟨K_normal, u, hu, example43_coset (Subgroup.zpowers u)
    ((Nat.card_zpowers u).trans hu) u (Subgroup.mem_zpowers u) hne⟩

end Huppert.Example43
end
