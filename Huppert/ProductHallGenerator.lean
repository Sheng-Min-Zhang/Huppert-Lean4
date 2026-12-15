import Huppert.HallImageLift

/-!
# Choosing and lifting a normal generator from an actual Hall image

The Frobenius-product theorem makes the image of an actual Hall subgroup
cyclic. Choosing its generator and lifting it produces an element with
the normal-generation and class-size properties needed for g0.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

section Product

variable {H ι : Type*} [Group H] [Fintype ι]

theorem exists_lifted_hall_image_normal_generator
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : H →* (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi)
    (A : Subgroup H) (hA : IsHallFor (Set.range q) A) :
    ∃ b : A,
      Subgroup.normalClosure ({psi (b : H)} :
        Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
      classSize (psi (b : H)) = ∏ i, ell i := by
  have hB := isHallFor_map_of_surjective (Set.range q) psi hpsi A hA
  obtain ⟨hcyc, hgens⟩ := hall_subgroup_and_generators ell q a hell hq ha hqin
    hell_avoid phi hfaithful (A.map psi) hB
  obtain ⟨b, c, hbc, hc⟩ := exists_lift_of_cyclic_subgroup_image psi A hcyc
  have hcon := hgens c hc
  rw [← hbc] at hcon
  exact ⟨b, hcon⟩

/-- Choose a Hall subgroup inside C and an element of it whose product
image normally generates the target. All existence statements are proved. -/
theorem exists_hall_le_and_lifted_normal_generator [Fintype H]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : H →* (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi)
    (C : Subgroup H)
    (hdis : Disjoint (Finset.univ.image q) (derivedPrimes C))
    (hC : ∀ i, ¬ q i ∣ C.index) :
    ∃ A : Subgroup H, A ≤ C ∧ IsHallFor (Set.range q) A ∧
      ∃ b : A,
        Subgroup.normalClosure ({psi (b : H)} :
          Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
        classSize (psi (b : H)) = ∏ i, ell i := by
  classical
  have hprime : ∀ p ∈ Finset.univ.image q, p.Prime := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hq i
  have hindex : ∀ p ∈ Finset.univ.image q, ¬ p ∣ C.index := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hC i
  obtain ⟨A, hAC, hA⟩ := exists_isHallFor_le_of_disjoint_derivedPrimes
    (Finset.univ.image q) hprime C hdis hindex
  have hset : (↑(Finset.univ.image q) : Set ℕ) = Set.range q := by
    ext p
    simp
  rw [hset] at hA
  exact ⟨A, hAC, hA, exists_lifted_hall_image_normal_generator
    ell q a hell hq ha hqin hell_avoid phi hfaithful psi hpsi A hA⟩

/-- In a concrete vector centralizer, the chosen Hall lift commutes with
w and has order coprime to w. The image remains a normal generator. -/
theorem exists_commuting_hall_normal_generator [Fintype H]
    {X : Type*} [Group X] (j : H →* X) (w : X)
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hqin : Function.Injective q)
    (hell_avoid : ∀ i k, ell i ≠ q k)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : H →* (∀ i, Factor (ell i) (q i) (a i) (phi i)))
    (hpsi : Function.Surjective psi)
    (hdis : Disjoint (Finset.univ.image q)
      (derivedPrimes ((Subgroup.centralizer ({w} : Set X)).comap j)))
    (hindex : ∀ i, ¬ q i ∣ ((Subgroup.centralizer ({w} : Set X)).comap j).index)
    (havoid : ∀ i, ¬ q i ∣ orderOf w) :
    ∃ b : H, Commute w (j b) ∧ (orderOf w).Coprime (orderOf (j b)) ∧
      Subgroup.normalClosure ({psi b} :
        Set (∀ i, Factor (ell i) (q i) (a i) (phi i))) = ⊤ ∧
      classSize (psi b) = ∏ i, ell i := by
  let C : Subgroup H := (Subgroup.centralizer ({w} : Set X)).comap j
  obtain ⟨A, hAC, hA, b, hbgen, hbclass⟩ := exists_hall_le_and_lifted_normal_generator
    ell q a hell hq ha hqin hell_avoid phi hfaithful psi hpsi C hdis hindex
  have hcomm : Commute w (j (b : H)) := by
    apply (commute_iff_eq _ _).mpr
    exact (Subgroup.mem_centralizer_singleton_iff.mp (hAC b.property)).symm
  have hcop := coprime_orderOf_image_of_isHallFor (Set.range q) A hA j b (orderOf w)
    (by rintro p ⟨i, rfl⟩; exact havoid i)
  exact ⟨(b : H), hcomm, hcop, hbgen, hbclass⟩

end Product

end Huppert.ProductFrobenius
