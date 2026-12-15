import Mathlib.FieldTheory.Finite.GaloisField
import Huppert.SemilinearAction
import Huppert.GroupDefinitions

/-!
# Section 2. A subgroup orbit need not divide the whole class size

Write the affine semilinear group with the two complements grouped together,
so that its elements are translations followed by a scalar and a field
automorphism. Conjugating a translation only sees the latter two factors.
-/

noncomputable section
namespace Huppert.ExampleF8

open SemilinearAction SemidirectProduct

abbrev K := ZMod 2
abbrev E := GaloisField 2 3
abbrev A := E ≃ₐ[K] E
abbrev H := GroupModel K E

theorem card_E : Nat.card E = 8 := GaloisField.card 2 3 (by decide)

theorem galois_orbit (v : E) (hv : v ≠ 0) (hv' : v ≠ 1) :
    (MulAction.orbit A v).ncard = 3 := by
  have hc : Nat.card A = 3 :=
    (IsGalois.card_aut_eq_finrank K E).trans (GaloisField.finrank 2 (by decide))
  rw [← MulAction.index_stabilizer]
  have hd := (MulAction.stabilizer A v).index_dvd_card
  rw [hc] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
  · have hf : FiniteField.frobeniusAlgEquivOfAlgebraic K E ∈ MulAction.stabilizer A v :=
      (Subgroup.index_eq_one.mp h).symm ▸ Subgroup.mem_top _
    change FiniteField.frobeniusAlgEquivOfAlgebraic K E v = v at hf
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hf
    have hsq : v ^ 2 = v := by simpa [K, ZMod.card] using hf
    exact (hv' (mul_left_cancel₀ hv (show v * v = v * 1 by rw [← sq, hsq, mul_one]))).elim
  · exact h

def action : H →* MulAut (Multiplicative E) where
  toFun g := AddEquiv.toMultiplicative (linearAction K E g).toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

abbrev G := Multiplicative E ⋊[action] H

def tr (v : E) : G := inl (Multiplicative.ofAdd v)

theorem tr_injective : Function.Injective tr := by
  intro u v h
  exact congrArg Multiplicative.toAdd (inl_injective h)

theorem conj_tr (g : G) (v : E) :
    g * tr v * g⁻¹ = tr (linearAction K E g.right v) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply SemidirectProduct.ext
  · change g.left * action g.right (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (linearAction K E g.right v) * action 1 g.left
    rw [map_one, MulAut.one_apply, mul_comm]
    rfl
  · change g.right * 1 = 1 * g.right
    rw [one_mul, mul_one]

/-- Field automorphisms form a genuine subgroup of the same affine group. -/
def embed : A →* G := inr.comp (inr : A →* H)

theorem embed_injective : Function.Injective embed :=
  inr_injective.comp inr_injective

theorem subgroup_orbit (v : E) (hv : v ≠ 0) (hv' : v ≠ 1) :
    (Set.range (fun s : A => embed s * tr v * (embed s)⁻¹)).ncard = 3 := by
  have heq : Set.range (fun s : A => embed s * tr v * (embed s)⁻¹) =
      tr '' MulAction.orbit A v := by
    have h (s : A) : embed s * tr v * (embed s)⁻¹ = tr (s • v) := by
      rw [conj_tr, linearAction_apply]
      change tr (1 * s v) = tr (s v)
      rw [one_mul]
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s • v, ⟨s,rfl⟩, (h s).symm⟩
    · rintro ⟨_, ⟨s,rfl⟩, rfl⟩
      exact ⟨s,h s⟩
  rw [heq, Set.ncard_image_of_injective _ tr_injective, galois_orbit v hv hv']

theorem class_size (v : E) (hv : v ≠ 0) : classSize (tr v) = 7 := by
  have hc : MulAction.orbit (ConjAct G) (tr v) = tr '' ({0} : Set E)ᶜ := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      dsimp only
      rw [ConjAct.smul_def, conj_tr]
      exact ⟨_, (linearAction K E _).map_ne_zero_iff.mpr hv, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      change y ≠ 0 at hy
      let a : Eˣ := Units.mk0 (y / v) (div_ne_zero hy hv)
      let g : G := inr (⟨a,1⟩ : H)
      refine ⟨ConjAct.toConjAct g, ?_⟩
      dsimp only
      rw [ConjAct.toConjAct_smul, conj_tr]
      exact congrArg tr (div_mul_cancel₀ y hv)
  rw [classSize_eq_orbit_ncard, hc, Set.ncard_image_of_injective _ tr_injective,
    Set.ncard_compl, Set.ncard_singleton, card_E]

theorem counterexample : ∃ v : E, v ≠ 0 ∧ v ≠ 1 ∧
    (MulAction.orbit A v).ncard = 3 ∧ classSize (tr v) = 7 ∧
    ¬ (MulAction.orbit A v).ncard ∣ classSize (tr v) := by
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (s := ({0,1} : Set E)ᶜ) (by
    rw [Set.ncard_compl, card_E, Set.ncard_pair zero_ne_one]; decide)
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  have ha := galois_orbit v hv.1 hv.2
  have hg := class_size v hv.1
  exact ⟨v,hv.1,hv.2,ha,hg,by rw [ha,hg]; decide⟩

end Huppert.ExampleF8
end
