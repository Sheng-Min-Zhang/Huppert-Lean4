import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.PGroup

/-!
# Multipliers from the actual finite-field Galois group

The Frobenius automorphism generates the Galois group of finite fields.
Sending it to any element whose order divides the extension degree gives
a homomorphism with explicitly computed range and kernel. In the
prime-power case this homomorphism is injective on every subgroup of that
prime-power order and kills every subgroup of coprime order.
-/

namespace Huppert.FiniteFieldMultiplier

variable (K E : Type*) [Field K] [Fintype K] [Field E]
    [Algebra K E] [Finite E]

theorem mem_zpowers_frobenius (s : Gal(E/K)) :
    s ∈ Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic K E) := by
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).surjective s
  rw [← hn]
  exact Subgroup.npow_mem_zpowers _ _

variable {M : Type*} [Group M]

/-- The actual cyclic Galois homomorphism, specified on Frobenius. -/
noncomputable def multiplier (u : M) (hu : orderOf u ∣ Module.finrank K E) :
    Gal(E/K) →* M :=
  monoidHomOfForallMemZpowers (mem_zpowers_frobenius K E)
    (by simpa only [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] using hu)

@[simp]
theorem multiplier_frobenius (u : M) (hu : orderOf u ∣ Module.finrank K E) :
    multiplier K E u hu (FiniteField.frobeniusAlgEquivOfAlgebraic K E) = u :=
  monoidHomOfForallMemZpowers_apply_gen _ _

theorem multiplier_range (u : M) (hu : orderOf u ∣ Module.finrank K E) :
    (multiplier K E u hu).range = Subgroup.zpowers u := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_frobenius K E s)
    rw [← hn, map_zpow, multiplier_frobenius]
    exact Subgroup.zpow_mem_zpowers u n
  · intro hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact ⟨FiniteField.frobeniusAlgEquivOfAlgebraic K E ^ n, by
      rw [map_zpow, multiplier_frobenius]⟩

theorem multiplier_range_card (u : M) (hu : orderOf u ∣ Module.finrank K E) :
    Nat.card (multiplier K E u hu).range = orderOf u := by
  rw [multiplier_range, Nat.card_zpowers]

theorem galois_card : Nat.card Gal(E/K) = Module.finrank K E :=
  (orderOf_eq_card_of_forall_mem_zpowers (mem_zpowers_frobenius K E)).symm.trans
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K E)

theorem multiplier_kernel_card (u : M) (hu : orderOf u ∣ Module.finrank K E)
    {q v n0 : ℕ} (hq : q.Prime) (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf u = q ^ v) :
    Nat.card (multiplier K E u hu).ker = n0 := by
  have h := (multiplier K E u hu).ker.index_mul_card
  rw [Subgroup.index_ker, multiplier_range_card, horder, galois_card,
    hdegree] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos v) h

/-- Every subgroup of q-power order embeds in the multiplier image when
the discarded part of the Galois group has order prime to q. -/
theorem multiplier_injective_on_pgroup (u : M)
    (hu : orderOf u ∣ Module.finrank K E)
    {q v n0 : ℕ} (hq : q.Prime) (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf u = q ^ v) (hcop : q.Coprime n0)
    (P : Subgroup Gal(E/K)) (hP : IsPGroup q P) :
    Function.Injective ((multiplier K E u hu).comp P.subtype) := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hdis : Disjoint P (multiplier K E u hu).ker := by
    apply Subgroup.disjoint_of_coprime_natCard
    rw [hk, multiplier_kernel_card K E u hu hq hdegree horder]
    exact hcop.pow_left k
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  have hmem : (x : Gal(E/K)) ∈ P ⊓ (multiplier K E u hu).ker :=
    ⟨x.property, hx⟩
  rw [hdis.eq_bot, Subgroup.mem_bot] at hmem
  exact hmem

theorem multiplier_image_card_on_pgroup (u : M)
    (hu : orderOf u ∣ Module.finrank K E)
    {q v n0 : ℕ} (hq : q.Prime) (hdegree : Module.finrank K E = q ^ v * n0)
    (horder : orderOf u = q ^ v) (hcop : q.Coprime n0)
    (P : Subgroup Gal(E/K)) (hP : IsPGroup q P) :
    Nat.card (P.map (multiplier K E u hu)) = Nat.card P := by
  have he := MonoidHom.ofInjective
    (multiplier_injective_on_pgroup K E u hu hq hdegree horder hcop P hP)
  have hc := (Nat.card_congr he.toEquiv).symm
  simpa only [MonoidHom.range_comp, Subgroup.range_subtype] using hc

/-- Every subgroup of order coprime to q is killed by a multiplier whose
image has q-power order. -/
theorem coprime_subgroup_le_multiplier_kernel (u : M)
    (hu : orderOf u ∣ Module.finrank K E)
    {q v : ℕ} (horder : orderOf u = q ^ v)
    (J : Subgroup Gal(E/K)) (hcop : (Nat.card J).Coprime q) :
    J ≤ (multiplier K E u hu).ker := by
  apply (Subgroup.map_eq_bot_iff J).mp
  apply Subgroup.card_eq_one.mp
  apply Nat.eq_one_of_dvd_coprimes (hcop.pow_right v)
  · exact Subgroup.card_map_dvd J _
  · have hd := Subgroup.card_dvd_of_le (J.map_le_range (multiplier K E u hu))
    rwa [multiplier_range_card, horder] at hd

end Huppert.FiniteFieldMultiplier
