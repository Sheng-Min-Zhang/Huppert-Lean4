import Huppert.AffineSemidirectNormalGeneration
import Huppert.ProductSurjectivity

/-!
# The product epimorphism in Lemma 4.1 (1)

Factors have the actual form C_ell semidirect C_(q^a), with a faithful
action. Their orders, cross-prime avoidance, and Sylow normal generation
are all proved before applying the subdirect-product theorem. In
particular no `havoid` or `hgenerate` premise remains in the final theorem.
-/

namespace Huppert.ProductFrobenius

/-- A concrete cyclic-by-cyclic Frobenius factor. -/
abbrev Factor (ell q a : ℕ)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))) :=
  Multiplicative (ZMod ell) ⋊[phi] Multiplicative (ZMod (q ^ a))

theorem factor_card {ell q a : ℕ}
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))) :
    Nat.card (Factor ell q a phi) = ell * q ^ a := by
  rw [SemidirectProduct.card]
  change Nat.card (ZMod ell) * Nat.card (ZMod (q ^ a)) = ell * q ^ a
  rw [Nat.card_zmod, Nat.card_zmod]

theorem factor_finite {ell q a : ℕ} (hell : ell.Prime) (hq : q.Prime)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))) :
    Finite (Factor ell q a phi) :=
  Nat.finite_of_card_ne_zero (by
    rw [factor_card]
    exact Nat.mul_ne_zero hell.ne_zero (pow_ne_zero _ hq.ne_zero))

/-- Faithfulness and the nontrivial q-group complement prove the required
normal generation for every Sylow q subgroup of the factor. -/
theorem factor_sylow_normalClosure {ell q a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (ha : 0 < a)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell)))
    (hfaithful : Function.Injective phi) (P : Sylow q (Factor ell q a phi)) :
    Subgroup.normalClosure (P.toSubgroup : Set (Factor ell q a phi)) = ⊤ := by
  letI : Fact ell.Prime := ⟨hell⟩
  letI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod (q ^ a))) = q ^ a := by
    change Nat.card (ZMod (q ^ a)) = q ^ a
    exact Nat.card_zmod _
  letI : Nontrivial (Multiplicative (ZMod (q ^ a))) :=
    Finite.one_lt_card_iff_nontrivial.mp
      (hcard.symm ▸ one_lt_pow₀ hq.one_lt (ne_of_gt ha))
  apply AffineSemidirect.sylow_normalClosure_eq_top phi hfaithful
  · change (Nat.card (ZMod ell)).Prime
    simpa only [Nat.card_zmod] using hell
  · exact hq
  · exact IsPGroup.of_card hcard

/-- The precise arithmetic exclusion needed for another coordinate. The
primes ell may repeat; only the q's are required to be distinct. -/
theorem not_dvd_factor_card {ell q r a : ℕ} (hell : ell.Prime)
    (hq : q.Prime) (hr : r.Prime) (hellne : ell ≠ r) (hqr : q ≠ r)
    (phi : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ell))) :
    ¬ r ∣ Nat.card (Factor ell q a phi) := by
  rw [factor_card]
  apply hr.not_dvd_mul
  · intro h
    exact hellne ((Nat.prime_dvd_prime_iff_eq hr hell).mp h).symm
  · intro h
    exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)).symm

/-- Lemma 4.1 (1), including the empty index type. This theorem
has only the manuscript's prime, positivity, faithfulness, and factor
epimorphism hypotheses. -/
theorem product_epimorphism_surjective {ι H : Type*} [Finite ι] [Group H] [Finite H]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i) (hq_injective : Function.Injective q)
    (hell_avoid : ∀ i j, ell i ≠ q j)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (psi : ∀ i, H →* Factor (ell i) (q i) (a i) (phi i))
    (hsurjective : ∀ i, Function.Surjective (psi i)) :
    Function.Surjective (MonoidHom.pi psi) := by
  classical
  letI : ∀ i, Finite (Factor (ell i) (q i) (a i) (phi i)) :=
    fun i => factor_finite (hell i) (hq i) (phi i)
  apply ProductSurjectivity.surjective_of_sylow_normal_generators q hq psi hsurjective
  · intro i j hji
    exact not_dvd_factor_card (hell j) (hq j) (hq i) (hell_avoid j i)
      (fun heq => hji (hq_injective heq)) (phi j)
  · intro i P
    exact factor_sylow_normalClosure (hell i) (hq i) (ha i) (phi i) (hfaithful i) P

end Huppert.ProductFrobenius
