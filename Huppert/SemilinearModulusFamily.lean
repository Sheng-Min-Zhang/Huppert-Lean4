import Huppert.SemilinearOddMultiplier
import Huppert.SimultaneousResidues

/-!
# One compatible family of the semilinear residue moduli

Each odd indexing prime divides the actual extension degree. The existing
arithmetic selection theorem supplies a modulus realizing its complete
prime-power part, and multiplicative orders prove that distinct indexing
primes give distinct coprime moduli. The color modulus may be any power of
the central prime. A two-power modulus is added only when its exponent is
zero or the central prime differs from two, exactly as in the manuscript.

The index type may be arbitrary for the selection; only the final CRT
assertion requires a Fintype. No finiteness assumption on tau is introduced.
-/

namespace Huppert.SemilinearModulusFamily

open scoped BigOperators

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] [Finite E]
  {ι : Type*} (q : ι → ℕ)

/-- The actual selected moduli retain the full extension-degree and
multiplicative-order data required by the local residue multipliers. -/
structure SelectedModuli where
  v : ι → ℕ
  n0 : ι → ℕ
  ell : ι → ℕ
  v_pos : ∀ i, 0 < v i
  degree_eq : ∀ i, Module.finrank K E = q i ^ v i * n0 i
  cofactor_coprime : ∀ i, (q i).Coprime (n0 i)
  ell_prime : ∀ i, (ell i).Prime
  ell_odd : ∀ i, Odd (ell i)
  q_lt_ell : ∀ i, q i < ell i
  order_eq : ∀ i, orderOf (Fintype.card K : ZMod (ell i)) = q i ^ v i
  ell_dvd_card_sub_one : ∀ i, ell i ∣ Nat.card E - 1
  ell_injective : Function.Injective ell
  pairwise_coprime : Pairwise fun i j => (ell i).Coprime (ell j)

/-- Select all moduli from the proved theorem for the actual finite fields.
No search through residue fields, groups or field elements is performed. -/
noncomputable def selectModuli (hq : ∀ i, (q i).Prime) (hodd : ∀ i, Odd (q i))
    (hinj : Function.Injective q) (hdegree : ∀ i, q i ∣ Module.finrank K E) :
    SelectedModuli K E q := by
  classical
  choose v n0 ell hv hdeg hcop hell hello hqlt horder hdiv using
    (fun i => SemilinearOddMultiplier.exists_modulus_of_odd_prime_dvd_degree K E
      (hq i) (hodd i) (hdegree i))
  refine ⟨v, n0, ell, hv, hdeg, hcop, hell, hello, hqlt, horder, hdiv, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    exact PrimeModuli.moduli_ne_of_primes_ne (hq i) (hq j) (hv i)
      (fun he => hne (hinj he)) (horder i) (horder j) hij
  · exact PrimeModuli.pairwise_coprime_moduli hq hell hv hinj horder

section Combining

variable {K E q}
omit [Finite E]

/-- Add one distinguished modulus to an indexed family. -/
def prependModulus (d : ℕ) (m : ι → ℕ) : Option ι → ℕ
  | none => d
  | some i => m i

theorem prepend_pairwise_coprime (d : ℕ) (m : ι → ℕ)
    (hpair : Pairwise fun i j => (m i).Coprime (m j))
    (hd : ∀ i, d.Coprime (m i)) :
    Pairwise fun i j => (prependModulus d m i).Coprime (prependModulus d m j) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some j => exact hd j
  | some i =>
    cases j with
    | none => exact (hd i).symm
    | some j => exact hpair (fun he => hij (congrArg some he))

namespace SelectedModuli

/-- The color modulus is the full b-primary modulus b^c; c = 1 is allowed. -/
def colorModuli (S : SelectedModuli K E q) (b c : ℕ) : Option ι → ℕ :=
  prependModulus (b ^ c) S.ell

/-- The optional two-power is represented by modulus 1 when k = 0. -/
def colorTwoModuli (S : SelectedModuli K E q) (b c k : ℕ) : Option (Option ι) → ℕ :=
  prependModulus (2 ^ k) (S.colorModuli b c)

theorem colorModuli_pairwise_coprime (S : SelectedModuli K E q)
    (b c : ℕ) (hb : b.Prime) (hne : ∀ i, S.ell i ≠ b) :
    Pairwise fun i j => (S.colorModuli b c i).Coprime (S.colorModuli b c j) := by
  apply prepend_pairwise_coprime _ _ S.pairwise_coprime
  intro i
  have hc : b.Coprime (S.ell i) :=
    (Nat.coprime_primes hb (S.ell_prime i)).mpr (Ne.symm (hne i))
  simpa only [pow_one] using hc.pow c 1

theorem colorTwoModuli_pairwise_coprime (S : SelectedModuli K E q)
    (b c k : ℕ) (hb : b.Prime) (hne : ∀ i, S.ell i ≠ b)
    (hallowed : k = 0 ∨ b ≠ 2) :
    Pairwise fun i j => (S.colorTwoModuli b c k i).Coprime (S.colorTwoModuli b c k j) := by
  apply prepend_pairwise_coprime _ _ (S.colorModuli_pairwise_coprime b c hb hne)
  intro i
  cases i with
  | none =>
    rcases hallowed with hk | hb2
    · simp only [colorModuli, prependModulus, hk, pow_zero]
      exact Nat.coprime_one_left _
    · exact ((Nat.coprime_primes Nat.prime_two hb).mpr (Ne.symm hb2)).pow k c
  | some i =>
    simpa only [colorModuli, prependModulus, pow_one] using
      (S.ell_odd i).coprime_two_left.pow k 1

theorem colorModuli_nonzero (S : SelectedModuli K E q)
    (b c : ℕ) (hb : b.Prime) : ∀ i, S.colorModuli b c i ≠ 0 := by
  intro i
  cases i with
  | none => exact pow_ne_zero _ hb.ne_zero
  | some i => exact (S.ell_prime i).ne_zero

theorem colorModuli_dvd (S : SelectedModuli K E q) (b c : ℕ)
    (hbdiv : b ^ c ∣ Nat.card E - 1) : ∀ i, S.colorModuli b c i ∣ Nat.card E - 1 := by
  intro i
  cases i with
  | none => exact hbdiv
  | some i => exact S.ell_dvd_card_sub_one i

theorem colorTwoModuli_nonzero (S : SelectedModuli K E q)
    (b c k : ℕ) (hb : b.Prime) : ∀ i, S.colorTwoModuli b c k i ≠ 0 := by
  intro i
  cases i with
  | none => exact pow_ne_zero _ (by decide)
  | some i => exact S.colorModuli_nonzero b c hb i

theorem colorTwoModuli_dvd (S : SelectedModuli K E q) (b c k : ℕ)
    (hbdiv : b ^ c ∣ Nat.card E - 1) (h2div : 2 ^ k ∣ Nat.card E - 1) :
    ∀ i, S.colorTwoModuli b c k i ∣ Nat.card E - 1 := by
  intro i
  cases i with
  | none => exact h2div
  | some i => exact S.colorModuli_dvd b c hbdiv i

/-- These are exactly the three arithmetic premises of the already
proved CRT on actual transported block coordinates. -/
theorem colorTwoModuli_properties (S : SelectedModuli K E q)
    (b c k : ℕ) (hb : b.Prime) (hne : ∀ i, S.ell i ≠ b)
    (hallowed : k = 0 ∨ b ≠ 2)
    (hbdiv : b ^ c ∣ Nat.card E - 1) (h2div : 2 ^ k ∣ Nat.card E - 1) :
    (∀ i, S.colorTwoModuli b c k i ≠ 0) ∧
    (∀ i, S.colorTwoModuli b c k i ∣ Nat.card E - 1) ∧
    Pairwise (fun i j => (S.colorTwoModuli b c k i).Coprime (S.colorTwoModuli b c k j)) :=
  ⟨S.colorTwoModuli_nonzero b c k hb, S.colorTwoModuli_dvd b c k hbdiv h2div,
    S.colorTwoModuli_pairwise_coprime b c k hb hne hallowed⟩

/-- A direct CRT consequence for any finite chosen index type. The
upstream set tau need not be finite. -/
theorem exists_simultaneous_color_two_residues [Fintype ι]
    (S : SelectedModuli K E q) (b c k : ℕ) (hb : b.Prime)
    (hne : ∀ i, S.ell i ≠ b) (hallowed : k = 0 ∨ b ≠ 2)
    (target : (i : Option (Option ι)) → ZMod (S.colorTwoModuli b c k i)) :
    ∃ n : ℕ, n < ∏ i, S.colorTwoModuli b c k i ∧
      ∀ i, (n : ZMod (S.colorTwoModuli b c k i)) = target i :=
  SimultaneousResidues.exists_nat_cast_eq_lt (S.colorTwoModuli b c k)
    (S.colorTwoModuli_nonzero b c k hb)
    (S.colorTwoModuli_pairwise_coprime b c k hb hne hallowed) target

end SelectedModuli

end Combining

end Huppert.SemilinearModulusFamily
