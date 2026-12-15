import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic

/-!
# Simultaneous affine residue selection

The finite Chinese remainder theorem supplies one natural number realizing
all coordinates for pairwise coprime nonzero moduli.  Inverting each unit
multiplier gives the corresponding simultaneous assertion after independent
affine changes of coordinates.  The construction uses the general Chinese
remainder theorem and does not enumerate natural numbers or residue classes.
-/

namespace Huppert.SimultaneousResidues

variable {ι : Type*} [Fintype ι]

/-- A finite collection of residues has a simultaneous natural representative
smaller than the product of the pairwise coprime nonzero moduli. -/
theorem exists_nat_cast_eq_lt (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (target : (i : ι) → ZMod (m i)) :
    ∃ n : ℕ, n < ∏ i, m i ∧ ∀ i, (n : ZMod (m i)) = target i := by
  classical
  let a : ι → ℕ := fun i => (target i).val
  have hm' : ∀ i ∈ (Finset.univ : Finset ι), m i ≠ 0 := fun i _ => hm i
  have hc' : Set.Pairwise (↑(Finset.univ : Finset ι) : Set ι)
      (fun i j => Nat.Coprime (m i) (m j)) := by
    intro i _ j _ hij
    exact hc hij
  let n := Nat.chineseRemainderOfFinset a m Finset.univ hm' hc'
  refine ⟨(n : ℕ), ?_, ?_⟩
  · exact Nat.chineseRemainderOfFinset_lt_prod a m hm' hc'
  · intro i
    letI : NeZero (m i) := ⟨hm i⟩
    have hn := n.property i (Finset.mem_univ i)
    have heq : ((n : ℕ) : ZMod (m i)) = ((target i).val : ZMod (m i)) :=
      (ZMod.natCast_eq_natCast_iff (n : ℕ) (a i) (m i)).mpr hn
    exact heq.trans (ZMod.natCast_zmod_val (target i))

/-- Unbounded form of simultaneous residue selection. -/
theorem exists_nat_cast_eq (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (target : (i : ι) → ZMod (m i)) :
    ∃ n : ℕ, ∀ i, (n : ZMod (m i)) = target i := by
  obtain ⟨n, _, hn⟩ := exists_nat_cast_eq_lt m hm hc target
  exact ⟨n, hn⟩

/-- Unit affine coordinate changes preserve simultaneous selection, with the
same product bound for a chosen natural representative. -/
theorem exists_nat_affine_eq_lt (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ n : ℕ, n < ∏ i, m i ∧
      ∀ i, (a i : ZMod (m i)) * (n : ZMod (m i)) + b i = target i := by
  obtain ⟨n, hnlt, hn⟩ := exists_nat_cast_eq_lt m hm hc
    (fun i => (a i).inv * (target i - b i))
  refine ⟨n, hnlt, ?_⟩
  intro i
  rw [hn i, ← mul_assoc, (a i).val_inv, one_mul, sub_add_cancel]

/-- One natural number satisfies every prescribed unit affine residue
condition for pairwise coprime nonzero moduli. -/
theorem exists_nat_affine_eq (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ n : ℕ, ∀ i, (a i : ZMod (m i)) * (n : ZMod (m i)) + b i = target i := by
  obtain ⟨n, _, hn⟩ := exists_nat_affine_eq_lt m hm hc a b target
  exact ⟨n, hn⟩

/-- Integer form of simultaneous affine residue selection. -/
theorem exists_int_affine_eq (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    (hc : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (a : (i : ι) → (ZMod (m i))ˣ)
    (b target : (i : ι) → ZMod (m i)) :
    ∃ n : ℤ, ∀ i, (a i : ZMod (m i)) * (n : ZMod (m i)) + b i = target i := by
  obtain ⟨n, hn⟩ := exists_nat_affine_eq m hm hc a b target
  refine ⟨(n : ℤ), ?_⟩
  intro i
  simpa only [Int.cast_natCast] using hn i

end Huppert.SimultaneousResidues
