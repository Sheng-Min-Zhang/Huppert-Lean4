import Huppert.ProductFrobeniusComplements
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Cyclicity of the canonical product complement

The tuple of additive ones has order the least common multiple of the
prime-power factor orders. Pairwise distinct primes make this the product,
equal to the group order. Thus it generates the whole complement, including
the empty-product case.
-/

namespace Huppert.ProductFrobenius

open scoped BigOperators

def canonicalComplementGenerator {ι : Type*} (q a : ι → ℕ) :
    ∀ i, Multiplicative (ZMod (q i ^ a i)) :=
  fun _ => Multiplicative.ofAdd 1

theorem canonicalComplementGenerator_order {ι : Type*} [Fintype ι]
    (q a : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqin : Function.Injective q) :
    orderOf (canonicalComplementGenerator q a) = ∏ i, q i ^ a i := by
  classical
  rw [Pi.orderOf]
  have hcoord (i : ι) : orderOf (canonicalComplementGenerator q a i) = q i ^ a i := by
    change orderOf (Multiplicative.ofAdd (1 : ZMod (q i ^ a i))) = q i ^ a i
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  calc
    Finset.univ.lcm (fun i => orderOf (canonicalComplementGenerator q a i)) =
        Finset.univ.lcm (fun i => q i ^ a i) :=
      Finset.lcm_congr rfl (fun i _ => hcoord i)
    _ = ∏ i, q i ^ a i := by
      apply Finset.lcm_eq_prod
      intro i _ j _ hij
      exact ((Nat.coprime_primes (hq i) (hq j)).mpr
        (fun heq => hij (hqin heq))).pow (a i) (a j)

theorem canonicalComplementGenerator_generates {ι : Type*} [Fintype ι]
    (q a : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqin : Function.Injective q) :
    Subgroup.zpowers (canonicalComplementGenerator q a) = ⊤ := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, canonicalComplementGenerator_order q a hq hqin, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact (Nat.card_zmod (q i ^ a i)).symm

theorem complement_isCyclic {ι : Type*} [Fintype ι]
    (q a : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqin : Function.Injective q) :
    IsCyclic (∀ i, Multiplicative (ZMod (q i ^ a i))) := by
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨canonicalComplementGenerator q a, canonicalComplementGenerator_generates q a hq hqin⟩

/-- A generator of a product of nontrivial groups has nonidentity entries.
This uses generation itself, without choosing any residue representatives. -/
theorem generator_coordinate_ne_one {ι : Type*} {K : ι → Type*}
    [∀ i, Group (K i)] [∀ i, Nontrivial (K i)]
    (b : ∀ i, K i) (hb : Subgroup.zpowers b = ⊤) (i : ι) : b i ≠ 1 := by
  classical
  intro hbi
  obtain ⟨k, hk⟩ := exists_ne (1 : K i)
  have hx : Pi.mulSingle i k ∈ Subgroup.zpowers b := by rw [hb]; trivial
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
  have heq := congrFun hz i
  have hone : (1 : K i) = k := by simpa [hbi] using heq
  exact hk hone.symm

/-- Any generator of the canonical complement has the manuscript's
class-size formula. Cyclicity above guarantees such generators exist. -/
theorem canonical_generator_classSize {ι : Type*} [Fintype ι]
    (ell q a : ι → ℕ) (hell : ∀ i, (ell i).Prime) (hq : ∀ i, (q i).Prime)
    (ha : ∀ i, 0 < a i)
    (phi : ∀ i, Multiplicative (ZMod (q i ^ a i)) →*
      MulAut (Multiplicative (ZMod (ell i))))
    (hfaithful : ∀ i, Function.Injective (phi i))
    (b : ∀ i, Multiplicative (ZMod (q i ^ a i)))
    (hb : Subgroup.zpowers b = ⊤) :
    classSize (productInr phi b) = ∏ i, ell i := by
  letI : ∀ i, NeZero (q i ^ a i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  letI : ∀ i, Nontrivial (Multiplicative (ZMod (q i ^ a i))) := fun i =>
    Finite.one_lt_card_iff_nontrivial.mp (by
      change 1 < Nat.card (ZMod (q i ^ a i))
      rw [Nat.card_zmod]
      exact one_lt_pow₀ (hq i).one_lt (ne_of_gt (ha i)))
  exact (complement_vector_classSize ell q a hell hq phi hfaithful b
    (generator_coordinate_ne_one b hb)).1

end Huppert.ProductFrobenius
