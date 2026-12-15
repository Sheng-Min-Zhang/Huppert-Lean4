import Huppert.SylowCriterion
import Huppert.CosetLemma
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# A normal Hall complement from derived-prime exclusion

In the abelianization, elements whose orders avoid the prescribed prime
set form a subgroup. Its full inverse image contains the derived subgroup.
Cauchy's theorem and Sylow containment prove that its order avoids exactly
the prescribed primes, while its index has no other prime divisors. No
general Hall conjugacy or enumeration theorem is used.
-/

namespace Huppert.NormalHallComplement

variable (A : Type*) [CommGroup A]

/-- In an abelian group, elements with orders avoiding the given finite
set of primes form an actual subgroup. -/
def avoidingSubgroup (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) : Subgroup A where
  carrier := {a | ∀ q ∈ tau, ¬ q ∣ orderOf a}
  one_mem' := by
    intro q hq
    simpa only [orderOf_one] using (hprime q hq).not_dvd_one
  mul_mem' := by
    intro a b ha hb q hq hdiv
    have hmul := hdiv.trans (Commute.all a b).orderOf_mul_dvd_mul_orderOf
    rcases (hprime q hq).dvd_mul.mp hmul with hqa | hqb
    · exact ha q hq hqa
    · exact hb q hq hqb
  inv_mem' := by
    intro a ha q hq
    simpa only [orderOf_inv] using ha q hq

end Huppert.NormalHallComplement

namespace Huppert

variable {G : Type*} [Group G]

/-- The full inverse image of the prime-avoiding subgroup in the actual
abelianization. Under derived-prime exclusion this is the normal Hall
complement required in the manuscript. -/
def normalHallSubgroup (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) : Subgroup G :=
  (NormalHallComplement.avoidingSubgroup (Abelianization G) tau hprime).comap Abelianization.of

instance normalHallSubgroup_normal (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) :
    (normalHallSubgroup (G := G) tau hprime).Normal := by
  unfold normalHallSubgroup
  infer_instance

/-- The constructed subgroup contains the entire derived subgroup. -/
theorem commutator_le_normalHallSubgroup (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) :
    commutator G ≤ normalHallSubgroup (G := G) tau hprime := by
  intro g hg
  have hone : Abelianization.of g = 1 := by
    rw [← Abelianization.ker_of G] at hg
    exact hg
  change Abelianization.of g ∈ NormalHallComplement.avoidingSubgroup (Abelianization G) tau hprime
  rw [hone]
  exact Subgroup.one_mem _

/-- The quotient by the constructed normal subgroup is abelian. -/
theorem normalHallSubgroup_quotient_isMulCommutative
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime) :
    IsMulCommutative (G ⧸ normalHallSubgroup (G := G) tau hprime) :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
    (commutator_le_normalHallSubgroup tau hprime)

/-- Every subgroup for a prime outside tau is contained in the constructed
subgroup, since the orders of its abelianization images are prime powers. -/
theorem pSubgroup_le_normalHallSubgroup
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    {r : ℕ} (hr : r.Prime) (hrnot : r ∉ tau)
    (P : Subgroup G) (hP : IsPGroup r P) : P ≤ normalHallSubgroup tau hprime := by
  intro g hg
  change ∀ q ∈ tau, ¬ q ∣ orderOf (Abelianization.of g)
  intro q hq hdiv
  obtain ⟨k, hk⟩ := hP ⟨g, hg⟩
  have hgpow : g ^ r ^ k = 1 := congrArg Subtype.val hk
  have himpow : Abelianization.of g ^ r ^ k = 1 := by
    rw [← map_pow, hgpow, map_one]
  have hqr : q = r := Nat.prime_eq_prime_of_dvd_pow (hprime q hq) hr
    (hdiv.trans (orderOf_dvd_of_pow_eq_one himpow))
  exact hrnot (hqr ▸ hq)

section Finite

variable [Finite G]

/-- Derived-prime exclusion ensures that the constructed subgroup itself
has no order divisor in the prescribed set of primes. -/
theorem not_dvd_card_normalHallSubgroup
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    (hdis : Disjoint tau (derivedPrimes G)) {q : ℕ} (hqtau : q ∈ tau) :
    ¬ q ∣ Nat.card (normalHallSubgroup (G := G) tau hprime) := by
  intro hdiv
  have hq := hprime q hqtau
  letI : Fact q.Prime := ⟨hq⟩
  let Y := normalHallSubgroup (G := G) tau hprime
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Y) q hdiv
  have hyavoid : ∀ r ∈ tau, ¬ r ∣ orderOf (Abelianization.of (y : G)) := y.property
  have himagedvd : orderOf (Abelianization.of (y : G)) ∣ q := by
    have h := orderOf_map_dvd ((Abelianization.of : G →* Abelianization G).comp Y.subtype) y
    change orderOf (Abelianization.of (y : G)) ∣ orderOf y at h
    rw [hy] at h
    exact h
  have himageorder : orderOf (Abelianization.of (y : G)) = 1 := by
    rcases (Nat.dvd_prime hq).mp himagedvd with hone | heq
    · exact hone
    · exact False.elim (hyavoid q hqtau (by simpa only [heq] using (dvd_rfl : q ∣ q)))
  have hyderived : (y : G) ∈ commutator G := by
    rw [← Abelianization.ker_of G]
    exact orderOf_eq_one_iff.mp himageorder
  let d : commutator G := ⟨(y : G), hyderived⟩
  have hdorder : orderOf d = q := by
    calc
      orderOf d = orderOf (d : G) :=
        (orderOf_injective (commutator G).subtype (commutator G).subtype_injective d).symm
      _ = orderOf y := orderOf_injective Y.subtype Y.subtype_injective y
      _ = q := hy
  have hqderived : q ∣ Nat.card (commutator G) := hdorder ▸ orderOf_dvd_natCard d
  apply Finset.disjoint_left.mp hdis hqtau
  exact (Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := commutator G)).ne').mpr
    ⟨hq, hqderived⟩

end Finite

section Fintype

variable [Fintype G]

/-- No prime outside tau divides the index of the constructed subgroup. -/
theorem prime_mem_of_dvd_normalHallSubgroup_index
    (tau : Finset ℕ) (hprime : ∀ q ∈ tau, q.Prime)
    {q : ℕ} (hq : q.Prime) (hdiv : q ∣ (normalHallSubgroup (G := G) tau hprime).index) :
    q ∈ tau := by
  classical
  by_contra hqnot
  let P : Sylow q G := Sylow.nonempty.some
  have hP : (P : Subgroup G) ≤ normalHallSubgroup tau hprime :=
    pSubgroup_le_normalHallSubgroup tau hprime hq hqnot (P : Subgroup G) P.isPGroup'
  exact ((not_dvd_index_iff_exists_sylow_le hq (normalHallSubgroup tau hprime)).mpr
    ⟨P, hP⟩) hdiv

end Fintype

end Huppert
