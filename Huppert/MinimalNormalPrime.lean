import Huppert.MinimalNormal
import Huppert.PrimeExponentModule
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Prime.Basic

/-!
# Prime exponent of finite solvable minimal normal subgroups

Inside an abelian normal subgroup, the elements killed by a fixed power form
an actual normal subgroup of the ambient group.  Cauchy's theorem makes this
subgroup nontrivial for a prime dividing the subgroup order.  Minimal
normality therefore makes it the whole subgroup, proving prime exponent.
The corresponding group order is then a positive power of that prime.
-/

namespace Huppert.MinimalNormalPrime

variable {G : Type*} [Group G]

/-- The elements of an abelian subgroup whose m-th powers are one, viewed
as a subgroup of the ambient group. -/
def exponentSubgroup (N : Subgroup G) [IsMulCommutative N] (m : ℕ) : Subgroup G where
  carrier := {x | x ∈ N ∧ x ^ m = 1}
  one_mem' := ⟨N.one_mem, one_pow m⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨N.mul_mem ha.1 hb.1, ?_⟩
    have hab : Commute a b := (commute_iff_eq a b).mpr (setLike_mul_comm ha.1 hb.1)
    rw [hab.mul_pow, ha.2, hb.2, mul_one]
  inv_mem' := by
    intro a ha
    refine ⟨N.inv_mem ha.1, ?_⟩
    rw [inv_pow, ha.2, inv_one]

@[simp] theorem mem_exponentSubgroup (N : Subgroup G) [IsMulCommutative N]
    (m : ℕ) (x : G) : x ∈ exponentSubgroup N m ↔ x ∈ N ∧ x ^ m = 1 := Iff.rfl

/-- The power-killed subgroup of an abelian normal subgroup is normal in
the ambient group, since conjugation commutes with taking powers. -/
theorem exponentSubgroup_normal (N : Subgroup G) [N.Normal]
    [IsMulCommutative N] (m : ℕ) : (exponentSubgroup N m).Normal := by
  constructor
  intro x hx g
  refine ⟨(inferInstance : N.Normal).conj_mem x hx.1 g, ?_⟩
  change (MulAut.conj g x) ^ m = 1
  rw [← map_pow, hx.2, map_one]

/-- The power-killed subgroup is contained in the original subgroup. -/
theorem exponentSubgroup_le (N : Subgroup G) [IsMulCommutative N] (m : ℕ) :
    exponentSubgroup N m ≤ N := fun _ hx => hx.1

end Huppert.MinimalNormalPrime

namespace Huppert.IsMinimalNormal

open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] {N : Subgroup G}

/-- For an abelian minimal normal subgroup, any prime divisor of its order
annihilates every element. The exponent conclusion is proved using Cauchy. -/
theorem pow_eq_one_of_prime_dvd_card (hN : Huppert.IsMinimalNormal N)
    [IsMulCommutative N] {p : ℕ} (hp : p.Prime) (hpd : p ∣ Nat.card N) :
    ∀ n : N, n ^ p = 1 := by
  letI : N.Normal := hN.normal
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpd
  have hnne : n ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hn
    exact hp.ne_one hn.symm
  have hnpow : n ^ p = 1 := by
    rw [← hn]
    exact pow_orderOf_eq_one n
  let T : Subgroup G := MinimalNormalPrime.exponentSubgroup N p
  have hTnormal : T.Normal := MinimalNormalPrime.exponentSubgroup_normal N p
  have hTne : T ≠ ⊥ := by
    intro hTbot
    have hnmem : (n : G) ∈ T := ⟨n.property, congrArg Subtype.val hnpow⟩
    have hngone : (n : G) = 1 := Subgroup.mem_bot.mp (hTbot ▸ hnmem)
    exact hnne (Subtype.ext hngone)
  have hT : T = N :=
    (hN.eq_bot_or_eq T hTnormal (MinimalNormalPrime.exponentSubgroup_le N p)).resolve_left hTne
  intro x
  have hx : (x : G) ∈ T := by rw [hT]; exact x.property
  exact Subtype.ext hx.2

/-- Every minimal normal subgroup of a finite solvable group has prime
exponent. Its abelianness is supplied by the proved solvable-group theorem. -/
theorem exists_prime_exponent [IsSolvable G] (hN : Huppert.IsMinimalNormal N) :
    ∃ p : ℕ, p.Prime ∧ ∀ n : N, n ^ p = 1 := by
  letI : IsMulCommutative N := hN.isMulCommutative
  have hcard : Nat.card N ≠ 1 := fun h => hN.ne_bot (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcard
  exact ⟨p, hp, hN.pow_eq_one_of_prime_dvd_card hp hpd⟩

/-- The same subgroup has order p^d with d positive, for the prime p that
annihilates every element. -/
theorem exists_prime_exponent_and_card [IsSolvable G]
    (hN : Huppert.IsMinimalNormal N) :
    ∃ p : ℕ, p.Prime ∧ (∀ n : N, n ^ p = 1) ∧
      ∃ d : ℕ, 0 < d ∧ Nat.card N = p ^ d := by
  obtain ⟨p, hp, hpow⟩ := hN.exists_prime_exponent
  letI : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p N := fun n => ⟨1, by simpa only [pow_one] using hpow n⟩
  obtain ⟨d, hd⟩ := hP.exists_card_eq
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have hcard : Nat.card N = 1 := by simpa only [hd0, pow_zero] using hd
    exact hN.ne_bot (Subgroup.card_eq_one.mp hcard)
  exact ⟨p, hp, hpow, d, hdpos, hd⟩

/-- A chosen prime proved to annihilate the minimal normal subgroup. -/
noncomputable def elementaryPrime [IsSolvable G] (hN : Huppert.IsMinimalNormal N) : ℕ :=
  hN.exists_prime_exponent.choose

/-- The chosen elementary characteristic is a prime. -/
theorem elementaryPrime_prime [IsSolvable G] (hN : Huppert.IsMinimalNormal N) :
    hN.elementaryPrime.Prime :=
  hN.exists_prime_exponent.choose_spec.1

/-- Every element is killed by the chosen elementary characteristic. -/
theorem pow_elementaryPrime [IsSolvable G] (hN : Huppert.IsMinimalNormal N) (n : N) :
    n ^ hN.elementaryPrime = 1 :=
  hN.exists_prime_exponent.choose_spec.2 n

/-- The actual module on the additive type of the minimal normal subgroup.
Both commutativity and the annihilating prime used in its construction have
been proved above. Install the returned structure with `letI` when using it. -/
noncomputable abbrev elementaryModule [IsSolvable G] (hN : Huppert.IsMinimalNormal N) :
    letI : IsMulCommutative N := hN.isMulCommutative
    Module (ZMod hN.elementaryPrime) (Additive N) := by
  letI : IsMulCommutative N := hN.isMulCommutative
  exact Huppert.primeExponentModule hN.elementaryPrime hN.pow_elementaryPrime

end Huppert.IsMinimalNormal
