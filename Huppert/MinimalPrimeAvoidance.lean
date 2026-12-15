import Huppert.MinimalCenter
import Huppert.MinimalNormalPrime
import Huppert.SolvableSocle

/-!
# Prime exclusion for the abelian normal factor

In a finite centerless group, a prime outside the derived-subgroup order
cannot divide an abelian normal subgroup.  Its prime-torsion subgroup would
otherwise be a nontrivial normal prime-power subgroup, hence central.
This applies directly to the whole socle of the selected minimal quotient.
-/

namespace Huppert

variable {G : Type*} [Group G] [Finite G] {q : ℕ}

/-- The order of an abelian normal subgroup of a centerless finite group
has no prime divisor outside the derived-subgroup order. -/
theorem not_dvd_card_abelian_normal_of_center_eq_bot
    (V : Subgroup G) [V.Normal] [IsMulCommutative V]
    (hcenter : Subgroup.center G = ⊥) (hq : q.Prime)
    (hnot : q ∉ derivedPrimes G) : ¬ q ∣ Nat.card V := by
  intro hdiv
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := V) q hdiv
  have hvne : v ≠ 1 := by
    intro heq
    rw [heq, orderOf_one] at hv
    exact hq.ne_one hv.symm
  have hvpow : v ^ q = 1 := by
    rw [← hv]
    exact pow_orderOf_eq_one v
  let T : Subgroup G := MinimalNormalPrime.exponentSubgroup V q
  letI : T.Normal := MinimalNormalPrime.exponentSubgroup_normal V q
  have hT : IsPGroup q T := by
    intro t
    refine ⟨1, ?_⟩
    apply Subtype.ext
    change (t : G) ^ (q ^ 1) = 1
    simpa only [pow_one] using t.property.2
  have hcentral : T ≤ Subgroup.center G :=
    normal_pSubgroup_le_center_of_not_mem_derivedPrimes hq T hT hnot
  have hvT : (v : G) ∈ T := ⟨v.property, congrArg Subtype.val hvpow⟩
  have hvbot : (v : G) ∈ (⊥ : Subgroup G) := hcenter ▸ hcentral hvT
  exact hvne (Subtype.ext (Subgroup.mem_bot.mp hvbot))

end Huppert

namespace Huppert.MinimalStructure

variable {G : Type*} [Group G] [Fintype G] {q : ℕ}

/-- Every abelian normal subgroup of the selected minimal quotient has
order prime to every prescribed prime. -/
theorem not_dvd_card_abelian_normal_in_minimal_quotient
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (V : Subgroup (G ⧸ N.subgroup)) [V.Normal] [IsMulCommutative V]
    (hq : q.Prime) (hqtau : q ∈ tau) : ¬ q ∣ Nat.card V := by
  apply not_dvd_card_abelian_normal_of_center_eq_bot V (center_eq_bot hN hdis) hq
  exact fun h => Finset.disjoint_left.mp
    (MinimalQuotient.disjoint_derivedPrimes tau N hdis) hqtau h

/-- The actual socle of the selected solvable minimal quotient avoids all
prescribed primes. This proves the whole-factor prime exclusion directly. -/
theorem not_dvd_card_socle [IsSolvable G]
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (hq : q.Prime) (hqtau : q ∈ tau) :
    ¬ q ∣ Nat.card (socle (G ⧸ N.subgroup)) :=
  not_dvd_card_abelian_normal_in_minimal_quotient hN hdis
    (socle (G ⧸ N.subgroup)) hq hqtau

/-- In particular every actual minimal normal factor avoids the prescribed
primes, without assuming a prime-power description as extra data. -/
theorem not_dvd_card_minimal_normal [IsSolvable G]
    {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (hN : MinimalQuotient.IsMinimal tau N)
    (hdis : Disjoint tau (derivedPrimes G))
    (D : Subgroup (G ⧸ N.subgroup)) (hD : IsMinimalNormal D)
    (hq : q.Prime) (hqtau : q ∈ tau) : ¬ q ∣ Nat.card D := by
  letI : D.Normal := hD.normal
  letI : IsMulCommutative D := hD.isMulCommutative
  exact not_dvd_card_abelian_normal_in_minimal_quotient hN hdis D hq hqtau

end Huppert.MinimalStructure
