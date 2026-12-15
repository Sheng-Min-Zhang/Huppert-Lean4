import Huppert.CosetLemma
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Normal prime-power subgroups outside the derived primes

A prime-power subgroup has trivial intersection with the derived subgroup
when that prime does not divide the derived-subgroup order.  If the subgroup
is normal, its commutators with the whole group lie in this intersection;
consequently it is central.
-/

namespace Huppert

variable {G : Type*} [Group G] {q : ℕ}

/-- A q-subgroup meets the derived subgroup trivially when q does not divide
the derived-subgroup cardinality. -/
theorem pSubgroup_inf_commutator_eq_bot_of_not_dvd
    (hq : q.Prime) (R : Subgroup G) (hR : IsPGroup q R)
    (hnot : ¬ q ∣ Nat.card (commutator G)) : R ⊓ commutator G = ⊥ := by
  letI : Fact q.Prime := ⟨hq⟩
  have hinf : IsPGroup q ↥(R ⊓ commutator G) := hR.to_le inf_le_left
  have hcard : Nat.card ↥(R ⊓ commutator G) = 1 :=
    hinf.card_eq_or_dvd.resolve_right (fun h =>
      hnot (h.trans (Subgroup.card_dvd_of_le inf_le_right)))
  exact Subgroup.card_eq_one.mp hcard

/-- A normal q-subgroup is central if q does not divide the derived-subgroup
cardinality. No Sylow maximality assumption is needed. -/
theorem normal_pSubgroup_le_center_of_not_dvd_commutator
    (hq : q.Prime) (R : Subgroup G) [R.Normal] (hR : IsPGroup q R)
    (hnot : ¬ q ∣ Nat.card (commutator G)) : R ≤ Subgroup.center G := by
  have hinf := pSubgroup_inf_commutator_eq_bot_of_not_dvd hq R hR hnot
  have hcommR : ⁅R, (⊤ : Subgroup G)⁆ ≤ R :=
    Subgroup.commutator_le_left R ⊤
  have hcommD : ⁅R, (⊤ : Subgroup G)⁆ ≤ commutator G :=
    Subgroup.commutator_mono le_top le_top
  have hcomm : ⁅R, (⊤ : Subgroup G)⁆ = ⊥ := by
    apply le_bot_iff.mp
    calc
      ⁅R, (⊤ : Subgroup G)⁆ ≤ R ⊓ commutator G := le_inf hcommR hcommD
      _ = ⊥ := hinf
  have hcentral := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm
  simpa only [Subgroup.coe_top, Subgroup.centralizer_univ] using hcentral

/-- The same centrality conclusion expressed using the genuine finite set
of derived primes. -/
theorem normal_pSubgroup_le_center_of_not_mem_derivedPrimes [Finite G]
    (hq : q.Prime) (R : Subgroup G) [R.Normal] (hR : IsPGroup q R)
    (hnot : q ∉ derivedPrimes G) : R ≤ Subgroup.center G := by
  apply normal_pSubgroup_le_center_of_not_dvd_commutator hq R hR
  intro hdiv
  apply hnot
  exact (Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := commutator G)).ne').mpr
    ⟨hq, hdiv⟩

end Huppert
