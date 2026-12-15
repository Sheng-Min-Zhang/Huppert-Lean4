import Huppert.InvariantSylowContaining

/-!
# Ambient invariant Sylow subgroups containing centralized p-subgroups

This is the group-theoretic interface needed after choosing a Sylow
p-subgroup of C_N(Q). The p-subgroup is included in N and centralized by Q;
the resulting Sylow subgroup of N contains it and is normalized by Q in G.
-/

namespace Huppert

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p q : ℕ}

/-- A p-subgroup of a normal q'-subgroup centralized by an ambient q-group
is contained in a Sylow p-subgroup normalized by that q-group. -/
theorem exists_normalized_sylow_containing_centralized_pSubgroup
    (hp : p.Prime) (hq : q.Prime) (N Q : Subgroup G) [N.Normal]
    (hQ : IsPGroup q Q) (hnot : ¬ q ∣ Nat.card N)
    (P0 : Subgroup N) (hP0 : IsPGroup p P0)
    (hcentral : Q ≤ Subgroup.centralizer (P0.map N.subtype : Set G)) :
    ∃ P : Sylow p N, P0 ≤ P.toSubgroup ∧
      Q ≤ Subgroup.normalizer (P.toSubgroup.map N.subtype : Set G) := by
  let phi : Q →* MulAut N := (MulAut.conjNormal (H := N)).comp Q.subtype
  letI : MulDistribMulAction Q N := MulDistribMulAction.compHom N phi
  have hP0inv : ∀ a : Q, a • P0 = P0 := by
    apply InvariantSylow.invariant_of_smul_mem P0
    intro a n hn
    have hcomm := Subgroup.mem_centralizer_iff.mp (hcentral a.property) (n : G)
      (Subgroup.mem_map_of_mem N.subtype hn)
    have hfixed : a • n = n := by
      apply Subtype.ext
      change (a : G) * (n : G) * (a : G)⁻¹ = (n : G)
      exact mul_inv_eq_iff_eq_mul.mpr hcomm.symm
    exact hfixed.symm ▸ hn
  obtain ⟨P, hP0P, hP⟩ := InvariantSylow.exists_invariant_sylow_containing
    hp hq hQ hnot P0 hP0 hP0inv
  refine ⟨P, hP0P, Subgroup.le_normalizer_iff.mpr ?_⟩
  intro a ha x hx
  obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
  have hPsub : ∀ b : Q, b • P.toSubgroup = P.toSubgroup :=
    fun b => congrArg Sylow.toSubgroup (hP b)
  have hnsmul : (⟨a, ha⟩ : Q) • n ∈ P.toSubgroup :=
    InvariantSylow.smul_mem_of_invariant P.toSubgroup hPsub (⟨a, ha⟩ : Q) hn
  have hmem := Subgroup.mem_map_of_mem N.subtype hnsmul
  change a * (n : G) * a⁻¹ ∈ P.toSubgroup.map N.subtype at hmem
  exact hmem

end Huppert
