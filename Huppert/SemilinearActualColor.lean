import Huppert.SemilinearOrbitResidues
import Huppert.SemilinearColorKernel
import Huppert.PrimeOrderBlocks

/-!
# Actual prime-residue color labels from a central prime-order element

The modulus is the central prime itself. Every block carries the genuine
transported model. The local prime-to-b stabilizer fixes its residue by
the checked affine b-group argument, so no local invariance hypothesis
is added when constructing the orbit labels used for coloring.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Fintype k] [Group H] [Finite H]
  [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} (S : System rho)
variable (E : Type*) [Field E] [Algebra k E] [Finite E] (B0 : S.blocks)
variable (base : Model k E (blockRepresentation rho (B0 : Submodule k W)))

omit [Fintype k] [Finite E] in
include base in
/-- The actual central scalar supplies the prime modulus in the true
model field. Prime-order block preservation is proved internally. -/
theorem System.central_prime_dvd_model_field
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0) : b ∣ Nat.card E - 1 := by
  let zB : stabilizer rho (B0 : Submodule k W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed B0⟩
  have hzB : orderOf zB = b := by
    rw [← orderOf_injective (stabilizer rho (B0 : Submodule k W)).subtype
      Subtype.val_injective zB]
    exact hz
  have hfixedB := block_fixedPointFree rho (B0 : Submodule k W) z zB.property hfixed
  have hcentralB : ∀ g : stabilizer rho (B0 : Submodule k W), Commute g zB := by
    intro g
    exact Subtype.ext (Subgroup.mem_center_iff.mp hcentral (g : H))
  have h := SemilinearColorMultipliers.central_order_dvd_field_card_sub_one k E base zB
    (hzB.symm ▸ hb) hfixedB hcentralB
  simpa only [hzB] using h

variable (t : S.blocks → H)
variable (ht : ∀ B, translate rho (t B) (B0 : Submodule k W) = (B : Submodule k W))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)

/-- The local invariance needed for the color orbit labels follows from
the actual central prime element and the order of J, on every block. -/
theorem System.prime_residue_stabilizer_invariant
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hm : b ∣ Nat.card E - 1) (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (B : S.blocks) (g : MulAction.stabilizer H B), (g : H) ∈ J →
      ∀ u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B,
      blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B
        (stabilizerAct (fun C : S.blocks => (C : Submodule k W)) S.permutes B g u) =
      blockFieldResidue (fun C : S.blocks => (C : Submodule k W))
        (S.fieldCoordinates E B0 base t ht) xi hxi hm B u := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro B g hg u
  let model := blockSemilinearModel rho (B0 : Submodule k W)
    (B : Submodule k W) (t B) (ht B) base
  let zB : stabilizer rho (B : Submodule k W) :=
    ⟨z, prime_order_stabilizes_blocks rho S z b hb hz hfixed B⟩
  have hzB : orderOf zB = b := by
    rw [← orderOf_injective (stabilizer rho (B : Submodule k W)).subtype
      Subtype.val_injective zB]
    exact hz
  have hfixedB := block_fixedPointFree rho (B : Submodule k W) z zB.property hfixed
  have hcentralB : ∀ s : stabilizer rho (B : Submodule k W), Commute s zB := by
    intro s
    exact Subtype.ext (Subgroup.mem_center_iff.mp hcentral (s : H))
  let Jloc := J.comap (stabilizer rho (B : Submodule k W)).subtype
  have hcop : (Nat.card Jloc).Coprime (orderOf zB) := by
    rw [hzB]
    exact (hb.coprime_iff_not_dvd.mpr (fun hd => hJ
      (hd.trans (Subgroup.card_comap_dvd_of_injective J
        (stabilizer rho (B : Submodule k W)).subtype Subtype.val_injective)))).symm
  have hm0 : orderOf zB ^ (0 + 1) ∣ Nat.card E - 1 := by
    simpa only [hzB, Nat.zero_add, pow_one] using hm
  have hres := SemilinearColorKernel.coprime_subgroup_fixes_residue k E model zB
    (hzB.symm ▸ hb) hfixedB hcentralB xi hxi 0 hm0 Jloc hcop
    (S.indexStabilizerEquiv B g) hg
    ((nonzeroVectorEquiv (fun C : S.blocks => (C : Submodule k W)) B).symm u)
  change S.blockResidue E B model xi hxi hm
      (stabilizerAct (fun C : S.blocks => (C : Submodule k W)) S.permutes B g u) =
    S.blockResidue E B model xi hxi hm u
  unfold System.blockResidue
  rw [S.nonzeroVectorEquiv_stabilizerAct B g u]
  let P : ℕ → Prop := fun n => ∀ hn : n ∣ Nat.card E - 1,
    model.residue k E xi hxi hn
      (nonzeroAction k (blockRepresentation rho (B : Submodule k W))
        (S.indexStabilizerEquiv B g)
        ((nonzeroVectorEquiv (fun C : S.blocks => (C : Submodule k W)) B).symm u)) =
    model.residue k E xi hxi hn
      ((nonzeroVectorEquiv (fun C : S.blocks => (C : Submodule k W)) B).symm u)
  have hP : P (orderOf zB ^ (0 + 1)) := fun _ => hres
  have hmod : orderOf zB ^ (0 + 1) = b := by
    simp only [hzB, Nat.zero_add, pow_one]
  have hPb : P b := hmod ▸ hP
  exact hPb hm

/-- The actual orbit labels are J-equivariant, with all local invariance
derived from the given central prime element. -/
theorem System.prime_orbitResidue_transport
    (z : H) (b : ℕ) (hb : b.Prime) (hz : orderOf z = b)
    (hcentral : z ∈ Subgroup.center H)
    (hfixed : ∀ w : W, rho z w = w → w = 0)
    (hm : b ∣ Nat.card E - 1) (J : Subgroup H) (hJ : ¬ b ∣ Nat.card J) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : H), g ∈ J → ∀ (B : S.blocks)
      (u : NonzeroBlock (fun C : S.blocks => (C : Submodule k W)) B),
      S.orbitResidue B0 t ht E base xi hxi hm J (g • B)
        (transport (fun C : S.blocks => (C : Submodule k W)) S.permutes g B u) =
      S.orbitResidue B0 t ht E base xi hxi hm J B u := by
  exact S.orbitResidue_transport B0 t ht E base xi hxi hm J
    (S.prime_residue_stabilizer_invariant E B0 base t ht xi hxi
      z b hb hz hcentral hfixed hm J hJ)

end Huppert.RepresentationBlocks
