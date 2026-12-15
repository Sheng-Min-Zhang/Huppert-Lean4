import Huppert.BlockSylow

/-!
# Nontrivial Sylow action on every block

An ambient Sylow subgroup fixing the block system cannot act trivially on
one block but nontrivially on the whole irreducible representation. Local
Sylow conjugacy is used through the already proved normal-kernel argument.
-/

namespace Huppert.RepresentationBlocks

open scoped Pointwise

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W} [Fintype H] {p : ℕ}

theorem System.sylow_trivial_of_trivial_block [Representation.IsIrreducible rho]
    (S : System rho) (hp : p.Prime) (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (U : S.blocks)
    (htriv : ∀ g ∈ Q, ∀ u : (U : Submodule k W), rho g (u : W) = u)
    (x : H) (hx : x ∈ Q) (w : W) : rho x w = w := by
  classical
  letI := S.indexAction
  letI := S.isPretransitive
  have hblocks : ∀ V : S.blocks, ∀ v ∈ (V : Submodule k W), rho x v = v := by
    intro V v hv
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H U V
    have htrans : translate rho g (U : Submodule k W) = V := congrArg Subtype.val hg
    have hmem : v ∈ translate rho g (U : Submodule k W) := htrans.symm ▸ hv
    obtain ⟨u, hu, rfl⟩ := hmem
    have hconj : g⁻¹ * x * g ∈ g⁻¹ • Q := by
      change g⁻¹ * x * g ∈ (MulAut.conj g⁻¹ • Q.toSubgroup)
      have h := Subgroup.smul_mem_pointwise_smul x (MulAut.conj g⁻¹) Q.toSubgroup hx
      simpa only [MulAut.smul_def, MulAut.conj_apply, inv_inv] using h
    have hfix := S.sylow_trivial_on_block_of_one hp Q hQ U htriv
      (g⁻¹ • Q) (g⁻¹ * x * g) hconj (⟨u, hu⟩ : (U : Submodule k W))
    have hgroup : g * (g⁻¹ * x * g) = x * g := by simp only [← mul_assoc, mul_inv_cancel, one_mul]
    calc
      rho x (rho g u) = rho (x * g) u := by rw [map_mul]; rfl
      _ = rho (g * (g⁻¹ * x * g)) u := by rw [hgroup]
      _ = rho g (rho (g⁻¹ * x * g) u) := by rw [map_mul]; rfl
      _ = rho g u := congrArg (rho g) hfix
  have hle : S.blocks.sup id ≤ LinearMap.ker (rho x - 1) := by
    apply Finset.sup_le
    intro V hV v hv
    change rho x v - v = 0
    exact sub_eq_zero.mpr (hblocks ⟨V, hV⟩ v hv)
  rw [S.spans] at hle
  have h := hle (show w ∈ (⊤ : Submodule k W) from trivial)
  change rho x w - w = 0 at h
  exact sub_eq_zero.mp h

/-- Every actual block detects nontriviality of an ambient Sylow subgroup
which fixes the block system. -/
theorem System.sylow_nontrivial_on_every_block [Representation.IsIrreducible rho]
    (S : System rho) (hp : p.Prime) (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) (U : S.blocks) :
    ∃ g ∈ Q, ∃ u : (U : Submodule k W), rho g (u : W) ≠ u := by
  classical
  by_contra h
  push Not at h
  obtain ⟨g, hg, w, hw⟩ := hnontrivial
  exact hw (S.sylow_trivial_of_trivial_block hp Q hQ U h g hg w)

/-- The actual image Sylow subgroup inside the faithful block image. -/
noncomputable def System.blockImageSylow (S : System rho) (hp : p.Prime)
    (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (U : S.blocks) :
    Sylow p (blockRepresentation rho (U : Submodule k W)).asGroupHom.range := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (Q.subtype (S.sylow_le_stabilizer hp Q hQ Q U)).mapSurjective
    (blockRepresentation rho (U : Submodule k W)).asGroupHom.rangeRestrict_surjective

theorem System.blockImageSylow_ne_bot [Representation.IsIrreducible rho]
    (S : System rho) (hp : p.Prime) (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (hnontrivial : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) (U : S.blocks) :
    (S.blockImageSylow hp Q hQ U).toSubgroup ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨g, hg, u, hu⟩ := S.sylow_nontrivial_on_every_block hp Q hQ hnontrivial U
  let gU : stabilizer rho (U : Submodule k W) := ⟨g, hQ g hg U⟩
  let f := (blockRepresentation rho (U : Submodule k W)).asGroupHom
  have hmem : f.rangeRestrict gU ∈ (S.blockImageSylow hp Q hQ U).toSubgroup :=
    Subgroup.mem_map_of_mem f.rangeRestrict
      (show gU ∈ Q.subtype (S.sylow_le_stabilizer hp Q hQ Q U) from hg)
  rw [hbot] at hmem
  have he : f gU = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
  have hker : gU ∈ f.ker := he
  exact hu ((mem_block_kernel_iff (U : Submodule k W) gU).mp hker u)

end Huppert.RepresentationBlocks
