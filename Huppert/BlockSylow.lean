import Huppert.BlockStabilizer
import Huppert.NormalSylow

/-!
# Sylow subgroups in actual block stabilizers

The kernel of the actual permutation action is normal. If one Sylow
subgroup fixes all blocks, every Sylow subgroup for the same prime does.
On a fixed block, triviality of one such Sylow subgroup then implies
triviality of every Sylow subgroup, through the normal representation kernel.
-/

namespace Huppert.RepresentationBlocks

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable {rho : Representation k H W}

/-- The genuine permutation homomorphism on the chosen finite block system. -/
def System.permutationHom (S : System rho) : H →* Equiv.Perm S.blocks := by
  letI := S.indexAction
  exact MulAction.toPermHom H S.blocks

theorem System.mem_permutation_kernel (S : System rho) (g : H) :
    g ∈ S.permutationHom.ker ↔
      ∀ U : S.blocks, translate rho g (U : Submodule k W) = U := by
  change S.permutationHom g = 1 ↔ _
  constructor
  · intro h U
    exact congrArg (fun e : Equiv.Perm S.blocks => ((e U : S.blocks) : Submodule k W)) h
  · intro h
    apply Equiv.ext
    intro U
    exact Subtype.ext (h U)

section FiniteGroup

variable [Fintype H] {p : ℕ}

/-- Fixing every block is shared by all Sylow subgroups for the prime. -/
theorem System.sylow_fixes_blocks_of_one (S : System rho) (hp : p.Prime)
    (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (P : Sylow p H) (g : H) (hg : g ∈ P) (U : S.blocks) :
    translate rho g (U : Submodule k W) = U := by
  have hQle : (Q : Subgroup H) ≤ S.permutationHom.ker := by
    intro x hx
    exact (S.mem_permutation_kernel x).mpr (hQ x hx)
  have hindex : ¬ p ∣ S.permutationHom.ker.index :=
    (not_dvd_index_iff_exists_sylow_le hp S.permutationHom.ker).mpr ⟨Q, hQle⟩
  have hle := sylow_le_normal_of_not_dvd_index hp S.permutationHom.ker hindex P
  exact (S.mem_permutation_kernel g).mp (hle hg) U

/-- Every ambient Sylow subgroup lies in every block stabilizer in this case. -/
theorem System.sylow_le_stabilizer (S : System rho) (hp : p.Prime)
    (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (P : Sylow p H) (U : S.blocks) :
    (P : Subgroup H) ≤ stabilizer rho (U : Submodule k W) :=
  fun g hg => S.sylow_fixes_blocks_of_one hp Q hQ P g hg U

end FiniteGroup

/-- Membership in the group-valued representation kernel means that every
vector of the actual block is fixed. -/
theorem mem_block_kernel_iff (U : Submodule k W) (g : stabilizer rho U) :
    g ∈ (blockRepresentation rho U).asGroupHom.ker ↔
      ∀ u : U, rho (g : H) (u : W) = u := by
  change (blockRepresentation rho U).asGroupHom g = 1 ↔ _
  constructor
  · intro h u
    have he := congrArg (fun v : Units (Module.End k U) => ((v : Module.End k U) u : W)) h
    exact he
  · intro h
    apply Units.ext
    ext u
    exact h u

section FiniteGroup

variable [Fintype H] {p : ℕ}

/-- If one ambient Sylow acts trivially on a block, every ambient Sylow
does, provided the Sylow subgroups fix the block system. -/
theorem System.sylow_trivial_on_block_of_one (S : System rho) (hp : p.Prime)
    (Q : Sylow p H)
    (hQ : ∀ g ∈ Q, ∀ U : S.blocks, translate rho g (U : Submodule k W) = U)
    (U : S.blocks)
    (htriv : ∀ g ∈ Q, ∀ u : (U : Submodule k W), rho g (u : W) = u)
    (P : Sylow p H) (g : H) (hg : g ∈ P) (u : (U : Submodule k W)) :
    rho g (u : W) = u := by
  classical
  let K := (blockRepresentation rho (U : Submodule k W)).asGroupHom.ker
  have hQle := S.sylow_le_stabilizer hp Q hQ Q U
  have hPle := S.sylow_le_stabilizer hp Q hQ P U
  have hlocalQ : (Q.subtype hQle : Subgroup (stabilizer rho (U : Submodule k W))) ≤ K := by
    intro x hx
    have hxQ : (x : H) ∈ Q := hx
    exact (mem_block_kernel_iff (rho := rho) (U : Submodule k W) x).mpr
      (htriv (x : H) hxQ)
  have hindex : ¬ p ∣ K.index :=
    (not_dvd_index_iff_exists_sylow_le hp K).mpr ⟨Q.subtype hQle, hlocalQ⟩
  have hlocalP := sylow_le_normal_of_not_dvd_index hp K hindex (P.subtype hPle)
  have hmem : (⟨g, hPle hg⟩ : stabilizer rho (U : Submodule k W)) ∈ K :=
    hlocalP (show (⟨g, hPle hg⟩ : stabilizer rho (U : Submodule k W)) ∈
      P.subtype hPle from hg)
  exact (mem_block_kernel_iff (rho := rho) (U : Submodule k W) ⟨g, hPle hg⟩).mp hmem u

end FiniteGroup
end Huppert.RepresentationBlocks
