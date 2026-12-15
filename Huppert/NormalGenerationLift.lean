import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Pulling normal generation back across an epimorphism

A normal subgroup containing the kernel and a lift of a normal generator
must be the whole source group. No finiteness assumption is required.
-/

namespace Huppert

variable {G L : Type*} [Group G] [Group L]

theorem eq_top_of_ker_le_of_normal_generator
    (phi : G →* L) (hphi : Function.Surjective phi)
    (M : Subgroup G) [M.Normal] (hker : phi.ker ≤ M)
    (g : G) (hg : g ∈ M)
    (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤) : M = ⊤ := by
  letI : (M.map phi).Normal := Subgroup.Normal.map inferInstance phi hphi
  have hmap : M.map phi = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply Subgroup.normalClosure_le_normal
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact Subgroup.mem_map.mpr ⟨g, hg, rfl⟩
  have hcomap := congrArg (Subgroup.comap phi) hmap
  rw [Subgroup.comap_map_eq, Subgroup.comap_top, sup_eq_left.mpr hker] at hcomap
  exact hcomap

/-- A homomorphism trivial on the epimorphism kernel and on one lifted
normal generator is trivial everywhere. -/
theorem hom_eq_one_of_ker_le_of_normal_generator
    {A : Type*} [Group A]
    (phi : G →* L) (hphi : Function.Surjective phi)
    (rho : G →* A) (hker : phi.ker ≤ rho.ker)
    (g : G) (hg : rho g = 1)
    (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤) : rho = 1 := by
  have htop := eq_top_of_ker_le_of_normal_generator phi hphi rho.ker hker g hg hgen
  apply MonoidHom.ext
  intro x
  have hx : x ∈ rho.ker := by rw [htop]; trivial
  exact hx

end Huppert
