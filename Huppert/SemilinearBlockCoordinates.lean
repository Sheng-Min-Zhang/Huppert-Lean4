import Huppert.SemilinearActionResidue
import Huppert.BlockStabilizer
import Huppert.AffineBlocks

/-!
# Actual semilinear block residues in the whole-group affine lemma

The two block stabilizers are explicitly identified. Nonzero vectors of
the block and nonzero ambient vectors lying in that block are explicitly
identified as well. The residue law for the current block model therefore
supplies the local data in the checked whole-group affine construction.
-/

namespace Huppert.BlockCoordinates

variable {k W Ω : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- The two usual presentations of the punctured subspace are equivalent. -/
def nonzeroVectorEquiv (V : Ω → Submodule k W) (j : Ω) :
    SemilinearAction.NonzeroVector (V j) ≃ NonzeroBlock V j where
  toFun u := ⟨u.val.val, u.val.property, fun h => u.property (Subtype.ext h)⟩
  invFun u := ⟨⟨u.val, u.property.1⟩, fun h => u.property.2 (congrArg Subtype.val h)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

end Huppert.BlockCoordinates

namespace Huppert.RepresentationBlocks

open SemilinearAction SemilinearActionResidue BlockCoordinates

variable {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
variable (rho : Representation k H W)

/-- The additive action supplied by the actual representation. -/
abbrev vectorDistribAction : DistribMulAction H W where
  smul g w := rho g w
  one_smul w := by
    change rho 1 w = w
    rw [map_one]
    rfl
  mul_smul g h w := by
    change rho (g * h) w = rho g (rho h w)
    rw [map_mul]
    rfl
  smul_zero g := map_zero (rho g)
  smul_add g u v := map_add (rho g) u v

variable {rho} (S : System rho)

/-- The stabilizer of the block index is the actual setwise stabilizer
of its underlying subspace. -/
def System.indexStabilizerEquiv (U : S.blocks) :
    letI := S.indexAction
    MulAction.stabilizer H U ≃* stabilizer rho (U : Submodule k W) := by
  letI := S.indexAction
  exact
    { toFun := fun g => ⟨g.val, congrArg Subtype.val
        (MulAction.mem_stabilizer_iff.mp g.property)⟩
      invFun := fun g => ⟨g.val, MulAction.mem_stabilizer_iff.mpr (Subtype.ext g.property)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }

@[simp] theorem System.indexStabilizerEquiv_coe (U : S.blocks) :
    letI := S.indexAction
    ∀ g : MulAction.stabilizer H U, ((S.indexStabilizerEquiv U g :
      stabilizer rho (U : Submodule k W)) : H) = (g : H) := by
  intro g
  rfl

/-- The actual stabilizer action commutes with the punctured-block
identification. Both sides have the same ambient vector. -/
theorem System.nonzeroVectorEquiv_stabilizerAct (U : S.blocks) :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : MulAction.stabilizer H U)
      (u : NonzeroBlock (fun V : S.blocks => (V : Submodule k W)) U),
      (nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm
        (stabilizerAct (fun V : S.blocks => (V : Submodule k W)) S.permutes U g u) =
      nonzeroAction k (blockRepresentation rho (U : Submodule k W))
        (S.indexStabilizerEquiv U g)
        ((nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm u) := by
  intro g u
  apply Subtype.ext
  apply Subtype.ext
  rfl

variable (E : Type*) [Field E] [Algebra k E]
variable (U : S.blocks) (model : Model k E (blockRepresentation rho (U : Submodule k W)))
variable (xi : Eˣ) (hxi : ∀ a : Eˣ, a ∈ Subgroup.zpowers xi)
variable {m : ℕ} (hm : m ∣ Nat.card E - 1)

/-- The actual model residue, now on ambient vectors in the chosen block. -/
noncomputable def System.blockResidue :
    NonzeroBlock (fun V : S.blocks => (V : Submodule k W)) U → ZMod m :=
  fun u => model.residue k E xi hxi hm
    ((nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm u)

theorem System.blockResidue_surjective :
    Function.Surjective (S.blockResidue E U model xi hxi hm) :=
  (model.residue_surjective k E xi hxi hm).comp
    (nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm.surjective

variable [Fintype k] [Finite E]

/-- Frobenius's actual multiplier and the semilinear coefficient cocycle
give the local affine law in the block-coordinate convention. -/
theorem System.blockResidue_stabilizerAct :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (g : MulAction.stabilizer H U)
      (u : NonzeroBlock (fun V : S.blocks => (V : Submodule k W)) U),
      S.blockResidue E U model xi hxi hm
        (stabilizerAct (fun V : S.blocks => (V : Submodule k W)) S.permutes U g u) =
      (multiplier k E hm model.hom (S.indexStabilizerEquiv U g) : ZMod m) *
        S.blockResidue E U model xi hxi hm u +
        translation k E hm xi hxi model.hom (S.indexStabilizerEquiv U g) := by
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro g u
  unfold System.blockResidue
  rw [S.nonzeroVectorEquiv_stabilizerAct U g u]
  have h := model_equivariance k E hm xi hxi model
    (S.indexStabilizerEquiv U g)
    ((nonzeroVectorEquiv (fun V : S.blocks => (V : Submodule k W)) U).symm u)
  rw [affineHom_apply] at h
  exact h

/-- The local model supplies all affine input except the group-theoretic
normal-transitivity and multiplier-kernel conditions. The resulting map
acts on the whole original group and its statistic is on actual vectors. -/
theorem System.affine_block_of_model :
    letI := S.indexAction
    letI := vectorDistribAction rho
    ∀ (J : Subgroup H) [J.Normal] [MulAction.IsPretransitive J S.blocks]
      (t : S.blocks → H) (ht : ∀ V, t V • U = V)
      (_htJ : ∀ V, t V ∈ J)
      (_hkill : ∀ s : stabilizer rho (U : Submodule k W),
        (s : H) ∈ J → multiplier k E hm model.hom s = 1),
    let V := fun B : S.blocks => (B : Submodule k W)
    let hs := assemble_bijective V S.internal
    let f := S.blockResidue E U model xi hxi hm
    ∃ (chi : H →* (ZMod m)ˣ) (phi : H →* affineGroup (ZMod m)),
      (∀ s : stabilizer rho (U : Submodule k W),
        chi (s : H) = multiplier k E hm model.hom s) ∧
      (∀ g ∈ J, chi g = 1) ∧
      (∀ g w, blockStatistic V hs S.permutes U t ht f (g • w) =
        (phi g : Equiv.Perm (ZMod m)) (blockStatistic V hs S.permutes U t ht f w)) ∧
      Function.Surjective (blockStatistic V hs S.permutes U t ht f) ∧
      (∀ w : fullSupport V hs S.permutes,
        (MulAction.stabilizer phi.range (blockStatistic V hs S.permutes U t ht f w)).index ∣
          (MulAction.stabilizer H w.val).index) := by
  classical
  letI := S.indexAction
  letI := vectorDistribAction rho
  intro J _ _ t ht htJ hkill
  let V := fun B : S.blocks => (B : Submodule k W)
  let e := S.indexStabilizerEquiv U
  let lambda : MulAction.stabilizer H U →* (ZMod m)ˣ :=
    (multiplier k E hm model.hom).comp e.toMonoidHom
  let c : MulAction.stabilizer H U → ZMod m :=
    fun g => translation k E hm xi hxi model.hom (e g)
  let f := S.blockResidue E U model xi hxi hm
  have hkill' : ∀ g : MulAction.stabilizer H U, (g : H) ∈ J → lambda g = 1 := by
    intro g hg
    exact hkill (e g) hg
  have hc : ∀ a b, c (a * b) = (lambda a : ZMod m) * c b + c a := by
    intro a b
    change translation k E hm xi hxi model.hom (e (a * b)) = _
    rw [map_mul]
    exact translation_mul k E hm xi hxi model.hom (e a) (e b)
  have hf : ∀ g u, f (stabilizerAct V S.permutes U g u) =
      (lambda g : ZMod m) * f u + c g :=
    S.blockResidue_stabilizerAct E U model xi hxi hm
  obtain ⟨chi, phi, hext, hJ, _, heq, hsurj, hdiv⟩ :=
    affine_block_lemma_of_internal V S.permutes U t ht S.internal J htJ
      lambda hkill' c hc f (S.blockResidue_surjective E U model xi hxi hm) hf
  refine ⟨chi, phi, ?_, hJ, heq, hsurj, hdiv⟩
  intro s
  have h := hext (e.symm s)
  change chi (s : H) = multiplier k E hm model.hom (e (e.symm s)) at h
  simpa only [e.apply_symm_apply] using h

end Huppert.RepresentationBlocks
