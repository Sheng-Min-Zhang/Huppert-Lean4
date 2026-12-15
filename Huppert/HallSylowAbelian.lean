import Huppert.PartitionPrimes
import Huppert.RepresentationImage
import Huppert.BlockSylowNontrivial

/-!
# Abelian Sylow images from the normal Hall hypothesis

A p-subgroup injects into an abelian quotient whose normal kernel has
order prime to p. Commutativity then passes to subgroup Sylows and to
the actual faithful image of a block representation.
-/

namespace Huppert

open scoped IsMulCommutative

variable {H J : Type*} [Group H] [Group J] {p : ℕ}

theorem pSubgroup_commutative_of_normal_quotient (hp : p.Prime)
    (Y P : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hY : ¬ p ∣ Nat.card Y) (hP : IsPGroup p P) : IsMulCommutative P := by
  let f := (QuotientGroup.mk' Y).comp P.subtype
  have hinf : P ⊓ Y = ⊥ := inf_eq_bot_of_isPGroup_of_not_dvd_card hp P Y hP hY
  have hinj : Function.Injective f := by
    intro a b hab
    have hmemY : (a : H)⁻¹ * (b : H) ∈ Y := QuotientGroup.eq.mp hab
    have hmem : (a : H)⁻¹ * (b : H) ∈ P ⊓ Y :=
      ⟨P.mul_mem (P.inv_mem a.property) b.property, hmemY⟩
    rw [hinf] at hmem
    exact Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem))
  refine ⟨⟨fun a b => hinj ?_⟩⟩
  rw [map_mul, map_mul, mul_comm]

theorem sylows_commutative_of_normal_quotient (hp : p.Prime)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hY : ¬ p ∣ Nat.card Y) (P : Sylow p H) : IsMulCommutative P :=
  pSubgroup_commutative_of_normal_quotient hp Y P.toSubgroup hY P.isPGroup'

/-- Commutativity of all ambient Sylow subgroups passes to every subgroup. -/
theorem sylows_commutative_subgroup
    (hcomm : ∀ P : Sylow p H, IsMulCommutative P) (K : Subgroup H)
    (Q : Sylow p K) : IsMulCommutative Q := by
  obtain ⟨P, hQP⟩ := (Q.isPGroup'.map K.subtype).exists_le_sylow
  letI : IsMulCommutative P := hcomm P
  apply IsMulCommutative.of_setLike_mul_comm
  intro a ha b hb
  apply Subtype.ext
  exact setLike_mul_comm (hQP (Subgroup.mem_map_of_mem K.subtype ha))
    (hQP (Subgroup.mem_map_of_mem K.subtype hb))

/-- Every target Sylow is an actual image of a source Sylow. -/
theorem sylows_commutative_surjective [Finite H] (hp : p.Prime)
    (f : H →* J) (hf : Function.Surjective f)
    (hcomm : ∀ P : Sylow p H, IsMulCommutative P) (Q : Sylow p J) :
    IsMulCommutative Q := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, rfl⟩ := Sylow.mapSurjective_surjective hf p Q
  letI : IsMulCommutative P := hcomm P
  change IsMulCommutative (P.toSubgroup.map f)
  infer_instance

open RepresentationBlocks RepresentationImage

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- The Hall hypothesis in the original group supplies exactly the Sylow
commutativity required to exclude the Liu--Yang exceptional block images. -/
theorem block_image_sylows_commutative_of_normal_quotient [Finite H]
    (rho : Representation k H W) (hp : p.Prime) (Y : Subgroup H)
    [Y.Normal] [IsMulCommutative (H ⧸ Y)] (hY : ¬ p ∣ Nat.card Y)
    (U : Submodule k W) (Q : Sylow p (Image (blockRepresentation rho U))) :
    IsMulCommutative Q := by
  apply sylows_commutative_surjective hp
    (toImage (blockRepresentation rho U)) (toImage_surjective (blockRepresentation rho U))
  intro P
  exact sylows_commutative_subgroup
    (sylows_commutative_of_normal_quotient hp Y hY) (stabilizer rho U) P

end Huppert
