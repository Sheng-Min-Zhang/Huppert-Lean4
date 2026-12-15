import Huppert.NormalGenerationLift
import Huppert.NormalSylow
import Huppert.DerivedPrimes
import Huppert.QuotientBridge
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The residual derived primes in the structural partition

This is the last group-theoretic step of Proposition 4.2. Work modulo
the ambient image of K'. The image of K is abelian, so its Sylow image
is characteristic and its ambient centralizer is normal. Normal generation
of g in G/K forces that centralizer to contain all of G. Coprimality
then lifts centralization back to the original Sylow subgroup, contrary
to Burnside's normal-complement criterion for a derived prime.
-/

namespace Huppert

open scoped commutatorElement

section Intersections

variable {G : Type*} [Group G] {p : ℕ}

theorem inf_eq_bot_of_isPGroup_of_not_dvd_card (hp : p.Prime)
    (P D : Subgroup G) (hP : IsPGroup p P) (hD : ¬ p ∣ Nat.card D) :
    P ⊓ D = ⊥ := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpd : IsPGroup p ↥(P ⊓ D) := hP.to_le inf_le_left
  apply Subgroup.card_eq_one.mp
  exact hpd.card_eq_or_dvd.resolve_right
    (fun h => hD (h.trans (Subgroup.card_dvd_of_le inf_le_right)))

end Intersections

section SylowImages

variable {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]

/-- If a homomorphism kills K', the image of every Sylow subgroup of the
normal subgroup K is normal in the target of an epimorphism. -/
theorem sylow_image_normal_of_derived_le_ker
    (pi : G →* Q) (hpi : Function.Surjective pi)
    (K : Subgroup G) [K.Normal] {p : ℕ} (hp : p.Prime)
    (P : Sylow p K)
    (hkill : commutator K ≤ (pi.comp K.subtype).ker) :
    ((P.toSubgroup.map K.subtype).map pi).Normal := by
  letI : Fact p.Prime := ⟨hp⟩
  let f : K →* Q := pi.comp K.subtype
  have hR : f.range = K.map pi := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  letI : f.range.Normal := by
    rw [hR]
    exact Subgroup.Normal.map inferInstance pi hpi
  have hcomm : commutator f.range = ⊥ := by
    rw [← commutator_map_eq_of_surjective f.rangeRestrict f.rangeRestrict_surjective,
      Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict]
    exact hkill
  letI : IsMulCommutative f.range := (commutator_eq_bot_iff f.range).mp hcomm
  let W : Sylow p f.range := P.mapSurjective f.rangeRestrict_surjective
  letI : W.toSubgroup.Characteristic := W.characteristic_of_normal inferInstance
  have hnormal : (W.toSubgroup.map f.range.subtype).Normal := inferInstance
  have heq : W.toSubgroup.map f.range.subtype = (P.toSubgroup.map K.subtype).map pi := by
    change (P.toSubgroup.map f.rangeRestrict).map f.range.subtype = _
    rw [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict, Subgroup.map_map]
  exact heq ▸ hnormal

end SylowImages

section Residual

variable {G L : Type*} [Group G] [Group L] [Fintype G] {p : ℕ}

/-- Residual primes of G' divide the class size of any lift of a normal
generator of G/K, provided p avoids both [G:K] and |K'|. -/
theorem remaining_prime_dvd_classSize
    (hp : p.Prime) (phi : G →* L) (hphi : Function.Surjective phi)
    (g : G) (hgen : Subgroup.normalClosure ({phi g} : Set L) = ⊤)
    (hderived : p ∣ Nat.card (commutator G))
    (hindex : ¬ p ∣ phi.ker.index)
    (hlocal : ¬ p ∣ Nat.card (commutator phi.ker)) :
    p ∣ classSize g := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let K : Subgroup G := phi.ker
  let D : Subgroup G := (commutator K).map K.subtype
  letI : D.Normal := inferInstance
  let pi : G →* G ⧸ D := QuotientGroup.mk' D
  have hpi : Function.Surjective pi := QuotientGroup.mk'_surjective D
  have hDcard : Nat.card D = Nat.card (commutator K) :=
    Subgroup.card_map_of_injective K.subtype_injective
  have hD : ¬ p ∣ Nat.card D := by rw [hDcard]; exact hlocal
  have hkill : commutator K ≤ (pi.comp K.subtype).ker := by
    intro z hz
    apply (QuotientGroup.eq_one_iff (z : G)).mpr
    exact Subgroup.mem_map.mpr ⟨z, hz, rfl⟩
  apply (dvd_classSize_iff_forall_sylow_not_centralized hp g).mpr
  intro P hgP
  have hPK : P.toSubgroup ≤ K := sylow_le_normal_of_not_dvd_index hp K hindex P
  let PK : Sylow p K := P.subtype hPK
  let W : Subgroup (G ⧸ D) := P.toSubgroup.map pi
  have hPmap : PK.toSubgroup.map K.subtype = P.toSubgroup :=
    Subgroup.map_subgroupOf_eq_of_le hPK
  letI : W.Normal := by
    have hn := sylow_image_normal_of_derived_le_ker pi hpi K hp PK hkill
    rw [hPmap] at hn
    exact hn
  let M : Subgroup G := (Subgroup.centralizer (W : Set (G ⧸ D))).comap pi
  letI : M.Normal := inferInstance
  have hKM : K ≤ M := by
    intro k hk
    change pi k ∈ Subgroup.centralizer (W : Set (G ⧸ D))
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hw
    let zK : K := ⟨z, hPK hz⟩
    let kK : K := ⟨k, hk⟩
    have hc : ⁅zK, kK⁆ ∈ commutator K :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hh : pi ⁅z, k⁆ = 1 := hkill hc
    rw [map_commutatorElement] at hh
    exact commutatorElement_eq_one_iff_mul_comm.mp hh
  have hgM : g ∈ M := by
    change pi g ∈ Subgroup.centralizer (W : Set (G ⧸ D))
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hw
    simpa only [map_mul] using congrArg pi (Subgroup.mem_centralizer_iff.mp hgP z hz)
  have hM : M = ⊤ :=
    eq_top_of_ker_le_of_normal_generator phi hphi M hKM g hgM hgen
  have hcommD : ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤ D := by
    apply Subgroup.commutator_le.mpr
    intro n _ z hz
    apply (QuotientGroup.eq_one_iff _).mp
    change pi ⁅n, z⁆ = 1
    rw [map_commutatorElement]
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    have hn : n ∈ M := by rw [hM]; trivial
    exact (Subgroup.mem_centralizer_iff.mp hn (pi z)
      (Subgroup.mem_map.mpr ⟨z, hz, rfl⟩)).symm
  have hcommP : ⁅Subgroup.normalizer (P : Set G), P.toSubgroup⁆ ≤ P.toSubgroup :=
    Subgroup.le_normalizer_iff_commutator_le_right.mp le_rfl
  have hbot : P.toSubgroup ⊓ D = ⊥ :=
    inf_eq_bot_of_isPGroup_of_not_dvd_card hp P.toSubgroup D P.isPGroup' hD
  have hNC : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    apply le_bot_iff.mp
    exact (le_inf hcommP hcommD).trans_eq hbot
  exact not_dvd_card_commutator_of_normalizer_le_centralizer hp P hNC hderived

/-- The same residual-prime statement with an explicitly named normal
subgroup, convenient when the quotient has already been constructed. -/
theorem remaining_prime_dvd_classSize_quotient
    (hp : p.Prime) (K : Subgroup G) [K.Normal] (g : G)
    (hgen : Subgroup.normalClosure ({QuotientGroup.mk' K g} : Set (G ⧸ K)) = ⊤)
    (hderived : p ∣ Nat.card (commutator G))
    (hindex : ¬ p ∣ K.index)
    (hlocal : ¬ p ∣ Nat.card (commutator K)) : p ∣ classSize g := by
  apply remaining_prime_dvd_classSize hp (QuotientGroup.mk' K)
    (QuotientGroup.mk'_surjective K) g hgen hderived
  · simpa only [QuotientGroup.ker_mk'] using hindex
  · rw [QuotientGroup.ker_mk']
    exact hlocal

end Residual

end Huppert
