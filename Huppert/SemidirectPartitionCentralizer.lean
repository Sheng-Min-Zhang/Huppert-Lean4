import Huppert.Divisibility
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.OrderOfElement

/-!
# The actual complement centralizer in an abelian-by-group semidirect product

For w in the abelian normal factor, its centralizer is the inverse image
under the complement projection of the centralizer inside the complement.
Consequently its class size is exactly that complement-centralizer index.
Equivariant coordinate maps give the orbit-index divisibility used when
assembling the vector in the structural partition.
-/

namespace Huppert.SemidirectPartition

variable {N H : Type*} [CommGroup N] [Group H]

/-- The actual subgroup C_H(w), using the canonical complement embedding. -/
def complementCentralizer (phi : H →* MulAut N) (w : N) : Subgroup H :=
  (Subgroup.centralizer ({SemidirectProduct.inl w} : Set (N ⋊[phi] H))).comap
    SemidirectProduct.inr

theorem mem_complementCentralizer_iff (phi : H →* MulAut N) (w : N) (h : H) :
    h ∈ complementCentralizer phi w ↔ phi h w = w := by
  change (SemidirectProduct.inr h : N ⋊[phi] H) ∈
    Subgroup.centralizer ({SemidirectProduct.inl w} : Set (N ⋊[phi] H)) ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro heq
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, MulAut.one_apply,
      one_mul, mul_one] using congrArg SemidirectProduct.left heq
  · intro hfix
    apply SemidirectProduct.ext
    · simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, MulAut.one_apply,
        one_mul, mul_one] using hfix
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, one_mul, mul_one]

theorem centralizer_inl_eq_comap (phi : H →* MulAut N) (w : N) :
    Subgroup.centralizer ({SemidirectProduct.inl w} : Set (N ⋊[phi] H)) =
      (complementCentralizer phi w).comap SemidirectProduct.rightHom := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  change g * SemidirectProduct.inl w = SemidirectProduct.inl w * g ↔
    g.right ∈ complementCentralizer phi w
  rw [mem_complementCentralizer_iff]
  constructor
  · intro heq
    have hleft : g.left * phi g.right w = w * g.left := by
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] using
        congrArg SemidirectProduct.left heq
    exact mul_left_cancel (hleft.trans (mul_comm w g.left))
  · intro hfix
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, hfix]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        one_mul, mul_one]

/-- The orbit index in H is the actual conjugacy class size in N semidirect H. -/
theorem classSize_inl_eq_index (phi : H →* MulAut N) (w : N) :
    classSize (SemidirectProduct.inl w : N ⋊[phi] H) =
      (complementCentralizer phi w).index := by
  rw [classSize, centralizer_inl_eq_comap]
  exact (complementCentralizer phi w).index_comap_of_surjective
    SemidirectProduct.rightHom_surjective

theorem not_dvd_complementCentralizer_index [Finite H]
    (phi : H →* MulAut N) (w : N) {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ primeSupport (SemidirectProduct.inl w : N ⋊[phi] H)) :
    ¬ p ∣ (complementCentralizer phi w).index := by
  intro hd
  apply hnot
  rw [primeSupport, classSize_inl_eq_index]
  exact (Nat.mem_primeFactors_of_ne_zero
    (complementCentralizer phi w).index_ne_zero_of_finite).mpr ⟨hp, hd⟩

theorem not_dvd_orderOf_inl_of_not_dvd_card
    (phi : H →* MulAut N) (w : N) {p : ℕ} (hnot : ¬ p ∣ Nat.card N) :
    ¬ p ∣ orderOf (SemidirectProduct.inl w : N ⋊[phi] H) := by
  rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  exact fun hd => hnot (hd.trans (orderOf_dvd_natCard w))

section Coordinates

variable {M J : Type*} [CommGroup M] [Group J]

/-- An actual equivariant coordinate map makes the source stabilizer a
subgroup of the inverse image of the coordinate stabilizer. -/
theorem complementCentralizer_le_comap_of_equivariant
    (phi : H →* MulAut N) (psi : J →* MulAut M)
    (f : N →* M) (r : H →* J)
    (heq : ∀ h n, f (phi h n) = psi (r h) (f n)) (w : N) :
    complementCentralizer phi w ≤ (complementCentralizer psi (f w)).comap r := by
  intro h hh
  apply (mem_complementCentralizer_iff psi (f w) (r h)).mpr
  have hfix := congrArg f ((mem_complementCentralizer_iff phi w h).mp hh)
  rwa [heq] at hfix

/-- Every actual coordinate quotient orbit index divides the class size
of the full vector. Surjectivity is needed only for the acting-group map. -/
theorem coordinate_classSize_dvd
    (phi : H →* MulAut N) (psi : J →* MulAut M)
    (f : N →* M) (r : H →* J) (hr : Function.Surjective r)
    (heq : ∀ h n, f (phi h n) = psi (r h) (f n)) (w : N) :
    classSize (SemidirectProduct.inl (f w) : M ⋊[psi] J) ∣
      classSize (SemidirectProduct.inl w : N ⋊[phi] H) := by
  rw [classSize_inl_eq_index, classSize_inl_eq_index]
  have hd := Subgroup.index_dvd_of_le
    (complementCentralizer_le_comap_of_equivariant phi psi f r heq w)
  rwa [(complementCentralizer psi (f w)).index_comap_of_surjective hr] at hd

theorem coordinate_primeSupport_subset [Finite H]
    (phi : H →* MulAut N) (psi : J →* MulAut M)
    (f : N →* M) (r : H →* J) (hr : Function.Surjective r)
    (heq : ∀ h n, f (phi h n) = psi (r h) (f n)) (w : N) :
    primeSupport (SemidirectProduct.inl (f w) : M ⋊[psi] J) ⊆
      primeSupport (SemidirectProduct.inl w : N ⋊[phi] H) := by
  apply Nat.primeFactors_mono (coordinate_classSize_dvd phi psi f r hr heq w)
  rw [classSize_inl_eq_index]
  exact (complementCentralizer phi w).index_ne_zero_of_finite

end Coordinates

end Huppert.SemidirectPartition
