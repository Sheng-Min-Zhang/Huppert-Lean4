import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Sylow

/-!
# Combining the factor epimorphisms

The slice of a subdirect product in a single factor is normal in that
factor. Isolated subgroups which normally generate the factors therefore
make the product map surjective. The isolation of Sylow subgroups is
deduced from the other factors having prime-to-p order.
-/

namespace Huppert.ProductSurjectivity

variable {ι H : Type*} {L : ι → Type*} [DecidableEq ι]
  [Group H] [∀ i, Group (L i)]

/-- Intersection of the image with the i-th direct factor, viewed in L i. -/
def slice (f : H →* ∀ i, L i) (i : ι) : Subgroup (L i) :=
  f.range.comap (MonoidHom.mulSingle L i)

/-- A subdirect product has normal single-coordinate slices. -/
theorem slice_normal (f : H →* ∀ i, L i) (i : ι)
    (hi : Function.Surjective (fun h => f h i)) : (slice f i).Normal := by
  constructor
  intro x hx g
  obtain ⟨h, hh⟩ := hi g
  have heq : Pi.mulSingle i (g * x * g⁻¹) =
      f h * Pi.mulSingle i x * (f h)⁻¹ := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [hh]
    · simp [Pi.mulSingle, hj]
  change Pi.mulSingle i (g * x * g⁻¹) ∈ f.range
  rw [heq]
  exact f.range.mul_mem (f.range.mul_mem ⟨h, rfl⟩ hx) (f.range.inv_mem ⟨h, rfl⟩)

/-- Isolated normally generating subgroups force surjectivity onto the
whole direct product; the index set is arbitrary finite. -/
theorem surjective_of_isolated_normal_generators [Finite ι]
    (f : (i : ι) → H →* L i) (hf : ∀ i, Function.Surjective (f i))
    (Q : ι → Subgroup H)
    (hisolate : ∀ i j, j ≠ i → ∀ h ∈ Q i, f j h = 1)
    (hgenerate : ∀ i, Subgroup.normalClosure ((f i) '' (Q i : Set H)) = ⊤) :
    Function.Surjective (MonoidHom.pi f) := by
  let phi := MonoidHom.pi f
  have hs (i : ι) : slice phi i = ⊤ := by
    letI : (slice phi i).Normal := slice_normal phi i (hf i)
    have himg : (f i) '' (Q i : Set H) ⊆ slice phi i := by
      rintro x ⟨h, hh, rfl⟩
      change Pi.mulSingle i (f i h) ∈ phi.range
      refine ⟨h, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        simp [phi]
      · simpa [phi, Pi.mulSingle, hj] using hisolate i j hj h hh
    apply top_unique
    rw [← hgenerate i]
    exact Subgroup.normalClosure_le_normal himg
  intro x
  have hx : x ∈ phi.range := by
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    have hi : x i ∈ slice phi i := by rw [hs i]; trivial
    exact hi
  exact hx

/-- A p-subgroup has trivial image in any finite group of order prime to p. -/
theorem map_eq_one_of_pGroup {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G]
    (Q : Subgroup H) (hQ : IsPGroup p Q)
    (f : H →* G) (hnot : ¬ p ∣ Nat.card G) (h : H) (hh : h ∈ Q) : f h = 1 := by
  obtain ⟨n, hn⟩ := hQ (⟨h, hh⟩ : Q)
  have hpow : (f h) ^ (p ^ n) = 1 := by
    rw [← map_pow]
    have heq : h ^ (p ^ n) = 1 := congrArg Subtype.val hn
    rw [heq, map_one]
  have hdiv := orderOf_dvd_of_pow_eq_one hpow
  have hcard := orderOf_dvd_natCard (f h)
  have hcop : (p ^ n).Coprime (Nat.card G) :=
    (hp.coprime_iff_not_dvd.mpr hnot).pow_left n
  have hone : orderOf (f h) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop hdiv hcard
  exact orderOf_eq_one_iff.mp hone

/-- The product epimorphism assertion reduced precisely to the normal
generation property of a Sylow subgroup in each target factor. The
cross-coordinate Sylow isolation is proved here from target orders. -/
theorem surjective_of_sylow_normal_generators [Finite ι] [Finite H]
    [∀ i, Finite (L i)] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (f : (i : ι) → H →* L i) (hf : ∀ i, Function.Surjective (f i))
    (havoid : ∀ i j, j ≠ i → ¬ p i ∣ Nat.card (L j))
    (hgenerate : ∀ i, ∀ P : Sylow (p i) (L i),
      Subgroup.normalClosure (P.toSubgroup : Set (L i)) = ⊤) :
    Function.Surjective (MonoidHom.pi f) := by
  classical
  let Q : (i : ι) → Sylow (p i) H := fun i => Classical.choice inferInstance
  apply surjective_of_isolated_normal_generators f hf (fun i => (Q i).toSubgroup)
  · intro i j hji h hh
    exact map_eq_one_of_pGroup (hp i) (Q i).toSubgroup (Q i).isPGroup'
      (f j) (havoid i j hji) h hh
  · intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    exact hgenerate i ((Q i).mapSurjective (hf i))

end Huppert.ProductSurjectivity
