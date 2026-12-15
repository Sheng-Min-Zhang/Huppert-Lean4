import Huppert.ClosedMainTheorems
import Huppert.AffineBlocks
import Huppert.ProductFrobeniusTheorem
import Huppert.NormalizerWeightBounds

/-!
# Numbered results of the paper

Theorems 1.1 and 1.2 appear at the end, in dependency order.
Each result lists the literature hypotheses it uses. Four lemmas are
aliases of more general statements proved in the corresponding modules.
-/

namespace Huppert.Paper

open LinearClassification
universe u v

section Preliminaries
variable {G : Type u} [Group G] [Fintype G]

/-- Lemma 2.1. Both parts refer to the same coset. The distribution in
the second part is chosen before any individual prime. -/
theorem lemma_2_1 (K : Subgroup G) [K.Normal] (x : G)
    (r : ℕ) (hr : r.Prime)
    (hindex : ∀ p ∈ cosetGamma K, r ≤ sylowNormalizerIndex p K) :
    (∀ p ∈ cosetGamma K,
      (Distribution.uniform : Distribution (CosetSample K x)).event
        (fun g => p ∣ classSize g.val) ≥ 1 - 1 / (sylowNormalizerIndex p K : ℝ) ∧
      1 - 1 / (sylowNormalizerIndex p K : ℝ) ≥ 1 - 1 / (r : ℝ)) ∧
    ((orderOf (QuotientGroup.mk' K x)).Coprime r →
      ∃ ν : Distribution (CosetSample K x), ∀ p ∈ cosetGamma K,
        ν.event (fun g => p ∣ classSize g.val) > 1 - 1 / (r : ℝ)) := by
  refine ⟨?_, coset_lemma_strict K x r hr hindex⟩
  intro p hp
  exact ⟨(coset_lemma_uniform K x r hr hindex p hp).1,
    normalizer_weight_ge_of_index_ge p r hr.pos (hindex p hp)⟩

/-- Corollary 2.2, including the bound on the number of derived primes. -/
theorem corollary_2_2 :
    (∀ η : Finset ℕ, η.Nonempty → η ⊆ derivedPrimes G →
      ∃ x : G, (η.card : ℝ) / 2 < ((primeSupport x ∩ η).card : ℝ)) ∧
    (¬ IsMulCommutative G → (derivedPrimes G).card ≤ 2 * sigma G - 1) :=
  ⟨exists_class_meeting_derived_subset_gt_half, derivedPrimes_card_bound_sub_of_nonabelian⟩

/-- Lemma 2.3. Minimality includes retention of all the primes in τ.
The statement also works when τ is empty. -/
theorem lemma_2_3 [IsSolvable G] {tau : Finset ℕ} {N : MinimalQuotient.NormalKernel G}
    (htau : tau ⊆ classPrimes G \ derivedPrimes G)
    (hN : MinimalQuotient.IsMinimal tau N) :
    let X := G ⧸ N.subgroup
    fitting X = socle X ∧
    (∀ q ∈ tau, ¬ q ∣ Nat.card (socle X)) ∧
    ∃ H : Subgroup X,
      (socle X).IsComplement' H ∧
      Function.Injective (ComplementReduction.complementAction (socle X) H) ∧
      Nonempty ((socle X) ⋊[ComplementReduction.complementAction (socle X) H] H ≃* X) ∧
      (∃ s : Finset (Subgroup (socle X)),
        (∀ A ∈ s, IsMinimalNormal (socleImage A)) ∧
        s.SupIndep id ∧ s.sup id = ⊤ ∧
        Nonempty (((i : s) → (i : Subgroup (socle X))) ≃* socle X)) ∧
      (∃ (Y : Subgroup H) (hY : Y.Normal), letI : Y.Normal := hY
        IsMulCommutative (H ⧸ Y) ∧
        (∀ q ∈ tau, ¬ q ∣ Nat.card Y) ∧
        (∀ q : ℕ, q.Prime → q ∣ Y.index → q ∈ tau)) ∧
      (∀ D : Subgroup X, IsMinimalNormal D →
        ∃ b ∈ tau, b.Prime ∧ ∃ z : H,
          orderOf z = b ∧ z ∈ Subgroup.center H ∧
          D ⊓ Subgroup.centralizer ({(z : X)} : Set X) = ⊥ ∧
          ∀ E : Subgroup X, IsMinimalNormal E → E ≠ D →
            E ⊓ Subgroup.centralizer ({(z : X)} : Set X) = E) := by
  apply MinimalStructure.minimal_lemma hN
  exact Finset.disjoint_left.mpr (fun _ hp hd => (Finset.mem_sdiff.mp (htau hp)).2 hd)

end Preliminaries

-- Lemma 2.4. The two cited coloring results are explicit arguments.
alias lemma_2_4 := Coloring.coloring_lemma

/-- Proposition 3.1. There is one w for all q. The exceptional conclusion
is an isomorphism out of an actual quotient H / N. No faithfulness of the
given representation on the individual irreducible summand is assumed. -/
theorem proposition_3_1 (hLit : FourLiteratureInputs.{u,v})
    {H : Type u} [Group H] [Fintype H] [IsSolvable H]
    {W : Type v} [AddCommGroup W] [Finite W] [Nontrivial W]
    (r : ℕ) [Fact r.Prime] [Module (ZMod r) W]
    (ρ : Representation (ZMod r) H W) [Representation.IsIrreducible ρ]
    (τ : Set ℕ) (hτ : ∀ p ∈ τ, p.Prime) (hr : r ∉ τ)
    (Y : Subgroup H) [Y.Normal] [IsMulCommutative (H ⧸ Y)]
    (hY : ∀ p ∈ τ, ¬ p ∣ Nat.card Y)
    (hi : ∀ p : ℕ, p.Prime → p ∣ Y.index → p ∈ τ)
    (z : H) (b : ℕ) (hb : b.Prime) (hbt : b ∈ τ) (hz : orderOf z = b)
    (hc : z ∈ Subgroup.center H) (hfix : ∀ w : W, ρ z w = w → w = 0) :
    ∃ w : W, w ≠ 0 ∧ ∀ q ∈ τ,
      (∃ Q : Sylow q H, ∃ h ∈ Q, ∃ v : W, ρ h v ≠ v) →
      ¬ q ∣ (vectorStabilizer ρ w).index →
      Odd q ∧ ∃ ℓ a : ℕ, ℓ.Prime ∧ 1 ≤ a ∧ ℓ ∣ (vectorStabilizer ρ w).index ∧
        ∃ φ : Multiplicative (ZMod (q ^ a)) →* MulAut (Multiplicative (ZMod ℓ)),
          Function.Injective φ ∧ ∃ (N : Subgroup H) (hN : N.Normal), letI := hN
            Nonempty ((H ⧸ N) ≃* ProductFrobenius.Factor ℓ q a φ) := by
  obtain ⟨w, hw, h⟩ := linearInput_of_four_literature hLit H W r ρ τ hτ hr
    Y hY hi z b hb hbt hz hc hfix
  refine ⟨w, hw, ?_⟩
  rintro q hq ⟨Q, hQ⟩ hmiss
  obtain ⟨F, hdvd⟩ := h q hq Q hQ hmiss
  exact ⟨F.q_odd, F.ell, F.a, F.ell_prime, F.a_pos, hdvd, F.phi, F.phi_injective,
    F.psi.ker, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective F.psi F.psi_surjective⟩⟩

-- Lemma 3.2 also holds without requiring r ≠ q.
alias lemma_3_2 := PrimeSelection.manuscript_prime_selection
-- Lemma 3.3 uses a genuine internal direct sum and extends the multiplier.
alias lemma_3_3 := BlockCoordinates.affine_block_lemma_of_internal
-- Lemma 4.1 includes all three assertions and permits repeated values of ℓ.
alias lemma_4_1 := ProductFrobenius.product_lemma

section Main
variable {G : Type u} [Group G] [Fintype G]

/-- Proposition 4.2. The prime set of K' minus the prime divisors of
[G : K] is gamma. We choose the coset before quantifying over its elements. -/
theorem proposition_4_2 [IsSolvable G] (hLit : FourLiteratureInputs.{u,u})
    (hG : ¬ IsMulCommutative G) :
    ∃ (K : Subgroup G) (hK : K.Normal), letI : K.Normal := hK
      ∃ (x g₀ : G) (β : Finset ℕ),
        β ⊆ classPrimes G \ derivedPrimes G ∧
        (orderOf (QuotientGroup.mk' K x)).Coprime
          (leastClassPrime G (classPrimes_nonempty_of_nonabelian hG)) ∧
        (classPrimes G \ (β ∪ cosetGamma K)) ⊆ primeSupport g₀ ∧
        (∀ g : G, x⁻¹ * g ∈ K → β ⊆ primeSupport g) := by
  obtain ⟨K,hK,x,g₀,β,hsub,hα,hβ,hcop⟩ :=
    exists_partition_of_four_literature hLit (classPrimes_nonempty_of_nonabelian hG)
  exact ⟨K,hK,x,g₀,β,hsub,hcop,hα,fun g hg => hβ ⟨g,hg⟩⟩

/-- Theorem 1.2. Apply Proposition 4.2, then use the explicit minimum
in Huppert.explicit_mixture. The same μ proves the bound for every weight. -/
theorem theorem_1_2 [IsSolvable G] (hLit : FourLiteratureInputs.{u,u})
    (hG : ¬ IsMulCommutative G) :
    let p₀ : ℝ := leastClassPrime G (classPrimes_nonempty_of_nonabelian hG)
    ∃ μ : Distribution G,
      (∀ p : PrimeIndex G, (p₀ - 1) / (2 * p₀ - 1) < μ.event (primeEvent p)) ∧
      (∀ w : PrimeIndex G → ℝ, (∀ p, 0 ≤ w p) → (∃ p, 0 < w p) →
        (∑ p, w p) < ((2 * p₀ - 1) / (p₀ - 1)) * maxWeightedScore w) := by
  intro p₀
  have hne := classPrimes_nonempty_of_nonabelian hG
  obtain ⟨K,hK,x,g₀,β,_,hcop,hα,hβ⟩ := proposition_4_2 hLit hG
  letI : K.Normal := hK
  obtain ⟨μ,hμ⟩ := exists_weighted_distribution_of_partition hne K x g₀ β hα
    (fun g => hβ g.val g.property) hcop
  refine ⟨μ, hμ, ?_⟩
  intro w hw hpos
  have hp : 2 ≤ p₀ := Nat.ofNat_le_cast.mpr (two_le_leastClassPrime hne)
  have hc : 0 < (p₀ - 1) / (2 * p₀ - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨y,hy⟩ := μ.exists_weighted_witness_div (primeEvent (G := G)) w _ hc hμ hw hpos
  calc
    (∑ p, w p) < Distribution.score primeEvent w y / ((p₀ - 1) / (2 * p₀ - 1)) := hy
    _ = ((2 * p₀ - 1) / (p₀ - 1)) * Distribution.score primeEvent w y := by
      rw [div_div_eq_mul_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (score_le_maxWeightedScore w y)
      (div_nonneg (by linarith) (by linarith))

/-- The maximum score for the constant weight 1 is exactly σ(G). -/
theorem unit_weight_max :
    maxWeightedScore (G := G) (fun _ => 1) = (sigma G : ℝ) := by
  obtain ⟨x,hx⟩ := exists_score_eq_maxWeightedScore (G := G) (fun _ => 1)
  obtain ⟨y,hy⟩ := exists_primeSupport_card_eq_sigma (G := G)
  apply le_antisymm
  · rw [← hx, score_one_eq_primeSupport_card]
    exact Nat.cast_le.mpr (primeSupport_card_le_sigma x)
  · have h := score_le_maxWeightedScore (fun _ => 1) y
    rwa [score_one_eq_primeSupport_card, hy] at h

/-- The strict least-prime estimate displayed immediately after Theorem 1.2. -/
theorem unit_weight_bound [IsSolvable G] (hLit : FourLiteratureInputs.{u,u})
    (hG : ¬ IsMulCommutative G) :
    let p₀ : ℝ := leastClassPrime G (classPrimes_nonempty_of_nonabelian hG)
    (rho G : ℝ) < (2 * p₀ - 1) / (p₀ - 1) * sigma G ∧
      (2 * p₀ - 1) / (p₀ - 1) * sigma G ≤ 3 * (sigma G : ℝ) := by
  intro p₀
  have hne := classPrimes_nonempty_of_nonabelian hG
  obtain ⟨_, _, h⟩ := theorem_1_2 hLit hG
  have hp : 2 ≤ p₀ := Nat.ofNat_le_cast.mpr (two_le_leastClassPrime hne)
  have h₁ := h (fun _ => 1) (fun _ => zero_le_one) ⟨⟨_, hne.choose_spec⟩, zero_lt_one⟩
  rw [sum_one_primeIndex, unit_weight_max] at h₁
  exact ⟨h₁, mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by linarith : 0 < p₀ - 1)).mpr (by linarith)) (Nat.cast_nonneg _)⟩

/-- Theorem 1.1. Unit weights give the first assertion. The partition
equality case is ruled out by the normalizer graph and the quotient argument. -/
theorem theorem_1_1 [IsSolvable G] (hLit : FourLiteratureInputs.{u,u})
    (hG : ¬ IsMulCommutative G) :
    rho G ≤ 3 * sigma G - 1 ∧ (2 ≤ sigma G → rho G ≤ 3 * sigma G - 2) := by
  obtain ⟨h₁,h₂⟩ := unit_weight_bound hLit hG
  have hstrict : rho G < 3 * sigma G := by exact_mod_cast h₁.trans_le h₂
  refine ⟨Arithmetic.first_bound_sub (Arithmetic.first_bound_of_strict hstrict), ?_⟩
  intro hs
  obtain ⟨K,hK,x,g₀,β,_,hcop,hα,hβ⟩ := proposition_4_2 hLit hG
  letI : K.Normal := hK
  apply Arithmetic.sharp_bound_sub
  apply Arithmetic.sharp_bound_of_no_boundary (Arithmetic.first_bound_of_strict hstrict)
  intro heq
  obtain ⟨ht,hd⟩ := boundary_cardinalities_of_structural_partition
    (classPrimes_nonempty_of_nonabelian hG) K x g₀ β hα
    (fun g => hβ g.val g.property) hcop hs heq
  exact normalizer_graph_extremal_cardinalities_impossible
    (classPrimes G \ derivedPrimes G) Finset.sdiff_subset Finset.sdiff_disjoint ht hs hd

end Main
end Huppert.Paper
