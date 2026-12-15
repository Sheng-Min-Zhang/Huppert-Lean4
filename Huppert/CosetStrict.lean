import Huppert.CosetCounting
import Huppert.CosetPowers
import Huppert.NormalizerAction

namespace Huppert
variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- Replacing the exact index by any positive lower bound weakens the
probability estimate in the required direction. -/
theorem uniform_coset_bound_of_index_ge (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K)
    (r : ℕ) (hr : 0 < r) (hindex : r ≤ normalizerCentralizerIndex P) :
    1 - 1 / (r : ℝ) ≤
      (Distribution.uniform : Distribution (CosetSample K x)).event
        (fun g => p ∣ classSize g.val) := by
  have hbound := uniform_coset_classSize_bound hp K hK x P
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hindexR : (r : ℝ) ≤ normalizerCentralizerIndex P := Nat.cast_le.mpr hindex
  have hinv := one_div_le_one_div_of_le hrR hindexR
  linarith

/-- Equality in a weaker bound forces the exact normalizer index to equal
that bound. -/
theorem coset_index_eq_of_uniform_equality (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K)
    (r : ℕ) (hr : 0 < r) (hindex : r ≤ normalizerCentralizerIndex P)
    (heq : (Distribution.uniform : Distribution (CosetSample K x)).event
      (fun g => p ∣ classSize g.val) = 1 - 1 / (r : ℝ)) :
    normalizerCentralizerIndex P = r := by
  have hbound := uniform_coset_classSize_bound hp K hK x P
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnR : (0 : ℝ) < normalizerCentralizerIndex P :=
    Nat.cast_pos.mpr (normalizerCentralizerIndex_pos P)
  have hinv : 1 / (r : ℝ) ≤ 1 / (normalizerCentralizerIndex P : ℝ) := by
    rw [heq] at hbound
    linarith
  have hleR : (normalizerCentralizerIndex P : ℝ) ≤ r := by
    simpa only [one_mul] using (div_le_div_iff₀ hrR hnR).mp hinv
  exact Nat.le_antisymm (Nat.cast_le.mp hleR) hindex

/-- The actual group elements needed for strictification at equality.
The recipient detects p, the donor does not, and every class-size prime
at the donor is also detected at the recipient. -/
theorem coset_transfer_pair_at_equality (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ K.index) (x : G) (P : Sylow p K)
    (hindex : 1 < normalizerCentralizerIndex P)
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime (normalizerCentralizerIndex P))
    (heq : (Distribution.uniform : Distribution (CosetSample K x)).event
      (fun g => p ∣ classSize g.val) = 1 - 1 / (normalizerCentralizerIndex P : ℝ)) :
    ∃ u v : CosetSample K x,
      p ∣ classSize u.val ∧ ¬ p ∣ classSize v.val ∧
      ∀ q : ℕ, q ∣ classSize v.val → q ∣ classSize u.val := by
  classical
  obtain ⟨hsize, hdisj⟩ := uniform_coset_bound_equality hp K hK x P heq
  have hpos : 0 < (sylowCosetCell K x P).card := by
    rw [hsize P]
    exact Nat.card_pos
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hyC := (mem_sylowCosetCell K x P y).mp hy
  obtain ⟨a, haN, haC⟩ := exists_normalizer_not_centralizer_of_one_lt_index
    P.toSubgroup hindex
  obtain ⟨e, _, he, hne⟩ := exists_coset_power_exponent
    (orderOf (QuotientGroup.mk' K x)) (normalizerCentralizerIndex P)
    (orderOf_pos _) (normalizerCentralizerIndex_pos P) hcop
  let u : CosetSample K x := ⟨y.val * (a : G), by
    simpa only [mul_assoc] using K.mul_mem y.property a.property⟩
  let v : CosetSample K x := ⟨u.val ^ e, pow_mem_coset K x u.val e u.property he⟩
  have haN' := local_normalizer_mem_ambient_normalizer K P.toSubgroup a haN
  have haC' := local_noncentralizer_not_mem_ambient_centralizer K P.toSubgroup a haC
  have haPow : (a : G) ^ e ∈
      Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) :=
    pow_mem_ambient_centralizer_of_local_index_dvd K P.toSubgroup a haN rfl hne
  have huC : u.val ∉ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) :=
    mul_not_mem_centralizer_of_mem_of_not_mem (P.toSubgroup.map K.subtype) hyC haC'
  have hvC : v.val ∈ Subgroup.centralizer (P.toSubgroup.map K.subtype : Set G) :=
    mul_pow_mem_centralizer_of_pow_mem (P.toSubgroup.map K.subtype) hyC haN' e haPow
  have huprime : p ∣ classSize u.val := by
    by_contra hnot
    obtain ⟨Q, hQ⟩ :=
      (not_dvd_classSize_iff_exists_sylow_normal_centralized hp K hK u.val).mp hnot
    have hvQ : v.val ∈ Subgroup.centralizer (Q.toSubgroup.map K.subtype : Set G) :=
      (Subgroup.centralizer (Q.toSubgroup.map K.subtype : Set G)).pow_mem hQ e
    have hQP : Q = P := by
      by_contra hneQP
      exact Finset.disjoint_left.mp (hdisj hneQP)
        ((mem_sylowCosetCell K x Q v).mpr hvQ)
        ((mem_sylowCosetCell K x P v).mpr hvC)
    rw [hQP] at hQ
    exact huC hQ
  have hvprime : ¬ p ∣ classSize v.val :=
    (not_dvd_classSize_iff_exists_sylow_normal_centralized hp K hK v.val).mpr ⟨P, hvC⟩
  exact ⟨u, v, huprime, hvprime, fun q hq => class_prime_of_power u.val e hq⟩

/-- A common distribution strictly improves the bound for every prime in
a finite prescribed set. All transfer pairs are constructed from the group;
the only index assumption is the one in the manuscript's coset lemma.
The proof in fact needs r ≥ 2, rather than primality of r. -/
theorem exists_strict_coset_distribution (K : Subgroup G) [K.Normal] (x : G)
    (s : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (Ps : (p : ℕ) → Sylow p K)
    (hprime : ∀ p ∈ s, p.Prime)
    (hK : ∀ p ∈ s, ¬ p ∣ K.index)
    (hindex : ∀ p ∈ s, r ≤ normalizerCentralizerIndex (Ps p))
    (hcop : (orderOf (QuotientGroup.mk' K x)).Coprime r) :
    ∃ ν : Distribution (CosetSample K x),
      ∀ p ∈ s, 1 - 1 / (r : ℝ) < ν.event (fun g => p ∣ classSize g.val) := by
  apply Distribution.strictify_uniform (fun p (g : CosetSample K x) => p ∣ classSize g.val)
    s (fun _ => 1 - 1 / (r : ℝ))
  · intro p hp
    exact uniform_coset_bound_of_index_ge (hprime p hp) K (hK p hp) x (Ps p)
      r (by omega) (hindex p hp)
  · intro p hp heq
    have hni := coset_index_eq_of_uniform_equality (hprime p hp) K (hK p hp)
      x (Ps p) r (by omega) (hindex p hp) heq
    apply coset_transfer_pair_at_equality (hprime p hp) K (hK p hp) x (Ps p)
    · omega
    · simpa only [hni] using hcop
    · simpa only [hni] using heq

end Huppert
