import Huppert.SylowCriterion
import Huppert.SylowCentralizerCount
import Huppert.FiniteCover

namespace Huppert
variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

noncomputable def sylowCentralizerCell (P : Sylow p G) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => g ∈ Subgroup.centralizer (P : Set G))

@[simp] theorem mem_sylowCentralizerCell (P : Sylow p G) (g : G) :
    g ∈ sylowCentralizerCell P ↔ g ∈ Subgroup.centralizer (P : Set G) := by
  classical
  simp [sylowCentralizerCell]

theorem sylowCentralizerCell_card (P : Sylow p G) :
    (sylowCentralizerCell P).card = Nat.card ↥(Subgroup.centralizer (P : Set G)) := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun g => g ∈ Subgroup.centralizer (P : Set G))).symm

/-- If no class size detects p, the Sylow p-subgroup is central. The proof
uses equality in a union count, including the identity common to all cells. -/
theorem sylow_le_center_of_no_class_divisibility (hp : p.Prime) (P : Sylow p G)
    (hnot : ∀ g : G, ¬ p ∣ classSize g) :
    (P : Subgroup G) ≤ Subgroup.center G := by
  classical
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  let n := normalizerCentralizerIndex P
  let c := Nat.card ↥(Subgroup.centralizer (P : Set G))
  have hvolume : Fintype.card G = n * (Fintype.card (Sylow p G) * c) := by
    have h := sylow_centralizer_volume hp P
    rw [Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card (α := Sylow p G)] at h
    simpa only [mul_comm n] using h.symm
  have hbad (g : G) : ¬ p ∣ classSize g ↔ ∃ Q : Sylow p G, g ∈ sylowCentralizerCell Q := by
    simp only [mem_sylowCentralizerCell]
    exact not_dvd_classSize_iff_exists_sylow_centralized hp g
  have hcell (Q : Sylow p G) : (sylowCentralizerCell Q).card ≤ c := by
    rw [sylowCentralizerCell_card]
    exact (sylow_centralizer_card_eq hp Q P).le
  have hzero : (Distribution.uniform : Distribution G).event (fun g => p ∣ classSize g) = 0 := by
    simp [Distribution.event, hnot]
  have hlower := Distribution.uniform_event_ge_of_finite_cover
    sylowCentralizerCell (fun g : G => p ∣ classSize g) c n
    (normalizerCentralizerIndex_pos P) hbad hcell hvolume
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (normalizerCentralizerIndex_pos P)
  have hone : n = 1 := by
    have hrecip : (1 : ℝ) ≤ 1 / (n : ℝ) := by rw [hzero] at hlower; linarith
    have hleR : (n : ℝ) ≤ 1 := by
      simpa only [one_mul] using (le_div_iff₀ hnR).mp hrecip
    have hle : n ≤ 1 := by exact_mod_cast hleR
    have hn := normalizerCentralizerIndex_pos P
    omega
  have heq : (Distribution.uniform : Distribution G).event (fun g => p ∣ classSize g) =
      1 - 1 / (n : ℝ) := by rw [hzero, hone]; norm_num
  obtain ⟨_, hdisj⟩ := Distribution.equality_of_uniform_finite_cover
    sylowCentralizerCell (fun g : G => p ∣ classSize g) c n
    (normalizerCentralizerIndex_pos P) hbad hcell hvolume heq
  have hC (g : G) : g ∈ Subgroup.centralizer (P : Set G) := by
    obtain ⟨Q, hQ⟩ := (not_dvd_classSize_iff_exists_sylow_centralized hp g).mp (hnot g)
    have hQP : Q = P := by
      by_contra hne
      have h1Q : (1 : G) ∈ sylowCentralizerCell Q := by simp
      have h1P : (1 : G) ∈ sylowCentralizerCell P := by simp
      exact Finset.disjoint_left.mp (hdisj hne) h1Q h1P
    simpa only [hQP] using hQ
  intro z hz
  apply Subgroup.mem_center_iff.mpr
  intro g
  exact (Subgroup.mem_centralizer_iff.mp (hC g) z hz).symm

/-- A class-size prime is exactly a prime dividing the index of the center. -/
theorem mem_classPrimes_iff_dvd_center_index (hp : p.Prime) :
    p ∈ classPrimes G ↔ p ∣ (Subgroup.center G).index := by
  classical
  constructor
  · intro hclass
    by_contra hnot
    obtain ⟨P, hP⟩ := (not_dvd_index_iff_exists_sylow_le hp (Subgroup.center G)).mp hnot
    obtain ⟨g, hg⟩ := mem_classPrimes.mp hclass
    have hcentral : g ∈ Subgroup.centralizer (P : Set G) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      exact (Subgroup.mem_center_iff.mp (hP hz) g).symm
    exact ((not_dvd_classSize_iff_exists_sylow_centralized hp g).mpr ⟨P, hcentral⟩)
      (mem_primeSupport.mp hg).2
  · intro hdiv
    by_contra hnot
    have hnone (g : G) : ¬ p ∣ classSize g := by
      intro hg
      exact hnot (mem_classPrimes.mpr ⟨g, mem_primeSupport.mpr ⟨hp, hg⟩⟩)
    have hP := sylow_le_center_of_no_class_divisibility hp (chosenSylow p G) hnone
    exact ((not_dvd_index_iff_exists_sylow_le hp (Subgroup.center G)).mpr
      ⟨chosenSylow p G, hP⟩) hdiv

/-- The exact prime-set identity used to bound all local normalizer indices. -/
theorem classPrimes_eq_center_index_primeFactors :
    classPrimes G = (Subgroup.center G).index.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (Subgroup.center G).index_ne_zero_of_finite]
  constructor
  · intro hp
    have hpprime := prime_of_mem_classPrimes hp
    exact ⟨hpprime, (mem_classPrimes_iff_dvd_center_index hpprime).mp hp⟩
  · rintro ⟨hpprime, hp⟩
    exact (mem_classPrimes_iff_dvd_center_index hpprime).mpr hp

end Huppert
