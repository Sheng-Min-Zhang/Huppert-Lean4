import Huppert.NormalSylow

/-!
# Powers in normalizer-centralizer quotients

These universal group lemmas support the transfer-pair construction in
Lemma 2.1(2). They do not assume the existence of those pairs or any
conclusion of the manuscript. All exponents and groups remain symbolic.
-/

namespace Huppert

variable {G : Type*} [Group G]

/-- The normalizer acts trivially on P exactly at the elements of its
centralizer. This exposes the kernel calculation in mathlib. -/
theorem normalizer_action_eq_one_iff (P : Subgroup G)
    (a : Subgroup.normalizer (P : Set G)) :
    P.normalizerMonoidHom a = 1 ↔ (a : G) ∈ Subgroup.centralizer (P : Set G) := by
  rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker]
  rfl

/-- Multiplying a normalizer element on the left by a centralizer element
does not change the induced automorphism of P. -/
theorem normalizer_action_mul_eq_right (P : Subgroup G)
    (y a : Subgroup.normalizer (P : Set G))
    (hy : (y : G) ∈ Subgroup.centralizer (P : Set G)) :
    P.normalizerMonoidHom (y * a) = P.normalizerMonoidHom a := by
  rw [map_mul, (normalizer_action_eq_one_iff P y).mpr hy, one_mul]

/-- A centralizer element times a normalizer element still normalizes P. -/
theorem mul_mem_normalizer_of_centralizer_mem (P : Subgroup G)
    {y a : G} (hy : y ∈ Subgroup.centralizer (P : Set G))
    (ha : a ∈ Subgroup.normalizer (P : Set G)) :
    y * a ∈ Subgroup.normalizer (P : Set G) :=
  (Subgroup.normalizer (P : Set G)).mul_mem
    (Subgroup.centralizer_le_normalizer (P : Set G) hy) ha

/-- If y centralizes P and a normalizes P, then every power of y*a induces
the same automorphism of P as the corresponding power of a. -/
theorem normalizer_action_mul_pow_eq (P : Subgroup G)
    (y a : Subgroup.normalizer (P : Set G))
    (hy : (y : G) ∈ Subgroup.centralizer (P : Set G)) (e : ℕ) :
    P.normalizerMonoidHom ((y * a) ^ e) = P.normalizerMonoidHom (a ^ e) := by
  rw [map_pow, map_pow, normalizer_action_mul_eq_right P y a hy]

/-- The corresponding ambient-group statement: if a^e centralizes P,
then (y*a)^e centralizes P. No commutativity of y and a is required. -/
theorem mul_pow_mem_centralizer_of_pow_mem (P : Subgroup G)
    {y a : G} (hy : y ∈ Subgroup.centralizer (P : Set G))
    (ha : a ∈ Subgroup.normalizer (P : Set G)) (e : ℕ)
    (hpow : a ^ e ∈ Subgroup.centralizer (P : Set G)) :
    (y * a) ^ e ∈ Subgroup.centralizer (P : Set G) := by
  let yN : Subgroup.normalizer (P : Set G) :=
    ⟨y, Subgroup.centralizer_le_normalizer (P : Set G) hy⟩
  let aN : Subgroup.normalizer (P : Set G) := ⟨a, ha⟩
  have haction : P.normalizerMonoidHom ((yN * aN) ^ e) = 1 := by
    rw [normalizer_action_mul_pow_eq P yN aN hy e]
    exact (normalizer_action_eq_one_iff P (aN ^ e)).mpr hpow
  exact (normalizer_action_eq_one_iff P ((yN * aN) ^ e)).mp haction

/-- An element of N(P), raised to [N(P):C(P)], centralizes P.
This is the power-to-index theorem in the quotient N(P)/C(P).
It is valid without a finiteness hypothesis, with mathlib's index convention. -/
theorem pow_normalizer_centralizer_index_mem (P : Subgroup G)
    {a : G} (ha : a ∈ Subgroup.normalizer (P : Set G)) :
    a ^ (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G)) ∈ Subgroup.centralizer (P : Set G) := by
  exact Subgroup.pow_index_mem
    ((Subgroup.centralizer (P : Set G)).subgroupOf
      (Subgroup.normalizer (P : Set G))) ⟨a, ha⟩

/-- Any multiple of the normalizer-centralizer index also gives a
centralizing power. -/
theorem pow_mem_centralizer_of_normalizer_index_dvd (P : Subgroup G)
    {a : G} (ha : a ∈ Subgroup.normalizer (P : Set G)) {e : ℕ}
    (he : (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G)) ∣ e) :
    a ^ e ∈ Subgroup.centralizer (P : Set G) := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_mul]
  exact (Subgroup.centralizer (P : Set G)).pow_mem
    (pow_normalizer_centralizer_index_mem P ha) k

/-- The local index inside K yields a centralizing power in the ambient
group after including the local subgroup P. -/
theorem pow_local_normalizer_index_mem_ambient_centralizer
    (K : Subgroup G) (P : Subgroup K) (a : K)
    (ha : a ∈ Subgroup.normalizer (P : Set K)) :
    (a : G) ^ (Subgroup.centralizer (P : Set K)).relIndex
      (Subgroup.normalizer (P : Set K)) ∈
      Subgroup.centralizer (P.map K.subtype : Set G) := by
  change a ^ (Subgroup.centralizer (P : Set K)).relIndex
    (Subgroup.normalizer (P : Set K)) ∈
    (Subgroup.centralizer (P.map K.subtype : Set G)).comap K.subtype
  rw [← centralizer_subtype_eq_comap K P]
  exact pow_normalizer_centralizer_index_mem P ha

/-- A form using the named local index r and an arbitrary multiple e. -/
theorem pow_mem_ambient_centralizer_of_local_index_dvd
    (K : Subgroup G) (P : Subgroup K) (a : K)
    (ha : a ∈ Subgroup.normalizer (P : Set K)) {r e : ℕ}
    (hr : (Subgroup.centralizer (P : Set K)).relIndex
      (Subgroup.normalizer (P : Set K)) = r) (he : r ∣ e) :
    (a : G) ^ e ∈ Subgroup.centralizer (P.map K.subtype : Set G) := by
  change a ^ e ∈
    (Subgroup.centralizer (P.map K.subtype : Set G)).comap K.subtype
  rw [← centralizer_subtype_eq_comap K P]
  exact pow_mem_centralizer_of_normalizer_index_dvd P ha (hr.symm ▸ he)

/-- A local normalizer element also normalizes the included subgroup in G. -/
theorem local_normalizer_mem_ambient_normalizer
    (K : Subgroup G) (P : Subgroup K) (a : K)
    (ha : a ∈ Subgroup.normalizer (P : Set K)) :
    (a : G) ∈ Subgroup.normalizer (P.map K.subtype : Set G) := by
  exact Subgroup.le_normalizer_map (H := P) K.subtype
    (Subgroup.mem_map.mpr ⟨a, ha, rfl⟩)

/-- Local and ambient centralization agree for elements of K. -/
theorem mem_ambient_centralizer_iff_mem_local_centralizer
    (K : Subgroup G) (P : Subgroup K) (a : K) :
    (a : G) ∈ Subgroup.centralizer (P.map K.subtype : Set G) ↔
      a ∈ Subgroup.centralizer (P : Set K) := by
  change a ∈ (Subgroup.centralizer (P.map K.subtype : Set G)).comap K.subtype ↔
    a ∈ Subgroup.centralizer (P : Set K)
  rw [centralizer_subtype_eq_comap K P]

/-- Failure to centralize locally remains failure to centralize after
including P and a in the ambient group. -/
theorem local_noncentralizer_not_mem_ambient_centralizer
    (K : Subgroup G) (P : Subgroup K) (a : K)
    (ha : a ∉ Subgroup.centralizer (P : Set K)) :
    (a : G) ∉ Subgroup.centralizer (P.map K.subtype : Set G) := by
  intro h
  exact ha ((mem_ambient_centralizer_iff_mem_local_centralizer K P a).mp h)

/-- Index greater than one supplies an element of the normalizer outside
the centralizer. Applied with ambient group K, this gives the required a:K. -/
theorem exists_normalizer_not_centralizer_of_one_lt_index (P : Subgroup G)
    (hindex : 1 < (Subgroup.centralizer (P : Set G)).relIndex
      (Subgroup.normalizer (P : Set G))) :
    ∃ a : G, a ∈ Subgroup.normalizer (P : Set G) ∧
      a ∉ Subgroup.centralizer (P : Set G) := by
  by_contra hn
  have hle : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) := by
    intro a ha
    by_contra hnot
    exact hn ⟨a, ha, hnot⟩
  exact (ne_of_gt hindex) (Subgroup.relIndex_eq_one.mpr hle)

/-- Multiplying by an element that centralizes P cannot turn a
noncentralizing element into a centralizing one. -/
theorem mul_not_mem_centralizer_of_mem_of_not_mem (P : Subgroup G)
    {y a : G} (hy : y ∈ Subgroup.centralizer (P : Set G))
    (ha : a ∉ Subgroup.centralizer (P : Set G)) :
    y * a ∉ Subgroup.centralizer (P : Set G) := by
  intro hmul
  have hcancel := (Subgroup.centralizer (P : Set G)).mul_mem
    ((Subgroup.centralizer (P : Set G)).inv_mem hy) hmul
  exact ha (by simpa using hcancel)

end Huppert
