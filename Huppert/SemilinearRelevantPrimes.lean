import Huppert.SemilinearScalarBlock

/-!
# Finite relevant primes for an arbitrary prescribed set

Only prime divisors of the finite ambient group order can have nontrivial
Sylow action. Filtering that symbolic finite set by tau and by existence
of an actual scalar-free Sylow witness supplies the finite family used
for simultaneous residue constraints. No group, subgroup, or orbit is
enumerated or evaluated.
-/

namespace Huppert.LinearClassification

/-- The relevant part of any set tau is bounded by the ambient order. -/
noncomputable def relevantPrimes (H : Type*) (tau : Set ℕ) : Finset ℕ := by
  classical
  exact (Nat.card H).primeFactors.filter (fun q => q ∈ tau)

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]

theorem mem_relevantPrimes (tau : Set ℕ) (q : ℕ) :
    q ∈ relevantPrimes H tau ↔ q ∈ tau ∧ q.Prime ∧ q ∣ Nat.card H := by
  classical
  rw [relevantPrimes, Finset.mem_filter,
    Nat.mem_primeFactors_of_ne_zero (Nat.card_pos (α := H)).ne']
  tauto

omit [Fintype H] in
/-- Any nontrivial actual Sylow action forces the prime into the order
of the original acting group, independently of faithfulness. -/
theorem prime_dvd_card_of_nontrivial_sylow_action
    (rho : Representation K H W) {q : ℕ} (hq : q.Prime) (Q : Sylow q H)
    (hact : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) : q ∣ Nat.card H := by
  letI : Fact q.Prime := ⟨hq⟩
  have hQne : Q.toSubgroup ≠ ⊥ := by
    intro hbot
    obtain ⟨g, hg, w, hw⟩ := hact
    have hgone : g = 1 := Subgroup.mem_bot.mp (hbot ▸ hg)
    subst g
    apply hw
    rw [map_one]
    rfl
  have hd : q ∣ Nat.card Q := Q.isPGroup'.card_eq_or_dvd.resolve_left
    (fun h => hQne (Subgroup.card_eq_one.mp h))
  exact hd.trans Q.toSubgroup.card_subgroup_dvd_card

theorem mem_relevantPrimes_of_nontrivial_sylow_action
    (rho : Representation K H W) (tau : Set ℕ) {q : ℕ} (hqtau : q ∈ tau)
    (hq : q.Prime) (Q : Sylow q H)
    (hact : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w) : q ∈ relevantPrimes H tau :=
  (mem_relevantPrimes tau q).mpr
    ⟨hqtau, hq, prime_dvd_card_of_nontrivial_sylow_action rho hq Q hact⟩

end Huppert.LinearClassification

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage LinearClassification

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}
variable (E : Type*) [Field E] [Algebra K E]

/-- A relevant scalar-free prime has an actual ambient Sylow witness;
the fixed-block and nontrivial-action conditions are recorded explicitly. -/
def System.ScalarFreeAmbientPrime (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (q : ℕ) : Prop :=
  ∃ hq : q.Prime, ∃ Q : Sylow q H,
    ∃ hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V,
      (∃ g ∈ Q, ∃ w : W, rho g w ≠ w) ∧
      (S.blockImageSylow hq Q hQ U).toSubgroup ⊓ (galoisPart K E model.hom).ker = ⊥

/-- A finite family of exactly the scalar-free relevant primes in tau. -/
noncomputable def System.scalarFreePrimes (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) : Finset ℕ := by
  classical
  exact (relevantPrimes H tau).filter (S.ScalarFreeAmbientPrime E U model)

theorem System.mem_scalarFreePrimes (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (q : ℕ) :
    q ∈ S.scalarFreePrimes E U model tau ↔
      q ∈ tau ∧ S.ScalarFreeAmbientPrime E U model q := by
  classical
  rw [System.scalarFreePrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hscalar⟩
    exact ⟨((mem_relevantPrimes tau q).mp hq).1, hscalar⟩
  · rintro ⟨hqtau, hscalar⟩
    obtain ⟨hq, Q, hQ, hact, hker⟩ := hscalar
    exact ⟨mem_relevantPrimes_of_nontrivial_sylow_action rho tau hqtau hq Q hact,
      hq, Q, hQ, hact, hker⟩

/-- A nontrivial Sylow fixing a nonzero base coordinate must be in the
scalar-free branch; the scalar-intersection branch was proved impossible. -/
theorem System.scalarFreeAmbientPrime_of_fixed_nonzero_coordinate
    (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : q.Prime) (Q : Sylow q H)
    (hQ : ∀ g ∈ Q, ∀ V : S.blocks, translate rho g (V : Submodule K W) = V)
    (hact : ∃ g ∈ Q, ∃ w : W, rho g w ≠ w)
    (u : (U : Submodule K W)) (hu : u ≠ 0)
    (hfixed : ∀ g ∈ Q, rho g (u : W) = (u : W)) :
    S.ScalarFreeAmbientPrime E U model q := by
  refine ⟨hq, Q, hQ, hact, ?_⟩
  by_contra hscalar
  obtain ⟨g, hg, hmove⟩ :=
    S.ambient_sylows_move_nonzero_of_ambient_scalar_intersection E U model hq Q hQ
      hscalar Q hQ u hu
  exact hmove (hfixed g hg)

/-- The odd-prime CRT family additionally removes the central prime b
and the separately handled prime two. -/
noncomputable def System.oddScalarFreePrimes (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) : Finset ℕ :=
  ((S.scalarFreePrimes E U model tau).erase b).erase 2

theorem System.mem_oddScalarFreePrimes (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b q : ℕ) :
    q ∈ S.oddScalarFreePrimes E U model tau b ↔
      q ≠ 2 ∧ q ≠ b ∧ q ∈ tau ∧ S.ScalarFreeAmbientPrime E U model q := by
  simp only [System.oddScalarFreePrimes, Finset.mem_erase,
    System.mem_scalarFreePrimes]

end Huppert.RepresentationBlocks
