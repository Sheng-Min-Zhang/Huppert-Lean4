import Huppert.SemilinearRelevantPrimes
import Huppert.SemilinearModulusFamily

/-!
# The actual odd-prime family and its selected moduli

All degree, primality, and oddness inputs to arithmetic selection are
derived from the actual scalar-free ambient Sylow witnesses. The index
type is a subtype of the proved finite relevant-prime set.
-/

namespace Huppert.RepresentationBlocks

open SemilinearAction RepresentationImage SemilinearModulusFamily

variable {K H W : Type*} [Field K] [Group H] [Fintype H]
  [AddCommGroup W] [Module K W]
variable {rho : Representation K H W}
variable (E : Type*) [Field E] [Algebra K E]

theorem System.scalarFreeAmbientPrime_prime (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : S.ScalarFreeAmbientPrime E U model q) : q.Prime := by
  obtain ⟨hq, _⟩ := hq
  exact hq

theorem System.oddScalarFreePrime_prime (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) (i : S.oddScalarFreePrimes E U model tau b) : (i : ℕ).Prime :=
  S.scalarFreeAmbientPrime_prime E U model
    ((S.mem_oddScalarFreePrimes E U model tau b i).mp i.property).2.2.2

instance System.oddScalarFreePrime_fact (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) (i : S.oddScalarFreePrimes E U model tau b) :
    Fact (i : ℕ).Prime :=
  ⟨S.oddScalarFreePrime_prime E U model tau b i⟩

theorem System.oddScalarFreePrime_odd (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) (i : S.oddScalarFreePrimes E U model tau b) : Odd (i : ℕ) :=
  (S.oddScalarFreePrime_prime E U model tau b i).odd_of_ne_two
    ((S.mem_oddScalarFreePrimes E U model tau b i).mp i.property).1

variable [Fintype K] [Finite E] [Representation.IsIrreducible rho]

/-- The actual scalar-free image has positive q-power Galois order,
so its prime divides the degree of the actual model field. -/
theorem System.scalarFreeAmbientPrime_dvd_degree (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    {q : ℕ} (hq : S.ScalarFreeAmbientPrime E U model q) : q ∣ Module.finrank K E := by
  obtain ⟨hq, Q, hQ, hact, hscalar⟩ := hq
  obtain ⟨_, _, _, _, hdegree⟩ :=
    SemilinearScalarKernel.galois_image_positive_prime_power K E model.hom hq
      (S.blockImageSylow hq Q hQ U).toSubgroup (S.blockImageSylow hq Q hQ U).isPGroup'
      (S.blockImageSylow_ne_bot hq Q hQ hact U) hscalar
  exact hdegree

theorem System.oddScalarFreePrime_dvd_degree (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) (i : S.oddScalarFreePrimes E U model tau b) :
    (i : ℕ) ∣ Module.finrank K E :=
  S.scalarFreeAmbientPrime_dvd_degree E U model
    ((S.mem_oddScalarFreePrimes E U model tau b i).mp i.property).2.2.2

/-- One-line arithmetic selection for the complete actual odd-prime
family, with every input proved from its membership witnesses. -/
noncomputable def System.selectedOddModuli (S : System rho) (U : S.blocks)
    (model : Model K E (representation (blockRepresentation rho (U : Submodule K W))))
    (tau : Set ℕ) (b : ℕ) :
    SelectedModuli K E (fun i : S.oddScalarFreePrimes E U model tau b => (i : ℕ)) :=
  selectModuli K E (fun i : S.oddScalarFreePrimes E U model tau b => (i : ℕ))
    (S.oddScalarFreePrime_prime E U model tau b)
    (S.oddScalarFreePrime_odd E U model tau b) Subtype.val_injective
    (S.oddScalarFreePrime_dvd_degree E U model tau b)

end Huppert.RepresentationBlocks
