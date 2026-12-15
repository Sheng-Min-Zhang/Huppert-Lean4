import Huppert
import Lean.Util.CollectAxioms

#print axioms Huppert.classSize_eq_orbit_ncard
#print axioms Huppert.classSize_map_dvd
#print axioms Huppert.classSize_pow_dvd
#print axioms Huppert.not_dvd_classSize_iff_exists_sylow_centralized
#print axioms Huppert.Distribution.exists_weighted_witness_div
#print axioms Huppert.Distribution.exists_simultaneous_transfer
#print axioms Huppert.Distribution.exists_strict_event_distribution
#print axioms Huppert.distribution_from_partition
#print axioms Huppert.Distribution.uniform_expectation_lt
#print axioms Huppert.first_bound_of_partition_cover
#print axioms Huppert.Arithmetic.partition_boundary_analysis
#print axioms Huppert.Bipartite.exists_right_with_two_left_neighbors
#print axioms Huppert.AffineSum.permHom
#print axioms Huppert.coset_lemma_uniform
#print axioms Huppert.coset_lemma_strict
#print axioms Huppert.coset_transfer_pair_at_equality
#print axioms Huppert.dvd_card_commutator_iff_one_lt_normalizerCentralizerIndex
#print axioms Huppert.exists_class_meeting_derived_subset_gt_half
#print axioms Huppert.derivedPrimes_card_bound_sub_of_nonabelian
#print axioms Huppert.classPrimes_eq_center_index_primeFactors
#print axioms Huppert.leastClassPrime_le_normalizerCentralizerIndex
#print axioms Huppert.exists_weighted_distribution_of_partition
#print axioms Huppert.exists_weighted_witness_of_partition
#print axioms Huppert.weighted_bound_of_structural_partition
#print axioms Huppert.first_bound_of_structural_partition
#print axioms Huppert.exists_multiplier_extension_of_transitive_normal
#print axioms Huppert.orbit_ncard_dvd_of_surjective_equivariant
#print axioms Huppert.exists_block_affine_hom_of_transitive_normal
#print axioms Huppert.BlockCoordinates.assemble_bijective
#print axioms Huppert.BlockCoordinates.coordinates_smul
#print axioms Huppert.BlockCoordinates.affine_block_lemma_of_internal
#print axioms Huppert.PrimeSelection.manuscript_prime_selection
#print axioms Huppert.PrimeModuli.pairwise_coprime_moduli
#print axioms Huppert.SimultaneousResidues.exists_nat_affine_eq_lt
#print axioms Huppert.Coloring.coloring_lemma
#print axioms Huppert.AffineDichotomy.stabilizer_index_of_nontrivial_kernel
#print axioms Huppert.AffineDichotomy.prime_power_orbits_of_trivial_kernel
#print axioms Huppert.MinimalQuotient.exists_minimal_with_derived_exclusion
#print axioms Huppert.MinimalQuotient.exists_prime_lost_by_normal_quotient
#print axioms Huppert.normal_pSubgroup_le_center_of_not_mem_derivedPrimes
#print axioms Huppert.MinimalStructure.frattini_eq_bot
#print axioms Huppert.ProductSurjectivity.surjective_of_sylow_normal_generators
#print axioms Huppert.ProductSurjectivity.normalClosure_eq_top_of_prime_normal_factor

#check Huppert.first_bound_of_partition_cover
#check Huppert.distribution_from_partition
#check Huppert.Distribution.exists_strict_event_distribution
#check Huppert.coset_lemma_strict
#check Huppert.exists_class_meeting_derived_subset_gt_half
#check Huppert.exists_weighted_distribution_of_partition
#check Huppert.weighted_bound_of_structural_partition
#check Huppert.BlockCoordinates.affine_block_lemma_of_internal
#check Huppert.PrimeSelection.manuscript_prime_selection
#check Huppert.Coloring.coloring_lemma
#check Huppert.MinimalStructure.frattini_eq_bot

#print axioms Huppert.center_inf_commutator_le_frattini
#print axioms Huppert.MinimalStructure.center_eq_bot
#print axioms Huppert.ComplementReduction.exists_complement_and_semidirect
#print axioms Huppert.exists_socle_directProduct
#print axioms Huppert.fitting_eq_socle
#print axioms Huppert.IsMinimalNormal.exists_prime_exponent_and_card
#print axioms Huppert.IsMinimalNormal.linearRepresentation_isIrreducible
#print axioms Huppert.IsMinimalNormal.linearRepresentation_isSimpleModule
#print axioms Huppert.MinimalStructure.not_dvd_card_socle
#print axioms Huppert.MinimalStructure.exists_central_prime_order_element_fixedPointFree
#print axioms Huppert.normalHallSubgroup_quotient_isMulCommutative
#print axioms Huppert.MinimalStructure.minimal_lemma
#print axioms Huppert.ProductFrobenius.product_lemma
#print axioms Huppert.SemilinearFixedPoint.automorphismPart_eq_one_of_prime_order
#print axioms Huppert.FiniteFieldResidueMultiplier.exists_multiplier
#print axioms Huppert.FiniteFieldGaloisCoordinates.fieldResidue_galois
#print axioms Huppert.SemilinearPrimePowerAffine.affine_two_power_isPGroup

#check Huppert.MinimalStructure.minimal_lemma
#check Huppert.ProductFrobenius.product_lemma
#check Huppert.IsMinimalNormal.linearRepresentation_isIrreducible
#check Huppert.SemilinearFixedPoint.automorphismPart_eq_one_of_prime_order
#check Huppert.FiniteFieldResidueMultiplier.exists_multiplier
#check Huppert.FiniteFieldGaloisCoordinates.fieldResidue_galois

#print axioms Huppert.RepresentationBlocks.exists_minimal_system
#print axioms Huppert.RepresentationBlocks.blockRepresentation_isIrreducible
#print axioms Huppert.RepresentationBlocks.blockRepresentation_isPrimitive
#print axioms Huppert.RepresentationBlocks.prime_order_stabilizes_blocks
#print axioms Huppert.RepresentationBlocks.block_prime_order_image
#print axioms Huppert.SemilinearAction.Model.central_prime_scalar
#print axioms Huppert.SemilinearColorKernel.coprime_subgroup_fixes_residue
#print axioms Huppert.SemilinearTwoAction.exists_model_residue_excluding_every_sylow
#print axioms Huppert.InvariantSylow.exists_invariant_sylow_containing
#print axioms Huppert.CoprimeAction.normalHall_centralizer_index_gives_edge
#print axioms Huppert.CoprimeAction.exists_neighbor_of_normalHall_complement
#print axioms Huppert.CoprimeAction.normalHall_commutator_data_of_unique_neighbor
#print axioms Huppert.CoprimeAction.quotient_map_le_center_of_commutator_le
#print axioms Huppert.remaining_prime_dvd_classSize
#print axioms Huppert.alpha_subset_primeSupport_of_index_cover
#print axioms Huppert.primeSupport_left_subset_lift_of_commute_of_coprime
#print axioms Huppert.ProductFrobenius.exists_partition_coset_of_factor_epimorphisms
#print axioms Huppert.ProductFrobenius.exists_commuting_hall_normal_generator
#print axioms Huppert.exists_isHallFor_le_of_disjoint_derivedPrimes

#check Huppert.RepresentationBlocks.blockRepresentation_isPrimitive
#check Huppert.SemilinearTwoAction.exists_model_residue_excluding_every_sylow
#check Huppert.CoprimeAction.normalHall_commutator_data_of_unique_neighbor
#check Huppert.ProductFrobenius.exists_partition_coset_of_factor_epimorphisms
#check Huppert.ProductFrobenius.exists_commuting_hall_normal_generator
#check Huppert.alpha_subset_primeSupport_of_index_cover

#print axioms Huppert.LinearClassification.exists_nonzero_full_support_of_primitive
#print axioms Huppert.LinearClassification.exists_actual_block_full_support
#print axioms Huppert.LinearClassification.isSemilinear_block_image_iff
#print axioms Huppert.RepresentationBlocks.System.blockImageSylow_semilinear_dichotomy
#print axioms Huppert.RepresentationBlocks.System.affine_block_of_model
#print axioms Huppert.BlockCoordinates.exists_fullSupport_with_affine_residues
#print axioms Huppert.BlockCoordinates.exists_central_threeColor_vector
#print axioms Huppert.SemidirectPartition.exists_partition_data_of_semidirect_factors
#print axioms Huppert.SemidirectPartition.weighted_bound_of_semidirect_factors
#print axioms Huppert.SemidirectPartition.first_bound_of_semidirect_factors
#print axioms Huppert.second_bound_of_structural_partition
#print axioms Huppert.second_bound_sub_of_structural_partition
#print axioms Huppert.SemidirectPartition.second_bound_of_semidirect_factors
#print axioms Huppert.normalizer_graph_extremal_cardinalities_impossible

#check Huppert.LinearClassification.LiuYangQuotedInput
#check Huppert.LinearClassification.CliffordHomogeneousDecompositionInput
#check Huppert.LinearClassification.exists_nonzero_full_support_of_primitive
#check Huppert.RepresentationBlocks.System.affine_block_of_model
#check Huppert.SemidirectPartition.exists_partition_data_of_semidirect_factors
#check Huppert.SemidirectPartition.second_bound_of_semidirect_factors

-- Final manuscript endpoints: internal linear/partition premises are discharged.
#check Huppert.LinearClassification.semilinearBranch
#check Huppert.LinearClassification.linearInput_of_four_literature
#check Huppert.exists_partition_of_four_literature
#check Huppert.global_theorem_of_four_literature
#check Huppert.weighted_theorem_of_four_literature
#print Huppert.LinearClassification.FourLiteratureFor
#print Huppert.LinearClassification.FourLiteratureInputs
#print axioms Huppert.LinearClassification.semilinearBranch
#print axioms Huppert.LinearClassification.linearInput_of_four_literature
#print axioms Huppert.exists_partition_of_four_literature
#print axioms Huppert.global_theorem_of_four_literature
#print axioms Huppert.weighted_theorem_of_four_literature

-- Numbered results and examples
#check Huppert.Paper.lemma_2_1
#print axioms Huppert.Paper.lemma_2_1
#check Huppert.Paper.corollary_2_2
#print axioms Huppert.Paper.corollary_2_2
#check Huppert.Paper.lemma_2_3
#print axioms Huppert.Paper.lemma_2_3
#check Huppert.Paper.lemma_2_4
#print axioms Huppert.Paper.lemma_2_4
#check Huppert.Paper.proposition_3_1
#print axioms Huppert.Paper.proposition_3_1
#check Huppert.Paper.lemma_3_2
#print axioms Huppert.Paper.lemma_3_2
#check Huppert.Paper.lemma_3_3
#print axioms Huppert.Paper.lemma_3_3
#check Huppert.Paper.lemma_4_1
#print axioms Huppert.Paper.lemma_4_1
#check Huppert.Paper.proposition_4_2
#print axioms Huppert.Paper.proposition_4_2
#check Huppert.Paper.theorem_1_2
#print axioms Huppert.Paper.theorem_1_2
#check Huppert.Paper.unit_weight_max
#print axioms Huppert.Paper.unit_weight_max
#check Huppert.Paper.unit_weight_bound
#print axioms Huppert.Paper.unit_weight_bound
#check Huppert.Paper.theorem_1_1
#print axioms Huppert.Paper.theorem_1_1
#check Huppert.cosetMinimum_empty
#print axioms Huppert.cosetMinimum_empty
#check Huppert.cosetMinimum_bounds
#print axioms Huppert.cosetMinimum_bounds
#check Huppert.explicit_mixture
#print axioms Huppert.explicit_mixture
#check Huppert.ExampleF8.subgroup_orbit
#print axioms Huppert.ExampleF8.subgroup_orbit
#check Huppert.ExampleF8.counterexample
#print axioms Huppert.ExampleF8.counterexample
#check Huppert.Example43.projection_125_7
#print axioms Huppert.Example43.projection_125_7
#check Huppert.Example43.example43
#print axioms Huppert.Example43.example43
#check Huppert.Example43.classSize_g₀
#print axioms Huppert.Example43.classSize_g₀
#check Huppert.Example43.quotient_class
#print axioms Huppert.Example43.quotient_class
#check Huppert.Example43.scalar_centralizer
#print axioms Huppert.Example43.scalar_centralizer
#check Huppert.Example43.scalar_class
#print axioms Huppert.Example43.scalar_class
#check Huppert.Example43.example43_coset
#print axioms Huppert.Example43.example43_coset
#check Huppert.Example43.exists_example43_coset
#print axioms Huppert.Example43.exists_example43_coset
#check Huppert.Example43.normal_le_projection_ker
#print axioms Huppert.Example43.normal_le_projection_ker
#check Huppert.Example43.loses_two
#print axioms Huppert.Example43.loses_two
#check Huppert.Example43.minimal_quotient
#print axioms Huppert.Example43.minimal_quotient

/- Audit every imported local declaration, including private helpers and
generated proof constants. This inspects the proof environment; it does
not enumerate groups, group elements, or mathematical cases. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut declarations := 0
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    let some moduleIndex := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[moduleIndex.toNat]!
    unless moduleName.toString.startsWith "Huppert" do continue
    declarations := declarations + 1
    if info.isTheorem then theorems := theorems + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom in {name}: {ax}"
  logInfo m!"ALL_LOCAL_AXIOMS_PASS: {declarations} declarations, {theorems} theorem constants; only propext, Classical.choice, Quot.sound. Literature parameters remain explicit in theorem types."

