import Radical.Domain
import PalSieve.Counterexample
import PalSieve.Ranges
import PalSieve.Conventions

/-! Public statements, transfer steps and dependencies of the two proofs. -/

#print RadicalSieve.TruncatedVojtaMovingTargets
#print PalSieve.RadicalEstimate
#print PalSieve.mb
#print PalSieve.Pal
#print PalSieve.pals
#print PalSieve.S
#print PalSieve.units
#print PalSieve.block
#print PalSieve.band
#print PalSieve.upto
#print PalSieve.cut
#print PalSieve.sqDivs
#print PalSieve.sqTail
#print PalSieve.squarefreeCount
#print PalSieve.squareError
#print PalSieve.bias
#print PalSieve.distribution
#print PalSieve.unweighted
#print PalSieve.pairError
#print PalSieve.digit
#print PalSieve.Phi
#print PalSieve.seg
#print PalSieve.joint
#print PalSieve.raw
#print PalSieve.windowMax
#print PalSieve.MediumFourier
#print PalSieve.OuterEstimate
#print PalSieve.TuxanidyInputs
#print PalSieve.ProductLevel
#print PalSieve.ProductWithConstant
#print PalSieve.SquarefreeLevel

/- Radical.Grid -/
#check RadicalSieve.exceptional_height
#print axioms RadicalSieve.exceptional_height
#check RadicalSieve.grid_bound
#print axioms RadicalSieve.grid_bound

/- Radical.Domain -/
#check RadicalSieve.admissible_unbounded
#print axioms RadicalSieve.admissible_unbounded

/- Radical.Magnitude -/
#check RadicalSieve.moving_contradiction
#print axioms RadicalSieve.moving_contradiction

/- Radical.Rows -/
#check RadicalSieve.Separate.finite_targets
#print axioms RadicalSieve.Separate.finite_targets
#check RadicalSieve.moving_target_rows
#print axioms RadicalSieve.moving_target_rows

/- Radical.Basis -/
#check RadicalSieve.Plane.basis_exists
#print axioms RadicalSieve.Plane.basis_exists

/- Radical.Cluster -/
#check RadicalSieve.critical_count
#print axioms RadicalSieve.critical_count

/- Radical.Arcs -/
#check RadicalSieve.cover_arc
#print axioms RadicalSieve.cover_arc

/- Radical.Parseval -/
#check RadicalSieve.wave_integral
#print axioms RadicalSieve.wave_integral

/- Radical.Sampling -/
#check RadicalSieve.gallagher_sampling
#print axioms RadicalSieve.gallagher_sampling

/- Radical.Main -/
#check RadicalSieve.radical_large_sieve
#print axioms RadicalSieve.radical_large_sieve

/- PalSieve.Basics -/
#check PalSieve.mem_block
#print axioms PalSieve.mem_block
#check PalSieve.divisor_bound
#print axioms PalSieve.divisor_bound

/- PalSieve.Short -/
#check PalSieve.rad_mul_square
#print axioms PalSieve.rad_mul_square
#check PalSieve.small_rad
#print axioms PalSieve.small_rad
#check PalSieve.short_positions
#print axioms PalSieve.short_positions
#check PalSieve.step_le
#print axioms PalSieve.step_le
#check PalSieve.short_count
#print axioms PalSieve.short_count
#check PalSieve.progression_tail
#print axioms PalSieve.progression_tail

/- PalSieve.Mirror -/
#check PalSieve.reflect_prefix
#print axioms PalSieve.reflect_prefix
#check PalSieve.mirror_gap
#print axioms PalSieve.mirror_gap
#check PalSieve.overlap_unique
#print axioms PalSieve.overlap_unique
#check PalSieve.member_unit
#print axioms PalSieve.member_unit

/- PalSieve.Windows -/
#check PalSieve.card_levels
#print axioms PalSieve.card_levels
#check PalSieve.sum_dyadic
#print axioms PalSieve.sum_dyadic

/- PalSieve.Groups -/
#check PalSieve.covered_ap
#print axioms PalSieve.covered_ap
#check PalSieve.quasi_span
#print axioms PalSieve.quasi_span
#check PalSieve.quasi_bound
#print axioms PalSieve.quasi_bound
#check PalSieve.members_bound
#print axioms PalSieve.members_bound

/- PalSieve.Maxima -/
#check PalSieve.rep_facts
#print axioms PalSieve.rep_facts
#check PalSieve.floor_endpoint
#print axioms PalSieve.floor_endpoint

/- PalSieve.Tail -/
#check PalSieve.palindrome_tail
#print axioms PalSieve.palindrome_tail
#check PalSieve.palindrome_tail_product
#print axioms PalSieve.palindrome_tail_product

/- PalSieve.Population -/
#check PalSieve.population
#print axioms PalSieve.population

/- PalSieve.Mobius -/
#check PalSieve.mu_sq
#print axioms PalSieve.mu_sq
#check PalSieve.root_factor
#print axioms PalSieve.root_factor
#check PalSieve.mu_inversion
#print axioms PalSieve.mu_inversion
#check PalSieve.squarefree_expand
#print axioms PalSieve.squarefree_expand

/- PalSieve.Basel -/
#check PalSieve.mobius_basel
#print axioms PalSieve.mobius_basel

/- PalSieve.Euler -/
#check PalSieve.euler_finite
#print axioms PalSieve.euler_finite
#check PalSieve.euler_value
#print axioms PalSieve.euler_value

/- PalSieve.Truncation -/
#check PalSieve.euler_truncation
#print axioms PalSieve.euler_truncation
#check PalSieve.main_term_tail
#print axioms PalSieve.main_term_tail
#check PalSieve.bias_bound
#print axioms PalSieve.bias_bound

/- PalSieve.Blocks -/
#check PalSieve.square_crt
#print axioms PalSieve.square_crt
#check PalSieve.pair_to_fourier
#print axioms PalSieve.pair_to_fourier
#check PalSieve.band_main
#print axioms PalSieve.band_main
#check PalSieve.pair_to_tail
#print axioms PalSieve.pair_to_tail
#check PalSieve.bias_blocks
#print axioms PalSieve.bias_blocks
#check PalSieve.distribution_blocks
#print axioms PalSieve.distribution_blocks

/- PalSieve.Saving -/
#check PalSieve.absorb_logs
#print axioms PalSieve.absorb_logs

/- PalSieve.Transfer -/
#check PalSieve.large_square
#print axioms PalSieve.large_square
#check PalSieve.complement_cost
#print axioms PalSieve.complement_cost
#check PalSieve.transfer_pair
#print axioms PalSieve.transfer_pair
#check PalSieve.transfer
#print axioms PalSieve.transfer
#check PalSieve.one_tenth
#print axioms PalSieve.one_tenth

/- PalSieve.Strings -/
#check PalSieve.index_injective
#print axioms PalSieve.index_injective
#check PalSieve.index_bound
#print axioms PalSieve.index_bound
#check PalSieve.piece_expand
#print axioms PalSieve.piece_expand

/- PalSieve.Orthogonal -/
#check PalSieve.orthogonality
#print axioms PalSieve.orthogonality

/- PalSieve.Correlations -/
#check PalSieve.piece_mean
#print axioms PalSieve.piece_mean
#check PalSieve.outer_estimate
#print axioms PalSieve.outer_estimate

/- PalSieve.Permutation -/
#check PalSieve.permute_classes
#print axioms PalSieve.permute_classes
#check PalSieve.joint_move
#print axioms PalSieve.joint_move
#check PalSieve.terminal_shift
#print axioms PalSieve.terminal_shift

/- PalSieve.Spectrum -/
#check PalSieve.shifted_signal
#print axioms PalSieve.shifted_signal
#check PalSieve.shifted_energy
#print axioms PalSieve.shifted_energy
#check PalSieve.fiber_card
#print axioms PalSieve.fiber_card
#check PalSieve.joint_spectrum
#print axioms PalSieve.joint_spectrum
#check PalSieve.joint_fibers
#print axioms PalSieve.joint_fibers
#check PalSieve.sieve_input
#print axioms PalSieve.sieve_input
#check PalSieve.joint_sieve
#print axioms PalSieve.joint_sieve

/- PalSieve.Coefficients -/
#check PalSieve.choices_energy
#print axioms PalSieve.choices_energy
#check PalSieve.law_energy
#print axioms PalSieve.law_energy

/- PalSieve.Mixture -/
#check PalSieve.amplitude_energy
#print axioms PalSieve.amplitude_energy
#check PalSieve.amplitude_norm
#print axioms PalSieve.amplitude_norm
#check PalSieve.mixed_mean
#print axioms PalSieve.mixed_mean
#check PalSieve.inner_mean
#print axioms PalSieve.inner_mean

/- PalSieve.Balance -/
#check PalSieve.digit_balance
#print axioms PalSieve.digit_balance

/- PalSieve.Joint -/
#check PalSieve.whole_mean
#print axioms PalSieve.whole_mean
#check PalSieve.joint_digits
#print axioms PalSieve.joint_digits
#check PalSieve.joint_digits_of_moving_targets
#print axioms PalSieve.joint_digits_of_moving_targets

/- PalSieve.Overlap -/
#check PalSieve.overlap_cauchy
#print axioms PalSieve.overlap_cauchy
#check PalSieve.reduce_centre
#print axioms PalSieve.reduce_centre
#check PalSieve.overlap_fourth
#print axioms PalSieve.overlap_fourth

/- PalSieve.Gain -/
#check PalSieve.gain_power
#print axioms PalSieve.gain_power
#check PalSieve.overlap_gain
#print axioms PalSieve.overlap_gain

/- PalSieve.Contraction -/
#check PalSieve.digit_contraction
#print axioms PalSieve.digit_contraction
#check PalSieve.near_chain
#print axioms PalSieve.near_chain

/- PalSieve.Col -/
#check PalSieve.weight_difference
#print axioms PalSieve.weight_difference
#check PalSieve.col_blocks
#print axioms PalSieve.col_blocks

/- PalSieve.Decay -/
#check PalSieve.col_decay
#print axioms PalSieve.col_decay
#check PalSieve.two_scales
#print axioms PalSieve.two_scales

/- PalSieve.Window -/
#check PalSieve.window_span
#print axioms PalSieve.window_span

/- PalSieve.Weighted -/
#check PalSieve.weighted_gain
#print axioms PalSieve.weighted_gain
#check PalSieve.weighted_window
#print axioms PalSieve.weighted_window

/- PalSieve.Fibers -/
#check PalSieve.pre_card
#print axioms PalSieve.pre_card
#check PalSieve.cancel_common
#print axioms PalSieve.cancel_common
#check PalSieve.fraction_cancel
#print axioms PalSieve.fraction_cancel

/- PalSieve.Reduction -/
#check PalSieve.reduced_sizes
#print axioms PalSieve.reduced_sizes
#check PalSieve.lift_fraction
#print axioms PalSieve.lift_fraction
#check PalSieve.raw_cells
#print axioms PalSieve.raw_cells

/- PalSieve.Halving -/
#check PalSieve.rectangle_cost
#print axioms PalSieve.rectangle_cost
#check PalSieve.raw_dyadic
#print axioms PalSieve.raw_dyadic
#check PalSieve.raw_window
#print axioms PalSieve.raw_window

/- PalSieve.Product -/
#check PalSieve.large_window
#print axioms PalSieve.large_window
#check PalSieve.product_level_of_gain
#print axioms PalSieve.product_level_of_gain
#check PalSieve.product_of_fourier
#print axioms PalSieve.product_of_fourier
#check PalSieve.eighth_of_fourier
#print axioms PalSieve.eighth_of_fourier

/- PalSieve.AllDigits -/
#check PalSieve.half_segment
#print axioms PalSieve.half_segment
#check PalSieve.whole_full
#print axioms PalSieve.whole_full
#check PalSieve.all_digits
#print axioms PalSieve.all_digits
#check PalSieve.raw_early
#print axioms PalSieve.raw_early

/- PalSieve.Frames -/
#check PalSieve.even_frame_dvd
#print axioms PalSieve.even_frame_dvd

/- PalSieve.Complete -/
#check PalSieve.truncate_bound
#print axioms PalSieve.truncate_bound

/- PalSieve.OddLengths -/
#check PalSieve.odd_members
#print axioms PalSieve.odd_members
#check PalSieve.incomplete_sum
#print axioms PalSieve.incomplete_sum

/- PalSieve.Transform -/
#check PalSieve.inverse_transform
#print axioms PalSieve.inverse_transform
#check PalSieve.discrepancy_bound
#print axioms PalSieve.discrepancy_bound
#check PalSieve.units_norm
#print axioms PalSieve.units_norm
#check PalSieve.envelope_bound
#print axioms PalSieve.envelope_bound

/- PalSieve.Envelope -/
#check PalSieve.source_permute
#print axioms PalSieve.source_permute
#check PalSieve.sum_envelope
#print axioms PalSieve.sum_envelope
#check PalSieve.unweighted_all
#print axioms PalSieve.unweighted_all

/- PalSieve.Fourier -/
#check PalSieve.early_cost
#print axioms PalSieve.early_cost
#check PalSieve.medium_fourier
#print axioms PalSieve.medium_fourier
#check PalSieve.full_product
#print axioms PalSieve.full_product
#check PalSieve.one_quarter
#print axioms PalSieve.one_quarter
#check PalSieve.one_eighth
#print axioms PalSieve.one_eighth

/- PalSieve.Carries -/
#check PalSieve.cost_sum
#print axioms PalSieve.cost_sum
#check PalSieve.code_sum
#print axioms PalSieve.code_sum
#check PalSieve.word_width
#print axioms PalSieve.word_width

/- PalSieve.Packing -/
#check PalSieve.spaced_card
#print axioms PalSieve.spaced_card
#check PalSieve.word_packing
#print axioms PalSieve.word_packing

/- PalSieve.Moments -/
#check PalSieve.weight_reverse
#print axioms PalSieve.weight_reverse
#check PalSieve.adjacent_product
#print axioms PalSieve.adjacent_product
#check PalSieve.moment_pointwise
#print axioms PalSieve.moment_pointwise
#check PalSieve.spaced_moment
#print axioms PalSieve.spaced_moment

/- PalSieve.Spacing -/
#check PalSieve.grid_spacing
#print axioms PalSieve.grid_spacing
#check PalSieve.farey_spacing
#print axioms PalSieve.farey_spacing
#check PalSieve.grid_moment
#print axioms PalSieve.grid_moment
#check PalSieve.farey_moment
#print axioms PalSieve.farey_moment

/- PalSieve.ThreeRanges -/
#check PalSieve.three_ranges
#print axioms PalSieve.three_ranges
#check PalSieve.three_budget
#print axioms PalSieve.three_budget
#check PalSieve.threshold_sum
#print axioms PalSieve.threshold_sum
#check PalSieve.elementary_gain
#print axioms PalSieve.elementary_gain

/- PalSieve.Fifth -/
#check PalSieve.fifth_window
#print axioms PalSieve.fifth_window
#check PalSieve.fifth_gain
#print axioms PalSieve.fifth_gain
#check PalSieve.small_range
#print axioms PalSieve.small_range
#check PalSieve.one_tenth_direct
#print axioms PalSieve.one_tenth_direct

/- PalSieve.Interfaces -/
#check PalSieve.tuxanidy_inputs
#print axioms PalSieve.tuxanidy_inputs
#check PalSieve.inputs_nonempty
#print axioms PalSieve.inputs_nonempty
#check PalSieve.inputs_iff
#print axioms PalSieve.inputs_iff
#check PalSieve.inputs_iff_small
#print axioms PalSieve.inputs_iff_small
#check PalSieve.raw_period
#print axioms PalSieve.raw_period
#check PalSieve.mem_centres
#print axioms PalSieve.mem_centres
#check PalSieve.window_iff
#print axioms PalSieve.window_iff
#check PalSieve.medium_iff
#print axioms PalSieve.medium_iff
#check PalSieve.centre_witness
#print axioms PalSieve.centre_witness

/- PalSieve.Suprema -/
#check PalSieve.unit_sup
#print axioms PalSieve.unit_sup
#check PalSieve.all_sup
#print axioms PalSieve.all_sup
#check PalSieve.mem_palsAt
#print axioms PalSieve.mem_palsAt
#check PalSieve.residueAt_eq
#print axioms PalSieve.residueAt_eq
#check PalSieve.distribution_eq
#print axioms PalSieve.distribution_eq
#check PalSieve.unweighted_eq
#print axioms PalSieve.unweighted_eq
#check PalSieve.tail_eq
#print axioms PalSieve.tail_eq
#check PalSieve.theorem_one
#print axioms PalSieve.theorem_one

/- PalSieve.Ranges -/
#check PalSieve.product_iff
#print axioms PalSieve.product_iff
#check PalSieve.proposition_107
#print axioms PalSieve.proposition_107
#check PalSieve.extended_108
#print axioms PalSieve.extended_108
#check PalSieve.inputs_original
#print axioms PalSieve.inputs_original
#check PalSieve.theorem_three
#print axioms PalSieve.theorem_three

/- PalSieve.Dense -/
#check PalSieve.totient_lower
#print axioms PalSieve.totient_lower
#check PalSieve.complete_band
#print axioms PalSieve.complete_band
#check PalSieve.band_lower
#print axioms PalSieve.band_lower
#check PalSieve.count_squares
#print axioms PalSieve.count_squares

/- PalSieve.Counterexample -/
#check PalSieve.witness_pal
#print axioms PalSieve.witness_pal
#check PalSieve.tail_obstruction
#print axioms PalSieve.tail_obstruction

/- PalSieve.Conventions -/
#print PalSieve.Conventions.numbers
#print PalSieve.Conventions.inClass
#print PalSieve.Conventions.correction
#print PalSieve.Conventions.trueError
#print PalSieve.Conventions.countsAt
#print PalSieve.Conventions.blockOf
#print PalSieve.Conventions.blockError
#print PalSieve.Conventions.productsAt
#print PalSieve.Conventions.ordinary
#print PalSieve.Conventions.toBase
#print PalSieve.Conventions.average
#print PalSieve.Conventions.interval
#print PalSieve.Conventions.pairs
#print PalSieve.Conventions.trueTail

#check PalSieve.Conventions.place
#print axioms PalSieve.Conventions.place
#check PalSieve.Conventions.reverse_iff
#print axioms PalSieve.Conventions.reverse_iff
#check PalSieve.Conventions.numbers_eq
#print axioms PalSieve.Conventions.numbers_eq
#check PalSieve.Conventions.exact_error
#print axioms PalSieve.Conventions.exact_error
#check PalSieve.Conventions.count_equivalence
#print axioms PalSieve.Conventions.count_equivalence
#check PalSieve.Conventions.squarefree_list_version
#print axioms PalSieve.Conventions.squarefree_list_version
#check PalSieve.Conventions.block_eq
#print axioms PalSieve.Conventions.block_eq
#check PalSieve.Conventions.check_products
#print axioms PalSieve.Conventions.check_products
#check PalSieve.Conventions.old_product
#print axioms PalSieve.Conventions.old_product
#check PalSieve.Conventions.new_product
#print axioms PalSieve.Conventions.new_product
#check PalSieve.Conventions.phi_eq
#print axioms PalSieve.Conventions.phi_eq
#check PalSieve.Conventions.average_eq
#print axioms PalSieve.Conventions.average_eq
#check PalSieve.Conventions.digit_bound
#print axioms PalSieve.Conventions.digit_bound
#check PalSieve.Conventions.pair_count
#print axioms PalSieve.Conventions.pair_count
#check PalSieve.Conventions.progression
#print axioms PalSieve.Conventions.progression
#check PalSieve.Conventions.tail_identity
#print axioms PalSieve.Conventions.tail_identity
#check PalSieve.Conventions.tail
#print axioms PalSieve.Conventions.tail
#check PalSieve.Conventions.tail_in_range
#print axioms PalSieve.Conventions.tail_in_range
#check PalSieve.Conventions.tail_counterexample
#print axioms PalSieve.Conventions.tail_counterexample
