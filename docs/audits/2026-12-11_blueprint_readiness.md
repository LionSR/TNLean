# Blueprint readiness in TNLean and QICLean

The audit follows the inputs of each web blueprint, including appendices and
the QICLean fragments. A finished theorem entry requires a Lean declaration
with the stated hypotheses and a checked proof. Descriptive remarks can cite
other entries for their mathematical content. The original theorem and lemma
entries for printed claims remain in place so that readers can find the source
statement and its correction together.

At the start of the audit, 128 linked TNLean entries and 62 linked QICLean
entries lacked a statement or proof annotation. Every linked entry now has
its applicable annotations. The remaining unresolved mathematical entries
are the 16 TNLean entries marked `notready` and listed below. Each records
a problem with the printed statement or its mathematical scope.

## TNLean entries with `notready`

| Entry | Mathematical status |
|---|---|
| `thm:pgwsvc08_physical_string_order` | Pérez-García et al., Theorem 1, admits a pure scalar physical twist under the printed condition $u\ne I$. The scalar-phase example satisfies that condition and has no nonidentity fixed twist. The projective definition and the twisted-transfer results give the corrected formulation. [Scalar-phase note](../paper-gaps/pgwsvc08_string_order_scalar_phase.tex) |
| `thm:cpsv_prop45_printed_status` | Cirac et al., Proposition 4.5, combines finite-chain monotonicity and a $4\log D$ bound with existence of an iterated limit. The parity example has mutual information $0$ at odd lengths and $h_2(1/3)$ at even lengths. The finite-chain statements and the counterexample have separate formalizations. |
| `thm:cpsv_theorem44_printed_status` | Pure purification fixed-point idempotence is equivalent to physical-trace idempotence. The canonical density expansion is proved using a tensor power of a common spin channel. The converse from the density formula fails for a locally purified product projector with a transient virtual block. [Purification note](../paper-gaps/cpsv16_purification_rfp_definition.tex) |
| `thm:cpsv_theorem414_printed_status` | Theorem 4.14 has a formalized active-sector version. An absent sector of a product has multiplicity zero, and reconstruction uses a coisometry onto the retained sector space. Those two conventions repair the printed fusion condition. [Fusion note](../paper-gaps/cpsv16_figure11_fusion_coisometry.tex) |
| `thm:pgvwc07_ti_uniqueness_printed` | Theorem 7 has a residual $N$-th root of unity at fixed length $N$. At bond dimension one, letters $1$ and $\eta$ with $\eta^N=1\ne\eta$ give the same length-$N$ state. The corrected theorem includes the phase. [Phase note](../paper-gaps/pgvwc07_quadratic_reconstruction_phase.tex) |
| `thm:fundamentalTheorem_normalPEPS` | The arbitrary-graph comparison gives edge gauges unique up to independent edge scalars and vertex scalars of total product one. The connected theorem absorbs the vertex scalars. Three isolated vertices refute the scalar-free conclusion while satisfying both blocking hypotheses with nonempty site-comparison cuts. [Blocking analysis](../paper-gaps/peps_normal_ft_section3_route.tex), [Connectivity counterexample](../paper-gaps/peps_gaugeConsistency_connectivity_gap.tex) |
| `thm:cpsv_charact_mps_status` | The literal virtual direct sum is characterized by common effective phases within each class and a joint square-root isometry for the representatives. The opposite-phase scalar example refutes independent phases in the displayed formula. A joint isometry cannot send the proportional residual columns of two literal copies to orthogonal summands. The accompanying physical-copy construction requires further specification. [Isometry note](../paper-gaps/cpsv16_rfp_isometry_scope.tex) |
| `thm:cpsv_theorem_zcl_pure_status` | Both directions of the printed equivalence between physical BNT zero correlation length and full transfer idempotence fail. Copy weights already obstruct one direction in bond dimension one within each copy. The chapter gives both counterexamples and the corrected implications. [Weight counterexample](../paper-gaps/cpsv16_pure_zcl_raw_weight_counterexample.tex) |
| `FundamentalMPU` | In the unblocked all-length wording, the standard-form gates can coincide while the periodic operators differ at odd lengths. The neighboring lemmas give the valid even-length or letter-level statements with their respective hypotheses. [Parity note](../paper-gaps/mpu_standard_form_parity_gap.tex) |
| `def:equivalent-symmetry` | A symmetry in one physical dimension does not specify its action after adjoining an ancilla. The coherent-family version supplies actions in all dimensions that intertwine identity-ancilla embeddings. [Ancilla transport note](../paper-gaps/mpu_symmetry_ancilla_transport.tex) |
| `lem:equivalent-symmetry` | A general strict symmetric path need not give continuous unblocked standard-form gates. Further blocking gives a forward implication. A path through the pointwise standard-form or simple locus gives an unblocked version. [Path criterion note](../paper-gaps/mpu_symmetry_path_criterion_blocking.tex) |
| `prop:conjsym-strict-equiv` | At even source ranks the unrestricted relation preserves the Case I/II class and the product of the gate determinants. The two determinants separately characterize the pointwise-standard-form relation. [Path criterion note](../paper-gaps/mpu_symmetry_path_criterion_blocking.tex) |
| `ex:all-phases-under-conjugation` | At even source ranks, the eight gate examples represent eight classes on the pointwise-standard-form locus and four under unrestricted paths. The chapter gives both classifications. [Path criterion note](../paper-gaps/mpu_symmetry_path_criterion_blocking.tex) |
| `prop:eqiv-U1-U2-conjugate` | For $d\equiv2\pmod 4$, the two tensors are separated on the pointwise-standard-form locus. They are strictly equivalent for every positive $d$ under unrestricted conjugation-invariant paths. [Path criterion note](../paper-gaps/mpu_symmetry_path_criterion_blocking.tex) |
| `thm:ldp_approximation_error_general` | Malz et al., Lemma $1'$(ii), fails for repeated copies and for distinct blocks with overlapping finite-chain states. A corrected state uses weights compensating for the chosen copy and a rate that includes mixed-transfer correlation lengths. [Repeated-copy note](../paper-gaps/mswc24_multiplicity_fixed_point.tex), [mixed-overlap note](../paper-gaps/mswc24_block_form_mixed_overlap.tex) |
| `thm:alvv_efficient_low_density_agsp` | The fourth-order soft family proves the sharp operator-count, bond-dimension and centered norm estimates. A gapped product-state chain has linear unshifted regional ground energy, which no operator of polylogarithmic norm can approximate on the lower window. Even at zero regional ground energy, the four-qubit example rules out the estimate for the actual regional Hamiltonian and its soft truncation. [Low-density note](../paper-gaps/alvv16_efficient_low_density_agsp.tex) |

## Periodic tensors and refinement

The Néel tensor has letters $E_{01}$ and $E_{10}$. Its transfer map
interchanges the diagonal entries, kills the off-diagonal entries and is a
trace-preserving completely positive map. Its unit-circle spectrum is
$\{1,-1\}$ and it is irreducible. Every positive odd power equals the map
itself. A positive square root would preserve its one-dimensional real
Hermitian eigenspace at $-1$, where its square would act by the square of a
real scalar. This gives a counterexample to inferring divisibility at every
order from refinements at arbitrarily large orders. The fixed-order statement
of Theorem 4.1 applies at each chosen order.
[Lean example](../../TNLean/MPS/Examples/Neel.lean)

The common-blocking comparison now states the two gauge conclusions in their
respective coordinates. A phase on a normal blocked sector is compensated
by the inverse phase on the copy weights. In the irreducible form, copy weights
also admit individual roots of unity of order the period. Those roots become
invisible on lengths that are multiples of that period.

## Other TNLean entries

| Entry | Mathematical status |
|---|---|
| `thm:weighted_sum_gap_transfer` | `ManyBody.norm_gap_parentSum_of_weightedSum` proves the comparison using the equality of kernels and the operator order between the weighted and unweighted sums. |
| `thm:mpo_rectangular_compression_gap` | `ManyBody.norm_gap_parentCompression_of_commute` proves the comparison by mapping the compressed kernel complement isometrically into the original kernel complement. |

Both proofs use lemmas already available at TNLean's pinned QICLean revision.
[Lean proofs](../../TNLean/MPS/ParentHamiltonian/Gap/Comparison/OpenKnabePadding.lean)

The small-target approximation theorem is formalized as
`MPUCircuit.controlledTarget_approximation`. The construction normalizes
the Choi tensor, evaluates the selected block, computes the pivoted sweep
and the angles in one Boolean graph, and applies the adjoint elimination
circuit. The proof bounds the error uniformly in the control word and
shows that every scratch site returns to zero. Explicit polynomials
bound the gate count and the number of scratch sites, and the logarithmic
target bound substitutes a fixed power of the chain length for the
target dimension.
[Source proof](2026-10-02_mpu_schmidt_unitary_obstruction.tex),
[Lean theorem](../../TNLean/MPS/MPU/Circuit/ControlledTargetApproximation.lean)

Hastings' Lemma 1 is formalized at the admissible Lieb–Robinson pair
$v=40c_RJ$, $\xi_C=80$, so the bound uses the source rate $\xi'=6\xi$.
Each positive semidefinite factor is mixed with the identity with weight
$e^{-l/\xi'}$. This preserves its support, gives strict positive definiteness,
and changes only the cubic error constant. The fixed-length appendix
estimates are recorded separately.
[Positivity note](../paper-gaps/hastings07_lemma1_positivity_rate.tex)

The spin-one reflection and its qubit extension both have Schmidt rank four. Their
left Schmidt spaces are the scalar-plus-skew spaces specified in the chapter.

The controlled Pauli example has an open-boundary representation with
internal bond dimensions $3,3,2$. Its right Schmidt space at the first
cut has dimension three and contains no unitary.

The orthogonal walk has bond dimension at most three. Its forward spin
product and its adjoint use exactly (2n) two-qubit gates in total, with
one layer of one-qubit gates between them. The adjacent implementation
uses at most (4n) two-qubit gates and at most (4n+2) layers including
the one-qubit layers.
[Lean construction](../../TNLean/MPS/MPU/Circuit/Gates/OrthogonalWalk.lean)

In the positive-defect example, both controlled rotations have bond dimension
at most two and exact circuits with $2m$ two-qubit gates. The cosine is a
contraction and occurs in the orthogonal Schmidt expansion at the target
cut. Its positive defect has rank $2^m$ at the cut between the control
registers. The signed completion uses the same bond and gate counts.
[Lean construction](../../TNLean/MPS/MPU/Circuit/Gates/PositiveDefectRankGrowth.lean)

The quasipolynomial approximation statement follows from the formal exact
bounded-cut-rank circuit theorem. The same theorem now applies explicitly
to the open-boundary family with fixed virtual matrices and boundary vectors,
using the bound on consecutive cut ranks.

For the small-target approximation, the computed pivot indices are held fixed
in the exact comparison. Given a lower bound $s$ on the exact pair lengths
and an upper bound $L$ on the exact matrix norms, the rounded updates
satisfy $\|Y_i-X_i\|\leq (2+4L/s)^i u$ for initial and per-step errors
at most $u$, provided the last bound is at most $s/4$.
For gain $c>0$, the entire sweep uses the threshold $s=c/(2\sqrt q)$.
The error after $k$ columns is at most $(2+6/s)^{qk}u$. At gain $1/2$,
a target error $2^{-p}$ requires $p+O(q^2\log(q+1))$ fractional
digits. The graph grows by at most $q$ times the maximum column cost.
The recorded inputs to each rotation have modulus at most two and
the represented pivot has modulus at least $s/2$. The full exact
product lists the swaps and rotations in their order of action, and a
single phase on the last row gives a positive real diagonal.
For the positive-diagonal triangular factor, the formal estimate is
$\|R-I\|\leq q(2+4q)^q\|R^\dagger R-I\|$ under the source bounds on
the diagonal and on $\|R\|$. The Boolean bounds are linear for addition,
subtraction and comparison, and quadratic for multiplication and division.
Integer square root takes at most $w$ bisections for inputs below $2^{2w}$.
Its rounding bound and the bound for a scaled quotient are both one unit
in the last binary place. A Boolean controller has a reversible schedule
with one scratch update per node and exact restoration after its target
operation. Each update acts on at most three qubits. For a Boolean
network with $m$ nodes, the forward and reverse evaluations together
use at most $49152m$ one- and two-qubit gates. A fixed unitary on $t$
target qubits selected by one bit uses at most $6(2^{t+1})^4$ one- and
two-qubit gates. The same bound per angle bit applies to the three
factors of the Givens decomposition and the final one-basis-state phase.
The reduced arctangent series, with reciprocal reduction outside the
unit interval, has truncation error at most $(4/3)4^{-N}$ after $N$
terms. On the nonnegative unit interval the word evaluation adds at
most $13/s$ rounding error at scale $s$. In particular, $p+1$ terms,
$p+5$ fractional digits and a word width of $2p+13$ give accuracy
$2^{-p}$. The Horner circuit adds at most $N(51w^2+34w)$ conjunction
nodes for $N$ terms on $w$-bit words. A bisection adds at most
$51w^2+58w$ such nodes. The complete arctangent circuit uses
$p+6$ bisections, $p+1$ Horner steps, and at most $219w^2+103w$
additional nodes. It shares one unit-interval evaluation across the
reciprocal branch, preserves the sign bit, and achieves error $2^{-p}$
for every sign-magnitude input at the stated width and scale.
For a complex phase, compare the two component magnitudes, divide the
smaller by the larger, and select the quadrant. The denominator is at
least the modulus divided by $\sqrt{2}$. The fixed-width phase circuit
uses $p+7$ bisections, $p+1$ Horner steps, and at most $234w^2+136w$
additional conjunction nodes at width $w=2p+15$. It attains chord error
$2^{-p}$ for nonzero represented inputs with both component magnitudes
at most four. Integer square roots round the two complex moduli
downward with error less than $1/S$ at scale $S$. The two phase
angles and the mixing angle of a Givens step are computed in one
counted Boolean graph. With $S=2^{p+6}$ and pivot modulus at least
$s$, the decoded rotation differs from the exact rotation on the
represented entries by at most
$4\,2^{-p}+2(1/s+4/s^2)/S$, under the stated modulus bounds and
$1/S\leq s/2$. A conjunction of $g$ tests can select a rotation on
a given pair of target basis states. Each of its three angle words
has width $w$. Applied to a target of $t$ qubits, the rotation takes
at most $9w\,6(2^{t+g+2})^4$ gates after evaluating its controls.
Complemented references read inverted node values. The physical
rotation satisfies the same local operator-norm bound as the decoded
rotation, and an ordered sequence of stages can share the graph
evaluation and erasure at cost at most $49152$ gates per node.
The signed QR words at scale $S=2^{p+6}$ retain their exact values when
the signs and the low $2p+15$ magnitude bits are extracted. This
conversion costs at most $54w$ Boolean nodes per complex word of
width $w$. The physical rotation and final phase read these computed
angles, with respective local gate bounds $9(2p+15)K$ and $2(2p+15)K$
for $K=6(2^{t+2})^4$. At exact pivot modulus at least $s$, the effect
of an entrywise error at most $e$ in the two coordinates is bounded
by $4e/s$ in operator norm for the rotation. The last phase incurs
at most $2|z-z'|/|z|$ from perturbing its nonzero exact pivot $z$ to
the nonzero represented pivot $z'$.
Signed complex dot products accumulate at the squared scale and round
each coordinate once, so their error is at most $2/S$. The Boolean
circuit for $N$ matrix--vector products of bond dimension at most $D$
adds at most $ND^2(60w^2+72w)$ nodes given the letter references. Quantizing
the contractive letters and evaluating at fixed width gives prefix error
at most $(D+\sqrt D)(2/S)ke$ after $k$ steps under the stated width and
smallness conditions. The exact prefix vectors give the open-boundary
coefficient at the final coordinate. A rounded real constant implements
rescaling by $\sqrt{2^N}$ for either parity of $N$. The chosen precision
gives operator-norm error at most $2^{-p}$ for a selected block of
dimension $q$, and the counted graph evaluates all its entries using
at most $q^2(ND^2(60w^2+78w)+30w^2+6w)$ new conjunction nodes. The
operator-norm error from replacing factors in an ordered unitary product
is at most the sum of the factor errors, and the full controlled error is
the maximum of the block errors. The pivot scan compares exact integer
squares of the represented magnitudes, returning a maximizing index of
the supplied column segment. For a prescribed pivot, the rounded update
uses one integer square root of the four squared components and divides
the integer row numerators by the result. Its operator-norm error from
the exact step on the same represented matrix is at most
$q(2+8/s)/S$ when the represented pivot length is at least $s$.
The comparison to an exact matrix with pivot length at least $s$ uses
the represented lower bound $s/2$ and adds the error amplification of
the exact update. Equality tests on the selected index control the same
row exchange in the numerical calculation and on the quantum target.
The leading triangular block supplies the residual of the next column.
One exact column sweep preserves all earlier columns, extends the
triangular block, and acts unitarily on the left. The rounded sweep
has error at most $C^L u$ after $L$ steps under the stated smallness
conditions, and the circuit retains the swap flags and the represented
pairs that determine those rotations. The iteration across columns,
the angles and final phase for that complete sequence, and the final
factorization comparison remain open.

The extended mixed-family supports link to the joint boundary map, the
complementary projection of its two-site range, and the sum of open-chain
translates. The five-region decomposition links to the interval and the
regional and crossing sums used in the formal additive identity.
The normal canonical-form conditions occur together in the conclusion of
the prepared-block construction. The unique-ground-state entry links to
the ground eigenspace and the two linear-algebra facts characterizing a
one-dimensional subspace by any one of its nonzero vectors.

## QICLean

The live theorem and definition entries have statement and, where applicable,
proof annotations. The remaining remarks concern interpretations and examples.
The trace-preservation predicate now permits distinct input and output matrix
coordinates. The declaration inventory includes the `fragment/` directory,
which the web blueprint already reads. The positively weighted sum and
reducing-compression norm estimates now have their own declarations in QICLean.

## Verification

Both repositories passed the full Lake build and the blueprint declaration
check. The TNLean build completed 32,019 Lake jobs. All 15 tests of the
QICLean declaration-inventory script passed. The source inventory resolves
every linked declaration. It counts 41,067
distinct references in TNLean and 16,085 in QICLean. The TNLean web render
reads 41,045 of those references from its live inputs. The inventory also
checks which theorem and proof annotations occur in those inputs. All 13,143
original TNLean labels and 5,743 original QICLean labels occur in the
same LaTeX environments as before the audit. The axiom checks
on the Néel example, cutoff bounds, circuit proofs, and QICLean norm estimates
use only `propext`, `Classical.choice`, and `Quot.sound`.

The focused TNLean Lake builds passed for the modules containing the new or
newly linked results. Both norm-gap results compile against the pinned
QICLean revision. Their proofs use the general norm-gap comparison and
the norm bound for an isometric compression.

The compiled declaration checker passed for 423 audited TNLean references,
using the current TNLean objects and QICLean objects at the pinned revision.
The axiom check covered the 232 declarations from the original inventory and
191 further declarations for the circuit, Hastings, repeated-copy,
purification, normal PEPS, and norm-gap results. They use only the three axioms
listed above.

Both web blueprints rendered. The updated circuit chapter also passed a
standalone HTML render, as did the revised purification, normal PEPS,
direct-sum, Hastings, and norm-gap chapters. The QICLean renderer used a local navigation-title
substitution after the standard layout recursed while formatting those titles.

The first full TNLean build found errors in 32 modules at the pinned Lean
4.37 revision. The compatibility repairs also reached dependent proofs in
the ground-state algorithms and the matrix refinement theory. Several
ground-state algorithm modules still exceeded the 50-second threshold in
local timing checks. The final build measured 166 seconds for
`PhysicalDGSampleOnceOutput`.

## TNLean annotations repaired

Each entry in the table has its applicable statement and proof annotations.
The middle column records what was missing at the start of the audit.

<details>

<summary>128 blueprint entries</summary>

[ch09_canonical_blocking_and_sectors](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:primitive_adjoint_equiv`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L87) | Proof entry | `IsPrimitive.adjoint_iff`, `peripheralEigenvalues_adjoint` |
| [`thm:primitive_blocking_divisible`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L106) | Proof entry | `MPSTensor.isPrimitive_transferMap_block_of_dvd` |
| [`thm:block_tensor_to_tensor_from_blocks`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L297) | Proof entry | `MPSTensor.sameMPV₂_block_toTensorFromBlocks` |
| [`thm:same_mpv2_pos_block_tensor`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L334) | Proof entry | `MPSTensor.sameMPV₂Pos_block` |
| [`thm:same_mpv2_pos_block_tensor_to_tensor_from_blocks`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L362) | Proof entry | `MPSTensor.sameMPV₂Pos_block_toTensorFromBlocks` |
| [`thm:same_mpv2_pos_to_tensor_from_blocks_block_power`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L378) | Proof entry | `MPSTensor.sameMPV₂Pos_toTensorFromBlocks_blockPower` |
| [`lem:block_weights_ne_zero`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L395) | Proof entry | `MPSTensor.blockWeights_ne_zero` |
| [`thm:iterated_blocking_transfer`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L406) | Proof entry | `MPSTensor.transferMap_block_mul` |
| [`thm:exists_common_blocked_cyclic_sector_family`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L591) | Proof entry | `MPSTensor.exists_commonBlockedCyclicSectorFamily_of_hasPrimitiveIrreducibleCyclicSectors` |
| [`thm:exists_common_blocked_cyclic_sector_family_common_multiple`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L610) | Proof entry | `MPSTensor.exists_commonBlockedCyclicSectorFamily_of_commonMultiple` |
| [`thm:common_blocked_cyclic_sector_derived_properties`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L625) | Proof entry | `MPSTensor.CommonBlockedCyclicSectorFamily.derived_properties` |
| [`thm:common_blocked_cyclic_sector_reindexed_samempv`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L643) | Proof entry | `MPSTensor.reindexPhysical_nestedBlockEquiv_block_block` |
| [`thm:common_blocked_cyclic_sector_block_tensor_common_reindexed`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L659) | Proof entry | `MPSTensor.CommonBlockedCyclicSectorFamily.block_sameMPV₂_commonSectorTensor` |
| [`thm:common_blocked_cyclic_sector_reindexed_nonzero_part`](../../blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex#L680) | Proof entry | `MPSTensor.CommonBlockedCyclicSectorFamily.reindexed_nonzero_part` |

[ch02_mps](../../blueprint/src/chapter/ch02_mps.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:periodic_relation_equivalences`](../../blueprint/src/chapter/ch02_mps.tex#L387) | Proof entry | `MPSChainTensor.instEquivalenceSameState`, `MPSChainTensor.instEquivalenceGaugeEquiv` |

[ch09_canonical_ft_reduction](../../blueprint/src/chapter/ch09_canonical_ft_reduction.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:sector_irred_unconditional`](../../blueprint/src/chapter/ch09_canonical_ft_reduction.tex#L526) | Proof entry | `MPSTensor.isIrreducibleOnCorner_of_cyclic_decomp_mps` |

[ch10_bnt_sector_canonical_form](../../blueprint/src/chapter/ch10_bnt_sector_canonical_form.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:paper_decomp_formula`](../../blueprint/src/chapter/ch10_bnt_sector_canonical_form.tex#L84) | Proof entry | `MPSTensor.SectorDecomposition.mpv_toTensor_eq_sum_coeff` |

[ch12_symmetry_string_order](../../blueprint/src/chapter/ch12_symmetry_string_order.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:physical_string_scalar_phases`](../../blueprint/src/chapter/ch12_symmetry_string_order.tex#L190) | Proof entry | `MPSTensor.twistedTransferMap_smul_twist`, `MPSTensor.physicalStringOrderParam_smul_twist`, `MPSTensor.hasPhysicalStringOrderWith_smul_twist_iff`, `MPSTensor.physicalStringOrderParam_scalar_twist`, `MPSTensor.exists_nonidentity_physicalStringOrderWith_of_unital`, `MPSTensor.scalar_twist_eq_one_of_nonzero_fixed` |
| [`lem:pgwsvc08_twisted_spectral_radius`](../../blueprint/src/chapter/ch12_symmetry_string_order.tex#L224) | Proof annotation | `MPSTensor.pureCanonical_twistedTransfer_spectral_lemma` |

[ch12_symmetry_string_order_asymptotics](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:physical_string_spectral_decay`](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex#L3) | Proof entry | `MPSTensor.physicalStringOrderParam_tendsto_zero_of_spectralRadius_lt_one` |
| [`lem:canonical_transfer_stationary_trace_limit`](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex#L31) | Proof entry | `MPSTensor.canonical_transfer_pow_tendsto_stationary_trace` |
| [`lem:twisted_transfer_vector_phase_limit`](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex#L53) | Proof entry | `MPSTensor.twistedTransferIter_phase_adjusted_tendsto` |
| [`thm:physical_string_phase_retaining_asymptotics`](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex#L74) | Proof entry | `MPSTensor.twistedTransferIter_eq_phase_mul_transfer_pow`, `MPSTensor.physicalStringOrderParam_phase_adjusted_tendsto`, `MPSTensor.physicalStringOrderParam_norm_tendsto` |
| [`thm:physical_string_fixed_endpoint_selection`](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex#L109) | Proof entry | `MPSTensor.hasPhysicalStringOrderWith_iff_endpoint_coefficients` |
| [`lem:physical_string_endpoint_pairing`](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex#L131) | Proof entry | `MPSTensor.phaseShiftedPhysicalUnitary_mul_conjTranspose`, `MPSTensor.rotatePhysical_phaseShift`, `MPSTensor.twistedTransferMap_eq_sum_rotatePhysical`, `MPSTensor.twistedTransferMap_conjTranspose`, `MPSTensor.twistedTransferMap_mul_intertwiner`, `MPSTensor.physicalStringEndpoint_pairing` |
| [`thm:physical_string_fixed_twist_letter_criterion`](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex#L162) | Proof entry | `MPSTensor.physicalStringEndpoint_coefficient`, `MPSTensor.exists_physicalStringEndpoint_left_iff`, `MPSTensor.exists_physicalStringEndpoints_iff`, `MPSTensor.exists_hasPhysicalStringOrderWith_iff_letter_coefficient`, `MPSTensor.pureCanonical_physicalString_selection_rule` |
| [`thm:physical_string_peripheral_letter_criterion`](../../blueprint/src/chapter/ch12_symmetry_string_order_asymptotics.tex#L201) | Proof entry | `MPSTensor.pureCanonical_exists_physicalStringOrderWith_iff_peripheral_letter` |

[ch12_symmetry_string_order_bounds](../../blueprint/src/chapter/ch12_symmetry_string_order_bounds.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:physical_string_geometric_decay`](../../blueprint/src/chapter/ch12_symmetry_string_order_bounds.tex#L3) | Proof annotation | `MPSTensor.physicalStringOrderParam_le_geometric` |
| [`thm:canonical_string_geometric_remainder`](../../blueprint/src/chapter/ch12_symmetry_string_order_bounds.tex#L26) | Proof annotation | `MPSTensor.canonical_transfer_pow_sub_stationary_le_geometric`, `MPSTensor.canonical_trace_mul_transfer_pow_le_geometric` |
| [`thm:physical_string_geometric_phase_error`](../../blueprint/src/chapter/ch12_symmetry_string_order_bounds.tex#L53) | Proof annotation | `MPSTensor.physicalStringOrderParam_phase_adjusted_le_geometric` |
| [`thm:periodic_string_geometric_expectations`](../../blueprint/src/chapter/ch12_symmetry_string_order_bounds.tex#L80) | Proof annotation | `MPSTensor.pureCanonical_periodic_expectations_le_geometric`, `MPSTensor.pureCanonical_mpvExpectation_fullRing_le_geometric` |

[ch12_symmetry_string_order_examples](../../blueprint/src/chapter/ch12_symmetry_string_order_examples.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:aklt_periodic_string_exact`](../../blueprint/src/chapter/ch12_symmetry_string_order_examples.tex#L250) | Proof annotation | `MPSTensor.akltPGWSVC08_transferMap_pow`, `MPSTensor.akltPGWSVC08_mpvState_inner_self`, `MPSTensor.akltPGWSVC08_mpvState_one`, `MPSTensor.akltPGWSVC08_mpvState_ne_zero_iff`, `MPSTensor.akltPGWSVC08_fullRing` |
| [`thm:cluster_periodic_string_exact`](../../blueprint/src/chapter/ch12_symmetry_string_order_examples.tex#L290) | Proof annotation | `MPSTensor.clusterTensorRMP_mpvState_norm_sq`, `MPSTensor.clusterTensorRMP_mpvState_ne_zero`, `MPSTensor.clusterTensorRMP_fullRing` |

[ch12_symmetry_string_order_spectrum](../../blueprint/src/chapter/ch12_symmetry_string_order_spectrum.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:canonical_fixed_space_irreducible`](../../blueprint/src/chapter/ch12_symmetry_string_order_spectrum.tex#L11) | Proof annotation | `MPSTensor.isIrreducibleMap_of_canonical_fixedSpace` |
| [`lem:irreducible_twisted_transfer_reduction`](../../blueprint/src/chapter/ch12_symmetry_string_order_spectrum.tex#L28) | Proof entry | `MPSTensor.twistedTPGaugeSetup_of_irreducible`, `MPSTensor.twistedTransfer_eigenvalue_norm_le_one_of_irreducible`, `MPSTensor.twistedTransfer_modulus_one_implies_gaugePhase_of_irreducible`, `MPSTensor.virtualUnitary_of_gaugePhaseEquiv_twisted_of_irreducible`, `MPSTensor.boundaryState_invariant_of_virtualUnitary_of_irreducible` |
| [`thm:irreducible_twisted_spectral_radius`](../../blueprint/src/chapter/ch12_symmetry_string_order_spectrum.tex#L56) | Proof entry | `MPSTensor.twistedTransfer_spectralRadius_le_one_of_irreducible`, `MPSTensor.twistedTransfer_spectralRadius_eq_one_iff_intertwiner`, `MPSTensor.pureCanonical_spectralRadius_eq_one_iff_localSymmetry` |
| [`lem:twisted_transfer_phase_conjugation`](../../blueprint/src/chapter/ch12_symmetry_string_order_spectrum.tex#L82) | Proof entry | `MPSTensor.twistedTransfer_eq_phase_mul_transfer` |
| [`thm:twisted_peripheral_eigendirection_unique`](../../blueprint/src/chapter/ch12_symmetry_string_order_spectrum.tex#L100) | Proof annotation | `MPSTensor.twistedTransfer_peripheral_eq_of_primitive`, `MPSTensor.twistedTransfer_peripheral_unique` |
| [`lem:physical_eigenbasis_intertwining`](../../blueprint/src/chapter/ch12_symmetry_string_order_spectrum.tex#L124) | Proof entry | `MPSTensor.physicalEigenbasis_intertwining_iff`, `MPSTensor.physicalEigenbasis_exp_intertwining_iff`, `MPSTensor.twistedTransfer_spectralRadius_eq_one_iff_eigenbasis` |

[ch13_parent_hamiltonian_injective_boundary](../../blueprint/src/chapter/ch13_parent_hamiltonian_injective_boundary.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:mpv_eq_ground_space_map_one`](../../blueprint/src/chapter/ch13_parent_hamiltonian_injective_boundary.tex#L513) | Proof entry | `MPSTensor.mpv_eq_groundSpaceMap_one` |
| [`lem:mpv_mem_chain_ground_space`](../../blueprint/src/chapter/ch13_parent_hamiltonian_injective_boundary.tex#L592) | Proof entry | `MPSTensor.mpv_mem_chainGroundSpace` |

[ch13_parent_hamiltonian_injective_ground_spaces_local_parent_interaction](../../blueprint/src/chapter/ch13_parent_hamiltonian_injective_ground_spaces_local_parent_interaction.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:ground_space_map_apply`](../../blueprint/src/chapter/ch13_parent_hamiltonian_injective_ground_spaces_local_parent_interaction.tex#L50) | Proof entry | `MPSTensor.groundSpaceMap_apply` |
| [`lem:nsite_space_finrank`](../../blueprint/src/chapter/ch13_parent_hamiltonian_injective_ground_spaces_local_parent_interaction.tex#L238) | Proof entry | `MPSTensor.nSiteSpace_finrank` |
| [`lem:extract_window_replace_window`](../../blueprint/src/chapter/ch13_parent_hamiltonian_injective_ground_spaces_local_parent_interaction.tex#L3231) | Proof entry | `MPSTensor.extractWindow_replaceWindow` |

[ch13_parent_hamiltonian_long_range_gaps](../../blueprint/src/chapter/ch13_parent_hamiltonian_long_range_gaps.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:positive_gap_transfer_loewner`](../../blueprint/src/chapter/ch13_parent_hamiltonian_long_range_gaps.tex#L250) | Proof entry | `LinearMap.IsPositive.re_inner_ge_of_norm_gap`, `LinearMap.IsPositive.norm_gap_of_le_of_ker_eq` |

[ch13_parent_hamiltonian_normal_closing_reverse](../../blueprint/src/chapter/ch13_parent_hamiltonian_normal_closing_reverse.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:chain_ground_space_eq_mpv_normal`](../../blueprint/src/chapter/ch13_parent_hamiltonian_normal_closing_reverse.tex#L620) | Proof entry | `MPSTensor.chainGroundSpace_eq_mpvSubmodule_normal` |

[ch13_parent_hamiltonian_spectral_gap_martingale](../../blueprint/src/chapter/ch13_parent_hamiltonian_spectral_gap_martingale.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:weighted-virtual-inner-product`](../../blueprint/src/chapter/ch13_parent_hamiltonian_spectral_gap_martingale.tex#L4) | Proof entry | `Matrix.rhoWeighted_inner` |
| [`lem:blocked_to_cyclic_ground_projector_comparison`](../../blueprint/src/chapter/ch13_parent_hamiltonian_spectral_gap_martingale.tex#L3729) | Proof entry | `MPSTensor.blockTensor_threeSite_openChain_defect_norm_eq` |

[ch15_examples_aklt](../../blueprint/src/chapter/ch15_examples_aklt.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:aklt_review_matrices`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L49) | Proof entry | `MPSTensor.akltTensorRMP_zero`, `MPSTensor.akltTensorRMP_one`, `MPSTensor.akltTensorRMP_two` |
| [`thm:aklt_review_spin_one`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L64) | Proof entry | `MPSTensor.akltRMPSpinOneState_transpose`, `MPSTensor.akltRMPSpinOneState_orthonormal` |
| [`thm:aklt_not_injective`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L194) | Proof entry | `MPSTensor.aklt_not_isInjective` |
| [`thm:aklt_normal`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L210) | Proof entry | `MPSTensor.aklt_isNormal` |
| [`thm:aklt_z2z2_symmetric`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L229) | Proof entry | `MPSTensor.aklt_isOnSiteSymmetric_Z2Z2` |
| [`thm:aklt_gauge_anticomm`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L247) | Proof entry | `MPSTensor.aklt_gauge_anticomm` |
| [`lem:aklt_comm_phase_neg_one`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L272) | Proof entry | `MPSTensor.aklt_commPhase_eq_neg_one` |
| [`thm:aklt_omega_cocycle`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L284) | Proof entry | `MPSTensor.akltOmega_isCocycle` |
| [`thm:aklt_nontrivial_spt`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L299) | Proof entry | `MPSTensor.aklt_isNontrivialSPT` |
| [`thm:aklt_unitary_z2z2`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L386) | Proof entry | `MPSTensor.aklt_isUnitary_Z2Z2` |
| [`thm:aklt_so3_symmetric`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L535) | Proof entry | `MPSTensor.aklt_isOnSiteSymmetric_SO3` |
| [`thm:aklt_subleading_eigenvalue`](../../blueprint/src/chapter/ch15_examples_aklt.tex#L1096) | Proof entry | `MPSTensor.aklt_transferMap_hasEigenvalue_one`, `MPSTensor.aklt_transferMap_hasEigenvalue_neg_third`, `MPSTensor.aklt_subleading_norm`, `MPSTensor.aklt_transferMap_one` |

[ch15_examples_cluster_state](../../blueprint/src/chapter/ch15_examples_cluster_state.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:cluster_review_gauge`](../../blueprint/src/chapter/ch15_examples_cluster_state.tex#L139) | Proof entry | `MPSTensor.clusterTensorRMP_eq_transpose`, `MPSTensor.clusterTensor_gaugeEquiv_clusterTensorRMP`, `MPSTensor.clusterTensor_sameMPV_clusterTensorRMP`, `MPSTensor.clusterBlocked_gaugeEquiv_clusterBlockedRMP` |
| [`thm:cluster_normal`](../../blueprint/src/chapter/ch15_examples_cluster_state.tex#L224) | Proof entry | `MPSTensor.cluster_isNBlkInjective_two`, `MPSTensor.clusterBlocked_isInjective` |
| [`thm:cluster_z2z2_symmetric`](../../blueprint/src/chapter/ch15_examples_cluster_state.tex#L259) | Proof entry | `MPSTensor.cluster_isOnSiteSymmetric_Z2Z2` |
| [`thm:cluster_gauge_anticomm`](../../blueprint/src/chapter/ch15_examples_cluster_state.tex#L279) | Proof entry | `MPSTensor.cluster_gauge_anticomm` |
| [`lem:cluster_comm_phase_neg_one`](../../blueprint/src/chapter/ch15_examples_cluster_state.tex#L303) | Proof entry | `MPSTensor.cluster_commPhase_eq_neg_one` |
| [`thm:cluster_omega_cocycle`](../../blueprint/src/chapter/ch15_examples_cluster_state.tex#L317) | Proof entry | `MPSTensor.clusterOmega_isCocycle` |
| [`thm:cluster_nontrivial_spt`](../../blueprint/src/chapter/ch15_examples_cluster_state.tex#L331) | Proof entry | `MPSTensor.cluster_isNontrivialSPT` |

[ch15_examples_w_state_sharper](../../blueprint/src/chapter/ch15_examples_w_state_sharper.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:w_state_nonzero_eigenvalue_word_span`](../../blueprint/src/chapter/ch15_examples_w_state_sharper.tex#L79) | Proof entry | `Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue` |

[ch21_mpdo_rfp_algebra_tower](../../blueprint/src/chapter/ch21_mpdo_rfp_algebra_tower.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:mpdo_stationary_tower_from_algebra`](../../blueprint/src/chapter/ch21_mpdo_rfp_algebra_tower.tex#L338) | Proof entry | `MPOTensor.stationaryOfFaithfulFixedPoint_compatible_of_hasBlockedAdjointFixedPointAlgebraTower` |

[ch21_mpdo_rfp_blocked_rfp_positive_blocking_and_sector_algebra](../../blueprint/src/chapter/ch21_mpdo_rfp_blocked_rfp_positive_blocking_and_sector_algebra.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:mpdo_vertical_bond_contraction_matrix_unit`](../../blueprint/src/chapter/ch21_mpdo_rfp_blocked_rfp_positive_blocking_and_sector_algebra.tex#L586) | Proof entry | `MPSTensor.contractBondMatrix_single_transpose` |
| [`lem:mpdo_weighted_contraction_matrix_unit_words`](../../blueprint/src/chapter/ch21_mpdo_rfp_blocked_rfp_positive_blocking_and_sector_algebra.tex#L619) | Proof entry | `MPOTensor.weightedVerticalBondContractionProduct_single` |
| [`lem:mpdo_weighted_contraction_span_transfer`](../../blueprint/src/chapter/ch21_mpdo_rfp_blocked_rfp_positive_blocking_and_sector_algebra.tex#L639) | Proof entry | `MPOTensor. weightedVerticalBondContractionProductSpanTop_of_wordTupleSpanTop` |

[ch21_mpdo_rfp_bnt_theorem_data_singleton](../../blueprint/src/chapter/ch21_mpdo_rfp_bnt_theorem_data_singleton.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:mpdo_bond_two_singleton_tensor_clause`](../../blueprint/src/chapter/ch21_mpdo_rfp_bnt_theorem_data_singleton.tex#L565) | Proof entry | `MPOTensor.BondTwoSingletonBaseModel.baseMPOBNTAlgebraTensorClause`, `MPOTensor.BondTwoSingletonBaseModel.baseMPO_hasBNTAlgebraTensorClause` |

[ch21_mpdo_rfp_commuting_form_bond_products](../../blueprint/src/chapter/ch21_mpdo_rfp_commuting_form_bond_products.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:mpdo_cyclic_edge_weight_tensor`](../../blueprint/src/chapter/ch21_mpdo_rfp_commuting_form_bond_products.tex#L368) | Proof entry | `MPOTensor.mpo_cyclicEdgeWeightTensor` |

[ch21_mpdo_rfp_simple_local_inverse_map_factorization](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_inverse_map_factorization.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:mpdo_injective_inverse_layer_spec`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_inverse_map_factorization.tex#L14) | Proof entry | `MPOTensor.inverseTensor_spec`, `MPSTensor.physRealizeLeft_spec` |

[ch21_mpdo_rfp_simple_local_neighboring_bond_contractions](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_neighboring_bond_contractions.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:mpdo_physical_sector_rephasing_invariance`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_neighboring_bond_contractions.tex#L395) | Proof entry | `MPOTensor.PhysicalSectorFactorization.rephase_neighboringOperator`, `MPOTensor.PhysicalSectorFactorization.rephase_cyclicNeighboringProduct`, `MPOTensor.PhysicalSectorFactorization.rephase_sectorVirtualMatrix`, `MPOTensor.PhysicalSectorFactorization. rephase_neighboringOperator_ne_zero_iff` |
| [`thm:mpdo_inverse_map_factorization_neighboring_operator`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_neighboring_bond_contractions.tex#L471) | Proof entry | `MPOTensor.inverseMapPhysicalSectorFactorization_neighboringOperator_eq_sectorEta` |
| [`cor:mpdo_sal_raw_physical_sector_factorization`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_neighboring_bond_contractions.tex#L544) | Proof entry | `MPOTensor.nonempty_physicalSectorFactorization_of_isSAL` |

[ch21_mpdo_rfp_simple_local_primitivity_active_trace_matrix](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_primitivity_active_trace_matrix.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:mpdo_active_one_site_matrix_spanning`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_primitivity_active_trace_matrix.tex#L110) | Proof entry | `MPOTensor.PhysicalSectorFactorization. oneSiteSectorMatrix_eq_sectorVirtualMatrix`, `MPOTensor.PhysicalSectorFactorization. activeSectorOneSiteMatrixFamily_span_eq_top` |
| [`thm:mpdo_active_sector_complementary_spaces`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_primitivity_active_trace_matrix.tex#L132) | Proof entry | `MPOTensor.PhysicalSectorFactorization. activeSectorOneSiteSpace_sup_compl_eq_top`, `MPOTensor.PhysicalSectorFactorization.activeSectorOneSiteSpace_ne_bot`, `MPOTensor.PhysicalSectorFactorization. mul_eq_zero_of_mem_activeSectorOneSiteSpace` |
| [`thm:mpdo_active_neighboring_support_strongly_connected`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_primitivity_active_trace_matrix.tex#L158) | Proof entry | `MPOTensor.PhysicalSectorFactorization. activeSector_reflTransGen_neighboringOperator_ne_zero`, `MPOTensor.PhysicalSectorFactorization. exists_active_neighboringOperator_ne_zero` |
| [`thm:mpdo_active_trace_matrix_positive_entries`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_primitivity_active_trace_matrix.tex#L238) | Proof entry | `MPOTensor.PhysicalSectorFactorization.activeSectorTraceMatrix_nonneg`, `MPOTensor.PhysicalSectorFactorization.activeSectorTraceMatrix_pos_iff` |
| [`thm:mpdo_active_sector_two_step_return`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_primitivity_active_trace_matrix.tex#L259) | Proof entry | `MPOTensor.PhysicalSectorFactorization.exists_active_two_cycle`, `MPOTensor.PhysicalSectorFactorization. activeSectorTraceMatrix_pow_two_diag_pos` |
| [`thm:mpdo_active_trace_matrix_irreducible`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_primitivity_active_trace_matrix.tex#L289) | Proof entry | `MPOTensor.PhysicalSectorFactorization.activeSectorTraceMatrix_isIrreducible` |

[ch21_mpdo_rfp_simple_local_refinement_channels_sector_coordinates](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_refinement_channels_sector_coordinates.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:mpdo_physical_sector_three_site_neighboring_operator_properties`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_refinement_channels_sector_coordinates.tex#L6) | Proof entry | `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.sector_nonempty`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.threeSiteMiddleIndex_nonempty`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.threeSiteNeighboringOperator_pos`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.threeSiteNeighboringOperator_eq_zero_of_mul_eq_zero` |
| [`thm:mpdo_physical_sector_t1_density_properties`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_refinement_channels_sector_coordinates.tex#L52) | Proof entry | `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.normalizedThreeSiteNeighboringDensity_pos`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.trace_normalizedThreeSiteNeighboringDensity`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.inactiveThreeSiteNeighboringDensity_posDef`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.inactiveThreeSiteNeighboringDensity_trace`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.completedThreeSiteNeighboringDensity_pos`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.trace_completedThreeSiteNeighboringDensity`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.completedThreeSiteNeighboringDensity_eq_normalized`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.completedThreeSitePreparationMap_eq_normalized`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.completedThreeSiteControlledMap_sameBlock_apply` |
| [`thm:mpdo_physical_sector_s1_map_cptp`](../../blueprint/src/chapter/ch21_mpdo_rfp_simple_local_refinement_channels_sector_coordinates.tex#L218) | Proof entry | `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.completedNeighboringControlledMap_isKrausCPTP`, `MPOTensor.PhysicalSectorFactorization.NeighboringTraceFactorization.s1Map_isKrausCPTP` |

[ch22_periodic_ft_overlap_cyclic_sectors](../../blueprint/src/chapter/ch22_periodic_ft_overlap_cyclic_sectors.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:sector_blocked_normal_periodic`](../../blueprint/src/chapter/ch22_periodic_ft_overlap_cyclic_sectors.tex#L292) | Proof entry | `MPSTensor.sectorBlocked_isNormal_of_isPeriodic` |
| [`lem:sector_match_propagation`](../../blueprint/src/chapter/ch22_periodic_ft_overlap_cyclic_sectors.tex#L397) | Proof entry | `MPSTensor.sectorMatch_propagation` |

[ch22_periodic_ft_overlap_sector_match_and_consequences](../../blueprint/src/chapter/ch22_periodic_ft_overlap_sector_match_and_consequences.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:sector_tensor_proportional_blocked_match`](../../blueprint/src/chapter/ch22_periodic_ft_overlap_sector_match_and_consequences.tex#L1) | Proof entry | `MPSTensor.sectorTensor_proportional_of_blockedMatch` |
| [`thm:periodic_overlap_gauge_equiv_sector_match`](../../blueprint/src/chapter/ch22_periodic_ft_overlap_sector_match_and_consequences.tex#L172) | Proof entry | `MPSTensor.periodicOverlap_gaugeEquiv_of_sector_match` |
| [`thm:periodic_overlap_zero_ne_dim`](../../blueprint/src/chapter/ch22_periodic_ft_overlap_sector_match_and_consequences.tex#L199) | Proof entry | `MPSTensor.periodicOverlap_tendsto_zero_of_ne_dim` |

[ch22_periodic_ft_physical_symmetries](../../blueprint/src/chapter/ch22_periodic_ft_physical_symmetries.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:projectiveRep_of_symmetry`](../../blueprint/src/chapter/ch22_periodic_ft_physical_symmetries.tex#L180) | Proof entry | `MPSTensor.projectiveRep_of_symmetry` |

[ch22_periodic_ft_z_gauge](../../blueprint/src/chapter/ch22_periodic_ft_z_gauge.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:z_gauge_entry_pow`](../../blueprint/src/chapter/ch22_periodic_ft_z_gauge.tex#L8) | Proof entry | `MPSTensor.zGaugeEntry_pow_eq_one_of_pow_eq` |
| [`lem:z_gauge_entry_mul`](../../blueprint/src/chapter/ch22_periodic_ft_z_gauge.tex#L19) | Proof entry | `MPSTensor.zGaugeEntry_mul_right` |
| [`lem:z_gauge_diagonal_pow`](../../blueprint/src/chapter/ch22_periodic_ft_z_gauge.tex#L39) | Proof entry | `MPSTensor.zGaugeDiagonal_pow_eq_one` |
| [`lem:z_gauge_diagonal_mul`](../../blueprint/src/chapter/ch22_periodic_ft_z_gauge.tex#L52) | Proof entry | `MPSTensor.zGaugeDiagonal_mul_diagonal` |

[ch24_peps_area_law_scan_histories](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:al_scan_nonfar_compact`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2098) | Statement and proof annotations | `TNLean.PEPS.AreaLaw.Scan.CollarScan.mem_truncationSet_of_not_far`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.state_far_compl_subset_truncationSet`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.oldChargeState_far_compl_subset_truncationSet` |
| [`def:al_scan_status_marginals`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2113) | Statement annotation | `TNLean.PEPS.AreaLaw.Scan.statusMarginalRegions` |
| [`thm:al_scan_common_status_budget`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2122) | Statement and proof annotations | `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_statusMarginal_cutLogBudget_le_log` |
| [`thm:al_scan_common_moment_interval`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2146) | Statement and proof annotations | `TNLean.PEPS.AreaLaw.Scan.tailRadius_antitone_budget`, `TNLean.PEPS.AreaLaw.Scan.tailRadius_eq_div_sqrt`, `TNLean.PEPS.AreaLaw.Scan.CollarScan.log_surprisalMoment_truncated_regionState_le_common` |
| [`thm:al_scan_common_status_moments`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2186) | Statement and proof annotations | `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_truncated_statusMarginal_moment_bounds` |
| [`thm:al_scan_status_scale_separation`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2208) | Statement and proof annotations | `TNLean.PEPS.AreaLaw.Scan.eight_mul_bandCount_mul_le`, `TNLean.PEPS.AreaLaw.Scan.eventually_status_scale_separation` |
| [`thm:al_scan_compact_quadratic_volume`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2223) | Statement and proof annotations | `ManyBody.card_filter_ambientDepth_le_quadratic` |
| [`thm:al_scan_positive_source_bands`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2236) | Statement and proof annotations | `TNLean.PEPS.AreaLaw.Scan.eventually_one_le_source_bandCount` |
| [`thm:al_scan_source_status_moments`](../../blueprint/src/chapter/ch24_peps_area_law_scan_histories.tex#L2247) | Statement and proof annotations | `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_source_statusMarginal_moment_bounds` |

[ch24_peps_ft_foundations](../../blueprint/src/chapter/ch24_peps_ft_foundations.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:applyGauge_stateCoeff`](../../blueprint/src/chapter/ch24_peps_ft_foundations.tex#L1003) | Proof entry | `TNLean.PEPS.applyGauge_stateCoeff` |
| [`thm:GaugeEquiv_sameState`](../../blueprint/src/chapter/ch24_peps_ft_foundations.tex#L1027) | Proof entry | `TNLean.PEPS.GaugeEquiv.sameState` |
| [`thm:peps_edgeLeftLocalConfig_eq_of_boundaryMatches`](../../blueprint/src/chapter/ch24_peps_ft_foundations.tex#L1468) | Proof entry | `TNLean.PEPS.edgeLeftLocalConfig_eq_of_boundaryMatches` |
| [`thm:peps_edgeRightLocalConfig_eq_of_boundaryMatches`](../../blueprint/src/chapter/ch24_peps_ft_foundations.tex#L1482) | Proof entry | `TNLean.PEPS.edgeRightLocalConfig_eq_of_boundaryMatches` |

[ch24_peps_ft_torus_corner_cancellation](../../blueprint/src/chapter/ch24_peps_ft_torus_corner_cancellation.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:peps_corner_extension_coefficient_composition`](../../blueprint/src/chapter/ch24_peps_ft_torus_corner_cancellation.tex#L145) | Proof entry | `TNLean.PEPS.threeBlockBlueCoeff_comp` |
| [`thm:peps_assemble_subregion_physical_config_restricts`](../../blueprint/src/chapter/ch24_peps_ft_torus_corner_cancellation.tex#L223) | Proof entry | `TNLean.PEPS.restrictSubRegionσ_assembleSubRegionσ`, `TNLean.PEPS.restrictSubRegionσ_sdiff_assembleSubRegionσ` |

[ch24_peps_regularized_patch_stationarity](../../blueprint/src/chapter/ch24_peps_regularized_patch_stationarity.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:peps_patch_uniform_log_radius_derivative`](../../blueprint/src/chapter/ch24_peps_regularized_patch_stationarity.tex#L353) | Statement and proof annotations | `ManyBody.exists_hasDerivAt_log_regularizedPatchObjective_exp_neg_uniform` |

[ch28_mpu_fundamental_theorem](../../blueprint/src/chapter/ch28_mpu_fundamental_theorem.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:mpu_matrix_reduced_projection`](../../blueprint/src/chapter/ch28_mpu_fundamental_theorem.tex#L3025) | Proof entry | `Matrix.toEuclideanLin_reducedProjection`, `Matrix.reducedProjection_isOrthogonalProjection`, `Matrix.mul_reducedProjection`, `Matrix.reducedProjection_mul`, `Matrix.reducedProjection_mul_second`, `Matrix.second_mul_reducedProjection`, `Matrix.exists_reducedProjection_rightFactor` |
| [`lem:mpu_doubled_rectangular_bond_map`](../../blueprint/src/chapter/ch28_mpu_fundamental_theorem.tex#L5128) | Proof entry | `MPOTensor.doubledBondMap`, `MPOTensor.doubleLayer_rectangularSandwich` |

[ch28_mpu_symmetry_examples](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`lem:mpu_time_reversal_blocked_open_words`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2274) | Proof entry | `MPOTensor.timeReversalPeriodicTrace_eq_sum`, `MPOTensor.timeReversalPeriodicTrace_blockOp`, `MPOTensor.timeReversalTwistedTransfer_pow_eq_sum_evalWord` |
| [`lem:mpu_intrinsic_blocked_twisted_trace`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2309) | Proof entry | `MPOTensor.swapMatrix_commute_timeReversalTwistedTransfer`, `MPOTensor.intrinsicTimeReversalSign_blockOp_eq_twistedTransfer_trace` |
| [`lem:mpu_stabilized_commuting_weighted_trace`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2334) | Proof entry | `Matrix.StabilizedRankOneData.isNilpotent_pow_sub_power`, `Matrix.StabilizedRankOneData.trace_mul_pow_eq_of_commute` |
| [`lem:mpu_canonical_twisted_transfer_comparison`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2357) | Proof entry | `MPOTensor.IsMPUCanonicalFormII.exists_twistedTransfer_signed_unitary_comparison` |
| [`lem:mpu_canonical_intrinsic_blocking_phase_formula`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2381) | Proof entry | `MPOTensor.IsMPUCanonicalFormII.exists_intrinsic_blocking_phase_formula` |
| [`lem:mpu_canonical_intrinsic_blocking_parity`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2404) | Proof entry | `MPOTensor.IsMPUCanonicalFormII.intrinsic_blocking_trace_eq_of_odd`, `MPOTensor.IsMPUCanonicalFormII.intrinsic_blocking_trace_eq_of_even` |
| [`lem:mpu_intrinsic_blocked_trace_representative`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2428) | Proof entry | `MPOTensor.intrinsicTimeReversalSign_eq_of_mpo_two_eq`, `MPOTensor.intrinsicTimeReversalSign_blockOp_eq_of_mpo_eq` |
| [`lem:mpu_intrinsic_blocking_parity`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2450) | Proof entry | `MPOTensor.IsMPU.intrinsic_blocking_trace_parity` |
| [`lem:mpu_raw_cut_two_letter_contraction`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2474) | Proof entry | `MPOTensor.mul_apply_eq_sum_of_sourceCut_factorizations` |
| [`lem:mpu_supplied_printed_two_block_standard_form`](../../blueprint/src/chapter/ch28_mpu_symmetry_examples.tex#L2516) | Proof entry | `MPOTensor.TwoSiteStandardFormData.blockOp_two` |

[ch35_finite_site_reset](../../blueprint/src/chapter/ch35_finite_site_reset.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:area_law_product_ground_state`](../../blueprint/src/chapter/ch35_finite_site_reset.tex#L406) | Statement annotation | `ManyBody.exists_isGapped_factors_of_kronecker_sum` |

[ch35_hastings_lemma1](../../blueprint/src/chapter/ch35_hastings_lemma1.tex)

| Entry | Original omission | Lean declaration |
|---|---|---|
| [`thm:hastings_part_commutators`](../../blueprint/src/chapter/ch35_hastings_lemma1.tex#L140) | Proof entry | `ManyBody.ChainInteraction.norm_commutator_partialHamiltonian_cutLeftSupports_le`, `ManyBody.ChainInteraction.norm_commutator_partialHamiltonian_cutRightSupports_le`, `ManyBody.ChainInteraction.commutator_partialHamiltonian_cutBufferSupports_eq`, `ManyBody.ChainInteraction.norm_commutator_partialHamiltonian_cutBufferSupports_le`, `ManyBody.ChainInteraction.isSupportedOn_commutator_partialHamiltonian_cutLeftSupports`, `ManyBody.ChainInteraction.isSupportedOn_commutator_partialHamiltonian_cutRightSupports` |
| [`thm:hastings_localized_parts`](../../blueprint/src/chapter/ch35_hastings_lemma1.tex#L181) | Proof entry | `TNLean.MPS.AreaLaw.norm_gaussianFilteredTerm_partialHamiltonian_cutLeftSupports_sub_localized_le`, `TNLean.MPS.AreaLaw.norm_gaussianFilteredTerm_partialHamiltonian_cutRightSupports_sub_localized_le`, `TNLean.MPS.AreaLaw.norm_gaussianFilteredTerm_partialHamiltonian_cutBufferSupports_sub_localized_le`, `TNLean.MPS.AreaLaw.isHermitian_partialHamiltonian_cutLeftSupports_localized`, `TNLean.MPS.AreaLaw.isHermitian_partialHamiltonian_cutRightSupports_localized`, `TNLean.MPS.AreaLaw.isHermitian_partialHamiltonian_cutBufferSupports_localized`, `TNLean.MPS.AreaLaw.isSupportedOn_localized_sub_self` |

</details>
