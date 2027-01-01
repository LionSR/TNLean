# Checks, scope and prior results

The [main note](README.md) gives the claims and the
[critical chain application](tlj.md) spells out the two spectral
conclusions. The statements in the
[blueprint](../../../blueprint/src/chapter/ch30_mpo_boundary_tests.tex)
are the narrower project results checked in Lean. No theorem from the
papers below is marked formalized by these checks.

## Reproduction

Starting in the repository root with the pinned Lean toolchain and
Mathlib cache, run

```bash
scripts/lake_build_locked.sh \
  TNLean.MPS.Operator.Boundary.IntervalReadout \
  TNLean.MPS.Operator.Boundary.ExteriorIntertwiners \
  TNLean.MPS.Symmetry.MPOSymmetry.Fusion.CutDimension \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryEnergyWindow \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.SeparatedFields \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.VacuumProjection \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.VacuumMultiplicity \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.FusionChannel \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargedThreshold \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.FusionSpectrum \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.SoftCharge \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargeSwap \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargeAffinity \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.BufferMass \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryLevelCount \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryPartition \
  TNLean.MPS.Operator.Boundary.TransferSlope \
  TNLean.MPS.Operator.Boundary.TransferNormalization \
  TNLean.MPS.Operator.Boundary.TransferInversion \
  TNLean.MPS.Operator.Boundary.RationalTransfer \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.ParticleThreshold \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.EnclosingPair \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargeOverlap \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargeResolution \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargePath \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryChargeTest \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryMatch \
  TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryObstruction
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
```

The exact examples are independent of Lean. The tested versions are
Python 3.12.16 and SymPy 1.14.0. With SymPy installed use

```bash
python3 -B docs/new-results/symmetry-boundary/checks.py
```

There is no input data file or random seed. Run without `-O` so
assertions remain enabled. The [script](checks.py) checks the following.

* Eight open matrix units for the regular parity module, odd and paired
  flips, disappearance after two sites and Jordan stack growth.
* The regular projection for Fibonacci, Ising and $\mathrm{Rep}(S_3)$,
  the Ising defect count $8>4$, and all two-label Ising candidates.
  Central induction checks 72 block dimensions with ordered group
  labels at an empty and a marked cut. Dropping the bend and reversing
  the order each fail for five charges. The parity model checks every
  exterior field product and adjoint. The ranks within and between
  sectors are $2/0$, $4/4$ and $10/8$ for three choices of missing
  interval. Cyclic charges through order nine test the sharp cost,
  and ordered bits test the vacuum count.
* The weighted vacuum formula in $\mathrm{Rep}(S_3)$, and a nonunitary
  similarity with the same fusion laws but an oblique average.
  Two parity models check open endpoint projections and twist counts
  at lengths three to five.
* The Ising path rotations for all 27 triples of simple labels, including
  empty spaces. Omitting the trace weights fails in two cases.
  For $z=(\sigma,\sigma)$ it checks a two-dimensional central cap, its
  rotation and the expectation identity on all eight physical matrix
  units of two $\sigma$ sites. In the real associator gauge the crossing
  of $\sigma$ is $H\,\mathrm{diag}(1,-i)H\,\mathrm{diag}(1,i)H$, with
  $H$ the normalized Hadamard. Common braiding phases cancel. The
  [existing Ising tensor](../../../TNLean/MPS/Examples/Ising/IsingFSymbol.lean)
  records this associator gauge, following
  [Bultinck et al., Appendix D.2](https://arxiv.org/abs/1511.08090).
* A two-dimensional electric charge in $Z(\mathrm{Vec}_{S_3})$ gives
  two copies of one twist in the regular module. Tracing over the
  multiplicity gives rank two on a **single** physical copy. Keeping
  just the first component changes a diagonal local expectation.
* For a small self-dual qubit ring put $A_j=(1-Z_j)/2$,
  $B_j=(1-X_jX_{j+1})/2$. The known point
  $\sum_j(A_j B_{j+1}+B_j A_{j+2})$ is the deformation at $1/2$
  of [Seiberg–Seifnashri–Shao, §4.2](https://arxiv.org/abs/2401.12281)
  after exchanging $X,Z$, rescaling and adding a constant.
  Its zero-energy amplitudes must agree along the allowed pair flips.
  The script counts two even and one odd connected components at
  lengths three through ten.
* The probabilities of different simple fusion channels for Ising,
  Fibonacci and $\mathrm{Rep}(S_3)$. Eight-strand open TLJ vacuum
  blocks at $k=2,3,4$ have sizes $8,13,14$. The script checks the
  projection and neighbor relations and connectivity in path
  coordinates conjugated by the square roots of the path weights.
* A $3$ by $3$ vertex disk over $\mathrm{Vec}_{\mathbb Z_2}$ with
  $128$ boundary words and $16$ fillings each, including every proper
  arc. A frustrated ring shows why a penalty matters. The
  $42$ fermionic tests check the CAR estimates' diagonal and off-diagonal
  identities over Gaussian rationals.

* [Charged swaps](charge_checks.py) include rectangular fields, a singular
  density matrix, the independent charge register, and a Fibonacci
  calculation in an exact algebraic number field. The ensemble inequality
  is saturated at $1/5$ and gives $9/32>1/4$ for a noncommuting
  singular pair. Orthogonal pure states fail the uncorrected estimate.
  Reversing with the
  wrong normalization and tracing out the wrong line both fail tests.
* [Realization](realization_checks.py) tests ordered particle bands and
  fusion inequalities, the nonsplit dyon and the nested pair identities.
  It works through 66,429 words with four pair labels and 97,655 with
  two, including the five-state two-label model through length seven.
* [Path tests](path_checks.py) verify every pinned Ising cut through
  eight sites and enumerate the 37 subgroups in
  the allowed union of 20 elements in the four-point example and
  compute the reachable components at both bounds. For the reverse
  arrow they compare two 40-element flux unions in a group of
  order 192 and verify all $48^3$ cocycle identities on its
  stabilizer. In the twelve-point example they check all 30 subgroups of the starting group and reject
  all 84 extra stabilizer candidates among 2,304 commuting permutations.
* [Planar strips](tlj_checks.py) check planar and marked closures
  and the finite cylinder. [Transfer rows](row_checks.py) check six
  spaces and 1,026 torus traces. [Heisenberg rings](xxx_checks.py)
  check rational local identities and 28 momentum sectors at lengths
  four through ten. These use finite matrices, independently of root
  finding.

An optional floating point experiment uses NumPy to check root counting
and finite-size errors in the [trial states](xxx_bethe.md). Run
`OPENBLAS_NUM_THREADS=1 python3 -B docs/new-results/symmetry-boundary/xxx_roots.py`.
Its output is excluded from the exact checks.

These finite checks diagnose normalizations and missing assumptions.
They cannot verify a thermodynamic limit.

## What Lean proves

All names below are in `MPOTensor`. The columns distinguish the
input still supplied on paper from the deduction performed in Lean.

| File | Supplied input | Main checked deduction |
|---|---|---|
| [IntervalReadout](../../../TNLean/MPS/Operator/Boundary/IntervalReadout.lean) | Site products, one-site spanning and reference stacking | `Rectangle.IsStackCoproduct.readoutAlgebra_eq_all_iff` and `inserted_mem_range_iff_of_readoutAlgebra` give the all-length test and intervention criterion. |
| [ExteriorIntertwiners](../../../TNLean/MPS/Operator/Boundary/ExteriorIntertwiners.lean) | Finite frames, their coordinate identity and a bimodular insertion | `ExteriorFrame.restrict_bijective` and `intertwines_iff_existsUnique` show that evaluation gives exactly all exterior intertwiners. |
| [BoundaryEnergyWindow](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryEnergyWindow.lean) | Exact code action, commuting violations and the retained-energy repair inequality | `Rectangle.HasBoundaryRepair.eigenspace_eq_map` and `Rectangle.IsStackCoproduct.eigenspace_eq_map_of_repair` exclude all additional low eigenvectors. |
| [CutDimension](../../../TNLean/MPS/Symmetry/MPOSymmetry/Fusion/CutDimension.lean) | Fusion and module matrices with units and transpose duality, occupied pairs and branching counts | `cutDimension_eq_of_branching`, `IsFusionRing.fusionDimension_le_cutDimension`, `pairing_of_cutDimension_le` and `cut_of_connected_boundary` prove the dimension and equality constraints. |
| [VacuumProjection](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/VacuumProjection.lean) | Fusion operators and pairings of two open maps | `IsFusionRing.fusionAverage_eq_self_iff` and `IsOpenPairing.distance_sq` identify and measure the invariant sector. |
| [SeparatedFields](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/SeparatedFields.lean) | Scalar commutant, norm-preserving field transport, separating coordinates and separated contractions | `exists_weak_intertwiner` and `SeparatedFields.exchange` prove the limiting and exchange arguments. |
| [VacuumMultiplicity](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/VacuumMultiplicity.lean) | Cyclic analytic tests with reflection, time evolution and the upper half-plane bound | `VacuumTests.card_le_finrank` bounds orthogonal commuting ranges by the vacuum dimension, on a possibly infinite Hilbert space. |
| [FusionChannel](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/FusionChannel.lean) | Dense preparations, irreducibility, a norm majorant, action on the two inputs and one finite cup total | `exists_weak_form` (in `SeparatedFields`) and `FusionChannel.inner_tendsto` recover all limiting matrix elements with the same weight. |
| [ChargedThreshold](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/ChargedThreshold.lean) | Bounded, eventually intertwining insertions, irreducibility, disjointness, a product rule and a positive channel on one unit probe | `ChargeInsertion.lower` and `gap_le_return_mul` derive a threshold by weak limits and iterate along a return. |
| [FusionSpectrum](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/FusionSpectrum.lean) | Linear local preparations, derivatives with a product rule, channel tests for each spectator | `add_mem_localSpectrum` and `ici_subset_localSpectrum` give spectral addition and the half-line for relative residuals on local vectors. |
| [FusionSpectrum](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/FusionSpectrum.lean) | The channel hypotheses above, a phase in the shift rule and isometry on the second preparation | `mul_mem_localMomenta` transports energy and momentum simultaneously, including a channel phase. |
| [SoftCharge](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/SoftCharge.lean) | A finite fusion ring and inclusions by left translations between closed sets in a compact group | `IsFusionRing.backward_closed` and `momentum_shift_iff` turn each inclusion into equality. |
| [ChargeSwap](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/ChargeSwap.lean) | A weighted frame and an intertwining identity for the buffer blocks | `ChargeSwap.experiment_eq`, `weighted_sum` and `window_weight` compute the signal, its sum and a finite count bound. |
| [ChargeAffinity](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/ChargeAffinity.lean) | Rectangular spectral arrays, nonnegative weights and subprobabilities | `ChargeSwap.affinity_eq` and `kept_signal_sq` bound the retained terms without an interior rank factor. |
| [ChargeOverlap](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/ChargeOverlap.lean) | Positive ensembles weighted by a common list, the second mixture normalized | `ChargeSwap.log_overlap` and `stationary_overlap` bound the matrix overlap even with singular inputs. |
| [BufferMass](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/BufferMass.lean) | Likelihood and matrix contraction hypotheses | `ChargeSwap.high_likelihood`, `kept_norm_fourth` and `mass_estimate` control discarded probability and the projected trace. The scalar estimate uses the slack constant one. |
| [ParticleThreshold](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/ParticleThreshold.lean) | Fusion rules and nonnegative species prices | `particleCosts.greatest`, `exact_iff`, `union_bands` and `soft_fusion` give a finite optimum, the realizable tables for the gas and the ray with a free unit particle. |
| [ChargeResolution](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/ChargeResolution.lean) | Fusion rules and a table subadditive on every allowed output | `ChargeResolution.generated_iff`, `price_le` and `full_lt` detect the fusion closure of cheap labels with a rank-dependent bound. |
| [ChargePath](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/ChargePath.lean) | Antitone tracked support, embedding sets closed at each positive resolution, fusion witnesses and persistence of each positive threshold | `ChargeResolution.walk_of_fusion` gives a directed walk respecting the count cap, allowing the rings to vary along the path. |
| [BoundaryChargeTest](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryChargeTest.lean) | Local energy and mass readings, irreducible excluded corner with the core property, compact extensions and separation by a low corner | `ChargeResolution.SectorCorner.threshold` preserves the full constant and `embedding_closed` gives closedness without purity of the extended state. |
| [BoundaryMatch](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryMatch.lean) | Commuting bond projections, two different local readings, cyclicity, a good tail in each lift and local trial penalties | `BoundaryMatch.agree` and `threshold` rule out a common fixed vector and give the full bond cost. |
| [BoundaryObstruction](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryObstruction.lean) | The graph, a subalgebra with the same tracked support, continuous readings, compact extensions and the stated realization and separation laws | `ChargeResolution.finite_obstruction_iff` characterizes nonreachability by robust rejection on finitely many marginal and energy tests. |
| [EnclosingPair](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/EnclosingPair.lean) | Finite pair labels, atomless right record, and separately a pairing with fusion operators | `EnclosingPair.unique_offset` and `IsOpenPairing.enclosing_zero_iff` give uniqueness of the shift and the test for annihilating a charge. |
| [BoundaryLevelCount](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryLevelCount.lean) | A contrast inequality for facing contacts, an energy moment and a Gram estimate | `BoundaryLevelCount.DetectsContacts.count_levels` gives the number of levels from binary tests. |
| [BoundaryPartition](../../../TNLean/MPS/Symmetry/MPOSymmetry/Action/BoundaryPartition.lean) | A positive comparison kernel with normalized rows and a barrier ratio | `BoundaryLevelCount.StripComparison.entry`, `cylinder`, `count_upper` and `count_lower` give spectral counts with the respective weight or overlap inputs. |
| [TransferSlope](../../../TNLean/MPS/Operator/Boundary/TransferSlope.lean) | Analyticity and contractivity on a strip, reflection and a unit boundary value with real logarithmic derivative | `TransferRow.strip_slope` bounds that derivative by the endpoint phase. |
| [TransferNormalization](../../../TNLean/MPS/Operator/Boundary/TransferNormalization.lean) | A finite product of quadratic factors | `TransferRow.bulkFactor_square` and `bulkSlope_le` give the normalization and the derivative estimate. |
| [TransferInversion](../../../TNLean/MPS/Operator/Boundary/TransferInversion.lean) | The inversion equation, reflection, auxiliary growth and a bound at both edges | `TransferRow.inversion_estimate` controls the entire middle line. |
| [RationalTransfer](../../../TNLean/MPS/Operator/Boundary/RationalTransfer.lean) | Positive even order, row growth and inversion data, value and slope at zero | `TransferRow.energy_momentum_bound` gives the rational momentum lower bound with error $\sqrt{3}\pi/(2N)$. |

In the path results the direction from the category to the excluded
sector hypothesis is [a paper argument](resolution_algebra.md).
Lean checks neither the categorical hypothesis itself nor the
converse construction of the microscopic models along a walk. The
[finite tests](local_certificate.md) that are formalized use compactness
and strict violations. The single matrix domination witness from
convex separation is given separately on paper.

The direct comparison of two ensembles uses the pinned QICLean
results [Matrix.quantumRelativeEntropy_sum_le and
Matrix.quantumRelativeEntropy_smul_self](https://github.com/LionSR/QICLean/blob/b377c35bc73a54198eeb635bb6d02d31f84430dd/QICLean/Entropy/Relative/MaximalRelativeEntropy.lean#L45-L66)
and [Matrix.neg_log_trace_mul_le_relativeEntropies](https://github.com/LionSR/QICLean/blob/b377c35bc73a54198eeb635bb6d02d31f84430dd/QICLean/Entropy/Relative/GoldenThompson.lean#L58-L69).
Joint subadditivity and the Golden–Thompson inequality are prior
results. The [choice of two ensembles](readout.md) and its role in
the charged experiment are given in the paper argument.

We reuse the rectangular coproduct, insertion and rank results of
[#11699](https://github.com/LionSR/TNLean/pull/11699), in particular
[the original criterion](../../../blueprint/src/chapter/ch30_mpo_boundary_reconstruction.tex#L672-L680).
The fusion calculations use the project's existing `IsFusionRing`,
`IsNIMRep`, `IsTransposeDual` and `perronFrobeniusDim`.
The Lean action matrices list inputs by row. The notes use the
transpose convention in the cut calculation, which leaves the weighted
symmetric matrix unchanged.

The construction of the path correspondences, their exterior frames and cup sums,
the disk geometry, the passage from finite systems to representations,
the application of the split theorem, identification of the local
approximate spectra with self-adjoint spectra, the full charged and
neutral spectral implications and the fixed-point constructions remain paper
proofs. This includes the mutual information and propagation bounds,
the category and infinite-volume state constructions, the planar
crossing events, identification of the transfer rows and all Bethe
root arguments. None of the Lean files assumes a theorem about a specified
critical model as an axiom.

## Closest comparisons

These comparisons describe the role of the cited results. The proof
proposals here do not establish priority.

* [Chatterjee–Wen, §II, pp. 6–7](https://arxiv.org/abs/2205.06244)
  ask for exact low-energy simulation by a gappable boundary. Their
  symmetric subspace and the unrestricted spectrum are different
  targets. Here one can choose the vacuum cap or the full prescribed
  cap. The model class is finite unitary fusion paths. The physical
  labels, junctions, adjoints and seam transport are supplied.
  [Moradi–Moosavian–Tiwari, §§2–3](https://arxiv.org/abs/2207.10712),
  [Huang–Cheng](https://arxiv.org/abs/2310.16878) and
  [Inamura–Wen, §§III–IV](https://arxiv.org/abs/2310.05790)
  give related operator, boundary-state and reconstruction perspectives.
* [Molnár et al., §§3–5](https://arxiv.org/abs/2204.05940) give
  the coalgebra and weak Hopf dictionary.
  [Lootens–Delcamp–Verstraete, §§III–IV and §V.B](https://arxiv.org/abs/2211.03777)
  treat twisted sectors and discuss the open case. Here the test
  concerns generated readings with independent endpoints and a chosen
  support. It does not reconstruct arbitrary boundary module pairs
  from periodic data.
* [Jones, §§3–4](https://arxiv.org/abs/2304.00068) constructs
  localized bimodules, braiding and the center equivalence.
  [Bunner–Jones, Definition 2.6 and Theorems 2.14–2.15](https://arxiv.org/abs/2605.21327v2)
  give the form used here, including the strong generator convention
  and physical anyon inclusion. Swapping module sides reverses the
  order and corresponding braiding convention. The use of the center
  as a bulk invariant is prior work.
* [Jones–Naaijkens–Penneys–Wallick, §4](https://arxiv.org/abs/2307.12552v2)
  supply the disk evaluation and boundary action.
  [Jones–Naaijkens–Penneys, Theorem A](https://arxiv.org/abs/2506.19969)
  give the fusion module boundary and its DHR category.
  [Bols–Kjær, Theorem 1.1](https://arxiv.org/abs/2603.01936v1)
  identify finite bulk sectors with the center.
  [Zhao–Liu, Theorem 6.2](https://arxiv.org/abs/2609.28120v2)
  recover a fusion spin chain for a self-dual strong generator and
  specified basis conditions. Our additional disk calculation is a
  finite, frustrated Hamiltonian comparison at fixed energy resolution
  for specified caps.
* [Evans–Jones, §§3 and 5](https://arxiv.org/abs/2507.05185v3)
  are the main prior work. They give the physical extension,
  categorical symmetry, internal end, the local and topological
  state conditions and anomaly obstructions. Theorem 5.13 already
  counts physical representations for a local symmetric state.
  Corollary 5.15 is an obstruction to pure topological symmetric
  states. These are state-level statements.
  [Jones, Definition 4.1, Theorem 4.2 and Corollary 6.6](https://arxiv.org/abs/2612.31353v1)
  addresses condensation representations and gapped representatives
  under related rationality and duality hypotheses. Here we use
  splitting at an adjacent cut, derive commutativity for periodic pure
  states, and examine the given Hamiltonian.
* The infinite-chain proof uses local inclusions and realization of
  intermediate Q-systems as in
  [Jones–Schatz–Williamson, §4 and Theorem 5.6](https://arxiv.org/abs/2410.08884).
  The gap input for ordinary spins is
  [Matsui, (1.1), (1.3) and Corollary 1.6](https://arxiv.org/abs/1109.5778).
  [Ukai, Theorem 4.4 and Example 4.5](https://arxiv.org/abs/2407.12324)
  give an independent entropy route to the required embedding.
  [Evans, Theorems 1.1 and 11.4](https://arxiv.org/abs/2611.27892v1)
  supplies the trivial absorption algebras at criticality. The
  [application](tlj.md) separates these inputs from the spectral
  deduction.
* [Bachmann–Dybalski–Naaijkens, Propositions 5.3 and 5.4](https://arxiv.org/abs/1412.2970)
  prove energy-momentum addition for translation-invariant spin systems
  under their Theorem 2.4 hypotheses (a gap and a unique vacuum), and
  a comparison with missing finite-volume spectral intervals.
  Neutral spectral addition by separation is a known argument.
  Here the issue is to keep a **specified** simple fusion channel of
  two one-sided defects, even with fusion multiplicity, and control
  its weight without assuming a gap. With shifts one also gets
  [joint addition](momentum.md). The open TLJ
  comparison keeps multiplicities inside one vacuum block.
* [Meng–Yang–Lan–Gu, §V and Appendix G](https://arxiv.org/abs/2412.20546)
  and [Ma–Yue–Lan, §4 and Theorems 6.13, 6.19, 7.1](https://arxiv.org/abs/2606.19137v2)
  treat fixed points, boundary conditions and their actions. The
  minimum proof uses this mechanism and supplies the finite twisted
  and open counts and the converse lower bound for a specified class
  of Hamiltonians.
* [Li–Bi](https://arxiv.org/abs/2611.16249) and
  [Zhang–Huang–Ye, Theorem 1](https://arxiv.org/abs/2612.39163)
  study noninvertible and geometric duality constraints on spin
  chains. The [orbit count](orbits.md) uses the actual low-energy
  extension hypothesis and counts distinct physical representations.
  In particular it does not derive either paper's full set of lattice
  conditions.

## Continuous paths and symmetry breaking

* [Bhardwaj–Pajer–Schäfer-Nameki–Warman, §§III–V](https://arxiv.org/abs/2403.00905)
  discuss charge absence, inclusion of condensable algebras and
  the partial order of deformations. This order is prior work.
  [The path argument](paths.md) uses a uniform lower bound on the
  specified full-sector thresholds and a continuous family of pure
  ground states. The proposed steps are fixed-resolution closedness
  of algebra embeddings, the converse construction with a local
  matching cost and the resulting component criterion for the
  existence of representatives. These assumptions do not describe
  every possible deformation of a phase. [Retaining absence at each
  time](persistent.md) gives a directed criterion with a reversible
  step for equal charge sets. [The example](reverse.md) needs this
  distinction from the oriented paths discussed in §V.
* [Davydov, §§3.3, 3.5](https://arxiv.org/abs/0908.1044) supplies
  the finite group algebra data. [The subgroup test](groups.md)
  applies the criterion to the minimum peak count, including the
  case where all charges individually pass at a proposed gapped
  endpoint but a path with the same symmetry breaking is excluded.

* [Xu et al., Supplementary Theorem 2.5](https://arxiv.org/abs/2606.03836)
  prove convergence of a hierarchy of upper bounds on the bulk gap.
  [Chavda et al., §§5.3–5.4](https://arxiv.org/abs/2605.27193)
  describe the multiplication of order parameters. Our [finite
  witness](local_certificate.md) concerns embedding an algebra at
  positive resolution for a prescribed symmetric marginal, including
  a gapless neutral sector.

## Charge thresholds and critical applications

* [Bhardwaj–Bottini–Schäfer-Nameki–Tiwari, §4, pp. 58–61](https://arxiv.org/abs/2405.05964v5)
  construct a larger model through a condensation interface, assuming
  a smaller gapless lattice model with all the required charges.
  [Pace–Schäfer-Nameki–Zhang, §3.5](https://arxiv.org/abs/2611.21715)
  discuss the reduced order, the expected CFT with all charges at
  $A=1$ and the cost of gapping. The identification of the residual
  topological order and the dyon interface are familiar physics.
  Here we ask about infima of spectra fixed by a microscopic
  commutator in a **specified state**. The [necessity proof](residual.md)
  and the [construction](classification.md) address those infima.
  Existence of a CFT with the desired operator content, and stability
  of a particular renormalization flow, are different problems.
* [Davydov–Müger–Nikshych–Ostrik, §3 and Theorem 4.10](https://arxiv.org/abs/1009.2117)
  give the center decomposition and the lattice of subalgebras.
  [Bravyi et al., Theorem 1 and Eq. (2)](https://arxiv.org/abs/1203.5801)
  and [Movassagh–Shor](https://arxiv.org/abs/1408.1657) supply the
  Motzkin construction and its colored version. The additional issue
  in [the nested model](arches.md) is the pure bulk state and the
  calculation of its entire absorption algebra for a general category.
* [Levin, Theorems 1–2](https://arxiv.org/abs/1903.09028) uses a
  sector gap to obtain order or disorder for Ising symmetry. The
  [two-copy test](residual.md) uses exterior intertwiners of a whole
  interval, a threshold in one simple sector and an entropy estimate.
  [Liu–van Luijk, Theorems 2.2 and 4.1](https://arxiv.org/abs/2609.13550)
  treat half-chain duality and entropy for spins. Our [fusion-chain
  argument](duality.md) has separate hypotheses. Neither argument
  assumes the general pure-state entropy-density conjecture.
* [Duminil-Copin–Li–Manolescu](https://arxiv.org/abs/1711.02338)
  and [Evans, §§8, 10–12](https://arxiv.org/abs/2611.27892) are
  inputs to the [finite strip argument](strip.md) and the
  [charged correlation calculation](tlj_sectors.md). The former
  estimates multiplicities up to constants. The [speed calculation](speed.md)
  concerns the joint spectral set in the infinite system.
* [des Cloizeaux–Pearson (1962)](https://doi.org/10.1103/PhysRev.128.2131)
  give the spin-wave dispersion. [Kozlowski, Theorem 4.1](https://arxiv.org/abs/1508.05741)
  proves root condensation including limiting density $1/2$ under
  the particle-hole hypotheses there. [Duminil-Copin et al., §1,
  Theorems 3 and 6](https://arxiv.org/abs/2012.11675) treat
  quantitative condensation. In their conventions Theorem 3
  excludes $\Delta=-1$, and the margin from half filling in
  Theorem 6 grows with size. The [rational application](xxx.md)
  pairs a uniform lower bound on every momentum sector, independent
  of root completeness, with an upper estimate using specific
  near-half-filled solutions and the [finite Bethe algebra](xxx_vector.md).
