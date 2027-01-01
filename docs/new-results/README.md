# New results

## PEPS row transfer and length-dependent fusion

[Which length-dependent fixed points can be PEPS boundaries?](peps-radial-fusion.md)
proves copy fusion for exact radial invariance at widths one and two and
integer fusion after a fixed rescaling for inserts uniform on their support.
A projectively fixed product PEPS has a genuine two-root coefficient on
its virtual Gram boundary. The note also constructs padded boundaries
with ordered group constraints and separates the Lean proofs from the
analytic torus classification for two local blocking equations.
[Exact finite checks](check-radial-fusion.py) also test the ordered $S_3$ examples.

## Comparing square tori across two seams

[Can a larger square choose a different ground state?](torus-square-comparison.md)
gives a proposed route to exponential local convergence and a polynomial
single-tensor approximation in Question 9 of Cirac, Garre-Rubio and
Pérez-García. The proof map distinguishes the finite theorems in Lean
from the geometric arguments still to be formalized. The [finite checks](check-square-comparison.py)
include a noncommuting spin model with size-dependent marginals.

## Symmetry topological orders and compact bosons

[What does a symmetry bulk remember?](what-a-symmetry-bulk-remembers.md)
gives a one-page example. Two rational bosons can have exactly the
same collection of symmetry bulks and different local fields. Under
explicit sewing assumptions the
[circle classification](circle-defect-classification.md) determines
all such pairs, including noninvertible lines and the comparison after
condensation. The proof uses a positive measure built from two-line
traces and transport of a finite family by a gauging interface.

[Which local fields can a twisted ring identify?](finite-shift-spectra.md)
gives two tests for compact bosons. At order three, the lightest energy
and the phase after three shears determine all charge products. For
rational theories, common finite-index sectors are classified by a
rational quadratic space. The notes give an open MPO measurement,
a counterexample at order two, and sharp counts for verifying a proposal.
They separate the algebraic proofs in Lean from the continuum arguments
and give [exact checks](check-finite-shift-spectra.py).

## Quantum Wielandt indices, finite rings and spectral gaps

[Exact quantum Wielandt indices and finite-size scaling](sharp-index-and-scaling.md)
gives the maxima $D(D-1)+1$ for both indices at every $D\ge2$ and
a trace-preserving two-letter witness. It links the proofs of the
period-dependent spanning bound, the all-ring ground-state dichotomy,
the optimal $L^3/N^2$ law for W, finite-size Dicke gaps and the
entanglement estimates from projector decay.

## One periodic PEPS from an open patch

[From an open patch to one tensor on every large square torus](periodic-patch.md)
transfers a mean interior marginal to a pure PEPS on the original alphabet.
The tensor works without a divisibility condition, with an explicit
finite-size error. This gives existence for every locally convergent
pure family. The [exact example](check-periodic-patch.py) traces a coherent
sum of Bell-pair configurations.

[A small physical record for local PEPS approximation](projected-torus.md)
gives a sample-size independent bound for any homogeneous cluster point,
then a polynomial comparison to one finite-range gapped torus. Full
convergence with a power rate on the even samples gives polynomial cost
for the entire family. The [hand calculation](check-projected-torus.py)
shows why retaining several projected outcomes matters.

## Periodic representations of translation-invariant chains

[The cost of closing a translation-invariant chain](periodic-bond/README.md)
proves that the minimum exact homogeneous periodic bond of a cyclic state
with middle Schmidt rank $R$ is at most $R$ or lies between $\sqrt{N/2}$
and $(2R^6+R^4)D_W(N)$, where $D_W(N)\sim\sqrt N$ is the minimum for W.
It gives a conversion from site-dependent open chains, characterizes the
bounded case when every bipartition has bounded rank, and treats tangent
states and cyclic word functionals. The note links the formal proofs and
independent finite checks.

## Asymptotic spectrum of quantum matter

[The asymptotic spectrum of quantum matter](asymptotic-spectrum/README.md)
applies Strassen's asymptotic spectrum of tensors to many-body states and
tensor networks, where the tensor product is stacking of layers and the direct
sum is a superposition of orthogonal sectors. Under uniform
translation-invariant on-site linear maps, conversion between superpositions of
wire rings is exact bin packing of their sector bond-dimension multisets, and
the monotone real semiring homomorphisms on the bin-packing semiring are
precisely the Dirichlet evaluations $\zeta_\alpha(a) = \sum_j D_j^\alpha$ for
$\alpha \ge 1$.

The formalized Lean theorems establish the restriction preorder, direct sums,
flattening rank as a spectral point, the wire triangle inequality
(`TNLean.Spectrum.isSpectralPoint_cutRank`,
`TNLean.Spectrum.IsSpectralPoint.wire_le_mul`), the classification of monotone
homomorphisms (`BinPacking.packs_monotone_iff_exists_eq_zeta`,
`BinPacking.not_packs_five_pow_three_add_four_pow`), and exact
translation-invariant conversion of wire-ring superpositions
(`MPTensor.tiRestricts_sectors_iff_packs`, `MPTensor.tiRestricts_wire_iff_le`).
The asymptotic stacking rate, blocking reduction, $\ell^\lambda$ PEPS law, and
wiring bounds remain analytic results in the note. Run
[`python3 docs/new-results/asymptotic-spectrum/check_packing.py`](asymptotic-spectrum/check_packing.py)
for the finite packing checks.

## The local cost of one-dimensional refinement

[Two steps to the peripheral dynamics of a quantum channel](peripheral-refinement.md)
gives a common fine tensor for every projected transfer power from step two.
For $D\ge7$ and each $p\ge2$, the worst minimum Kraus rank of a channel
$p$th root among divisible targets with peripheral range is exactly
$\lfloor D^2/4\rfloor$. For the periodic states, $\max\{D,2D-2\}$ letters suffice
even with transient inputs. A graph of logical transitions with local
resets gives a finite-time extension that preserves decaying modes.
The note gives the proofs, links to the Lean
statements and an [independent numerical check](check-peripheral-refinement.py).
The unrestricted converse of [Theorem 4.1](../paper-gaps/dccsp17_root_kraus_rank_thm41.tex)
remains open.

## The parent gap of well-conditioned PEPS

[The gap from stars of the graph](peps-star-gap.md) gives a lower bound
$2q-1$ for edge projections on arbitrary finite graphs without isolated
vertices when $qI\le A_v^\dagger A_v\le I$. At degree at most $\Delta$ the
bound improves to $2\Delta q/(\Delta-1+q)-1$. For the square lattice this
reduces the sufficient singular-value ratio from about $0.890$ to $0.655$.
The proof treats positive terms, nonuniform tensors and more general
supports meeting pairwise at most once. The note gives a family of stars
approaching equality and an [independent check](check-peps-star-gap.py).

## From one PEPS boundary to a bulk gap

[A gap from the boundary of the overlap alone](peps-one-boundary.md)
reduces four compatible boundary products to one for injective PEPS
and improves the physical projection bound from $8\varepsilon$ to
$\varepsilon$, with a sharp three-site example. It treats singular
overlaps under a support condition. Uniform error below $1/2$ on
two strip covers gives a gap $(1-2\varepsilon)^2$ for bounded canonical
patches. The note includes a finite-range criterion on individual
boundary Hamiltonians and [independent checks](check-peps-one-boundary.py).

[Robust gluing for arbitrary exteriors](peps-robust-gluing.md)
turns the existence of a uniform angle below one into linear equations
on the middle tensor. Equivalently one invertible physical filter makes
every pair exact. The [tensor-square test](peps-robust-gluing.md#three-tests-on-the-square)
decides this condition by three exact intersections on two copies.
The [fixed-right criterion](peps-exact-gluing.md)
gives a lossless semidefinite test at a specified error.
[How fast must the boundary interaction decay?](peps-boundary-decay.md)
proves a weighted support-growth estimate for long-range boundary
interactions and exhibits an exponentially small long-range obstruction
whose projection defect tends to one.

## Box weights and open-boundary patch gaps

[The dimension cost of a box test for parent Hamiltonians](peps-box-weights.md)
proves a dimension-dependent lower bound
$(D+1)(D+2)/(D(\ell+6(D+2))^2)$ for arbitrary jointly weighted box tests
in dimension $D \ge 2$ via discrete Dirichlet torsion, determines the
optimal continuum leading coefficient, and accompanies the Lean proofs
with [exact rational checks](check-peps-box-weights.py).
[Open-boundary patch gaps](peps-open-patches.md) constructs an
open-boundary square-plaquette gap test with optimal leading coefficient
and combines it with bounded-rectangle boundary tests to certify bulk
parent Hamiltonian gaps above possibly degenerate ground spaces.

## Physical refinement in two dimensions

[Exact physical blocking and chirality](exact-physical-blocking/README.md)
proposes a commuting-parent theorem for uniformly gapped, translation-invariant
frustration-free codes with exact disjoint-block refinement. The old spins and
a fixed, possibly entangled auxiliary vector are encoded by one isometry per
block. This allows degenerate codes and requires no inverse for the PEPS tensor.
[Overlapping refinement circuits](exact-physical-blocking/filtered.md) give
a separate gapped path result for normal and filtered PEPS.
[Charge-conserving refinement](exact-physical-blocking/Hall.md) concerns
the trace curvature of the actual flux family.

The Lean entries prove strict separation for graph circuits, the algebra of
compressed rectangle checks, a local lemma on the ground space, and the filtered
strip gap estimate. The entropy limit and geometric arguments are in the notes.
With NumPy installed, run the two finite checks from the repository root.

```bash
python3 docs/new-results/exact-physical-blocking/check.py
python3 docs/new-results/exact-physical-blocking/diagnostics.py
```

## Exact MPDO fixed points

[Commuting Gibbs weights for exact MPDO fixed points](exact-mpdo-rfp-markov-gibbs.tex)
is a self-contained revision of the 19 November argument. Compile twice with
`pdflatex`. The paper proof uses the all-insertions channels of
[CPSV, Definition 4.1](https://arxiv.org/abs/1606.00608) and the equality
case of strong subadditivity from [Hayden, Jozsa, Petz and Winter](https://arxiv.org/abs/quant-ph/0304007).

For a fixed tensor with positive, nonzero periodic operators and the two
channels on **every** virtual insertion, the same Hermitian two-site
interaction and the same positive coefficients work on every ring of
length at least two. The translates commute. The three-site argument
gives at most $d^3$ coefficients for $N\ge3$. Contracting two exterior
sites includes the two-site ring and improves
the bound to **$d$**, the single-site dimension. This bound is optimal
over all choices of the fixed interaction. Each spectral projection
has a fixed MPO tensor and insertion of dimension at most
$\sum_{j=1}^r (Dd^2)^j$ for $r$ coefficients and input bond dimension $D$.

The coefficients multiply a Gibbs operator. The probability of a sector
also includes the Gibbs weight of its projection. The note shows that
the probabilities of these spectral sectors are constant as well.
Vertical fusion coefficients can vary with length. This removes a
hypothesis of [CPSV Theorem 4.15](https://arxiv.org/abs/1606.00608) at
the level of normalized states, without a classification of fusion rules
or a priority claim.

### Formal results

The Lean entry point is
[`MPOTensor.IsRFPViaTS.exists_markov_gibbs_mpo`](../../TNLean/MPS/MPDO/RFP/UniformProjections.lean).
It includes orthogonality, commutation, the support identity, fixed
strictly positive sector probabilities summing to one and the explicit MPO bound. The [state-only theorem](../../TNLean/MPS/MPDO/RFP/ExactMarkovGibbs.lean)
is `MPOTensor.IsRFPViaTS.exists_markov_gibbs_decomposition`.
Both require only `IsRFPViaTS M`, `IsMPDO M` and nonzero one-site trace.
The channel equations make the trace constant at all positive lengths.

* [Proper intervals](../../TNLean/MPS/MPDO/RFP/ProperIntervalMarkov.lean)
  and [cyclic windows](../../TNLean/MPS/MPDO/RFP/WindowMarginal.lean)
  establish the common marginal and Markov identities, including windows
  crossing the chosen cut.
* [Markov slices](../../TNLean/MPS/MPDO/Entropy/MarkovSlices.lean),
  [middle weights](../../TNLean/MPS/MPDO/Entropy/MarkovMiddleWeights.lean)
  and the [commuting bond](../../TNLean/MPS/MPDO/Entropy/MarkovBond.lean)
  use one splitting of the proper three-site state. The
  [open recurrence](../../TNLean/MPS/MPDO/RFP/OpenRecurrence.lean)
  propagates it to [all lengths](../../TNLean/MPS/MPDO/RFP/OpenWeights.lean).
* [Interior channels](../../TNLean/MPS/MPDO/RFP/EndpointRecovery.lean)
  work for the state and every linear endpoint operation. A
  [single Kraus operator](../../TNLean/MPS/MPDO/RFP/ExactMarkovGibbs.lean)
  closes all the open states. The proof also gives a length-independent
  reference trace, which need not equal one.
  [Exterior contraction](../../TNLean/MPS/MPDO/CommutingForm/ExteriorClosure.lean)
  gives a [single insertion](../../TNLean/MPS/MPDO/RFP/ReferenceInsertion.lean)
  for the ring reference and hence the
  [one-site bound](../../TNLean/MPS/MPDO/RFP/RecoveryDimension.lean).
* [Recovery](../../TNLean/MPS/MPDO/RFP/ReversibleWeights.lean) preserves
  relative spectra and intertwines the modular action. It transports the
  [spectral projections and their weights](../../TNLean/MPS/MPDO/RFP/RelativeGibbs.lean).
  The formal
  [commutation proof](../../TNLean/MPS/MPDO/RFP/MarkovGibbs.lean) uses
  [moments](../../TNLean/MPS/MPDO/RFP/MomentTransfer.lean) and
  [bounded power traces](../../TNLean/Algebra/BoundedTracePowers.lean).
  The note also gives the original argument by repeating edge eigenvectors.
  Its [power-sum test](../../TNLean/MPS/MPDO/RFP/RepeatedRing.lean) and
  [blocked transfer identity](../../TNLean/MPS/MPDO/RFP/RepeatedEntry.lean)
  are separate lemmas.
* [Local logarithms](../../TNLean/MPS/MPDO/RFP/ReferenceBonds.lean)
  handle singular bonds. [Interpolation](../../TNLean/MPS/Operator/Boundary/ProjectionBoundary.lean)
  produces each projection from a finite sum of positive powers with
  coefficients inserted once.

The [classical copy family](../../TNLean/MPS/Examples/GHZ/WeightedCopyMPDO.lean)
gives distinct probabilities by assigning letter $i$ exactly $i+1$ virtual
copies, starting with letter zero. The
[sharpness proof](../../TNLean/MPS/Examples/GHZ/WeightedCopySharpness.lean)
shows that every uniform decomposition must include all $d$ probabilities
among its coefficients, even if required only for sufficiently large lengths.

For examples with varying vertical coefficients see the
[singleton](../../TNLean/MPS/Examples/BondTwoSingleton/LengthDependentRFPExample.lean),
[weighted dimer](../../TNLean/MPS/Examples/Dimer/RescalingStableExplicitVerticalBNT.lean)
and [Ising boundary](../../TNLean/MPS/Examples/Ising/IsingBoundaryTensor.lean).
The [deformed example](../../TNLean/MPS/Examples/MPDOCounterexamples/KatoDeformedRFPObstruction.lean)
shows why the reversible equations cannot be replaced by entropy saturation.
The note also proves directly that the deformed states admit no such
uniform decomposition and that the normalized GHZ projector can require a
boundary insertion. These two obstructions, the refinement
$r\le\operatorname{rank}\rho_1$ and integrality of the reference trace
are analytic supplements to the Lean statements above.

## Length-dependent fusion at exact MPDO fixed points

[Proof note](length-dependent-fusion.tex) ·
[Five-state example](../../TNLean/MPS/Examples/Dimer/VacuumDimerFusion.lean) ·
[Two-ring invariant](../../TNLean/MPS/MPDO/Fusion/PeriodicCoefficientCovariance.lean) ·
[Twisted dimer](../../TNLean/MPS/Examples/Dimer/TwistedDimerHeights.lean)

The question immediately after [CPSV Theorem 4.14](https://arxiv.org/pdf/1606.00608v4#page=27)
has an affirmative answer. A vacuum and an entangled dimer give a tensor
with $d=D=5$, **maximum weight one on both axes**, periodic trace two and
vertical coefficient $1+(7/25)^L$. Its variation survives every positive
physical blocking, restriction to multiples of the height, nonzero fixed
complex label scales and changes of canonical fixed-point realization of
the same normalized states. The proper adjacent pair has a negative
partial-transpose eigenvalue at every ring size at least three.

Lean entry points in `MPOTensor` include
`VacuumDimer.exists_normalized_rfp_with_genuine_length_dependence`,
`VacuumDimer.hankel_of_same_states` and
`BNTAlgebraTensorClause.splittingChi_eq_of_consecutive`.
The last identifies a probability distribution for each output label
from any two consecutive full rings starting at size two. Its entries
are the positive fusion roots multiplied by $m_a m_b/m_c$, with
$m_a$ the vertical multiplicity trace. For TNLean's existing two-flag
example, `TwistedDimer.height_eq_of_diagonal_equiv` distinguishes every
pair of heights, even allowing fresh operator scales and permutations at
each height. [Exact periodic transfer](../../TNLean/MPS/MPDO/RFP/PeriodicTransfer.lean)
proves that a canonical tensor with identical unnormalized periodic
operators inherits both channels. Thus
`TwistedDimer.exists_fusion_of_same_mpo` needs no separate fixed-point
hypothesis on the new tensor.

The paper proof sharpens the fusion test to a **single full ring of size at least three**.
The cyclic and quaternion groups of order eight show why two sites can fail.
The **analytic appendices** give Bell bonds with an ordered $S_3$
constraint and sharp dimension bounds under both weight conventions
and entanglement of a proper two-site marginal. They include the
distinction between raw and spectrally normalized coefficients.
The note lists reproduction commands for the [group and ring tests](length-dependent-fusion-check.py)
and the [dimension checks](length-dependent-fusion-dimensions.py).
These results concern the vertical basis of normal tensors. The Gibbs
sector coefficients above can stay fixed throughout.

## Mutual information near a bounded number of points

[How much information can pass through a point?](information-near-points.md)
proves a uniform bound at contact and exponential decay away from
contact for unique gapped square ground states. At each distance scale
only the sites with a nearby partner across the gap must fit in
boundedly many boxes. A single Bell pair between opposing wedges
shows why the bound at contact need not vanish.

## Local PEPS approximation on open squares

The following results are already formalized in
`TNLean.PEPS.Approximation.ShiftedTiling`. Both give **one normalized PEPS**
on the native open square graph, with all edge dimensions between $1$ and $D$.
The error bound is the supremum of the **full trace norm** of the differences
of the reduced states over the specified family of regions. Both take $q\ge2$
and $0<\varepsilon\le1$. The separate global theorem
[`polynomialPEPSApproximation`](../../TNLean/PEPS/Approximation/PolynomialPEPSTheorem.lean#L107)
approximates gapped nearest-neighbor grid ground states within $L^{-1}$
in vector norm up to phase, with polynomial bond dimension.

| Regions and input | Bond bound | Proof |
| --- | --- | --- |
| Every subset of any translated $w\times w$ window, $w\ge1$, including disconnected subsets. Any normalized pure state on an open $L\times L$ square, $L\ge1$. | $\log_q D\le320w^2/\varepsilon^2$ | [`exists_open_square_window_peps_sup`](../../TNLean/PEPS/Approximation/Local/WindowPEPS.lean#L185) in [#11104](https://github.com/LionSR/TNLean/pull/11104) and [#11213](https://github.com/LionSR/TNLean/pull/11213) |
| All subsets of at most $k$ sites, $k\ge1$, $L\ge2$. Unique normalized ground vector of a finite-range Hamiltonian with local strength bound and positive gap. | $\log_q D\le K k^4/\varepsilon^2$ | [`exists_open_square_sparse_peps_sup`](../../TNLean/PEPS/Approximation/Local/SparsePEPS.lean#L128) in [#11113](https://github.com/LionSR/TNLean/pull/11113) |

In the sparse result $K$ depends only on the range $r$, local dimension $q$,
strength bound $J>0$ and gap lower bound $\Delta>0$. It is chosen before
$L$, the interaction, the vector, $k$ and $\varepsilon$. The Hermitian terms
have supports of graph diameter at most $r$. The
[weighted strength](../../TNLean/PEPS/Approximation/Local/SquareClustering.lean#L44)
bounds the sum of support size times operator norm over terms touching a site.
An [unweighted per-site bound](../../TNLean/PEPS/Approximation/Local/SquareClustering.lean#L70)
suffices after multiplying $J$ by $5^r$. With distinct supports, the
[termwise norm variant](../../TNLean/PEPS/Approximation/Local/SparsePEPS.lean#L154)
applies directly.

## Two windows on a square torus

[How two windows certify a pure state](torus-information.md)
transfers the point-contact estimate to square tori of every size.
Two overlapping buffered comparisons give a pure state on the
physical spins with the same exact density symmetries and controlled
full trace error. The construction preserves the spin alphabet and
requires no gap assumption on the state being tested.

## Shortening one circumference

[How to shorten one circumference of a gapped square](torus-seams.md)
constructs one pure state on the shorter rectangle. Its density has
both translation symmetries and its full-height strips agree with
the square up to exponentially small trace error. No divisibility or
rectangular gap assumption is needed.

## Joining square tori

[How many squares fit on one pure rectangle?](torus-extension.md)
joins exponentially many copies along one axis. One pure state with
translation-invariant density matches every full-height strip of
admissible width, including strips crossing the join. The proof uses
only the gap of the source square.

## From vertical strips to horizontal bands

[Six points control a horizontal cut](torus-horizontal.md)
bounds information between two regions winding around the new
circumference. The cost is constant per cell, including for
the tapered gaps used to reconstruct a band from its two sides.
The proof gives the exact positions of the six possible contacts.

## Partial cycles across two seams

[How a product input gives a partial cycle](torus-preparation.md)
realizes the independent insertions by local unitaries. The same
gates yield a positive overlap for every replica count. On the
rectangle the cycle differs from the flat physical cycle by two
separate corrections, one for each collar.

## Testing two seams with local filters

[How to compare two states that pass different tests](torus-sweep.md)
gives a discrete filter argument. A low-energy vector can be
extracted even if neither input has small total energy. A reverse
comparison and a conditioning estimate then give a local trace
norm bound.

## Positive tests on square tori

[One local test on two periodic squares](torus-constraints.md)
constructs a positive contraction on an open patch and places it
unchanged at every anchor. For one fixed interaction, two sets of
local charts and overlap estimates then suffice to compare ground
state marginals without assuming a rate of convergence in energy.

## A two-copy swap alternative

[What can prevent an approximate swap?](torus-swap.md)
isolates a possible obstruction to turning a positive overlap
into agreement of joint marginals. A large discrepancy requires
a low-energy vector in one copy, orthogonal to the original state
and still visible in the corrected exchange.

## Ordered transverse ferromagnets

[An entanglement area law for ordered transverse ferromagnets](ferromagnetic-mtp2-area-law.md)
proves a uniform edge bound for every cut of a finite box or rectangular
torus in fixed dimension, including three, under a unique ground state
and a uniform full-system gap. See the [box and explicit spin theorems](../../TNLean/PEPS/AreaLaw/Ferromagnet/Box.lean)
and the [periodic theorem](../../TNLean/PEPS/AreaLaw/Ferromagnet/Torus.lean).

[Ordered spins from unconditional correlations](ordered-spin-refinements.md)
gives directional bounds, including algebraic decay with exponent above
$d+1$, a one-cut Schmidt approximation and an exact characterization of
MTP₂ heat kernels. The [Ising comparison theorem](../../TNLean/PEPS/AreaLaw/Ferromagnet/Subcritical.lean)
derives a strict free-box area bound from two finite-cylinder inequalities
and the reference two-point estimate, without a separate gap assumption.

## Simple MPDO fixed points: SAL $\Leftrightarrow$ GSNNCH and the $n \ge 3$ blocking threshold

[Simple MPDO fixed points: SAL $\Leftrightarrow$ GSNNCH and the sharp $n \ge 3$ blocking threshold](mpdo-sal-gsnnch-and-three-site-rfp.md)
resolves the false two-site blocking claim in [CPSV Proposition C.15 / Theorem 4.9 `(ii) ⇒ (v)`](https://arxiv.org/abs/1606.00608)
by proving channels between physical closures of all lengths $m, n \ge 3$
([`exists_isChannel_physCloseN_of_isSAL_of_physTraceTransfer_sq`](../../TNLean/MPS/MPDO/BNTSectors/BNTFactorizationChannels.lean))
and that every blocking $M^{[n]}$ with $n \ge 3$ is an operational
renormalization fixed point
([`blockOp_isRFPViaTS_of_isSAL_of_physTraceTransfer_sq`](../../TNLean/MPS/MPDO/BNTSectors/BNTFactorizationChannels.lean)),
sharp against the five-letter $n = 2$ trace-norm counterexample. It also
establishes the unconditional SAL $\Leftrightarrow$ GSNNCH equivalence
for simple biCF MPDO tensors with source zero correlation length
([`isSAL_iff_hasGSNNCHForm_of_isSourceZCL`](../../TNLean/MPS/MPDO/BNTSectors/OrthogonalSectorAreaLaw.lean)).

## Matrix product operator symmetries up to quantum cellular automata

[Weak integrality and index homogeneity for matrix product operator symmetries](mpo-symmetry-weak-integrality.md)
proves that for periodic matrix product symmetries on a tensor-product spin
chain closing up to arbitrary matrix product unitaries (with $O_e = \mathbf{1}$
and adjoint closure), all fusion channels of a product share the same index
(`MPOTensor.IsMPOFusionUpToQCA.index_mul`), every squared quantum dimension
$d_a^2 = \rho(O_a)\rho(O_a^\dagger)$ is a natural number
(`MPOTensor.IsMPOFusionUpToQCA.exists_nat_eq_sq_perronFrobeniusDim`), and every
prime dividing $d_a^2$ to an odd power divides the on-site dimension $d$
(`MPOTensor.IsMPOFusionUpToQCA.dvd_of_odd_multiplicity`). It also gives a short
rank-density proof of integrality $d_a \in \mathbb{N}$ when all channel automata
have index one, together with near-group and Fibonacci exclusions and the
Kramers--Wannier example (`KWExample.two_dvd_of_isingFusion`).

## Which sites carry Ising fusion?

[When can Ising duality move a whole site?](mpo-ising-site-dimensions.md)
proves two exact conditions for periodic MPOs. Arbitrary QCA corrections
allow every even site dimension. Whole-site translations allow exactly
twice a square. The note includes a local projector that distinguishes
two eight-state constructions and the subgroup bound for general fusion
rules.

## Two-sided zippers

[Two-sided zippers on one site](mpo-two-sided-zippers.md) answers
Inamura's Outlook Question 1. The four local equations with their fixed
points and periodic fusion give both zipper conditions simultaneously
on one site, even with multiplicities. Under the periodic fusion-ring
hypotheses above, one common finite blocking works for regular
representatives of all corrected channels.

## What two local operators reveal about a virtual cut

[Comparing two zipper choices](mpo-zipper-overlaps.md) gives a physical
rank test for the largest removable zero block in a stack of two
injective layers. Its size is the exact rank threshold for a change in
the bare comparison. One ordinary spectator block restores an invertible
comparison even with multiple targets. In a pair of four-state examples
the two closed products agree at every length, yet one Pauli insertion
gives opposite signs.

The same short rings determine all two-mark responses at arbitrary
separation. When the three-site table grouped by layer has rank $d$,
they determine **every** physical insertion. The two-site end tests
imply this rank. A three-state example with rank one needs a third
operation. Fully marking both rings always suffices.

## Open boundaries and stacking

[What a periodic trace forgets about stacking](open-boundaries-and-stacking.md)
gives a scalar test excluding every finite stacking quotient for a Jordan
extension. For Fibonacci stacks on plaquette and edge pairs it computes the
least fixed linear boundary dimensions at every depth. From three layers
onward the input dimension is twice the output dimension, even after
blocking. A last-site map retains all entries using only the smaller
dimension in the interior.

## Frustration-free ground states at matrix-multiplication cost, universal chain gap bound, and LVV exponent

[Frustration-free ground states at matrix-multiplication cost, universal chain gap bound, and LVV exponent](frustration-free-matrix-multiplication-cost.md)
repairs three defects in the unique frustration-free ground-state algorithm of
ALVV (arXiv:1602.08828, Theorem 6.2) via the detectability filter, relative
trimming, and the frustration-free area law, achieving cost
$O(n^{1+\omega+\varepsilon})$ for all accuracies
$\log(1/\delta) \le C_\delta \log^a(n+2)$ with $a < 3/2$
(`TNLean.MPS.AreaLaw.ALVV.exists_ffRelativeRefinement_success_matMulCost`),
alongside an analytic Motzkin-chain counterexample refuting the unrestricted
$\delta = n^{-\omega(1)}$ claim for $a > 2$. It also records the sharp
universal upper bound $\gamma \le 2$ for arbitrary nearest-neighbour chains
with $0 \le h_i \le \mathbf{1}$ (`TNLean.MPS.AreaLaw.ALVV.gap_le_two`) and the
explicit $2^{O(\log^3 d/\varepsilon)}$ running-time exponent of LVV Theorem 1
(`TNLean.MPS.AreaLaw.exists_theorem_one_exponent_of_valid`).

## Rapid preparation of injective PEPS and Gibbs states

[Reflection-based and block-switched preparation of injective PEPS and Gibbs states](rapid-peps-gibbs-preparation.md)
strengthens the polylogarithmic adiabatic bounds of
[Ge, Molnár and Cirac](https://arxiv.org/abs/1508.00570v2) by replacing
adiabatic stages with localized ground-state reflections and block switches.
With $\Lambda(x) = (1+\log x)/\sqrt{\delta}$ on a $D$-dimensional lattice, this
gives explicit gap and logarithmic exponents ($O(N\Lambda^{D+1})$ gates and
$O(\Lambda^{D+1}(1+\log\Lambda))$ depth), improves the depth to
$O(\sqrt{\Lambda^D/\delta}\,\Lambda(1+\log\Lambda))$ under an all-values gap on
doubling lattices (and unconditionally to $O(L^{D/2+1}(1+\log L))$ at high
temperature with $L=1+\log(N/\varepsilon)$), and gives $N$-independent depth and
influence radius $O(\log(m/(\delta\varepsilon))/\sqrt{\delta})$ for observables
on $m$ sites. See
[`ReflectionPreparation.lean`](../../TNLean/PEPS/ParentHamiltonian/Filtered/ReflectionPreparation.lean),
[`LocalPreparation.lean`](../../TNLean/PEPS/ParentHamiltonian/Filtered/LocalPreparation.lean),
[`BlockPreparation.lean`](../../TNLean/PEPS/ParentHamiltonian/Filtered/BlockPreparation.lean),
and [`BlockStates.lean`](../../TNLean/PEPS/ParentHamiltonian/Filtered/BlockStates.lean).

## Gap and preparation bounds from hidden spins

[Critical PEPS from hidden spins](hidden-spin-peps.md) gives an injective
square-torus tensor with bond dimension two and physical dimension sixteen.
Lean identifies the canonical gap with the rate-one edge heat-bath
gap and compares it with every exact unique parent of bounded term size
and extensive total strength. Separated block second moments then give
an inverse-square gap upper bound. A fourth moment yields a fixed-error
depth lower bound. The note derives the classical inputs and treats the
full-rank Potts dynamics analytically.

## A bare group projector with 81 winding sectors

[Coloured currents and the nine-state Potts law](coloured-current-peps.md)
identifies the exact plaquette kernel of an unfiltered $\mathbb Z_9$
average with bond dimension 12 and rank 2376. Lean bounds the gap of
every Hamiltonian with this ground space in terms of a Swendsen–Wang
eigenvalue. Classical torus slowdown yields an exponential gap upper
bound for bounded term sizes and extensive total strength.

## Anisotropic sign representations and four winding states

[An inverse-logarithmic gap obstruction](anisotropic-winding-peps.md)
uses unequal horizontal and vertical alphabets. Lean proves the rank-74
example, the full four-sector kernel and the exact periodic Ising law.
The only input to the gap estimate from outside Lean is the finite
Hobrecht–Hucht partition product near criticality.

## A cubic area law from column records

[An area law for column records under a global gap](word-record-area-law.md)
bounds the entropy by the multiplicity of the records, their number and
the mean cost of end edits. The finite estimate yields a strict cubic
area law and exponentially accurate Schmidt approximations for a class
of frustration-free systems with a global gap. The note constructs a
noncommuting example with a closing regional gap. The Lean results include
the [cubic criterion](../../TNLean/PEPS/AreaLaw/WordRecord/Cube.lean)
and the [Schmidt bound](../../TNLean/PEPS/AreaLaw/WordRecord/Tail.lean).
The microscopic application is analytic.

## Weakly filtered quantum wires

[An area law for weakly filtered quantum wires](weakly-filtered-wires.md)
bounds the normalized order-one-half Rényi entropy after a weak complex
circuit on independent FF wires. The [surface law](../../TNLean/MPS/AreaLaw/FilteredWires/Cube.lean)
uses only full wire gaps. A separate [parent-gap estimate](../../TNLean/MPS/AreaLaw/FilteredWires/OutputGap.lean)
uses open restrictions with inherited endpoint terms. The [coloured
Motzkin example](../../TNLean/MPS/AreaLaw/FilteredWires/MotzkinCube.lean)
retains a volume lower bound on log Schmidt rank.

## Singlet columns and a closing regional gap

[Singlet columns](bell-columns.md) derives the [six-face entropy
bound](../../TNLean/PEPS/Examples/BellColumns/AreaLaw.lean) directly
from a local model of ordered colours hopping between fixed qutrit
pairs. The [explicit contacts](../../TNLean/PEPS/Examples/BellColumns/Joined.lean)
give a unique frustration-free ground state with full gap at least one
and exactly one bit per column. The regional gap is at most $1/R$ for
height $R$. The regional kernel has dimension exponential in the volume
and contains no product over individual sites.

## Regular group boundaries

[Recovery, noise and entanglement within a regular boundary](regular-boundary.md)
computes the sharp trace-distance recovery error and the white-noise
negativity across all grouped cuts for any finite group. An abelian
cover gives sharp full-separability thresholds for the triangle, square,
quaternion and finite-field Heisenberg examples. The note compares
permutation traces with degree statistics and includes an independently
checkable pair of nonisomorphic groups invisible to both diagnostics.

## Mutual information of a normalized ground-space projector

[Strict area law in one dimension](ground-projector-chain.tex) gives the
chain argument and a three-spin diagnostic for the effect of clipping.
For an open chain with bounded nearest-neighbour interactions and a
uniform global gap above the entire ground space, let $P$ be its projector.
Then $I(A:A^c)_{P/\operatorname{Tr} P}\le C|\partial A|$ for every subset
of sites, counting crossing bonds. The constant is independent of length
and degeneracy. The Hamiltonian may be frustrated.

The [Lean entry points](../../TNLean/MPS/AreaLaw/MixedProjector/ChainAreaLaw.lean)
are `TNLean.MPS.AreaLaw.MixedProjector.chain_area_law` and
`TNLean.MPS.AreaLaw.MixedProjector.chain_interval_bounds` for positive
contraction bonds and site dimension at least two. The interval theorem
also gives $P/\operatorname{Tr}P\le K\sigma_A\otimes\tau_{A^c}$ with
$K$ uniform and the reference states optimized. There is no smoothing.
For comparison, [Arad, Firanko and Jain, Corollary 2.6](https://arxiv.org/abs/2310.19028v2)
has logarithmic size dependence. The final page gives an analytic corollary.
The full state has a locally purified MPO approximation to trace norm $\eta$
with $\log b=O(x^{3/4}\log(2+x))$ for bond dimension $b$ and
$x=\log(L/\eta)$. This existence proof is outside the formal statement.

[When does a spectral gap limit the information shared across a cut?](ground-projector.tex)
starts with the [existing 2D counterexample](../formalization/affine-qubit-ground-projector.md).
It uses a deterministic parity code to explain how vanishing row penalties
add up to a uniform global gap. A shared classical message violates the strict
area law even though the uniform ground state is separable.

The new argument concerns a filter $K$ preserving both sides of the ground-space
projection $P$, so $KP=PK=P$. If its operator Schmidt rank is at most $D$ and
$\|K-P\|^2\le\Delta$ in operator norm, $D\Delta<1$ suffices for a bound on
$I(A:B)_{P/\operatorname{Tr} P}$ depending only on $D,\Delta$. The
[Lean theorem](../../TNLean/MPS/AreaLaw/MixedProjector/GroundProjector.lean)
is `TNLean.MPS.AreaLaw.MixedProjector.mutualInformation_le_of_agsp`. It
states the explicit bound with an exponent $0<t<1/2$ satisfying
$(D^2)^{1-t}(\Delta^2)^t<1$. Such exponents exist by continuity at $1/2$.
There is no full-rank hypothesis on the marginals.

The [weighted approximation theorem](../../TNLean/MPS/AreaLaw/MixedProjector/WeightedRealignment.lean)
also admits independent approximants, as required for the frustrated
chain. Compile either note twice with `pdflatex` and run
[`python3 ground-projector-check.py`](ground-projector-check.py) with NumPy.

## Exact refinement of rank-two tensors and independent layers

[When does a single quantum channel step admit a finer lattice?](layer-refinement/README.md)
gives an existence test at Choi rank two in arbitrary bond dimension,
a linear criterion for a cut into two nonunitary channels, and a rank
product law on a grid of physical qubits. For primitive reflection–shift
layers it gives all CP roots, physical encodings and repeated refinements.
