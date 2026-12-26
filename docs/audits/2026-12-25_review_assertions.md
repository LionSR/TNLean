# The assertions of the review arXiv:2011.12127 against the library

Every mathematical assertion in the text and appendix of the review
(`Papers/2011.12127/TN-Review-main.tex`, lines 90–2630) was compared with a Lean signature of
TNLean or QICLean. Numbers in brackets are source lines. Assertions quoted from other papers are
counted. Only assertions without an exact counterpart are listed.

**How far this was checked.** The sections were read by separate read-only passes that opened the
signatures; nothing was compiled. Entries marked ✓ were read a second time against the source and,
where one exists, the signature. For the entries called missing, the names and docstrings of both
libraries were searched again with other keywords. The remaining entries rest on one reading: check
the signature before starting work on one of them.

| Lines | Subject | Proved | Narrower | Missing | Imprecise | Not mathematics |
|---|---|---|---|---|---|---|
| 90–643 | networks, area laws, approximation | 55 | 15 | 30 | 14 | 18 |
| 644–1069 | tangent space, boundary theory, fixed points | 40 | 8 | 17 | 9 | 27 |
| 1070–1424 | symmetries in one dimension | 60 | 11 | 15 | 6 | 12 |
| 1425–1709 | symmetries in two dimensions | 34 | 23 | 26 | 12 | 19 |
| 1710–2320 | formal results | 53 | 8 | 18 | 8 | 6 |
| 2321–2630 | examples | 36 | 3 | 7 | 13 | 4 |
| | total | 278 | 68 | 113 | 62 | 86 |

"Not mathematics" counts only passages that look like assertions. "(s)" marks work estimated at a
few hundred lines or fewer; the estimates are untested.

Four assertions of Section III.A found narrower in this comparison were proved with it and are
counted as proved: projective gauges for normal tensors invariant up to a phase [1089], no
time-reversal invariant normal state for \(P\bar P=-1\) [1117], Kramers pairs in the entanglement
spectrum [1171], and the Lieb–Schultz–Mattis obstruction for every half-integer spin [1230]. The
filling constraint of [1230] is proved for uniform normal states, `MPSTensor.dvd_of_isNormal_of_charge`;
for gapped Hamiltonians it is `ManyBody.exists_forall_not_isGapped_of_not_dvd` in QICLean.

The block size of the parent Hamiltonian, which [539] states for any regular lattice, is proved for the
square lattice on a torus and is counted as proved in that form.

## The twelve numbered statements

- [1852] Characterization of bases of normal tensors: proved.
- [1891] Proportional vectors: proved, with every member of a basis occurring in the expansion
  (`cpsv16_bnt_uniqueness_zero_coefficient.tex`). ✓
- [1896] Equal vectors, and [1911] the theorem without blocking: proved in the notation of the
  review, `MPSTensor.dim_eq_and_isGaugeRelated_of_sameMPV₂Pos_of_isNormalTensor` and
  `MPSTensor.exists_isDiag_and_gauge_of_sameMPV₂Pos_of_isIrreducibleFamily`; in the second,
  \(Z=1\) already works. The table above was made before these two statements existed. ✓
- [1905] Unitary similarities: proved, `fundamentalTheorem_proportional_canonicalForm_unitary` and
  `fundamentalTheorem_equal_canonicalForm_unitary`. They are stated for \(\sum A^{i\dagger}A^i=1\);
  the unital gauge \(\sum A^iA^{i\dagger}=1\) of the source is the same statement for the transposed
  matrices, which generate the vectors of the reversed chain. ✓
- [1951] Normal PEPS on one torus, and [1960] the corollary for all sizes: proved,
  `TNLean.PEPS.torusSiteState_forall_eq_iff_exists_gaugeSiteTensor`, with the uniqueness in
  `TNLean.PEPS.IsNormalSiteTensor.gaugeSiteTensor_unique`. ✓
- [2042] Unique ground state from \(2L_0\) sites: proved for chains and for PEPS injective at each
  site; the square lattice with \(H\times V\) blocks needs the blocked PEPS (s).
- [2087] Unique ground state from \(L_0+1\) sites: proved for chains. The PEPS part is the subject
  of #11515 (`cpgsv21_normal_range_reduction.tex`).
- [2123, 2127] Ground space of several blocks: corrected and proved; the interaction range has to
  be named (`cpgsv21_block_diagonal_parent_ground_space.tex`).
- [2148] Matsui's theorem: missing, and it needs a pure state. For the Ising projector the kernels
  have dimension 2 and the mean of the two product states is not a normal matrix product state. ✓
- [2185] Gap of parent Hamiltonians: false at short range, proved from range \(S+1\) on
  (`cpgsv21_short_range_parent_gap.tex`).
- [2237] Stability under local topological order: proved in QICLean.
- [2248] Stability for normal tensors: proved for every positive interaction with the same kernel,
  `MPSTensor.IsParentInteraction.exists_gap_stability`. The table above was made before this
  statement existed. ✓

## False or imprecise in the source, without a note ✓

- [186] States with equal entanglement entropy are interconvertible only asymptotically. For one
  copy, different spectra with the same entropy do not majorize one another.
- [196] Extremal marginals obey an area law only with a gap.
- [199] The singlet has \(S\cdot S=-3/4\), not \(-1\). "At most ½ ebit" with each neighbour depends
  on the measure.
- [223] The thermal bound diverges as \(T^{-2/3}\), not \(T^{2/3}\).
- [310] Plaquette states and pairs are equivalent only up to a change of bond dimension.
- [418] A linear map can lower the rank; the bound \(2\log D\) stands.
- [436] \(\operatorname{Tr}E^N\) is the squared norm.
- [532, 576] Matrix product states are not in bijection with gapped ground states.
- [587–591] The overlap bound \(D\lambda^N\), \(\lambda<1\), with product states needs \(D\ge2\), and
  \(N\) counts blocks.
- [597] Imaginary time \(1/\Delta\) has to be multiplied by the logarithm of
  1/(error × overlap).
- [626] The displayed bound gives bond dimension \((\ell/\epsilon)^{1+o(1)}\), not
  \(\ell/\epsilon\).
- [637] The cited theorem on localization covers one disordered chain under a condition on level
  attraction.
- [651, 657] (`cpgsv21_tangent_space_dimension.tex`) The gauge directions span \(D^2-1\)
  dimensions, not \(D^2\), since \([1,A^i]=0\). The count \((d-1)D^2\) is that of the tangent
  vectors modulo the state itself; on a ring they span \((d-1)D^2+1\) dimensions.
- [761–799] The adjoints of the boundary isometry are exchanged, and it is an isometry only for an
  injective region (`cpgsv21_boundary_partial_isometry.tex`).
- [835] The vectors \(\varphi_r\) lie in the ground space; that they span it needs an intersection
  property.
- [901] A saturated area law does not give a fixed point: two product blocks of unequal weight.
- [1111] The kernel of \(C\to G\) is a discrete central subgroup and need not be cyclic:
  \(\mathrm{Spin}(8)\to\mathrm{PSO}(8)\).
- [1138] A unique gapped ground state is approximated by matrix product states, not equal to one.
- [1399–1417] A normal tensor can have a matrix product operator symmetry with nontrivial \(F\) even
  if all \(N_{ab}^c\le1\): for \(\mathrm{Rep}(S_3)\), \(O_\alpha|e\cdots e\rangle=d_\alpha|e\cdots
  e\rangle\) (`repS3MPO_isMPOSymmetric_repS3UnitState`, `exists_fusionFMatrix_ne_one_repS3MPO`). The
  proof needs action multiplicity one; that form is `fusionFMatrix_rescale_eq_one_of_singleBlock`.
  The consequence for Hamiltonians fails with it (`glm23_mpo_symmetric_mps_scope.tex`).
- [1468] The entries of the operators are the cocycle only for the canonical representative.
- [1561] "Exactly \(N\) fixed points" holds in the deconfined phase only, as [1564] itself implies.
  At the fixed point of the quantum double it is proved,
  `TNLean.PEPS.finrank_fixedPoints_rowTransferOperator_groupIsometricTensor`. ✓
- [1572] Lagrangian subgroups exist for abelian anyons; in general one needs a Lagrangian algebra.
  The GHZ ground state of the edge depends on the edge Hamiltonian.
- [1581] States with and without a string are orthogonal for G-isometric tensors; for G-injective
  ones they are linearly independent.
- [1597] The Drinfeld double needs one opposite coproduct, and for weak Hopf algebras it is a proper
  quotient of \(\mathcal A\otimes\mathcal A^*\).
- [1632] The simplified \(P_{h,\alpha}\) is not central; it agrees with the first one only after
  contraction with the PEPS.
- [1701] Rule 2 has to say "confined", not "condensed": with \(e\) condensed in the toric code, \(m\)
  is confined (`cpgsv21_anyon_condensation_rule.tex`,
  `TNLean.PEPS.AbelianAnyon.notMem_unconfined_iff`).
- [1703] The references to the two pulling-through equations are exchanged.
- [1817] The period of an irreducible map need not divide \(D\): the chain \(0\leftrightarrow\{1,2\}\)
  has \(D=3\) and period 2 (`cpgsv21_period_divides_bond_dimension.tex`,
  `MPSTensor.alternatingThreeTensor_isPeriodic`). True is \(p\le D\),
  `MPSTensor.IsPeriodic.period_le_bondDim`.
- [1861] \(A_k=e^{i\phi}XA_jX^\dagger\) needs a common unital gauge, and the eigenvector is
  \(X^\dagger\rho_k\).
- [2256] A commuting parent Hamiltonian does not give local topological order: the GHZ state in two
  dimensions (`cpgsv21_commuting_parent_local_order.tex`,
  `TNLean.PEPS.half_le_of_hasLocalTQO_ghzInteraction`). ✓ The named examples are not affected: for
  the quantum doubles stability is proved (`TNLean.PEPS.exists_quantumDoubleK_stability`). It also
  holds for the parent Hamiltonian of an isometric PEPS on every graph of polynomial growth without
  isolated vertices (`TNLean.PEPS.exists_isometricPEPS_stability`). ✓
- [2531] \(c_{2n}c_{2n+1}|\Omega\rangle=0\) forces \(|\Omega\rangle=0\), since the product is
  invertible; \((c_{2n}+ic_{2n+1})|\Omega\rangle=0\) is meant. The order of the fermions is not
  fixed: the printed tensors give the paired state on the ring when the fermions are created from
  the last site to the first (`kitaevRingState_pairing`,
  `kitaevRingHamiltonian_unique_groundState`), and not in the opposite order for
  \(N\ge3\) (`kitaevTwistedCoeff_not_eigenvector`; `rmp_kitaev_chain_bosonic_scope.tex`).

The other imprecise passages are corrected in Lean or in a note: [440, 752, 886, 894, 952, 978,
1149, 1445, 1472, 1563, 2036, 2123, 2168, 2185, 2275, 2387, 2402, 2447, 2452, 2460, 2514, 2548,
2585, 2620, 2623]. [2588] says "injective" for a tensor that is injective only after blocking.
The list of tensors for the second site of a time-reversal symmetric chain [1220] seems to omit the
physical \(\sigma_y\); this depends on how \(\sigma_y\otimes1\) is read and is not settled.

## Narrower in Lean

**90–643.** [179] blocking to nearest neighbours (s); [236] the bound in \(\alpha^{-3}/\Delta\) (s)
and \(\epsilon(D)\) (s); [240] corrections beyond finite groups; [345] Gibbs distributions on
general lattices (s); [400] cellular automata without translation covariance, evolutions as unitary
operators (s); [403] pulling through between two networks (s); [475] the two types of graded
algebras (s); [525] MERA with disentanglers in every layer are defined; their efficient contraction
(s); [561, 603] dependence of the Gibbs operator on \(\beta\); [572] Rényi index below 1 (s); [606,
609] other approximation theorems; [612] degenerate infinite chains (s).

**644–1069.** [817, 834] boundary states of operator-injective PEPS; [918] circuits and gapped
paths, one direction (s); [1020] iterated quantum-double circuit (s); [1048] infinitely divisible
channels, one direction. Proved after the table was made: [876] zero correlation length with the
ground-space projector for commuting terms,
`ManyBody.Interaction.dotProduct_mul_mulVec_eq_of_commute` and
`MPSTensor.IsCommutingParentHam.dotProduct_mul_mulVec_eq` ✓; [1020] \(\langle AB\rangle=\langle
A\rangle\langle B\rangle\) in the ground states of commuting terms if \(PAP=zP\),
`ManyBody.Interaction.dotProduct_mul_mulVec_eq_mul_of_commute` ✓, which covers the models of the
source only where this condition is known: the quantum doubles
(`TNLean.PEPS.exists_compression_quantumDoubleKInteraction`), not the string nets; [1020] ground
states of commuting projections as projected product states,
`ManyBody.Interaction.span_range_regionGroundProjection_mulVec_productVector` ✓; [1007] trees and
MERA from a product state by unitaries, `MPSPreparation.MERA.exists_unitary_isometryLayer_eq` ✓.

**1070–1424.** [1088] uniform tensor of the same bond dimension for a translation-invariant normal
chain (s); [1147] the \(H^1\) factor; [1161] the 1024 phases: the cohomology groups are computed,
every pair of classes has a fixed point, and the classes with time reversal or reflection are
constant along a continuous path of normal tensors of fixed bond dimension; missing for these
symmetries are gapped paths of Hamiltonians and a symmetric path between two states with the same
classes; [1208, 1212] induced form of the gauges and the classification for broken symmetry (s);
[1257] graded parent Hamiltonians (the Kitaev ring is proved); [1313] Clebsch–Gordan tensors of a
general group (s); [1322, 1348, 1354] dual algebra, weak Hopf algebras, quantum-dimension weights;
[1388] commuting Hamiltonians from a fusion family (s).

**1425–1709.** [1453] point group; [1458] gap of the square-lattice AKLT state (uniqueness is now
proved); [1462, 1502] pulling through for operators beyond groups (s); [1474] operator-injective
PEPS; [1486, 1643, 1652, 1666] dyons and their braiding, groups (s); [1488] kagome lattice; [1490]
half-integer spins force a virtual \(\mathbb Z_2\) (s); [1533, 1534] flat-band Hamiltonian, several
copies, antiperiodic boundary (s); [1543] fermionic approximation; [1558, 1569] entanglement
Hamiltonians; [1563, 1581, 1582, 1591] operators beyond groups; [1695] stability of string nets;
the \(N\) fixed points away from the fixed point of the quantum double.

**1710–2320.** Besides the numbered statements: [1964] spatial symmetries of normal PEPS on a torus
(s); [2190] clustering on general graphs (s); [2287] uncle Hamiltonians, all lengths (s); [2243]
response of observables to perturbations of the tensors: only a bound on the derivative at
\(\epsilon=0\) that is uniform in the system size,
`ManyBody.Interaction.exists_hasDerivAt_expectation_of_hasLocalTQO`,
`cpgsv21_local_order_response_scope.tex`. Proved after the table was made: [2196] Knabe's bound for
an arbitrary projection,
`ManyBody.Interaction.exists_isGapped_translationInvariant_of_nearestNeighbor` ✓; [2100] injective
images of a general unique ground state, `TNLean.PEPS.ker_hamiltonian_ofPlace_eq_span_piKronecker`
✓, with semi-injective PEPS as a case,
`TNLean.PEPS.ker_hamiltonian_ofPlace_plaquetteProduct_eq_span` ✓; [2192] the gap near a commuting
parent: for \(2\times2\) blocks on the torus and the ratio 0.967
`TNLean.PEPS.torusParent_deform_gap`, for terms that satisfy only the martingale condition
`TNLean.PEPS.torusPlaquette_gap_deform`, and for pairs of neighbours on any graph of bounded
degree, near an isometric PEPS, `TNLean.PEPS.isGapped_edgeParent_of_gram_near_one` with the
explicit bound \(q^2-(\Delta-1)(1-q)\) ✓.

**2321–2630.** [2540] the correlation formula is a definition; [2609] the shift and time-dependent
evolutions (s) ✓; [2615] string-net tensors with multiplicities.

### What each narrower statement needs

The three groups say what separates the Lean statement from the one of the source.

**The existing lemmas suffice; the statement has to be changed or assembled.** None are left. The
entries on Section IV.C.2 with a gap criterion or stability are treated in #11583.

**A new argument is needed.** Short ones: [179, 236, 345, 400, 403, 475, 525, 572, 612, 1020
(circuit), 1088, 1161, 1208, 1212, 1313, 1388, 1462, 1486, 1490, 1502, 1533, 1534, 1581, 1643,
1652, 1666 (groups), 2042, 2190, 2287, 2609], [1964] for spatial symmetries, and [918] from a
circuit to a path. Long ones: [240, 561, 603, 606, 609, 817, 834, 1048, 1147, 1257, 1322, 1348,
1354, 1453, 1458, 1474, 1488, 1543, 1558, 1563, 1569, 1582, 1591, 1695, 2615], and [918] from a
path to a circuit. The gap in [1458] is an open problem, `docs/open_problems.md`.

**A convention of the library.** [300] In the definition by fiducial states the pairing of the bonds
is part of the network and not of the state. [2540] The correlation formula of a Gaussian state is
taken as its definition; deriving it by contraction needs the theory of Gaussian fermionic states.

## Missing

**90–643.** [194, 336, 559] complexity; [199] de Finetti; [218, 230, 232] free fields, long range,
volume law, integrable spectra; [336] contraction cost (s); [375] two counterexamples on
purifications; [451, 571] critical models; [480] the classification by 8; [482] fermionic
unitaries; [489, 494] continuous matrix product states; [500, 504] vertex-operator states; [532]
Kähler structure; [556, 602, 605, 607, 609] cited approximation theorems; [623, 624, 626] the
translation-invariant operator (first part s).

**644–1069.** [649] bundle and Kähler structure; [657, 658] canonical gauges and the tangent
projector; [677] symplectic form; [686] excitation ansatz; [723, 731] higher and hyperbolic MERA;
[815, 893] boundary Hamiltonians and gaps; [945] fast mixing; [1003] correlations of trees; [1005]
higher MERA; [1020] string nets; [1050] continuum limit.

**1070–1424.** [1095] Clebsch–Gordan form; [1140] paths without blocking; [1189] classes with
trivial commutator phases; [1232] Mermin–Wagner; [1236, 1247] domain walls and spinons (s); [1256,
1269] fermionic phases (partly s); [1320] Ocneanu rigidity; [1328, 1334, 1379, 1421] bimodule
categories, tube algebra; [1393] the XY model (s) and criticality; [1419] MERA.

**1425–1709.** [1443] Clebsch–Gordan form, and the blocked tensor for the classes under blocking
(s; the tensor powers of the bond matrices are `TNLean.projectiveTensorPower`); [1451] universality
of measurements on the cluster state; [1470] PEPS of a 3-cocycle (s); [1508, 1511, 1523, 1526]
bimodule, graded and Majorana tensors, order parameters; [1534, 1540, 1541] decay, edge modes and
obstructions for chiral states; [1597] that the sector of a torus state can be measured in either
of two cylinders (s; given this, the states of definite sector have minimal entanglement,
`TNLean.sum_mul_vonNeumannEntropy_le_superposition`, `cpgsv21_minimally_entangled_states.tex`);
[1659, 1664] topological spin and the fermion (s); [1666, 1689] fusion of anyons, equivalences of
models (partly s); [1699] confinement: powers of a map of spectral radius below one decay
exponentially, `geometric_bound_of_spectralRadius_lt_one` in QICLean ✓, but the norm of a PEPS with
two anyons is not written as such a power; [1701] the rules of anyon condensation beyond abelian
groups (for abelian groups `TNLean.PEPS.AbelianAnyon.restrict_eq_iff` and the results beside it);
[1703] all SET phases from condensation.

**1710–2320.** [1939] quantum Wielandt bound in two dimensions; [1966] semi-injective PEPS and
operator intertwiners; [1968] undecidability; [2101, 2134] operator-injective and twisted PEPS,
kagome; [2182] converse of the martingale criterion (s in one dimension); [2190] critical Ising
PEPS; [2196] Knabe's bound in two dimensions and the \(n^{-3/2}\) bound for open chains; [2287]
uncle Hamiltonian of the toric code. Proved after the table was made: [2132] GHZ-type PEPS, whose
parent Hamiltonian on pairs of neighbours has the ground space spanned by the blocks,
`TNLean.PEPS.ker_hamiltonian_ofPlace_edgePairs_coherentSum_eq_span`, if all blocks together are
injective (each block alone is not enough,
`docs/paper-gaps/cpgsv21_ghz_type_peps_injectivity.tex`); [2196] the improved threshold
\(6/(n(n+1))\), `ManyBody.Interaction.exists_isGapped_translationInvariant_of_six_div_lt` ✓.

**2321–2630.** [2467, 2480] categorical reading of the quantum doubles; [2471] the string-net PEPS (s
without multiplicities); [2494] critical classical PEPS; [2538] Wick's theorem; [2553] rational
symbols (s); [2623] gauge of the Fibonacci symbols (s).

## Being done elsewhere

Unique ground state of a normal PEPS: #11515. Arbitrary tensors: #11567. Unitary operators and
controlled-Z examples: #11424. Pentagon rigidity: #11457.
