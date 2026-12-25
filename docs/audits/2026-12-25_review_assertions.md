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
| 90–643 | networks, area laws, approximation | 38 | 21 | 41 | 14 | 18 |
| 644–1069 | tangent space, boundary theory, fixed points | 29 | 13 | 23 | 9 | 27 |
| 1070–1424 | symmetries in one dimension | 43 | 17 | 26 | 6 | 12 |
| 1425–1709 | symmetries in two dimensions | 21 | 25 | 37 | 12 | 19 |
| 1710–2320 | formal results | 51 | 10 | 18 | 8 | 6 |
| 2321–2630 | examples | 35 | 4 | 7 | 13 | 4 |
| | total | 218 | 89 | 152 | 62 | 86 |

"Not mathematics" counts only passages that look like assertions. "(s)" marks work estimated at a
few hundred lines or fewer; the estimates are untested.

Four assertions of Section III.A found narrower in this comparison were proved with it and are
counted as proved: projective gauges for normal tensors invariant up to a phase [1089], no
time-reversal invariant normal state for \(P\bar P=-1\) [1117], Kramers pairs in the entanglement
spectrum [1171], and the Lieb–Schultz–Mattis obstruction for every half-integer spin [1230].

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
- [1951] Normal PEPS on one torus: proved. The corollary [1960] for all sizes is narrower: one pair
  \(X,Y\) for every size, \(\lambda=1\), and the converse are missing (s). ✓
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
- [651, 657] The gauge directions span \(D^2-1\) dimensions, not \(D^2\), since \([1,A^i]=0\). The count
  \((d-1)D^2\) is that of the tangent vectors modulo the state itself; on a ring they span
  \((d-1)D^2+1\) dimensions (checked numerically for two random tensors).
- [761–799] The adjoints of the boundary isometry are exchanged, and it is an isometry only if the
  physical space is large enough.
- [835] The vectors \(\varphi_r\) lie in the ground space; that they span it needs an intersection
  property.
- [901] A saturated area law does not give a fixed point: two product blocks of unequal weight.
- [1111] The kernel of \(C\to G\) is a discrete central subgroup and need not be cyclic:
  \(\mathrm{Spin}(8)\to\mathrm{PSO}(8)\).
- [1138] A unique gapped ground state is approximated by matrix product states, not equal to one.
- [1399–1417] A normal tensor can have a matrix product operator symmetry with nontrivial \(F\) even
  if all \(N_{ab}^c\le1\): for \(\mathrm{Rep}(S_3)\), \(O_\alpha|e\cdots e\rangle=d_\alpha|e\cdots
  e\rangle\) (`repS3MPO_isMPOSymmetric_repS3UnitState`, `exists_fusionFMatrix_ne_one_repS3MPO`). The
  proof needs action multiplicity one; that form is `exists_fusionFMatrix_eq_one_of_singleBlock`.
  The consequence for Hamiltonians fails with it (`glm23_mpo_symmetric_mps_scope.tex`).
- [1468] The entries of the operators are the cocycle only for the canonical representative.
- [1561] "Exactly \(N\) fixed points" holds in the deconfined phase only, as [1564] itself implies.
- [1572] Lagrangian subgroups exist for abelian anyons; in general one needs a Lagrangian algebra.
  The GHZ ground state of the edge depends on the edge Hamiltonian.
- [1581] States with and without a string are orthogonal for G-isometric tensors; for G-injective
  ones they are linearly independent.
- [1597] The Drinfeld double needs one opposite coproduct, and for weak Hopf algebras it is a proper
  quotient of \(\mathcal A\otimes\mathcal A^*\).
- [1632] The simplified \(P_{h,\alpha}\) is not central; it agrees with the first one only after
  contraction with the PEPS.
- [1701] Rule 2 has to say "confined", not "condensed": with \(e\) condensed in the toric code, \(m\)
  is confined.
- [1703] The references to the two pulling-through equations are exchanged.
- [1817] The period of an irreducible map need not divide \(D\): the chain \(0\leftrightarrow\{1,2\}\)
  has \(D=3\) and period 2 (`cpgsv21_period_divides_bond_dimension.tex`,
  `MPSTensor.alternatingThreeTensor_isPeriodic`). True is \(p\le D\),
  `MPSTensor.IsPeriodic.period_le_bondDim`.
- [1861] \(A_k=e^{i\phi}XA_jX^\dagger\) needs a common unital gauge, and the eigenvector is
  \(X^\dagger\rho_k\).
- [2256] A commuting parent Hamiltonian does not give local topological order: the GHZ state in two
  dimensions.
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

**90–643.** [179] blocking to nearest neighbours (s); [234] monotonicity of the Rényi entropies in
\(\alpha\) (s); [236] the bound in \(\alpha^{-3}/\Delta\) (s) and \(\epsilon(D)\) (s); [240] corrections
beyond finite groups; [258] symmetric tensors give symmetric PEPS, one general statement (s); [300]
fiducial states (s); [345] Gibbs distributions on general lattices (s); [375] purifications with a
general gauge (s); [400] cellular automata without translation covariance, evolutions as unitary
operators (s); [403] pulling through between two networks (s); [430, 442] block spectrum on the
infinite chain (s); [475] the two types of graded algebras (s); [525] MERA with
disentanglers in every layer (s); [561, 603] dependence of the Gibbs operator on \(\beta\); [566]
overlap form of the truncation (s); [572] Rényi index below 1 (s); [606, 609] other approximation
theorems; [612] degenerate infinite chains (s).

**644–1069.** [700, 761] boundary isometry for a general region (s); [817, 834] boundary states of
operator-injective PEPS; [819] boundary symmetries of PEPS regions (s); [876] zero correlation length
with the ground-space projector (s); [901] limit of the block entropy (s); [918] circuits and gapped
paths, one direction (s); [922] pair form of an arbitrary normal fixed point (s); [1007] trees and MERA
by unitaries (s); [1020] iterated quantum-double circuit (s) and its vanishing correlations (s); [1048]
infinitely divisible channels, one direction; [1057] refinement with free physical dimension (s).

**1070–1424.** [1088] uniform tensor of the same bond dimension for a translation-invariant normal
chain (s); [1106] the sign of every half-integer spin (s); [1121] cocycles
with time reversal and reflection (s); [1147] the \(H^1\) factor; [1157] groups of order 3 and 4 (s);
[1174] lifting virtual operators (s); [1191] the
trace formula (s); [1208, 1212] induced form of the gauges and the classification for broken symmetry
(s); [1218] Kramers' theorem for \(N\) odd spins (s); [1224] tensors of period two (s); [1257] graded parent Hamiltonians (the Kitaev ring is proved); [1313]
Clebsch–Gordan tensors of a general group (s); [1322, 1348, 1354] dual algebra, weak Hopf algebras,
quantum-dimension weights; [1388] commuting Hamiltonians from a fusion family (s).

**1425–1709.** [1437, 1443] one pair \(X,Y\) for a symmetric uniform PEPS (s); [1453] point group;
[1458] gap of the square-lattice AKLT state (uniqueness is now proved); [1462, 1502] pulling through
for operators beyond groups (s); [1474] operator-injective PEPS; [1486, 1643, 1652, 1666] dyons and
their braiding, groups (s); [1488] kagome lattice; [1490] half-integer spins force a virtual
\(\mathbb Z_2\) (s); [1533, 1534] flat-band Hamiltonian, several copies, antiperiodic boundary (s);
[1543] fermionic approximation; [1558, 1569] entanglement Hamiltonians; [1563, 1581, 1582] operators
beyond groups; [1637] characters of the centralizer in place of its classes (s) and the toric-code
projectors (s); [1695] stability of string nets.

**1710–2320.** Besides the numbered statements: [1964] symmetries of normal PEPS on a torus (s);
[2100] deformations of a general unique ground state (s); [2190] clustering on general graphs (s);
[2256] stability of isometric PEPS (s); [2287] uncle Hamiltonians, all lengths (s). Proved after the
table was made: [2196] Knabe's bound for an arbitrary projection,
`ManyBody.Interaction.exists_isGapped_translationInvariant_of_nearestNeighbor` ✓.

**2321–2630.** [2452] coefficients of the primal quantum-double network for general groups (s);
[2540] the correlation formula is a definition; [2609] the shift and time-dependent
evolutions (s) ✓; [2615] string-net tensors with multiplicities.

### What each narrower statement needs

The three groups say what separates the Lean statement from the one of the source.

**The existing lemmas suffice; the statement has to be changed or assembled.** [258] symmetric
tensors; [375] purification with a gauge; [566] overlap form; [922] pair form of a normal fixed
point; [1020] vanishing correlations of quantum doubles; [1057] free physical dimension; [1174]
lifting; [1191] trace formula; [1218] odd number of spins; [1437, 1443] uniform \(X,Y\) for a
symmetric PEPS; [1637] irreducible representations of the centralizer (the count) and the toric-code
projectors; [1960, 1964] one pair \(X,Y\) for all sizes and on-site symmetries on a torus; [2452]
coefficients for general groups. The entries on Section IV.C.2 with a gap criterion or stability are
treated in #11583.

**A new argument is needed.** Short ones: [179, 234, 236, 345, 400, 403, 430, 442, 475, 525, 572,
612, 700, 761, 819, 876, 901, 1007, 1020 (circuit), 1088, 1106, 1121, 1157, 1208, 1212, 1224, 1313,
1388, 1462, 1486, 1490, 1502, 1533, 1534, 1581, 1643, 1652, 1666 (groups), 2042, 2100, 2190, 2256,
2287, 2609], and [918] from a circuit to a path. Long ones: [240, 561, 603, 606, 609, 817, 834,
1048, 1147, 1257, 1322, 1348, 1354, 1453, 1458, 1474, 1488, 1543, 1558, 1563, 1569, 1582, 1695,
2615], and [918] from a path to a circuit. The gap in [1458] is an open problem,
`docs/open_problems.md`.

**A convention of the library.** [300] In the definition by fiducial states the pairing of the bonds
is part of the network and not of the state. [2540] The correlation formula of a Gaussian state is
taken as its definition; deriving it by contraction needs the theory of Gaussian fermionic states.

The entries [1437, 1443, 1960, 1964] rest on the torus theorems of `PEPS/FundamentalTheorem/Torus`
and belong together.

## Missing

**90–643.** [191] invariance of a unique ground state (s); [194] convexity of the marginals and the
tangent Hamiltonian (s); [194, 336, 559] complexity; [199] frustration of the Heisenberg chain (s), de
Finetti; [218, 230, 232] free fields, long range, volume law, integrable spectra; [290] entanglement
swapping (s; teleportation circuits are in QICLean); [336] contraction cost (s); [375] two
counterexamples on purifications; [401] zero index of circuits (s); [434] generic uniqueness (s); [443]
squared Schmidt coefficients (s); [451, 571] critical models; [480] the classification by 8; [482]
fermionic unitaries; [489, 494] continuous matrix product states; [500, 504] vertex-operator states;
[523] entropy of trees (s) and their contraction (s); [532] Kähler structure; [539] a block with
\(D^{|\partial|}<d^{V}\) (s); [556, 602, 605, 607, 609] cited approximation theorems; [561, 597]
commuting terms give exact PEPS (s); [623, 624, 626] the translation-invariant operator (first part s).

**644–1069.** [649] bundle and Kähler structure; [651] corrected tangent dimension (s); [657, 658]
canonical gauges and the tangent projector; [677] conservation laws (s) and symplectic form; [686]
excitation ansatz; [720] entropy of MERA in one dimension (s); [723, 731] higher and hyperbolic MERA;
[815, 893] boundary Hamiltonians and gaps; [855] edge Hamiltonian and projector (s); [945] fast mixing;
[1003] entropy (s) and correlations of trees; [1005] higher MERA; [1020] string nets, and projected
product states (s); [1048] a channel without square root (s); [1050] continuum limit.

**1070–1424.** [1095] Clebsch–Gordan form; [1100] alternation of the bond spins (s); [1109, 1128]
finiteness of the cohomology groups (s); [1140] paths without blocking; [1147] \(H^1\) under blocking
(s); [1161] the 1024 phases (s); [1174] edge entanglement (s); [1181, 1188] selection rule for string
order (s); [1189] classes with trivial commutator phases; [1230] filling (s); [1232] Mermin–Wagner;
[1236, 1247] domain walls and spinons (s); [1256, 1269] fermionic phases (partly s); [1277] the
gauge-field tensor (s); [1320] Ocneanu rigidity; [1328, 1334, 1379, 1421] bimodule categories, tube
algebra; [1361] the group projector as an operator (s); [1393] the XY model (s) and criticality; [1419]
MERA.

**1425–1709.** [1443] Clebsch–Gordan form, classes under blocking (s); [1451] the symmetry \(Y^{\otimes
N}\) of the honeycomb cluster state (s) and universality; [1470] PEPS of a 3-cocycle (s); [1508, 1511,
1523, 1526] bimodule, graded and Majorana tensors, order parameters; [1534, 1540, 1541] decay, edge
modes and obstructions for chiral states; [1556, 1558, 1560] symmetries and fixed points of the
transfer matrix (s); [1591, 1597, 1613, 1626, 1638] the tube algebra of a group (s); [1659, 1664]
topological spin and the fermion (s); [1666, 1689] fusion of anyons, equivalences of models (partly s);
[1695, 1699] fixed points and confinement (s); [1701, 1703] condensation (the global symmetry of a
quotient s).

**1710–2320.** [1939] quantum Wielandt bound in two dimensions; [1966] semi-injective PEPS and operator
intertwiners; [1968] undecidability; [2101, 2134] operator-injective and twisted PEPS, kagome; [2132]
GHZ-type PEPS (s); [2182] converse of the martingale criterion (s in one dimension); [2190] critical
Ising PEPS; [2192] gap near a commuting parent in two dimensions (s); [2196] Knabe's bound in two dimensions and
the \(n^{-3/2}\) bound for open chains; [2243] smoothness of expectation values, gap part (s); [2287]
uncle Hamiltonian of the toric code. Proved after the table was made: [2196] the improved threshold
\(6/(n(n+1))\), `ManyBody.Interaction.exists_isGapped_translationInvariant_of_six_div_lt` ✓.

**2321–2630.** [2467, 2480] categorical reading of the quantum doubles; [2471] the string-net PEPS (s
without multiplicities); [2494] critical classical PEPS; [2538] Wick's theorem; [2553] rational
symbols (s); [2623] gauge of the Fibonacci symbols (s).

## Being done elsewhere

Unique ground state of a normal PEPS: #11515. Arbitrary tensors: #11567. Unitary operators and
controlled-Z examples: #11424. Pentagon rigidity: #11457.
