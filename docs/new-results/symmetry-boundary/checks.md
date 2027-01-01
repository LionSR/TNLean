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
  TNLean.MPS.Symmetry.MPOSymmetry.Action.FusionSpectrum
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
  arc. A frustrated ring shows why a penalty matters. The final
  $42$ tests check the CAR estimates' diagonal and off-diagonal
  identities over Gaussian rationals.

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
proofs. None of the Lean files assumes a theorem about a specified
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
  its weight without assuming a gap. We use energy only. The open TLJ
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
