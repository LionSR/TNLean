# Mathlib v4.38.0-rc1 replacement audit

Date: 2026-12-26.

This audit accompanies the upgrade of LionSR/TNLean#11423 from Lean and Mathlib
`v4.37.0-rc2` (Mathlib `0c200c9b`) to `v4.38.0-rc1` (Mathlib `59eeb892`), 363
Mathlib commits, with QICLean pinned at `372ed5ed` (LionSR/QICLean#1575). It is
the audit required by `docs/project_conventions.md`, §Toolchain and Mathlib
upgrades.

## Method

1. The declarations added to Mathlib in the range were read off the diff (about
   1,700 names). Those in areas TNLean or QICLean use (matrices, C\*-algebras and
   the continuous functional calculus, star algebras, normed and inner product
   spaces, linear algebra, measure theory, special functions) were compared with
   local declarations by name and by the shape of their statements.
2. Every theorem of QICLean, private ones included, was compared with every
   theorem of Mathlib by statement, up to the names of bound variables and
   universe levels. TNLean was compared in seven groups of modules (the whole
   library does not load in one process here), each against Mathlib and the
   QICLean modules the group imports.
3. Every theorem of QICLean and of TNLean whose statement mentions only Mathlib
   and core notions was tested against the Mathlib theorems whose conclusion
   matches it: a Mathlib theorem counts as a replacement when its conclusion
   unifies with the local one and every remaining hypothesis is a local
   hypothesis or an instance. This finds Mathlib theorems more general than the
   local ones.
4. The Mathlib diff was read in the areas the conventions list.

## Replacements by declarations new in the range

| Local declaration | New Mathlib declaration | Where it lands |
| --- | --- | --- |
| QICLean `Matrix.isCompact_unitaryGroup` and its `CompactSpace (unitaryGroup n ℂ)` instance (`Probability/Haar/UnitaryHaar`) | `Matrix.isCompact_unitary` and the instance `CompactSpace (unitary (Matrix n n 𝕜))`, over any `RCLike` field | TNLean's one use, in `MPS/Symmetry/StringOrder/ContinuousSymmetryCriterion`, moves in this PR; QICLean deletes its copy, with its three own uses, in a QICLean follow-up |
| QICLean private instance `CompactSpace (SU(D))` (`Representation/SO3ProjectiveCohomology`) | the instance `CompactSpace (specialUnitaryGroup n 𝕜)` | the same QICLean follow-up |
| The two calculations of the idempotence of `AᴴA` and `AAᴴ` in QICLean `partialIsometryDilation_mem_unitaryGroup` | `IsStarPartialIsometry.isStarProjection_star_mul_self` and `isStarProjection_mul_star_self` | the same QICLean follow-up |

No other declaration new in the range has a local counterpart. The renames the
upgrade forced (`Std.Sat`, `Finsupp.lapply`, `Finsupp.finsetSum_apply`, the
orientation of `Finsupp.single_apply` and `MvPolynomial.coeff_monomial`) are
listed in the PR description; they are not replacements.

## Older Mathlib coverage found by the statement comparisons

These local declarations restate Mathlib theorems that were already present
before the range, so they are not migrations owed by this bump.

QICLean, all handled in the same QICLean follow-up:

- private `unitary_mul_star_eq_one` and `unitary_star_mul_eq_one`
  (`Spectral/Eigenvalue/DiagonalExpectation`): `Unitary.mul_star_self_of_mem`
  and `Unitary.star_mul_self_of_mem`;
- private `dotProduct_sumElim` (`Channel/Entanglement/RankOneCoherence`):
  `sumElim_dotProduct_sumElim`;
- private `trace_fromBlocks'` (`Channel/Distance/InducedTraceNorm`):
  `Matrix.trace_fromBlocks`;
- local instance `matrixFin_isSimpleRing`
  (`Channel/FixedPoint/DirectSum/DirectSumBlockPermutation`): the instance
  `IsSimpleRing.matrix`;
- the instances `SMulCommClass ℂ ℝ (Matrix n n ℂ)`, `IsScalarTower ℝ ℂ (Matrix n n ℂ)`,
  `ContinuousSMul ℝ ℂ` and `ContinuousSMul ℝ (Matrix n n ℂ)` in
  `Analysis/Norm/MatrixOperatorSpace`: instance search finds them from
  Mathlib's instances.

TNLean:

- `MPSTensor.MPOSymmetry.toEuclideanLin_one`
  (`MPS/Symmetry/MPOSymmetry/MixedPath/Joint/JointMixedEndpointEdgeCompression`):
  `Matrix.toLpLin_one`;
- `MPSTensor.MPOSymmetry.sum_pull2`
  (`MPS/Symmetry/MPOSymmetry/PhaseClassification/MultiBlockCoupledPentagon`):
  `Finset.sum_comm_cycle`;
- the instance `MPSTensor.instSimple` (`MPS/CanonicalForm/BlockPermutation`):
  the instance `IsSimpleRing.matrix`;
- `TNLean.PEPS.map_comm_apply`
  (`PEPS/Injectivity/GInjective/GInjectiveConcatenation`): `TensorProduct.map_comm`;
- private `ControlledZGauging.natCast_eq_mk`
  (`MPS/Examples/ControlledZ/ControlledZSimpsEndpoints`): `Fin.natCast_eq_mk`;
- private instance `MPSTensor.instContinuousSMulRectMatrix`
  (`MPS/ParentHamiltonian/LocalExpectation/MixedObservableInsertion`): the
  instance `instContinuousSMulMatrix`;
- private `scale_self`
  (`PEPS/AreaLaw/BirthRegions/BirthTemplates/BirthSeparationNormalization`):
  `div_mul_cancel_of_invertible`;
- private `zmod2_sub_one` (`PEPS/Examples/Multigraph/SquareSpinModels`):
  `CharTwo.sub_eq_add`;
- private `direction_next_prev` and `direction_prev_next`
  (`PEPS/Graph/Cell/IntegerCellBoundaryContour`): `add_neg_cancel_right` and
  `neg_add_cancel_right`.

The comparison also matched the instance shortcuts of `Algebra/InstanceShortcuts`
and the `Fact (1 < p)` instances derived from primality, which exist to shorten
instance search, and two lemmas whose replacement would be an internal lemma of
the `grind` tactic; these stay. The TNLean items above are left for a separate
cleanup, since they do not depend on this bump.

The statement comparison found no TNLean theorem stated as a Mathlib theorem.
It found nine stated as QICLean theorems; four of the QICLean theorems are
public and can be used directly (`Hypercube.zmod_two_eq_zero_or_one` for
`MPSTensor.zmod2_cases`, `Complex.sqrtTwo_mul_invSqrtTwo`,
`Multiplicative.zmod2_cases` and `Matrix.IsIsometry.l2_opNorm_le_one` for three
private TNLean lemmas), and five are private in QICLean.

## Areas rechecked

- Group cohomology. The range adds the functoriality of continuous cohomology
  (`continuousCohomologyFunctor` and the restriction maps of topological
  representations) and two lemmas on Tate cohomology. There is still no
  multiplicative degree-3 API, no universe-polymorphic replacement for the local
  layer, no projective representations, no twisted group algebras and no
  comparison of circle-valued with complex-unit coefficients.
- Weak and pre-bialgebras, C\*-structures on Hopf algebras. The bialgebra,
  coalgebra and Hopf-algebra files change only in maintenance edits; the range
  adds no declaration there, and none of these structures.
- Rigid, pivotal, spherical, fusion and module categories, Frobenius–Perron
  dimensions. `CategoryTheory/Monoidal/Rigid/Basic` changes in maintenance edits
  and the monoidal files add no declaration; Mathlib still has no pivotal,
  spherical or fusion categories and no Frobenius–Perron dimensions.
- Fusion (based) rings and NIM-reps: absent.
- Semisimplicity of star-closed matrix algebras. The simple-module,
  simple-ring and Artinian files add no declaration, and Mathlib still does not
  prove it; QICLean's `Algebra/StarSubalgebra/StarClosedSemisimple` stays.

## Deferred migrations

None. No local layer in the listed areas is newly covered, and the one TNLean
use of a declaration the range covers moves in this PR. The QICLean changes
above are QICLean's own and reach TNLean with the next QICLean pin.
