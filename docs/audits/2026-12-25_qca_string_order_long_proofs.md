# Quantum cellular automata and string order: long proofs

The proofs of at least 80 lines in `TNLean/QCA/` were read, with the string-order proofs in
`TNLean/MPS/Transfer/Correlation/` and `TNLean/MPS/Symmetry/StringOrder/`.

## One statement for regrouping sites

Relabelling the alphabets, moving the sites, blocking `L` sites, regrouping sites into cells and
splitting a cell into registers all have the same form: a map of sites `π : W → V` such that the
alphabet of `v` is the product of the alphabets of the sites `w` with `π w = v`. The observables of
a region are then the observables of its preimage (`SpinSystem.fiberLocalEquiv`), compatibly with
the inclusions, and compatible isomorphisms of the local algebras extend to the algebra of local
observables (`SpinSystem.algebraicEquivOfLocal`) and to the quasi-local algebra
(`SpinSystem.quasiLocalEquivOfLocal`, `SpinSystem.quasiLocalEquivOfFibers`). Each of these was
proved separately before.

## Shortened

| Result | Now |
|---|---|
| `relabelQuasiLocalEquiv` and its two properties (`QuasiLocal/SiteQuasiLocal.lean`) | instances of `quasiLocalEquivOfLocal` |
| `regroupQuasiLocalEquiv`, `regroupQuasiLocalEquiv_range` (`SupportAlgebra/GNVWRegroupingEquiv.lean`) | instances of `quasiLocalEquivOfFibers` |
| `localBlocking_localInclusion`, `algebraicLocalBlocking` and its formulas (`QuasiLocal/AlgebraicBlocking.lean`) | instances of `fiberLocalEquiv_localInclusion` and `algebraicEquivOfLocal` |
| `splitRegisterQCA`, its propagation and its index (`SupportAlgebra/SiteDependentSplitRegister.lean`) | the registers are taken as the sites, and the automorphism is a composite of two `quasiLocalEquivOfFibers`; the index follows from `embeddedEvenSupportAlgebra_eq_of_split` in place of a computation of matrix entries |
| the comparison of regions in `HasFinitePropagation.gnvwIndex_trans` and `PropagatesWithin.gnvwIndex_blocked` (`SupportAlgebra/GNVWGroupHomomorphism.lean`, `SupportAlgebra/GNVWRegroupingInvariance.lean`) | rewriting with the images under completed equivalences; two copies of two private lemmas are gone |
| `quasiLocalSupportedIn_iff_commute_disjoint` (`QuasiLocal/SiteQuasiLocalCommutant.lean`) | unitarity by `Unitary.map_mem` |
| `boundaryState_invariant_of_virtualUnitary_of_irreducible` (`MPS/Transfer/Correlation/StringOrderAux.lean`) | the invariance of the transfer map under unitary mixing, applied to the adjoint family |
| `twistedTransfer_modulus_one_implies_gaugePhase_of_irreducible` (same file) | mixed-transfer rigidity applied to the adjoint families, which are already trace-preserving |
| the string-order criterion for continuous symmetries (`MPS/Symmetry/StringOrder/ContinuousSymmetryCriterion.lean`) | virtual unitaries are scalars by `twistedTransfer_peripheral_eq_of_primitive` |

## Removed declarations

| Removed | Now |
|---|---|
| `SpinSystem.siteBijectionConfigEquiv`, `siteBijectionLocalEquiv`, `siteBijectionLocalEquiv_localInclusion` | `SpinSystem.fiberConfigEquiv`, `fiberLocalEquiv`, `fiberLocalEquiv_localInclusion` |
| `SpinSystem.relabelAlgebraicEquiv` | `SpinSystem.algebraicEquivOfLocal` |
| `SiteDependentChain.regroupConfigEquiv`, `regroupLocalEquiv`, `regroupAlgebraicEquiv` | `SpinSystem.fiberConfigEquiv`, `fiberLocalEquiv`, `algebraicEquivOfLocal` |
| `SpinChain.algebraicLocalBlockingHom`, `algebraicLocalUnblockingHom`, their `_localObservable` formulas, `algebraicLocalBlockingHom_comp_unblockingHom`, `algebraicLocalBlocking_apply`, `algebraicLocalBlocking_symm_apply` | the equivalence `SpinChain.algebraicLocalBlocking` with its formulas `algebraicLocalBlocking_localObservable` and `algebraicLocalBlocking_symm_localObservable` |
| `SiteDependentChain.SubConfig`, `SubLocalAlg`, `regionSubcellEquiv`, `regionSubcellAlgEquiv`, `subcellDimEquiv`, `subcellPermAlgEquiv`, `subcellShiftLocalHom`, `subcellShiftAlgHom`, `subcellShiftAlgHom_cancel`, `subcellShiftAlgHom_norm`, `splitRegisterAlgEquiv` | `SiteDependentChain.registerEquiv`, `registerEquiv_range` |
| `MPSTensor.TwistedTPGaugeSetup`, `twistedTPGaugeSetup_of_irreducible`, `twistedTPGaugeSetup`, `twistedTPGaugeSetup_hasEigenvalue` | not needed: the adjoint families are used without a gauge |
| In `TNLean.PEPS`: `regionPhysicalConfigCongr_apply`, `outside_not_internal`, `boundary_not_internal`, `boxBootstrapConstant_pos`, `reading_eventuallyEq`, `isRegionBoundaryEdge_normalSquareComparisonRegion`, `isRegionBoundaryEdge_normalSquareComparisonSquare` | nothing referred to them; elementary facts, not results of a source |

## Read and left

- `gnvwIndex_shiftOne`, `gnvwIndex_regroup_of_gap_four_even_ends`, `gnvwIndex_regroup`,
  `gnvwIndex_trans_regroupDouble`: the interval counting at both parities is the content.
- The translations (`QuasiLocal/AlgebraicTranslation.lean`, `QuasiLocal/QuasiLocalTranslation.lean`)
  and `liftLocalEmbedding` (`SupportAlgebra/GNVWStackEmbeddings.lean`): the first are group actions, the
  second is not surjective.
- `ContinuousSymmetryCriterion.lean`, the tangent argument.
