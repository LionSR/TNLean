# MPO symmetry campaign — 2026-11-16

## Claimed scope and baseline

Owner: the separate campaign delegated from thread `6af54194-8060-8191-9800-f45dd86d90e6`.
Branch: `feat/10521-controlled-z-combined-symmetry`. Issue: #10521, combined family and
relative action class; the physical phase theorem remains open.
Claim comment: https://github.com/LionSR/TNLean/issues/10521#issuecomment-6903716068.

## Mathematical dependency order

1. Reuse existing diagonal dressing and letter-rescaling normality; prove a commuting
   diagonal twist of an exact normal group family is again exact and normal.
2. Instantiate the construction for the combined controlled-Z/on-site Z symmetry on the
   actual qubit chain, using the existing controlled-Z family and character on the other bit.
3. Identify its operator with the product of the existing split-leg phases on the ring;
   derive invariance of the controlled-Z state and reference product state at every positive
   length, including length one. Obtain actual action/fusion data through existing results.
4. Compute and compare the two actual L-symbol classes, and prove continuity of relative
   classes along continuous left action reduction paths and the closed-fusion obstruction
   for the combined controlled-Z family and its positive blockings.
   Remaining: physical path invariance or a source-faithful physical classification.

## Verified mathematical results

- `TNLean/MPS/Tensor/Reduction/Reduction.lean`: Kronecker compatibility of entrywise ring
  maps (`Matrix.complexOfRing_kronecker`) and transport of local reduction compression
  identities (`MPTensor.isReduction_complexOfRing_of_local_compression`).
- `TNLean/MPS/Symmetry/MPOSymmetry/Anomaly/DiagonalTwist.lean`: a commuting diagonal on-site
  twist preserves the exact normal group multiplication law, the original bond dimensions,
  and common invariant states.
- `TNLean/MPS/Symmetry/MPOSymmetry/Anomaly/LSymbolComputation.lean`: one-letter dressed
  proportionality and ring-coefficient transport for computing single-block L-symbols.
- `TNLean/MPS/Symmetry/MPOSymmetry/Anomaly/SingleBlockLSymbolGauge.lean`: single-block
  specialization of the permuted-block gauge law, proving coboundary independence of the
  relative L-symbol from all choices of action and common fusion reductions.
- `TNLean/MPS/Symmetry/MPOSymmetry/Anomaly/LSymbolPathInvariance.lean`: uniform `|w| > 2E`
  comparison and continuity of reduction scalars and action L-symbols, endpoint cohomology
  invariance for continuous finite-group cocycle paths without supplied virtual paths, and
  constancy of relative action classes along continuous normal invariant paths of fixed
  positive bond dimensions with continuous left action caps.
- `TNLean/MPS/Examples/ControlledZ/ControlledZCombinedSymmetry.lean`: the exact normal
  combined controlled-Z and on-site Z representation of `ℤ₂ × ℤ₂`, its unitary ring
  operators matching the split-leg phase products at every positive length, invariance of
  the bond-three controlled-Z state and bond-one zero product state, existence of action
  reductions, and vanishing of the degree-three anomaly class.
- `TNLean/MPS/Examples/ControlledZ/ControlledZCombinedReductions.lean`: explicit rational
  action caps for both states and common fusion caps for the combined family, verified by
  local compression identities on all words.
- `TNLean/MPS/Examples/ControlledZ/ControlledZSimpsLSymbol.lean`: the relative class of the
  action L-symbols of a normal realization of any split-index state, taken against the zero
  product state, is the split-index class of the state.
- `TNLean/MPS/Examples/ControlledZ/ControlledZNotOnSiteObstruction.lean`: no normal family
  satisfying exact letterwise closed fusion realizes the combined family or any positive
  blocking of it.

## Remaining physical obligations

The remaining physical work is to construct suitable continuous local action reductions from
an independent physical path, address changes of minimal state bond dimension, and prove the
connection to the source's allowed symmetric gapped paths. A GLM23 route must construct and
verify an alternative admissible arbitrary-boundary symmetry embedding; the unchanged
combined family and its positive blockings cannot satisfy exact closed fusion. These remain
open mathematical obligations, documented in
`docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.
