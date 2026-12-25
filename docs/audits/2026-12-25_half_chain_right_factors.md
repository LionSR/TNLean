# Shorter proofs for half-chain exchanges and approximate ground projections

No theorem statement changes. The proofs below repeated an argument or carried explicit
bookkeeping that a general statement removes.

- Half-chain domain-wall operators (`MPS/FundamentalTheorem/OperatorGroup/DomainWallHalfChain.lean`
  and `DomainWallHalfChainStatistics.lean`). The double and the triple exchange each evaluated
  every product of operators on a chain cut into up to seven segments. A half-chain operator
  replaces the right factor `R` of a state by `V (O · R)`, and words of the next block can be
  pulled out of this factor (`BlockActionData.Absorbs`). The two exchanges follow from this and
  from the local action with an open right end
  (`IsDomainWallAction.exists_mul_evalWord_eq`), used once and twice.
- `IsDomainWallAction.mul` compares the two L-symbols once, in the orientation of the
  conclusion. `isMulCocycle₃_omega` gets the second inverse identity from the first.
- `lemmaOneConst_le_pow` bounds each term by a power of the length scale with big-O estimates.
- `cutoffPair_bounds`, `exists_chain_normalization`, `exists_normalizedCutBlock_eq_sum_sub`,
  the spectral-cluster estimate and the window regrouping state a repeated step once.

| Removed | Replacement |
|---------|-------------|
| `MPOTensor.physAct_cutConfig` | `MPOTensor.physAct_halfSplit` |

Two long proofs were read and left as they are. In `FrustrationFreeAccuracyParameters` the
length comes from the explicit constants in the statement. In
`exists_conjTriangular_leftRow_eq_and_rightCol_eq` (`Arbitrary/ReductionPair.lean`) each step
is a separate identity between blocks, and none is repeated.
