# Hypotheses that are stated but never used

A hypothesis that the proof does not use makes a theorem look weaker than it is, and every caller
has to supply it. This note records a search for such hypotheses in `QCA/`, `Network/`, `PEPS/` and
the parts of `MPS/` above the parent Hamiltonians, at commit `a9c8dbaa`.

## Method

Two searches: hypotheses whose name starts with an underscore, and `#lint only unusedArguments` over
the whole library (214 declarations). The rest of `MPS/` is treated separately. Removing a
hypothesis can leave another one unused in a caller, so the linter was run again after each round.

## Removed

| Statements | Hypothesis removed |
|------------|--------------------|
| Classical mutual information of the diagonal of a finite-chain MPO (`Entropy/DiagonalFiniteChain`) | diagonality: the bound holds for the diagonal entries of any positive operator |
| Unitary and phase from gauge-phase equivalence of unital tensors; the domain-wall collision | normality of the second tensor |
| Clearance and block-repainting steps of the dyadic guides | membership of the band operation in the list of the edge |
| Common weight of a BNT sector, the absorbed representative, its injectivity and its support | equality of the weights of the copies; the weight is defined as that of the first copy |
| `explicitClusterMPOTensor` | positivity of the range |
| Ping-pong words and the middle-bond counterexample | `2 ≤ q`; the local dimension is an explicit argument |
| About 100 theorems on torus graphs, preparation circuits, matrix product unitaries, scanners and examples | nonzero size, finiteness, or a group structure |

`bondInclusion` keeps its hypothesis `D ≤ D'`, and its definition now uses it.

The public definition `padMat2` is removed. Its replacement is `Matrix.zeroPad` of QICLean.

`IsDiagonalAt` and `IsDiagonal` remain as definitions, although no theorem takes them now: they name
the case in which the diagonal entries are the whole state, which the blueprint compares with the
source.

## Kept

| Item | Reason |
|------|--------|
| `WordBoundaryPreBialgebra` | the counit laws are carried by the type, and its algebraic structure reads them from there |
| `IsMPU.tensorPhysicalId` | a caller is being rewritten in an open pull request |
| Finiteness and decidability instances on definitions | dropping them moves the same unused argument into many later statements |
| Arguments that only fix an implicit parameter (`IsCrossingEdge`, `chargeWeight`) | they are used for inference |
| Findings in `GroundStateAlgorithm/` and in files of open pull requests | left to that work |
