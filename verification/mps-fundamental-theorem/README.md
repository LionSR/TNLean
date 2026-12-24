# The fundamental theorem of matrix product states, as a Comparator challenge

`TNLeanComparator/MPSFundamentalTheorem/Challenge.lean` imports Mathlib only and states three
theorems about the states `tr (A (σ 0) * ⋯ * A (σ (N - 1)))` of a family `A` of square matrices:

1. every tensor generates, on all rings, the states of a direct sum of irreducible blocks;
2. two direct sums of irreducible blocks generate the same states on all large rings if and only if
   their blocks agree up to a permutation and invertible changes of basis;
3. if the states are proportional on all large rings, with nonzero constants depending on the
   length, every block of either is similar to a nonzero multiple of a block of the other.

`Solution.lean` proves them from `TNLean/MPS/FundamentalTheorem/Arbitrary/`. The sources are
arXiv:1606.00608, Appendix A, and arXiv:1708.00029, Section 3. The statements differ from the
sources in form: blocks are irreducible and not normalized, so weights belong to the blocks and the
phases of the sources become nonzero constants.

`formalization.yaml` carries the metadata that the [Palomar registry](https://palomar-registry.org)
requires. To check the statement against the proof:

```sh
lake build TNLeanComparator
lake comparator \
  --config verification/mps-fundamental-theorem/TNLeanComparator/MPSFundamentalTheorem/comparator.json
```
