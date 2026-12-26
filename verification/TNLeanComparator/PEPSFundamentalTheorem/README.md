# The fundamental theorem of injective PEPS, as a Comparator challenge

`Challenge.lean` imports Mathlib only and states three theorems about projected entangled pair
states (PEPS) on a finite simple graph, with one tensor for each vertex:

1. on a connected graph, two injective PEPS have the same state if and only if their tensors are
   related by a gauge, that is, by invertible matrices on the edges;
2. on an arbitrary graph, the same holds up to one scalar for each vertex, with product one;
3. two gauges act in the same way on an injective PEPS if and only if they differ by one nonzero
   scalar for each edge, with product one at each vertex when the scalar is inverted at one end of
   each edge.

`Solution.lean` proves them from `TNLean/PEPS/FundamentalTheorem/Injective/`. The source is
arXiv:1804.04964, Section 3, the theorem labelled `thm:inj`. The statements differ from the source
in three points.

- The source does not say that the graph is connected. The first statement is false without it
  (`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`).
- The source says that the gauges are unique up to a multiplicative constant. There is one constant
  for each edge, and the condition at the vertices is needed
  (`docs/paper-gaps/peps_gauge_edge_scalars.tex`).
- Injectivity includes the convention of the source that bond spaces are not zero
  (`docs/paper-gaps/peps_injective_ft_section3_route.tex`).

`formalization.yaml` carries the metadata that the [Palomar registry](https://palomar-registry.org)
requires. To check the statement against the proof:

```sh
lake build TNLeanComparator
lake comparator \
  --config verification/TNLeanComparator/PEPSFundamentalTheorem/comparator.json
```
