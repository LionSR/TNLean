# The gap of the product vacua with boundary states, as a Comparator challenge

`Challenge.lean` imports Mathlib only. It defines the spin chains with `n` species of particles of
Bachmann and Nachtergaele (arXiv:1112.4097v3, Section II), as sums of two-site projections on open
chains and on rings, and the gap as the distance from the ground energy to the next eigenvalue. The
source conjectures that "the exact gap in the thermodynamic limit" is
`γ = min { (1 - λ_i)² / (1 + λ_i²) : 1 ≤ i ≤ n }`. The file states:

1. if two species have the same modulus `r`, the gap of every open chain with at least three sites
   is at most `1/2 + min (r², 1) / (1 + r²)`;
2. if there are at least two species and all moduli are equal to `r`, with `r < √5 - 2` or
   `r > √5 + 2`, the gaps of all these open chains stay below `γ` by a fixed amount;
3. the conjecture is false on open chains for every `n ≥ 2`;
4. on rings the gap converges to `γ`, for every `n ≥ 1`, all moduli `λ_i ≠ 1` and all phases.

For example, at `r = 1/10` the conjectured value is `81/101`, about `0.80`, and the bound is
`103/202`, about `0.51`.

The source defines its Hamiltonians on open chains but does not say how the limit is taken. The
authors repeat the conjecture in arXiv:1212.3718v3, Section 2.2, in a discussion of the gaps of
finite open chains. The gap of the infinite system in the representation of its bulk ground state is
not treated here, nor is the value of the gap on open chains.

`Solution.lean` proves the statements from `TNLean/MPS/Examples/PVBS/`. The library also allows
species with modulus zero, which the source excludes.

`formalization.yaml` carries the metadata that the [Palomar registry](https://palomar-registry.org)
requires. To check the statement against the proof:

```sh
lake build TNLeanComparator
lake comparator --config verification/TNLeanComparator/PVBS/comparator.json
```
