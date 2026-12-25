# The two gap notions of the parent-Hamiltonian theory

The theorems on gaps of parent Hamiltonians speak about two conditions, and each of them used to
be written out in every statement.

* **Finite volume.** "Every eigenvalue is zero or at least `γ`" was written out 124 times in
  `TNLean/MPS/ParentHamiltonian/`. It is now `HasGapAboveKernel H γ`
  (`TNLean/Algebra/HasGapAboveKernel.lean`), an abbreviation, so that statements elsewhere which
  still write the condition out apply without conversion.
* **Infinite volume.** The commutator estimate of Nachtergaele, arXiv:cond-mat/9410110,
  Theorem 1.2, an 18-line statement, was written out nine times. It is now
  `MPSTensor.HasPureCommutatorGap h γ`.

The infinite-volume statements used to quantify over a filter and two diverging margin functions.
The definition takes the limit along `atTop ×ˢ atTop` on `ℕ × ℕ`. The two forms are equivalent:
the old one specializes to the two projections, and the new one gives the old one by composition
with `Filter.Tendsto.prodMk`.

## Removed theorems

With the conditions named, four theorems turned out to be conjunctions of two others or contained
in a stronger one.

| Removed | Use instead |
|---|---|
| `exists_finite_quasiLocal_gap_of_periodic_family_of_eventual_kernel` | `exists_hamiltonian_chainTranslates_gap_of_periodic_family_of_eventual_kernel` and `exists_pos_quasiLocalCommutator_limit_gap_of_periodic_family` |
| `exists_given_interaction_finite_quasiLocal_gap_of_leftCanonical_of_posDef_fixedPoint` | `exists_given_interaction_gap_of_leftCanonical_of_posDef_fixedPoint` and `exists_pos_quasiLocalCommutator_limit_gap_of_leftCanonical_of_posDef_fixedPoint` |
| `exists_ker_hamiltonian_parentChainInteraction_of_leftCanonical_of_posDef_fixedPoint` | `exists_hamiltonian_parentChainInteraction_gap_of_leftCanonical_of_posDef_fixedPoint` |
| `exists_posSemidef_ker_hamiltonian_chainTranslates_of_leftCanonical_of_posDef_fixedPoint` | `exists_positive_parent_finite_and_quasiLocal_gap_of_leftCanonical_of_posDef_fixedPoint` |

The last two were the whole of the module `Stationary/FaithfulParentInteractionGap.lean`.
`exists_given_interaction_gap_of_leftCanonical_of_posDef_fixedPoint` keeps its statement; it now
follows from the theorem on periodic families, because the ground spaces of a faithful stationary
tensor are those of a finite sum of periodic tensors.

## Left as it was

The directories `MPS/Symmetry`, `MPS/Examples`, `MPS/Preparation` and `PEPS` still write the
finite-volume condition out. One hypothesis in `MultiblockLocalCommutatorGap` speaks about a
linear map which is not given by a matrix, and also keeps the written form.
