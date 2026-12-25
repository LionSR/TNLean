# The AKLT ground state on the torus: one polynomial argument

`TNLean/PEPS/Examples/ValenceBondSolid.lean` treats spins `n v / 2` on a finite simple graph with the
highest-spin projector on every edge. A vector is encoded by a polynomial, and the projector of `uv`
annihilates it exactly when `X u - X v` divides the polynomial. This gives the dimension of the ground
space, and its uniqueness when `n v = deg v`.

For the spin-2 AKLT PEPS the polynomial is the product of the factors of all bonds. Its annihilation by
every bond term, its nonvanishing and the uniqueness of the zero-energy state
(`ker_akltParentHamiltonian`) follow. The earlier proof of the annihilation, which exchanged two leg
labels of every bond, is removed with its private lemmas.

| Removed | Now |
|---|---|
| `spinFourProjector_mul_isometryConjTranspose` | had one use, in the removed proof; the entries of the projector are given by `spinFourProjector_eq_topSpinProjector` |

The spectral gap of the square-lattice model is not treated.

The one-dimensional results in `TNLean/MPS/Examples/AKLT/` keep their proofs. They follow from the
general theorems for block-injective tensors, except for the three-site intersection property, which is
the calculation that the review itself indicates. To take it from the graph theorem one would have to
change from the Cartesian to the weight basis, which costs about as much as the calculation.
