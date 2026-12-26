# The eigenvalue bound for the twisted transfer map

Let `A` be a tensor whose transfer map is unital and `u` a matrix with `u uᴴ = 1`. Every eigenvalue
of the twisted transfer map `X ↦ ∑ i j, u i j • A j X (A i)ᴴ` has modulus at most one
(arXiv:0802.0447, Lemma 1, lines 189–239). The library stated this bound for an irreducible tensor,
where the proof passed to a common trace-preserving gauge, and once more for an injective tensor,
under a name that says "spectral radius". Neither hypothesis is needed: the block-diagonal sum of
`A` and its twisted companion has a unital completely positive transfer map, which contracts the
operator norm by the Russo–Dye theorem, and the twisted transfer map is an off-diagonal corner of
it.

| Removed or changed declaration (namespace `MPSTensor`) | Replacement |
|---|---|
| `twistedTransfer_eigenvalue_norm_le_one_of_irreducible` | `twistedTransfer_eigenvalue_norm_le_one`, without irreducibility |
| `twistedTransfer_spectralRadius_le_one_of_irreducible` | `twistedTransfer_spectralRadius_le_one`, without irreducibility |
| `twistedTransfer_spectralRadius_le_one`, the former statement about one eigenvalue of an injective tensor | `twistedTransfer_eigenvalue_norm_le_one`; the name now belongs to the bound for the spectral radius |

The equality case, that an eigenvalue of modulus one gives a virtual intertwiner, does use
irreducibility and is unchanged.
