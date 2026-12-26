/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Spin.HeisenbergFrustration
public import TNLean.MPS.Examples.Spin.SpinHalf
public import TNLean.MPS.Examples.Spin.SpinOne
public import TNLean.MPS.Examples.Spin.SpinOperator

/-!
# Spin operators on chains

For a family `S = (Sˣ, Sʸ, Sᶻ)` of `d × d` matrices, the site operators `S^α_j`, the exchange
`S_j·S_k` and the squared total spin of a chain, specialized to spin `½` (`S^α = σ^α/2`, with
`S_j·S_k = ½ P_{jk} - ¼` for `j ≠ k`) and to spin `1` in the basis `m = 0, +1, -1` of the AKLT
tensor. These are the standard spin operators, used by the AKLT and Majumdar–Ghosh examples; the
modules cite no paper. The exception is `HeisenbergFrustration`, on the frustration of the spin-½
antiferromagnet (arXiv:2011.12127, line 199).

## General theorems instantiated

None: the directory is generic spin algebra with no tensor network, and uses only cyclic-window
bookkeeping lemmas of the library.
-/
