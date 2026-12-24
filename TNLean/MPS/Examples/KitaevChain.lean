/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.KitaevChain.Bosonic
public import TNLean.MPS.Examples.KitaevChain.GradedMPS
public import TNLean.MPS.Examples.KitaevChain.KitaevOpenMajorana

/-!
# Kitaev chain

The non-trivial fixed point of the Kitaev (Majorana) chain (Kitaev 2001,
arXiv:cond-mat/0010440; Bultinck, Williamson, Haegeman, Verstraete 2017, arXiv:1610.07849,
Section II; Cirac, Pérez-García, Schuch, Verstraete 2021, arXiv:2011.12127, Section II.B.4,
Section III.A.4, and Appendix A), formalized in both its bosonic and fermionic `ℤ₂`-graded
settings:

* `TNLean.MPS.Examples.KitaevChain.Bosonic` : the fixed-point matrices `A⁰ = 1`, `A¹ = Y`,
  closed-form twisted and untwisted periodic amplitudes, open-boundary closures, bosonic
  reducibility and non-normality, decomposition into two injective bond-dimension-one MPS,
  and the gauge bridge to `evenParityTensor`.
* `TNLean.MPS.Examples.KitaevChain.GradedMPS` : the `ℤ₂`-graded MPS layer (parity operators,
  Koszul signs, even tensors, odd twists, even- and odd-parity periodic contractions with
  exact parity eigenvalues and fermionic translation sign rules, graded irreducibility, and
  even- and odd-type graded injectivity), odd-type graded injectivity and graded
  irreducibility of `kitaevTensor`, vanishing of its even-parity periodic contraction,
  parity mixing of its bosonic summands `a_±`, and the `ℤ₂`-graded tensor product of two
  Kitaev chains reduced to the even-type graded-injective tensor `{1, -iσz, -iσx, Y}`.
* `TNLean.MPS.Examples.KitaevChain.KitaevOpenMajorana` : the open-chain Kitaev Majorana
  Hamiltonian on `N ≥ 2` sites, including Jordan--Wigner Majorana operators and Clifford
  algebra, global fermion parity, commuting bond stabilizers `K_j = X_j X_{j+1}`, unpaired
  edge modes inducing parity-switching ground-space isomorphisms, Hadamard diagonalization,
  the two-dimensional parity-split ground space, the unitary open-boundary MPS bridge to
  `kitaevTensor`, and the exact uniform spectral gap `Δ = 2`.
-/
