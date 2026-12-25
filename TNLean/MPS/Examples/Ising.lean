/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Ising.IsingDimension
public import TNLean.MPS.Examples.Ising.IsingFSymbol
public import TNLean.MPS.Examples.Ising.IsingFusion
public import TNLean.MPS.Examples.Ising.IsingFusionAlgebra
public import TNLean.MPS.Examples.Ising.IsingFusionRules
public import TNLean.MPS.Examples.Ising.IsingGSymbol
public import TNLean.MPS.Examples.Ising.IsingSectorAction
public import TNLean.MPS.Examples.Ising.IsingSigmaProduct
public import TNLean.MPS.Examples.Ising.IsingTensors
public import TNLean.MPS.Examples.Ising.IsingThreeObjectTwist
public import TNLean.MPS.Examples.Ising.IsingWeightedTwist

/-!
# The Ising matrix product operator algebra

The Ising string-net matrix product operators of BMWSHV17 (arXiv:1511.08090, Appendix D.2,
lines 1305–1323): three blocks `A_1`, `A_ψ`, `A_σ` on the ten fusion-tree labels `(x', ρ, x)`,
whose letters are the Ising F-symbols, with the `σ` block stored scaled by `√2` so that every
entry lies in `ℤ[√2]` (a **Local fix** recorded in
`docs/paper-gaps/bmwshv17_ising_boundary_tensor_normalization.tex`). Their periodic operators
satisfy the Ising fusion rules `ψ × ψ = 1`, `ψ × σ = σ × ψ = σ`, `σ × σ = 1 + ψ` at every positive
length, the Ising analogue of the operator identities the source prints only for Fibonacci
(line 1268), and the source's G-symbol tensors have the same periodic operators. A weighted bond
object `5 A_1 ⊕ 3 A_ψ`, or `5 A_1 ⊕ 3 A_ψ ⊕ 2 A_σ`, inserted before the `σ` strand, is a
construction of this development motivated by the question after Theorem 4.14 of CPSV16
(arXiv:1606.00608, line 995): it gives the length-dependent coefficient `5^L + 3^L`; the
three-object statement concerns the sitewise product of bond dimension forty. The full boundary
tensors with this bond object, of bond dimensions 48, 48 and 64, fuse with coefficients
`∑_b λ_b^L N_{fbf'}^c`, and their weighted sum is a renormalization fixed point generating
normalized density operators (`docs/paper-gaps/tnlean_ising_three_object_twist_scope.tex`).

## General theorems instantiated

* `MPOTensor.IsMPOFusionAlgebra` (matrix product operator fusion algebras): the three blocks,
  with `(√2)⁻¹ A_σ`, realize the Ising structure constants at every positive length;
  arXiv:2203.12563, lines 361–362.
* `MPOTensor.perronFrobeniusDim_eq_of_dimension_relation` (quantum dimensions): the dimension
  relation for `(1, 1, √2)` gives `d_σ = √2`; arXiv:2204.05940, mpo.tex line 6068.
* `MPOTensor.not_isMPOSymmetric_of_forall_not_isFusionCharacter` (fusion-character
  obstruction): the Ising ring has no fusion character in `ℕ`, so no single normal matrix product
  state is symmetric under the algebra with the unit acting trivially.
* `MPSTensor.MultiBlockCompression.ofRingFusionTensors` (split compressions from fusion tensors):
  the fusion rules, the weighted products `(5 A_1 ⊕ 3 A_ψ) ⋆ (√2 A_σ)` and
  `(5 A_1 ⊕ 3 A_ψ ⊕ 2 A_σ) ⋆ (√2 A_σ)`, and the action of the three-object bond object on
  `|σ1σ⟩^{⊗ L}` are each given by fusion tensors with at most two nonzero entries in a column, over
  `ℤ[√2]`; the remainder vanishes.
* `MPSTensor.MultiBlockCompression.trace_evalWord_eq_sum` (word traces of a compression): the
  word-trace identities of these products.
* `MPOTensor.mpo_eq_of_diagonal_conj` (bond similarities): a diagonal similarity carries the
  source's G-symbol tensors to the stored blocks.
* `MPOTensor.mpo_mulTensor` and `MPOTensor.mpo_mulVec_mpv` (operator products and action
  tensors): the word-trace identities become identities of periodic operators and of periodic
  vectors; arXiv:1606.00608, lines 962–993, and arXiv:2203.12563, lines 1070–1078.
-/
