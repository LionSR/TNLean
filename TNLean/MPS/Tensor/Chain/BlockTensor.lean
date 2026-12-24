/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Chain.Defs
public import TNLean.MPS.Tensor.Physical.Blocking
public import QICLean.Kraus.Transfer

/-!
# Blocking a site-dependent chain

A chain of `n` site-dependent tensors `A₀, …, A_{n-1}` with a common bond dimension `D` blocks
into one tensor on the alphabet `Fin n → Fin d`: its matrix at the word `σ` is the ordered
product `eval A σ = A₀^{σ₀} ⋯ A_{n-1}^{σ_{n-1}}`. For a constant chain this is the blocked
tensor `Kraus.block A n`.

The inhomogeneous matrix product states of arXiv:2307.01696, paragraph "Inhomogeneous
short-range correlated MPS", have "bond dimension at most `D`" varying along the ring; padding
their rectangular matrices with zeros (`VaryingBondChain.zeroPad`) gives a chain
with the common bond dimension `D` and the same state, to which the blocking here applies.

## Main declarations

* `MPSChainTensor.eval_const_eq_block` — for a constant chain the blocked tensor `eval A` is
  `Kraus.block A n`.
* `MPSChainTensor.eval_eq_prod_ofFn` — the ordered product along a chain as a list product.
* `MPSChainTensor.prod_transferMap_apply`, `MPSChainTensor.transferMap_eval`: ordered
  transfer products of inhomogeneous chains.

## References

* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS".
-/

@[expose] public section

section BlockTensor

open scoped Matrix

namespace MPSChainTensor

variable {α β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

/-- On a constant chain, the ordered product is the evaluation of the word. -/
theorem eval_const (A : MPTensor α β) (σ : Fin n → α) :
    eval (fun _ => A) σ = Kraus.evalWord A (List.ofFn σ) :=
  Kraus.Chain.eval_const_eq_evalWord A σ

/-- **The blocked tensor of a site-dependent chain.** Read as a family indexed by the words
`σ : Fin n → α`, the ordered product `eval A` is the blocked tensor of the chain; for a
constant chain it is `Kraus.block A n`.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS": the tensor obtained
"after blocking `q`" sites of a matrix product state that is not translation invariant. -/
theorem eval_const_eq_block (A : MPTensor α β) :
    eval (fun _ : Fin n => A) = Kraus.block A n :=
  funext (eval_const A)

end MPSChainTensor

end BlockTensor

section Transfer

/-!
## Ordered transfer products of inhomogeneous chains

The transfer map of a blocked site-dependent chain is the ordered composition of its site
transfer maps, in the same order as the matrices in the physical coefficients. This identifies
an actual blocked tensor with the map used in uniform mixing estimates; powers of one map
are not substituted for products of different maps.

### Main results

* `MPSChainTensor.prod_transferMap_apply`: expansion in physical words.
* `MPSChainTensor.transferMap_eval`: the exact ordered transfer product.

### References

* arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS" and eq. (8), which
  identifies the regrouped blocked Gram matrix with the transfer map.
-/

open Matrix
open scoped BigOperators

namespace MPSChainTensor

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {n : ℕ}

/-- The ordered composition of site transfer maps sums over all words of the chain. -/
theorem prod_transferMap_apply (A : MPSChainTensor α β n) (X : Matrix β β ℂ) :
    ((List.ofFn fun i => Kraus.mapLM (A i)).prod) X =
      ∑ s, eval A s * X * (eval A s)ᴴ := by
  rw [← Kraus.Chain.transfer_constBond_eq_prod_ofFn (fun _ => α) A]
  exact Kraus.Chain.transfer_apply (fun _ => α) (fun _ => β) A X

/-- **Blocking an inhomogeneous chain composes its transfer maps in order.** This applies
also to a contiguous block extracted from a longer ring; the first site's map is the outermost
map in the composition. -/
theorem transferMap_eval (A : MPSChainTensor α β n) :
    Kraus.mapLM (eval A) = (List.ofFn fun i => Kraus.mapLM (A i)).prod := by
  ext X : 1
  rw [prod_transferMap_apply, Kraus.transferMap_apply]

end MPSChainTensor

end Transfer
