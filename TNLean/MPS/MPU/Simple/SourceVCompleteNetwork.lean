/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Simple.SourceVIsometry
public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.MPS.MPU.Simple.SuppliedFixedWitnesses
import TNLean.MPS.MPU.Simple.SourceUCompleteNetwork
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking

/-!
# The complete network for the paper source gate v

This file contracts the same-tensor network of arXiv:1703.09188, equation
`vUnitary` (lines 577--588), for the paper gate $v=X_1\mathbin{-}X_2$ of one
tensor $\mathcal U$.  Every cut, rank, factor, and the gate refer to that tensor.

The dressed Gram matrix $(Y_1\otimes Y_2)^\dagger v^\dagger v(Y_1\otimes Y_2)$
is first identified, entry by entry, with the product of two double-layer
letters, using only the two source-cut factorizations `XY`.  The undressed
Gram matrix $(Y_1\otimes Y_2)^\dagger(Y_1\otimes Y_2)$ is identified with the
same two letters separated by the rank-one insertion $|\rho^{\mathsf T})(\Phi|$,
using the two normalizations `X1X2b`.  Hence the dressed Gram equation holds
exactly when the two-letter identity `simple2` holds with that insertion.
Cancelling $Z_1\otimes Z_2$ by `YZ=1` gives $v^\dagger v=\Id$.

**Local fix (source-weight orientation):** the weighted normalization
$X_1^\dagger(\Id_d\otimes\rho)X_1=\Id$ pairs the conjugated leg of $X_1$ with the
row index of $\rho$, whereas the transfer fixed point inserted between two
double-layer letters pairs the conjugated leg with the column index of $\rho$
in the column-stacking coordinates of `Matrix.vec`.  The formal statements keep
the printed weight and insert the column-stacking vector of
$\rho^{\mathsf T}$. The source works with a diagonal $\rho$, where this vector
is $|\rho)$ and the gate remains the one built from the same weight $\rho$.
Documented in `docs/paper-gaps/mpu_source_cut_orientation.tex`.

## Main results

* `MPOTensor.sourceYTensor_conjTranspose_sourceV_gram_apply`: the dressed Gram entry is
  the ordinary two-letter double-layer entry.
* `MPOTensor.sourceYTensor_gram_apply_eq_doubleLayerTensor_rankOne_mul_apply`: the
  undressed Gram entry is the two-letter entry with $|\rho^{\mathsf T})(\Phi|$ inserted.
* `MPOTensor.sourceVDressedGram_iff_simple2_transpose_fixed_pair`: the dressed Gram
  equation is equivalent to `simple2` with the insertion $|\rho^{\mathsf T})(\Phi|$.
* `MPOTensor.IsMPUCanonicalFormII.sourceV_isIsometry`: the forward direction of
  Theorem `ThmFund1`, $1\to2$, under the standing canonical-form-II convention:
  the gate built from the recorded weight has $v^\dagger v=\Id$.
* `MPOTensor.IsMPUCanonicalFormII.rightRank_mul_leftRank_le`: the resulting rank
  bound $r\ell\le d^2$.
* `MPOTensor.IsMPU.isMPUSimple_of_sourceV_isIsometry`: the direction $4\to1$ of
  Theorem `ThmFund1` from $v^\dagger v=\Id$.
* `MPOTensor.IsMPUCanonicalFormII.isMPUSimple_tfae`: the simple-tensor equivalence theorem.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017, arXiv:1703.09188], equations
  `simple2`, `X1X2b`, `XY`, `YZ=1`, `uuvv`, and `vUnitary`, and the proof of
  Theorem `ThmFund1` (lines 363--374, 487--543, and 563--600).
-/

@[expose] public section

section SourceVCompleteNetwork

open scoped Matrix BigOperators Kronecker ComplexOrder
open Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} (U : MPTensor (α × α) (Fin D))

/-- The dressed Gram entry of the paper gate $v=X_1\mathbin{-}X_2$ is the
entry of two ordinary double-layer letters.  The physical pair `p` is starred
and `q` is unstarred; the doubled-bond row and column are `(a.1, b.1)` and
`(a.2, b.2)`.

Only the two source-cut factorizations are used: after regrouping
$Y^\dagger(v^\dagger v)Y=(vY)^\dagger(vY)$, each factor $vY$ closes to two
tensor coefficients by `XY`.  This is the first equality in arXiv:1703.09188,
equation `vUnitary` (lines 577--588), before `simple2` is applied. -/
theorem sourceYTensor_conjTranspose_sourceV_gram_apply
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (p q : α × α) (a b : Fin D × Fin D) :
    ((sourceYTensor U ρ hρ)ᴴ * ((sourceV U ρ hρ)ᴴ * sourceV U ρ hρ) *
        sourceYTensor U ρ hρ) ((a.1, p.1), (p.2, a.2)) ((b.1, q.1), (q.2, b.2)) =
      (doubleLayerTensor U (p.1, q.1) * doubleLayerTensor U (p.2, q.2))
        (finProdFinEquiv (a.1, b.1)) (finProdFinEquiv (a.2, b.2)) := by
  have hY : (sourceYTensor U ρ hρ)ᴴ * ((sourceV U ρ hρ)ᴴ * sourceV U ρ hρ) *
      sourceYTensor U ρ hρ =
      (sourceV U ρ hρ * sourceYTensor U ρ hρ)ᴴ *
        (sourceV U ρ hρ * sourceYTensor U ρ hρ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hY, Matrix.mul_apply, doubleLayerTensor_mul_apply_four_u]
  simp only [Matrix.conjTranspose_apply, sourceV_mul_sourceYTensor_apply,
    Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Fintype.sum_last_two_first_four]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

/-- The undressed Gram entry of $Y_1\otimes Y_2$ is the entry of two
double-layer letters separated by the rank-one insertion
$|\rho^{\mathsf T})(\Phi|$, where $|\rho^{\mathsf T})$ is the column-stacking
vector of $\rho^{\mathsf T}$ and $(\Phi|$ is that of the identity.  The physical
pair `p` is starred and `q` is unstarred.

This is the last equality in arXiv:1703.09188, equation `vUnitary`
(lines 577--588), obtained from the two normalizations `X1X2b`
(lines 487--526).  The transpose records the source-weight orientation
described in the module docstring. -/
theorem sourceYTensor_gram_apply_eq_doubleLayerTensor_rankOne_mul_apply
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (p q : α × α) (a b : Fin D × Fin D) :
    ((sourceYTensor U ρ hρ)ᴴ * sourceYTensor U ρ hρ)
        ((a.1, p.1), (p.2, a.2)) ((b.1, q.1), (q.2, b.2)) =
      (doubleLayerTensor U (p.1, q.1) *
        Matrix.vecMulVec (fun x ↦ ρᵀ.vec (finProdFinEquiv.symm x))
          (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec (finProdFinEquiv.symm x)) *
        doubleLayerTensor U (p.2, q.2))
        (finProdFinEquiv (a.1, b.1)) (finProdFinEquiv (a.2, b.2)) := by
  have h := doubleLayerTensor_rankOne_mul_apply_four_u U ρᵀ p q a b
  simp only [Matrix.transpose_apply] at h
  rw [h, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  rw [sourceYTensor_gram_eq_four_u_weighted]
  conv_rhs => rw [Fintype.sum_permute_five]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun β' _ ↦
    Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun δ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ ?_
  ring

/-- The complete same-tensor source-$v$ network: the dressed Gram equation
$(Y_1\otimes Y_2)^\dagger v^\dagger v(Y_1\otimes Y_2)
=(Y_1\otimes Y_2)^\dagger(Y_1\otimes Y_2)$ holds if and only if the two-letter
identity `simple2` holds with the insertion $|\rho^{\mathsf T})(\Phi|$.

Both directions compare the two entry identities above; the network is kept
combined, and neither source cut is contracted separately.  This is
arXiv:1703.09188, equation `vUnitary` (lines 577--588), read in both directions
as in the proof of Theorem `ThmFund1`, $1\to2$ and $4\to1$ (lines 577--600). -/
theorem sourceVDressedGram_iff_simple2_transpose_fixed_pair
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    SourceVDressedGram U ρ hρ ↔
      ∀ i j k l : α,
        doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l) =
          doubleLayerTensor U (i, j) *
            Matrix.vecMulVec (fun x ↦ ρᵀ.vec (finProdFinEquiv.symm x))
              (fun x ↦ (1 : Matrix (Fin D) (Fin D) ℂ).vec
                (finProdFinEquiv.symm x)) *
            doubleLayerTensor U (k, l) := by
  constructor
  · intro h i j k l
    have h' : (sourceYTensor U ρ hρ)ᴴ * ((sourceV U ρ hρ)ᴴ * sourceV U ρ hρ) *
        sourceYTensor U ρ hρ = (sourceYTensor U ρ hρ)ᴴ * sourceYTensor U ρ hρ := h
    ext x y
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective y
    have hA := sourceYTensor_conjTranspose_sourceV_gram_apply U ρ hρ
      (i, k) (j, l) (a₁, a₂) (b₁, b₂)
    have hB := sourceYTensor_gram_apply_eq_doubleLayerTensor_rankOne_mul_apply U ρ hρ
      (i, k) (j, l) (a₁, a₂) (b₁, b₂)
    dsimp only at hA hB
    rw [← hA, h', hB]
  · intro h
    unfold SourceVDressedGram
    ext ⟨⟨a₁, p₁⟩, ⟨p₂, a₂⟩⟩ ⟨⟨b₁, q₁⟩, ⟨q₂, b₂⟩⟩
    have hA := sourceYTensor_conjTranspose_sourceV_gram_apply U ρ hρ
      (p₁, p₂) (q₁, q₂) (a₁, a₂) (b₁, b₂)
    have hB := sourceYTensor_gram_apply_eq_doubleLayerTensor_rankOne_mul_apply U ρ hρ
      (p₁, p₂) (q₁, q₂) (a₁, a₂) (b₁, b₂)
    dsimp only at hA hB
    rw [hA, hB, h]

/-- Theorem `ThmFund1`, $1\to2$: under the source's standing canonical-form-II
convention, the paper gate $v$ built from the recorded weight $\rho$ satisfies
$v^\dagger v=\Id$.

Diagonality of $\rho$ identifies the inserted vector $|\rho^{\mathsf T})$ with
the stabilized vector $|\rho)$, after which the complete network and `YZ=1`
give the isometry. Source: arXiv:1703.09188, lines 495 and 577--588. -/
theorem IsMPUCanonicalFormII.sourceV_isIsometry
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) (hS : IsMPUSimple U) :
    (sourceV U hU.ρ hU.ρ_posDef).IsIsometry := by
  have := hU.neZero_bond
  have := hU.nonempty_phys
  rw [← sourceVDressedGram_iff_isIsometry,
    sourceVDressedGram_iff_simple2_transpose_fixed_pair]
  simpa only [hU.ρ_isDiag.isSymm.eq] using hU.simple2_recorded_fixed_pair hS

/-- Theorem `ThmFund1`, $1\to2$, rank consequence: a simple tensor in canonical
form II satisfies $r\ell\le |\alpha|^2$, since the isometry $v$ maps
$\C^r\otimes\C^\ell$ into $\C^\alpha\otimes\C^\alpha$.

The isometry used here is the source gate built from the recorded weight
$\rho$, so the bound is read off the printed network of the source rather than
off a reparametrized gate.

Source: arXiv:1703.09188, proof of Theorem `ThmFund1`, $1\to2$
(lines 577--588). -/
theorem IsMPUCanonicalFormII.rightRank_mul_leftRank_le
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) (hS : IsMPUSimple U) :
    r[U] * ℓ[U] ≤ Fintype.card α * Fintype.card α := by
  have h := Matrix.IsIsometry.card_le _ (hU.sourceV_isIsometry hS)
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- Theorem `ThmFund1`, $4\to1$: if the paper gate $v$ of an MPU tensor
satisfies $v^\dagger v=\Id$, then the tensor is simple, with witnesses
$|\rho^{\mathsf T})$ and $(\Phi|$.

The dressed Gram equation follows from $v^\dagger v=\Id$, the complete network
turns it into `simple2` with the insertion $|\rho^{\mathsf T})(\Phi|$, and
`simple1` with the same witnesses follows from unitarity, as in Corollary
`cor:simple1`.

Source: arXiv:1703.09188, proof of Theorem `ThmFund1`, $4\to1$
(lines 596--600). -/
theorem IsMPU.isMPUSimple_of_sourceV_isIsometry
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef)
    (hv : (sourceV U ρ hρ).IsIsometry) : IsMPUSimple U := by
  have h₂ := (sourceVDressedGram_iff_simple2_transpose_fixed_pair U ρ hρ).mp
    ((sourceVDressedGram_iff_isIsometry U ρ hρ).mpr hv)
  exact ⟨_, _, hU.simple1_of_simple2_supplied _ _ h₂, h₂⟩

end MPOTensor

end SourceVCompleteNetwork

section SimpleTensorEquivalence

/-!
## The simple-tensor equivalence theorem

This file proves Theorem `ThmFund1` of arXiv:1703.09188 (lines 563--601) under
the source's standing canonical-form-II convention: for an MPU tensor
$\mathcal U$ in canonical form II, with source-cut ranks $r$ and $\ell$ and
source gates $u=Y_2\mathbin{-}Y_1$ and $v=X_1\mathbin{-}X_2$, the following are
equivalent:

1. $\mathcal U$ is simple;
2. $r\ell=d^2$;
3. $u$ is unitary;
4. $v$ is unitary.

The proof follows the source route $1\to2\to3\to4\to1$.  The isometry
$u^\dagger u=\Id$ of Lemma `lemuisometry` holds before any of the four
conditions is assumed.  Simplicity gives $v^\dagger v=\Id$ and hence
$r\ell\le d^2$, which with $d^2\le r\ell$ gives $r\ell=d^2$; then the isometry
$u$ is square and therefore unitary; the two-site factorization
$\operatorname{reindex}(U^{(2)})=v\,\operatorname{swap}_{r,\ell}(u)$ of
equations `SVDforms2`--`uuvv` makes $v$ a product of unitaries; and
$v^\dagger v=\Id$ gives `simple2`, hence simplicity.

The fixed pair is the one the convention records: $\rho>0$ is the diagonal
right fixed point of canonical form II (arXiv:1703.09188, line 495), and the
normalized double-layer diagonal satisfies $E^J=|\rho)(\Phi|$ with
$(\Phi|=\operatorname{vec}(\Id_D)^{\mathsf T}$ (equation `Erightleft`,
lines 274--280).  The source cuts, ranks, and both gates are computed from the
same tensor $\mathcal U$ with the same weight $\rho$.
-/

open scoped Matrix BigOperators ComplexOrder
open Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Theorem `ThmFund1` under the standing canonical-form-II convention: for an
MPU tensor $\mathcal U$ in canonical form II, with the source-cut ranks $r$,
$\ell$ and the source gates $u$, $v$ computed from $\mathcal U$ using the
recorded weight $\rho$, the following are equivalent:

1. $\mathcal U$ is simple;
2. $r\ell=|\alpha|^2$;
3. $u$ is unitary;
4. $v$ is unitary.

The proof is the source's cycle $1\to2\to3\to4\to1$:
`IsMPUCanonicalFormII.mul_self_le_rightRank_mul_leftRank` and the same-weight
`IsMPUCanonicalFormII.rightRank_mul_leftRank_le` give $1\to2$; the standing isometry
$u$ with $\ell r=|\alpha|^2$ is unitary ($2\to3$);
`mpo_two_reindex_eq_sourceV_mul_sourceU_swap` writes the unitary $U^{(2)}$ as
$v$ times the reindexed $u$, so $v$ is unitary ($3\to4$); and
`IsMPU.isMPUSimple_of_sourceV_isIsometry` gives $4\to1$.

Source: arXiv:1703.09188, Theorem `ThmFund1` and its proof (lines 563--601),
with the diagonal fixed point of line 495. -/
theorem IsMPUCanonicalFormII.isMPUSimple_tfae {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) :
    List.TFAE [IsMPUSimple U,
      r[U] * ℓ[U] = Fintype.card α * Fintype.card α,
      (sourceU U hU.ρ hU.ρ_posDef).IsUnitaryBetween,
      (sourceV U hU.ρ hU.ρ_posDef).IsUnitaryBetween] := by
  have hu : (sourceU U hU.ρ hU.ρ_posDef).IsIsometry := hU.sourceU_isIsometry
  have hrankLower : Fintype.card α * Fintype.card α ≤ r[U] * ℓ[U] :=
    hU.mul_self_le_rightRank_mul_leftRank
  tfae_have 1 → 2 := fun hS ↦
    le_antisymm (hU.rightRank_mul_leftRank_le hS) hrankLower
  tfae_have 2 → 3 := fun h ↦
    hu.isUnitaryBetween_of_card_eq _ (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [mul_comm]
      exact h)
  tfae_have 3 → 4 := fun h ↦ by
    have hmpo := (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr
      (hU.isMPU.mpo_mem_unitaryGroup (N := 2) one_lt_two)
    have hre := hmpo.reindex _ (finTwoArrowEquiv α) (finTwoArrowEquiv α)
    rw [mpo_two_reindex_eq_sourceV_mul_sourceU_swap U hU.ρ hU.ρ_posDef] at hre
    exact Matrix.IsUnitaryBetween.of_mul_right _ _ (h.reindex _ _ _) hre
  tfae_have 4 → 1 := fun h ↦
    hU.isMPU.isMPUSimple_of_sourceV_isIsometry hU.ρ hU.ρ_posDef h.1
  tfae_finish

end MPOTensor

end SimpleTensorEquivalence
