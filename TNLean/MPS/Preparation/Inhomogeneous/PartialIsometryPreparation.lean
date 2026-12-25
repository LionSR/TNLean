/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
public import TNLean.MPS.Tensor.VaryingBond.BlockUnitary
import TNLean.MPS.Preparation.Polar.BlockGateUnitary
import TNLean.MPS.Preparation.Polar.SequentialFactorization
import QICLean.Analysis.Isometry.IsometricDomainExtension
import QICLean.Circuit.Compile.ChainUniversality
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation

/-!
# Preparation without injectivity: isometric extensions of the partial isometries

For a blocked tensor `B_k = V_k P_k` that is not injective, the isometric factor `V_k` is a
partial isometry, `V_k†V_k = Π_k` with `Π_k` the projector onto the range of `P_k`
(arXiv:2307.01696, Supplemental Material, "Proof of Lemma 1 and extension to non-normal
tensors"). The source's circuit implements `V_k` by a unitary on the block; its footnote to
the paragraph "The sequential-RG circuit" states that the derivation "remains valid also for
non-injective tensors `B`", with `P⁻¹` read as the pseudo-inverse.

This file carries this out. The block unitary implements an isometry `W_k` with
`W_k Π_k = V_k`, an isometric extension of `V_k`
(`MPSPreparation.exists_blockUnitary_isometricExtension`): a unitary on the pair space whose
first columns span the range of `Π_k` (`Matrix.exists_unitary_mul_diagonal_of_isHermitian`)
turns the range into the span of the first inputs, the sequential factorization of `V_k` on those
inputs gives a staircase, and a gate on the input pair undoes the change of basis
(`MPSPreparation.exists_blockUnitary_of_equiv_mul`). Since `B_k = W_k P_k` with `W_k` an
isometry, `|φ_N⟩ = (⊗ₖ W_k) |φ_pos⟩` and the isometries preserve the overlap
(`MPSPreparation.inner_blockMatVector_chainState_normalize`), so the prepared state
`(⊗ₖ W_k) |Ω⟩` has error exactly `ε(Ω, φ_pos)` against `|φ_N⟩`, with no injectivity
(`MPSPreparation.exists_isPreparedInDepth_inhomogeneous_isometricExtension`,
`MPSPreparation.exists_isPreparedInDepth_of_isPairApproximable`). Since `W_k Π_k = V_k`,
`(⊗ₖ W_k)(⊗ₖ Π_k)|Ω⟩ = (⊗ₖ V_k)|Ω⟩`.

The blocks have at least `2 ⌈log_d D⌉` sites, so that they hold the two bond indices of a block in
disjoint registers of `⌈log_d D⌉` sites, as in the source's circuit (eq. (10)). This implies the
source's requirement `d^q ≥ D²` for its polar decompositions. For `D = 1` the blocks are arbitrary
and the state is a product vector. See `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.

## Main results

* `MPSPreparation.inner_blockMatVector_chainState_normalize` — isometric extensions preserve the
  overlap.
* `MPSPreparation.exists_isPreparedInDepth_blockMatVector_of_bondDim_one` — depth `0` for `D = 1`.
* `MPSPreparation.exists_isPreparedInDepth_blockMatVector` — preparation in depth `O(L)` for chains
  of bond dimension `D`.
* `MPSPreparation.exists_isPreparedInDepth_inhomogeneous_isometricExtension` — preparation in
  depth `O(L)` with error exactly `ε(Ω, φ_pos)`, for chains with bond dimensions at most `D`.
* `MPSPreparation.exists_isPreparedInDepth_of_isPairApproximable` — the same with error at most
  `δ` under the approximation hypothesis.

## References

* arXiv:2307.01696, paragraphs "Approximation through the fixed-point state" (with its footnote),
  "Preparing the approximate state" (eq. `eq:phi_tilde`), "The sequential-RG circuit" (with its
  footnote) and "Inhomogeneous short-range correlated MPS", and Supplemental Material, "Proof of
  Lemma 1 and extension to non-normal tensors".
-/

@[expose] public section

section

/-!
## The block unitary of a tensor that is not injective

For a blocked tensor `B = V P` that is not injective, the isometric factor `V` is a partial
isometry, `V†V = Π` with `Π` the projector onto the range of `P` (arXiv:2307.01696,
Supplemental Material, "Proof of Lemma 1 and extension to non-normal tensors"). A unitary `T` on
the pair space whose first `r` columns span the range of `Π`
(`Matrix.exists_unitary_mul_diagonal_of_isHermitian`) makes `V T` isometric on its first `r`
inputs and zero on the others; `V T` is a matrix product map, so it has a sequential
factorization on those inputs (`MPSPreparation.exists_isometric_chain_polarIsoMatrix_mul_unitary`),
and the block unitary of that chain, preceded by the gate `T†` on the input pair
(`MPSPreparation.exists_blockUnitary_of_equiv_mul`), implements an isometry `W` with `W Π = V`,
an isometric extension of `V` (`MPSPreparation.exists_blockUnitary_isometricExtension`).

## Main results

* `Matrix.exists_unitary_mul_diagonal_of_isHermitian` — an orthonormal basis adapted to an
  orthogonal projector.
* `MPSTensor.polarIsoMatrix_mul_polarSupportMatrix` — `V Π = V`.
* `MPSPreparation.exists_blockUnitary_isometricExtension` — a block unitary of depth `O(q)`
  implementing an isometric extension of `V`.

## References

* arXiv:2307.01696, paragraph "The sequential-RG circuit" and its footnote ("The subsequent
  derivation remains valid also for non-injective tensors `B`. In that case `P⁻¹` is understood
  as pseudo-inverse."), and Supplemental Material, "Proof of Lemma 1 and extension to non-normal
  tensors" (`V†V = Π`).
-/

open Matrix MPSTensor
open MPSChainTensor (eval)
open scoped BigOperators ComplexOrder
open QuantumCircuit

/-! ### The isometric factor on the support projector -/

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- **The isometric factor is supported on the projector:** `V Π = V`, as `V†V = Π` and
`Π² = Π`.

arXiv:2307.01696, Supplemental Material, "Proof of Lemma 1 and extension to non-normal
tensors": `V†V = Π`. -/
theorem polarIsoMatrix_mul_polarSupportMatrix (B : MPTensor α (Fin D)) :
    polarIsoMatrix B * polarSupportMatrix B = polarIsoMatrix B := by
  set V := polarIsoMatrix B
  set E := polarSupportMatrix B
  have hE : Eᴴ = E := isHermitian_polarSupportMatrix B
  have h : (V * (1 - E))ᴴ * (V * (1 - E)) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
      conjTranspose_polarIsoMatrix_mul_polarIsoMatrix, conjTranspose_sub, conjTranspose_one, hE,
      Matrix.mul_sub, Matrix.mul_one, polarSupportMatrix_mul_self, sub_self, Matrix.mul_zero]
  have h' := conjTranspose_mul_self_eq_zero.mp h
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at h'

end MPSTensor

/-! ### The block unitary implementing an isometric extension -/

namespace MPSPreparation

variable {d D : ℕ}

/-- **The unitary of a block implementing an isometric extension of the partial isometry.** Let
`D ≥ 1` and `dig` encode the bond indices injectively in `r₁ ≥ 1` sites. There is `C` such that
for every chain `A₀, …, A_{q-1}` of tensors of bond dimension `D`, `q ≥ 2r₁`, there are a unitary
`U` on the `q` sites, a product of at most `C q` gates on neighbouring sites, and an isometry
`W : ℂ^{D²} → ℂ^{d^q}` with `W Π = V` for the polar decomposition `B = V P`, `V†V = Π`, of the
blocked tensor, such that `U |l, 0 ⋯ 0, r⟩ = W |l, r⟩`. No injectivity is assumed.

arXiv:2307.01696, paragraph "The sequential-RG circuit" and its footnote: the derivation of the
staircase "remains valid also for non-injective tensors `B`", with `P⁻¹` the pseudo-inverse; and
Supplemental Material, "Proof of Lemma 1 and extension to non-normal tensors", `V†V = Π`. -/
theorem exists_blockUnitary_isometricExtension (hd : 0 < d)
    {r₁ : ℕ} (hr₁ : 1 ≤ r₁) {dig : Fin D → Cfg d r₁}
    (hdig : Function.Injective dig) (hD : 0 < D) :
    ∃ C : ℕ, ∀ q, 2 * r₁ ≤ q → ∀ A : MPSChainTensor (Fin d) (Fin D) q,
      ∃ (U : Matrix (Cfg d q) (Cfg d q) ℂ)
        (W : Matrix (Fin q → Fin d) (Fin (D * D)) ℂ),
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph q)) (C * q) U ∧ W.IsIsometry ∧
        W * polarSupportMatrix (MPSChainTensor.eval A) =
          polarIsoMatrix (MPSChainTensor.eval A) ∧
        ∀ (l r : Fin D) τ, U τ (blockInputCfg hd q dig l r) =
          W τ (finProdFinEquiv (l, r)) := by
  classical
  obtain ⟨C, hC⟩ := exists_blockUnitary_of_equiv_mul hd hr₁ hdig hD (virtualPairEquiv D)
  refine ⟨C, fun q hq A => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  set B := MPSChainTensor.eval A with hBdef
  set V := polarIsoMatrix B with hV
  set E := polarSupportMatrix B with hEdef
  obtain ⟨r, T, hr, hT, hET⟩ := Matrix.exists_unitary_mul_diagonal_of_isHermitian
    (isHermitian_polarSupportMatrix B) (polarSupportMatrix_mul_self B)
  set Λ : Matrix (Fin (D * D)) (Fin (D * D)) ℂ := diagonal fun y => if y.val < r then 1 else 0
    with hΛ
  obtain ⟨b, Q, hb0, hbl, -, hrow, -, hiso, hVQ, -⟩ :=
    exists_isometric_chain_polarIsoMatrix_mul_unitary A (Nat.succ_pos n) hr hT hET
  obtain ⟨U, Z, hU, hZ, hUZ⟩ := hC (n + 1) hq b Q hb0 hrow hiso (star T) (Unitary.star_mem hT)
  let W : Matrix (Fin (n + 1) → Fin d) (Fin (D * D)) ℂ := of fun i x =>
    U i (blockInputCfg hd (n + 1) dig (virtualPairEquiv D x).1 (virtualPairEquiv D x).2)
  have hWZ : W = (of fun i y => Z i y) * star T := by
    ext i x
    simp only [W, of_apply, Matrix.mul_apply]
    exact hUZ x i
  refine ⟨U, W, hU, ?_, ?_, fun l r' τ => ?_⟩
  · -- the columns of `W` are columns of the unitary `U` at distinct configurations
    have hUu := Unitary.star_mul_self_of_mem hU.mem_unitaryGroup
    ext x x'
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun hUu
      (blockInputCfg hd (n + 1) dig (virtualPairEquiv D x).1 (virtualPairEquiv D x).2))
      (blockInputCfg hd (n + 1) dig (virtualPairEquiv D x').1 (virtualPairEquiv D x').2)
    rw [Matrix.mul_apply] at h
    simp only [W, conjTranspose_apply, of_apply]
    simp only [star_apply] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    refine if_congr ⟨fun hxx => ?_, fun hxx => by rw [hxx]⟩ rfl rfl
    obtain ⟨h1, h2⟩ := blockInputCfg_injective hd (by omega) hdig hxx
    exact (virtualPairEquiv D).injective (Prod.ext h1 h2)
  · -- `W Π = Z Λ T† = V T T† = V`
    have hTE : star T * E = Λ * star T := by
      have h := congrArg conjTranspose hET
      rwa [conjTranspose_mul, conjTranspose_mul, isHermitian_polarSupportMatrix B,
        diagonal_conjTranspose, ← star_eq_conjTranspose,
        show (star fun y : Fin (D * D) => if y.val < r then (1 : ℂ) else 0) =
          fun y => if y.val < r then 1 else 0 from funext fun y => by
            simp only [Pi.star_apply]; split_ifs <;> simp] at h
    have hZΛ : (of fun i y => Z i y) * Λ = V * T := by
      have hVTΛ : V * T * Λ = V * T := by
        rw [Matrix.mul_assoc, ← hET, ← Matrix.mul_assoc, hV,
          polarIsoMatrix_mul_polarSupportMatrix]
      rw [← hVTΛ]
      ext i y
      rw [hΛ, mul_diagonal, mul_diagonal, of_apply]
      split_ifs with hy
      · rw [hZ y (by rw [hbl]; exact hy), ← hVQ i y hy]
      · simp
    rw [hWZ, Matrix.mul_assoc, hTE, ← Matrix.mul_assoc, hZΛ, Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem hT, Matrix.mul_one]
  · simp only [W, of_apply, virtualPairEquiv, Equiv.symm_apply_apply]

end MPSPreparation

end

open Matrix MPSTensor
open MPSChainTensor (eval)
open scoped BigOperators InnerProductSpace
open QuantumCircuit

namespace MPSPreparation

variable {d D : ℕ}

/-! ### The state and its overlap -/

variable {M N : ℕ} {ℓ : Fin M → ℕ}

/-- Matrices on the blocks preserve zero. -/
theorem blockMatVector_zero {W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ}
    (hN : ∑ k, ℓ k = N) :
    blockMatVector W hN 0 = 0 := by
  ext s
  simp [blockMatVector_apply]

/-- Matrices on the blocks are additive. -/
theorem blockMatVector_add {W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ}
    (hN : ∑ k, ℓ k = N) (x y : MPVSpace (Fin (D * D)) M) :
    blockMatVector W hN (x + y) = blockMatVector W hN x + blockMatVector W hN y := by
  ext s
  simp only [blockMatVector_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Matrices on the blocks commute with finite sums. -/
theorem blockMatVector_sum {ι : Type*} {W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ}
    (hN : ∑ k, ℓ k = N) (t : Finset ι) (x : ι → MPVSpace (Fin (D * D)) M) :
    blockMatVector W hN (∑ j ∈ t, x j) = ∑ j ∈ t, blockMatVector W hN (x j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using blockMatVector_zero (W := W) hN
  | insert a t ha ih => rw [Finset.sum_insert ha, blockMatVector_add, ih, Finset.sum_insert ha]

/-- Matrices on the blocks commute with scalars. -/
theorem blockMatVector_smul {W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ}
    (hN : ∑ k, ℓ k = N) (c : ℂ) (x : MPVSpace (Fin (D * D)) M) :
    blockMatVector W hN (c • x) = c • blockMatVector W hN x := by
  ext s
  simp only [blockMatVector_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- **The state is an isometric extension applied to the positive parts:** if
`W_k Π_k = V_k` for the polar decompositions `B_k = V_k P_k` of the blocked tensors, then
`|φ_N⟩ = (⊗ₖ W_k) |φ_pos⟩`, as `W_k P_k = W_k Π_k P_k = V_k P_k = B_k`.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS" and Supplemental
Material, "Proof of Lemma 1 and extension to non-normal tensors": `Π P = P`. -/
theorem chainState_eq_blockMatVector {A : MPSChainTensor (Fin d) (Fin D) N} (hN : ∑ k, ℓ k = N)
    {W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ}
    (hW : ∀ k, W k * polarSupportMatrix (chainBlockTensor A hN k) =
      polarIsoMatrix (chainBlockTensor A hN k)) :
    chainState A = blockMatVector W hN (chainPosState A hN) := by
  have hrot : ∀ k, rotatePhysical (W k) (polarPosTensor (chainBlockTensor A hN k)) =
      chainBlockTensor A hN k := fun k => by
    conv_lhs => rw [← rotatePhysical_polarSupportMatrix]
    rw [rotatePhysical_rotatePhysical, hW, rotatePhysical_polarIsoMatrix_polarPosTensor]
  ext s
  have h := mpvFamily_rotatePhysical W (fun k => polarPosTensor (chainBlockTensor A hN k))
    (blockCfgEquiv d hN s)
  simp only [hrot] at h
  rw [chainState_apply, coeff_eq_mpvFamily_chainBlockTensor A hN, h, blockMatVector_apply]
  simp only [chainPosState_apply]

/-- **Isometric extensions preserve the overlap.** If every `W_k` is an isometry with
`W_k Π_k = V_k`, then for every family of pairs, `⟨(⊗ₖ W_k) Ω, φ_N⟩ = ⟨Ω, φ_pos⟩`, where `φ_N`
and `φ_pos` are the normalized states. The identity holds for every chain, with the convention
`0⁻¹ = 0`; it is an identity of overlaps with normalized states when `φ_pos ≠ 0`, equivalently
`φ_N ≠ 0`. No injectivity is assumed.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS": the scheme has "error
`ε(Ω, φ_pos)`"; Supplemental Material, "Proof of Lemma 1 and extension to non-normal tensors",
`V†V = Π`. -/
theorem inner_blockMatVector_chainState_normalize {A : MPSChainTensor (Fin d) (Fin D) N}
    (hN : ∑ k, ℓ k = N) {W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ}
    (hWi : ∀ k, (W k).IsIsometry)
    (hW : ∀ k, W k * polarSupportMatrix (chainBlockTensor A hN k) =
      polarIsoMatrix (chainBlockTensor A hN k)) (ω : Fin M → Fin D × Fin D → ℂ) :
    ⟪blockMatVector W hN (pairFamilyVector ω), (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ =
      ⟪pairFamilyVector ω, (‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN⟫_ℂ := by
  rw [norm_chainState_eq A hN, chainState_eq_blockMatVector hN hW, ← blockMatVector_smul,
    inner_blockMatVector hN hWi]

/-! ### Bond-dimension-one product-state isometric extensions -/

/-- A chain of `1 × 1` matrices evaluates to the scalar product of its site entries. -/
private theorem eval_bondDim_one {q : ℕ} (A : MPSChainTensor (Fin d) (Fin 1) q)
    (s : Fin q → Fin d) :
    eval A s 0 0 = ∏ j : Fin q, A j (s j) 0 0 := by
  induction q with
  | zero =>
      simp [eval, Kraus.Chain.eval]
  | succ q ih =>
      rw [MPSChainTensor.eval_succ', Matrix.mul_apply, Fin.sum_univ_one, ih, Fin.prod_univ_castSucc]

/-- For bond dimension `D = 1` and `d ≥ 1`, every block admits an isometric extension of its polar
partial isometry whose single column is a scalar multiple of a product vector across the block. -/
private theorem exists_product_isometricExtension_of_bondDim_one (hd : 0 < d) {q : ℕ}
    (A : MPSChainTensor (Fin d) (Fin 1) q) :
    ∃ (W : Matrix (Fin q → Fin d) (Fin (1 * 1)) ℂ) (c : ℂ) (f : Fin q → Fin d → ℂ),
      W.IsIsometry ∧
      W * polarSupportMatrix (eval A) = polarIsoMatrix (eval A) ∧
      ∀ s, W s 0 = c * ∏ j : Fin q, f j (s j) := by
  classical
  have h1 : ∀ x : Fin (1 * 1), x = 0 := fun x => Fin.ext (by omega)
  set B := eval A
  set E := polarSupportMatrix B with hEdef
  have hEE : E 0 0 * E 0 0 = E 0 0 := by
    have h := congrFun (congrFun (polarSupportMatrix_mul_self B) 0) 0
    rw [← hEdef, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (1 * 1))] at h
    · exact h
    · intro j _ hj; exact absurd (h1 j) hj
    · simp
  have h01 : E 0 0 = 0 ∨ E 0 0 = 1 := by
    have hfac : E 0 0 * (E 0 0 - 1) = 0 := by linear_combination hEE
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h01 with hE0 | hE1
  · have hEzero : E = 0 := by
      ext i j
      rw [h1 i, h1 j]
      exact hE0
    let W : Matrix (Fin q → Fin d) (Fin (1 * 1)) ℂ :=
      Matrix.of fun s _ => ∏ j : Fin q, (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℂ) : Fin d → ℂ) (s j)
    refine ⟨W, 1, fun _ => Pi.single ⟨0, hd⟩ 1, ?_, ?_, fun s => by simp [W]⟩
    · ext i j
      rw [h1 i, h1 j, Matrix.mul_apply, Matrix.one_apply_eq]
      simp only [W, conjTranspose_apply, of_apply, prod_single_zero_apply hd]
      simp [Finset.sum_ite_eq']
    · rw [hEzero, Matrix.mul_zero, ← polarIsoMatrix_mul_polarSupportMatrix B, ← hEdef,
        hEzero, Matrix.mul_zero]
  · have hEone : E = 1 := by
      ext i j
      rw [h1 i, h1 j, Matrix.one_apply_eq]
      exact hE1
    set M := physicalMatrix B
    have hMsupp : Matrix.polarSupport M (0, 0) (0, 0) = 1 := by
      have hv : virtualPairEquiv 1 (0 : Fin (1 * 1)) = (0, 0) := Subsingleton.elim _ _
      simpa [hEdef, polarSupportMatrix, M, hv] using hE1
    have hmem : (fun _ : Fin 1 × Fin 1 => (1 : ℂ)) ∈
        LinearMap.range (Matrix.polarPos M).mulVecLin := by
      rw [← Matrix.range_polarSupport M]
      refine ⟨fun _ => 1, funext fun p => ?_⟩
      rw [Subsingleton.elim p (0, 0)]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hMsupp]
    obtain ⟨x, hx⟩ := hmem
    have hpx : Matrix.polarPos M (0, 0) (0, 0) * x (0, 0) = 1 := by
      have h0 := congrFun hx (0, 0)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one] using h0
    refine ⟨polarIsoMatrix B, x (0, 0), fun j a => A j a 0 0, ?_, ?_, fun s => ?_⟩
    · rw [IsIsometry, conjTranspose_polarIsoMatrix_mul_polarIsoMatrix, ← hEdef, hEone]
    · rw [hEone, Matrix.mul_one]
    · have hvp : Matrix.polarIso M s (0, 0) * Matrix.polarPos M (0, 0) (0, 0) = eval A s 0 0 := by
        have h := congrFun (congrFun (Matrix.polarIso_mul_polarPos M) s) (0, 0)
        simpa [B, M, physicalMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
          using h
      have hv : virtualPairEquiv 1 (0 : Fin (1 * 1)) = (0, 0) := Subsingleton.elim _ _
      have hiso : polarIsoMatrix B s 0 = Matrix.polarIso M s (0, 0) := by
        simp [polarIsoMatrix, M, hv]
      calc polarIsoMatrix B s 0
          = Matrix.polarIso M s (0, 0) * (Matrix.polarPos M (0, 0) (0, 0) * x (0, 0)) := by
            rw [hiso, hpx, mul_one]
        _ = (Matrix.polarIso M s (0, 0) * Matrix.polarPos M (0, 0) (0, 0)) * x (0, 0) := by
            ring
        _ = x (0, 0) * ∏ j : Fin q, A j (s j) 0 0 := by
            rw [hvp, eval_bondDim_one A s, mul_comm]

/-- **Depth-0 product-state isometric extensions for `D = 1`.** For every physical dimension
`d ≥ 1` and every partition of a positive ring into blocks of arbitrary lengths, a bond-dimension-1
chain admits isometric extensions `W_k` with `W_k Π_k = V_k` such that `(⊗_k W_k) |Ω⟩` is a
product vector prepared in depth `0`.

arXiv:2307.01696, paragraph "Inhomogeneous short-range correlated MPS": bond dimension `D = 1`
yields `2 ⌈log_d 1⌉ = 0` and requires no entangling gates. -/
theorem exists_isPreparedInDepth_blockMatVector_of_bondDim_one (hd : 0 < d)
    {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N)
    (A : MPSChainTensor (Fin d) (Fin 1) N) (ω : Fin M → Fin 1 × Fin 1 → ℂ) :
    ∃ W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (1 * 1)) ℂ,
      (∀ k, (W k).IsIsometry) ∧
      (∀ k, W k * polarSupportMatrix (chainBlockTensor A hN k) =
        polarIsoMatrix (chainBlockTensor A hN k)) ∧
      IsPreparedInDepth (Geometry.ring N) 0
        fun s => blockMatVector W hN (pairFamilyVector ω) s := by
  classical
  choose W c f hWi hWE hWf using fun k =>
    exists_product_isometricExtension_of_bondDim_one hd (fun j => A (blockSite hN k j))
  refine ⟨W, hWi, hWE, 1, IsUnitaryCircuit.one _ _ 0, ?_⟩
  let e := blockSigmaEquiv hN
  let α : ℂ := (∏ k, c k) * pairFamilyVector ω (fun _ => 0)
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let v : Fin N → Fin d → ℂ := fun i a =>
    (if i = i₀ then α else 1) * f (e.symm i).1 (e.symm i).2 a
  refine ⟨v, funext fun s => ?_⟩
  rw [Matrix.one_mulVec, blockMatVector_apply]
  have hsum :
      ∑ τ : Cfg (1 * 1) M,
          (∏ k, W k (blockCfgEquiv d hN s k) (τ k)) * pairFamilyVector ω τ =
        (∏ k, W k (blockCfgEquiv d hN s k) 0) * pairFamilyVector ω (fun _ => 0) := by
    rw [Finset.sum_eq_single (fun _ => (0 : Fin (1 * 1)))]
    · intro τ _ hτ
      exact absurd (funext fun k => Fin.ext (by omega)) hτ
    · simp
  rw [hsum]
  have hprod :
      ∏ i : Fin N, v i (s i) =
        α * ∏ k : Fin M, ∏ j : Fin (ℓ k), f k j (s (blockSite hN k j)) := by
    calc ∏ i : Fin N, v i (s i)
        = (∏ i : Fin N, if i = i₀ then α else 1) *
            ∏ i : Fin N, f (e.symm i).1 (e.symm i).2 (s i) := by
          simp only [v, Finset.prod_mul_distrib]
      _ = α * ∏ p : Σ k, Fin (ℓ k), f p.1 p.2 (s (blockSite hN p.1 p.2)) := by
          rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => α), ite_eq_left (Finset.mem_univ i₀)]
          congr 1
          rw [← e.prod_comp (fun i => f (e.symm i).1 (e.symm i).2 (s i))]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [e.symm_apply_apply]
          rfl
      _ = α * ∏ k : Fin M, ∏ j : Fin (ℓ k), f k j (s (blockSite hN k j)) := by
          rw [Fintype.prod_sigma]
  rw [hprod]
  have hWprod :
      ∏ k : Fin M, W k (blockCfgEquiv d hN s k) 0 =
        (∏ k : Fin M, c k) * ∏ k : Fin M, ∏ j : Fin (ℓ k), f k j (s (blockSite hN k j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simpa [blockCfgEquiv_apply] using hWf k (s ∘ blockSite hN k)
  rw [hWprod]
  dsimp only [α]
  ring

/-! ### Preparation on blocks of at least `2 ⌈log_d D⌉` sites -/

/-- **Single-ring preparation with isometric extensions at the optimal threshold `2 ⌈log_d D⌉`.**
For `d ≥ 2` and any bond dimension `D`, there is `C` depending only on `d` and `D` such that
cutting a positive ring into blocks of lengths `2 ⌈log_d D⌉ ≤ ℓ k ≤ L` yields isometric extensions
`W_k` with `W_k Π_k = V_k` preparing `(⊗_k W_k) |Ω⟩` in depth at most `C L`. No injectivity of the
blocked tensors and no auxiliary `D² ≤ d^{3 D}` condition are assumed.

arXiv:2307.01696, eq. (10), paragraphs "Preparing the approximate state", "The sequential-RG
circuit" (with its footnote), and "Inhomogeneous short-range correlated MPS". -/
theorem exists_isPreparedInDepth_blockMatVector (d D : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N)
      (A : MPSChainTensor (Fin d) (Fin D) N) (ω : Fin M → Fin D × Fin D → ℂ),
      (∀ k, ∑ p, star (ω k p) * ω k p = 1) → ∀ L : ℕ,
        (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        ∃ W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ,
          (∀ k, (W k).IsIsometry) ∧
          (∀ k, W k * polarSupportMatrix (chainBlockTensor A hN k) =
            polarIsoMatrix (chainBlockTensor A hN k)) ∧
          IsPreparedInDepth (Geometry.ring N) (C * L)
            fun s => blockMatVector W hN (pairFamilyVector ω) s := by
  classical
  have hd0 : 0 < d := by omega
  rcases D with _ | _ | D'
  · refine ⟨0, fun {M} _ ℓ N _ hN A ω hω L _ _ =>
      absurd (hω ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩) ?_⟩
    simp
  · refine ⟨0, fun {M} _ ℓ N _ hN A ω _ L _ _ => ?_⟩
    rw [zero_mul]
    exact exists_isPreparedInDepth_blockMatVector_of_bondDim_one hd0 ℓ hN A ω
  · set D := D' + 2
    set r₁ := Nat.clog d D
    have hr₁ : 1 ≤ r₁ := Nat.clog_pos (by omega) (by omega)
    have hDd : D ≤ d ^ r₁ := Nat.le_pow_clog (by omega) D
    obtain ⟨dig⟩ : Nonempty (Fin D ↪ Cfg d r₁) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hDd)
    have hdig : Function.Injective dig := dig.injective
    obtain ⟨Cb, hCb⟩ :=
      exists_blockUnitary_isometricExtension hd0 hr₁ hdig (by omega : 0 < D)
    have : NeZero (r₁ + r₁) := ⟨by omega⟩
    obtain ⟨Kw, hKw⟩ : ∃ Kw, ∀ X : Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ,
        X ∈ unitary (Matrix (Cfg d (r₁ + r₁)) (Cfg d (r₁ + r₁)) ℂ) →
          IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (r₁ + r₁))) Kw X :=
      ⟨_, fun X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
    refine ⟨Cb + Kw, fun {M} _ ℓ N _ hN A ω hω L hℓ hL => ?_⟩
    choose Wp hWu hWp using fun k => exists_pairUnitary hd0 hdig (ω k) (hω k)
    have hr : ∀ k, r₁ + r₁ ≤ ℓ k := fun k => by have := hℓ k; omega
    choose U X hUpp hX hXE hUX using fun k => hCb (ℓ k) (hℓ k) fun j => A (blockSite hN k j)
    have hL1 : 1 ≤ L := by
      have := hℓ ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
      have := hL ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
      omega
    refine ⟨X, hX, hXE, blockLayerOp hN U * pairLayerOp hN hr Wp, ?_,
      fun _ => Pi.single ⟨0, hd0⟩ 1, funext fun s => ?_⟩
    · have hc := (isUnitaryCircuitOn_blockLayerOp hN fun k =>
            (hUpp k).mono (Nat.mul_le_mul_left Cb (hL k))).mul
          (isUnitaryCircuitOn_pairLayerOp hN hr fun k => hKw (Wp k) (hWu k))
      refine (hc.mono ?_).isUnitaryCircuit
      have : Kw ≤ Kw * L := Nat.le_mul_of_pos_right _ hL1
      linarith
    · exact blockMatVector_pairFamilyVector_eq_mulVec hd0 hN hr hdig X ω
        (fun c _ k τ => hUX k _ _ τ) hWp s

open VaryingBondChain in
/-- **Inhomogeneous preparation with exact error at the optimal threshold `2 ⌈log_d D⌉`.** For
`d ≥ 2` and any bond bound `D`, there is `C` depending only on `d` and `D` such that on any ring
cut into blocks of lengths `2 ⌈log_d D⌉ ≤ ℓ k ≤ L`, any chain with bond dimensions at most `D`
and unit pairs `ω^k` admits isometric extensions `W_k` with `W_k Π_k = V_k` such that
`|ψ⟩ = (⊗_k W_k) |Ω⟩` is a unit vector prepared in depth at most `C L` with exact error
`ε(ψ, φ_N) = ε(Ω, φ_pos)`.

arXiv:2307.01696, eq. (10) and paragraph "Inhomogeneous short-range correlated MPS". -/
theorem exists_isPreparedInDepth_inhomogeneous_isometricExtension (d D : ℕ)
    (hd : 2 ≤ d) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N)
      (A : VaryingBondChain d D N)
      (ω : ∀ k, Fin (rightBond A ℓ k) × Fin (rightBond A ℓ k) → ℂ),
      (∀ k, ∑ p, star (ω k p) * ω k p = 1) → ∀ L : ℕ,
        (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        ∃ W : ∀ k, Matrix (Fin (ℓ k) → Fin d) (Fin (D * D)) ℂ,
          (∀ k, (W k).IsIsometry) ∧
          (∀ k, W k * polarSupportMatrix (chainBlockTensor (zeroPad A) hN k) =
            polarIsoMatrix (chainBlockTensor (zeroPad A) hN k)) ∧
          ‖blockMatVector W hN (pairFamilyVector (padPairs A ℓ ω))‖ = 1 ∧
          IsPreparedInDepth (Geometry.ring N) (C * L)
            (fun s => blockMatVector W hN (pairFamilyVector (padPairs A ℓ ω)) s) ∧
          1 - ‖⟪blockMatVector W hN (pairFamilyVector (padPairs A ℓ ω)),
              (‖state A‖ : ℂ)⁻¹ • state A⟫_ℂ‖ =
            1 - ‖⟪pairFamilyVector (padPairs A ℓ ω),
              (‖chainPosState (zeroPad A) hN‖ : ℂ)⁻¹ • chainPosState (zeroPad A) hN⟫_ℂ‖ := by
  obtain ⟨C, hC⟩ := exists_isPreparedInDepth_blockMatVector d D hd
  refine ⟨C, fun {M} _ ℓ N _ hN A ω hω L hℓ hL => ?_⟩
  obtain ⟨W, hWi, hW, hprep⟩ := hC ℓ hN (zeroPad A) (padPairs A ℓ ω)
    (sum_star_padPairs_mul_self A ℓ hω) L hℓ hL
  refine ⟨W, hWi, hW, ?_, hprep, ?_⟩
  · rw [norm_blockMatVector hN hWi, norm_pairFamilyVector (sum_star_padPairs_mul_self A ℓ hω)]
  · rw [state_eq_chainState, inner_blockMatVector_chainState_normalize hN hWi hW]

open VaryingBondChain in
/-- From pair approximability with error `δ`, the normalized state of the chain has unit norm and
zero self-error at most `δ`. -/
theorem normalizedState_of_isPairApproximable {M N : ℕ} [NeZero N] {ℓ : Fin M → ℕ}
    {hN : ∑ k, ℓ k = N} {A : VaryingBondChain d D N} {δ : ℝ} (hA : IsPairApproximable A hN δ) :
    ‖(‖state A‖ : ℂ)⁻¹ • state A‖ = 1 ∧
      1 - ‖⟪(‖state A‖ : ℂ)⁻¹ • state A, (‖state A‖ : ℂ)⁻¹ • state A⟫_ℂ‖ ≤ δ := by
  obtain ⟨hne, ω, hω, hδ⟩ := hA
  have hn : ‖state A‖ ≠ 0 := by
    rw [state_eq_chainState, norm_chainState_eq _ hN]
    exact norm_ne_zero_iff.mpr hne
  have hunit : ‖(‖state A‖ : ℂ)⁻¹ • state A‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hn]
  refine ⟨hunit, ?_⟩
  have hu : ‖(‖chainPosState (zeroPad A) hN‖ : ℂ)⁻¹ • chainPosState (zeroPad A) hN‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hle := norm_inner_le_norm (𝕜 := ℂ) (pairFamilyVector (padPairs A ℓ ω))
    ((‖chainPosState (zeroPad A) hN‖ : ℂ)⁻¹ • chainPosState (zeroPad A) hN)
  rw [hu, norm_pairFamilyVector (sum_star_padPairs_mul_self A ℓ hω), mul_one] at hle
  rw [inner_self_eq_norm_sq_to_K, hunit]
  norm_num
  linarith

open VaryingBondChain in
/-- **Single-ring preparation under pair approximation at the optimal threshold `2 ⌈log_d D⌉`.**
For every physical dimension `d` and bond bound `D`, there is `C` depending only on `d` and `D`
such that on any positive ring cut into blocks of lengths `2 ⌈log_d D⌉ ≤ ℓ k ≤ L`, pair
approximability with error `δ` gives a unit state prepared in depth at most `C L` with error at
most `δ`. Handles `d ≤ 1` (depth `0`), `D = 1` (product state, depth `0`), and `d, D ≥ 2`
(optimal register width `⌈log_d D⌉`) uniformly.

arXiv:2307.01696, eq. (10) and paragraph "Inhomogeneous short-range correlated MPS". -/
theorem exists_isPreparedInDepth_of_isPairApproximable (d D : ℕ) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N)
      (A : VaryingBondChain d D N) (L : ℕ) (δ : ℝ),
        (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) → IsPairApproximable A hN δ →
          ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
            IsPreparedInDepth (Geometry.ring N) (C * L) (fun s => ψ s) ∧
            1 - ‖⟪ψ, (‖state A‖ : ℂ)⁻¹ • state A⟫_ℂ‖ ≤ δ := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · refine ⟨0, fun ℓ N _ hN A L δ _ _ hA => ?_⟩
    obtain ⟨hunit, herr⟩ := normalizedState_of_isPairApproximable hA
    exact ⟨(‖state A‖ : ℂ)⁻¹ • state A, hunit,
      by rw [zero_mul]; exact isPreparedInDepth_zero_of_le_one (by omega) _, herr⟩
  · obtain ⟨C, hC⟩ := exists_isPreparedInDepth_inhomogeneous_isometricExtension d D hd2
    refine ⟨C, fun ℓ N _ hN A L δ hℓ hL ⟨_, ω, hω, hδ⟩ => ?_⟩
    obtain ⟨W, -, -, hn, hprep, herr⟩ := hC ℓ hN A ω hω L hℓ hL
    exact ⟨_, hn, hprep, herr ▸ hδ⟩

end MPSPreparation
