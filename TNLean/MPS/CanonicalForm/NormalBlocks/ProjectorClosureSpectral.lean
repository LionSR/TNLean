/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosure
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureDecomposition
import TNLean.MPS.Transfer.Scaling
import QICLean.Channel.Irreducible.SpectralRadius
import TNLean.MPS.Tensor.DirectSum.IrreducibleDecomposition
import TNLean.MPS.Tensor.Words.ScaledNormality
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer

/-!
# Spectral steps of the canonical-form sufficient condition

This file completes the spectral part of the sufficient condition for canonical
form of Cirac, Pérez-García, Schuch, and Verstraete, arXiv:1606.00608,
lines 253--255: a tensor with no nontrivial `p`-periodic vectors whose
invariant projections are all two-sided invariant generates the same matrix
product vectors as a direct sum `⊕ₖ μₖ Aₖ` of normal tensors with nonzero
weights (eq:II_CF1, lines 237--242).

The two steps beyond the direct-sum decomposition of
`MPSTensor.exists_irreducible_blockDecomp_with_isometry_of_hasInvariantProjectorClosure`
are those of arXiv:1606.00608, lines 220--230:

* every nonzero irreducible corner is rescaled so that its transfer map has
  spectral radius one, the removed scale becoming the weight `μₖ`
  (lines 224--225); and
* the absence of nontrivial `p`-periodic vectors — peripheral transfer
  eigenvalues `exp(2πiq/p) ≠ 1` of the rescaled corners (line 226) — makes
  every rescaled corner a normal tensor.

Corners carrying the zero tensor cannot be rescaled to spectral radius one;
they are the zero blocks of eq:II_Aiplusk1 (line 219, `∑ₖ Dₖ ≤ D`).  They
vanish from every positive-length matrix product vector, so the conclusion
retains only the nonzero corners and the structural dimension bound `∑ₖ Dₖ ≤ D`.
The positive-length convention is recorded in
`docs/paper-gaps/cpsv16_projector_closure_canonical_form.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {d D : ℕ}

/-- **Absence of nontrivial `p`-periodic vectors** (arXiv:1606.00608,
lines 220--230).

The source attaches to each block `A_k` of the invariant-subspace
decomposition (eq:II_Aiplusk1, lines 214--219) the completely positive map
`E_k(X) = ∑ᵢ A_kⁱ X (A_kⁱ)†` and rescales it to spectral radius one
(lines 220--225); a `p`-periodic vector is an eigenvector of a rescaled `E_k`
with peripheral eigenvalue `exp(2πiq/p) ≠ 1` (line 226).  Under the projector
hypothesis of the proposition at lines 253--255 every projection in that
decomposition commutes with the tensor matrices, so the blocks of any run of
the source procedure are precisely the restrictions of `A` to minimal
invariant subspaces: isometries `V` with `A i * V = V * B i` whose corner
tensor `B` is irreducible.

Accordingly, `A` has no nontrivial `p`-periodic vectors if for every such
corner `B` and every positive eigenvalue `r` of `Kraus.mapLM B` with
positive-definite eigenvector — by Wolf Theorem 6.3(4)
(`spectralRadius_eq_of_posDef_eigenvector_of_positive`) this `r` is the
spectral radius of `Kraus.mapLM B` — every eigenvalue of `Kraus.mapLM B` of
modulus `r` equals `r`.  After rescaling by `r^{-1/2}` this says the corner
transfer map has no peripheral eigenvalue besides `1`, which is the source's
condition. -/
def HasNoPeriodicVectors {β : Type*} [Fintype β] [DecidableEq β]
    (A : MPTensor α β) : Prop :=
  ∀ ⦃n : ℕ⦄ (V : Matrix β (Fin n) ℂ) (B : MPTensor α (Fin n))
    (ρ : Matrix (Fin n) (Fin n) ℂ) (r : ℝ),
    Vᴴ * V = 1 → (∀ i : α, A i * V = V * B i) → Kraus.IsIrreducibleFamily B →
    ρ.PosDef → 0 < r → Kraus.mapLM (ι := α) (n := Fin n) B ρ = (r : ℂ) • ρ →
    ∀ μ : ℂ, Module.End.HasEigenvalue (Kraus.mapLM (ι := α) (n := Fin n) B) μ →
      ‖μ‖ = r → μ = (r : ℂ)

/-- Absence of nontrivial periodic vectors passes to an isometric corner.

If `C` is intertwined with `A` by an isometry `V`, then every irreducible
corner of `C` is an irreducible corner of `A` through the composite isometry.
The peripheral-eigenvalue conclusion for `A` therefore gives the same
conclusion for `C`.

Source: arXiv:1606.00608, lines 220--230. -/
theorem HasNoPeriodicVectors.of_isometry_intertwine
    {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
    {A : MPTensor α β} {C : MPTensor α (Fin n)}
    (hA : HasNoPeriodicVectors A)
    (V : Matrix β (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hint : ∀ i : α, A i * V = V * C i) :
    HasNoPeriodicVectors C := by
  intro m W B ρ r hW hintW hirr hρ hr hfix μ hμ hnorm
  apply hA (V * W) B ρ r
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ V W, hV, Matrix.one_mul, hW]
  · intro i
    rw [← Matrix.mul_assoc, hint i, Matrix.mul_assoc, hintW i,
      ← Matrix.mul_assoc]
  · exact hirr
  · exact hρ
  · exact hr
  · exact hfix
  · exact hμ
  · exact hnorm

/-- Projector closure and absence of periodic vectors descend to each block of
a dependent block-diagonal decomposition, even when the block coordinates are
reindexed by separate equivalences.

The canonical inclusion of one dependent summand, transported back to the
ambient coordinates, is an isometry intertwining the selected block with the
ambient tensor on both sides.  Its range projection therefore commutes with
every ambient letter, so projector closure passes to the compression; absence
of periodic vectors passes through the same isometric intertwiner.

Source: arXiv:1606.00608, canonical nonzero-sector decomposition at lines
214--230. -/
theorem projectorClosure_and_noPeriodicVectors_block_of_reindex_eq_blockDiagonal
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (dim : ι → ℕ) (blockIndex : ι → Type*)
    [(k : ι) → Finite (blockIndex k)]
    (blockEquiv : (k : ι) → Fin (dim k) ≃ blockIndex k)
    (A : MPTensor α (Fin D)) (B : (k : ι) → MPTensor α (Fin (dim k)))
    (e : Fin D ≃ (k : ι) × blockIndex k)
    (hblock : ∀ i, Matrix.reindex e e (A i) =
      Matrix.blockDiagonal' fun k ↦
        Matrix.reindex (blockEquiv k) (blockEquiv k) (B k i))
    (hClosure : HasInvariantProjectorClosure A)
    (hPer : HasNoPeriodicVectors A) (k : ι) :
    HasInvariantProjectorClosure (B k) ∧ HasNoPeriodicVectors (B k) := by
  classical
  let := Fintype.ofFinite ι
  let (l : ι) := Fintype.ofFinite (blockIndex l)
  let E := Matrix.sigmaBlockInclusion blockIndex k
  let V : Matrix (Fin D) (Fin (dim k)) ℂ :=
    E.submatrix e (blockEquiv k)
  have hV : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e _,
      Matrix.sigmaBlockInclusion_isometry,
      Matrix.submatrix_one_equiv]
  have hint : ∀ i, A i * V = V * B k i := by
    intro i
    let C := fun l ↦ Matrix.reindex (blockEquiv l) (blockEquiv l) (B l i)
    have h := Matrix.blockDiagonal'_mul_sigmaBlockInclusion C k
    have hleft : A i * V =
        (Matrix.reindex e e (A i) * E).submatrix e (blockEquiv k) := by
      simpa only [V, E, Matrix.reindex_apply, Matrix.submatrix_submatrix,
        Equiv.symm_comp_self, Matrix.submatrix_id_id] using
        (Matrix.submatrix_mul_equiv (Matrix.reindex e e (A i)) E
          e e (blockEquiv k))
    have hright : V * B k i =
        (E * C k).submatrix e (blockEquiv k) := by
      simpa only [V, E, C, Matrix.reindex_apply,
        Matrix.submatrix_submatrix, Equiv.symm_comp_self,
        Matrix.submatrix_id_id] using
        (Matrix.submatrix_mul_equiv E (C k) e (blockEquiv k) (blockEquiv k))
    rw [← hblock i] at h
    have hpull := congrArg (fun M ↦ M.submatrix e (blockEquiv k)) h
    exact hleft.trans (hpull.trans hright.symm)
  have hintStar : ∀ i, Vᴴ * A i = B k i * Vᴴ := by
    intro i
    let C := fun l ↦ Matrix.reindex (blockEquiv l) (blockEquiv l) (B l i)
    have h := Matrix.sigmaBlockInclusion_conjTranspose_mul_blockDiagonal' C k
    have hleft : Vᴴ * A i =
        (Eᴴ * Matrix.reindex e e (A i)).submatrix (blockEquiv k) e := by
      simpa only [V, E, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_submatrix, Equiv.symm_comp_self,
        Matrix.submatrix_id_id] using
        (Matrix.submatrix_mul_equiv Eᴴ (Matrix.reindex e e (A i))
          (blockEquiv k) e e)
    have hright : B k i * Vᴴ =
        (C k * Eᴴ).submatrix (blockEquiv k) e := by
      simpa only [V, E, C, Matrix.reindex_apply,
        Matrix.conjTranspose_submatrix, Matrix.submatrix_submatrix,
        Equiv.symm_comp_self, Matrix.submatrix_id_id] using
        (Matrix.submatrix_mul_equiv (C k) Eᴴ
          (blockEquiv k) (blockEquiv k) e)
    rw [← hblock i] at h
    have hpull := congrArg (fun M ↦ M.submatrix (blockEquiv k) e) h
    exact hleft.trans (hpull.trans hright.symm)
  have hComm : ∀ i, A i * (V * Vᴴ) = (V * Vᴴ) * A i := by
    intro i
    calc
      A i * (V * Vᴴ) = (A i * V) * Vᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (V * B k i) * Vᴴ := by rw [hint i]
      _ = V * (B k i * Vᴴ) := Matrix.mul_assoc _ _ _
      _ = V * (Vᴴ * A i) := by rw [hintStar i]
      _ = (V * Vᴴ) * A i := (Matrix.mul_assoc _ _ _).symm
  have hcompress : (fun i ↦ Vᴴ * A i * V) = B k := by
    funext i
    rw [Matrix.mul_assoc, hint i, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  constructor
  · rw [← hcompress]
    exact hasInvariantProjectorClosure_compress_of_commutes A hClosure V hV hComm
  · exact hPer.of_isometry_intertwine V hV hint

/-- The transfer map of an intertwined corner: if `A i * V = V * B i` for
every letter, then conjugation by `V` intertwines the transfer maps,
`E_A(V X V†) = V E_B(X) V†`.

This is the normalization-free relation between the transfer map of a tensor
and the transfer maps of the corners of its invariant-subspace decomposition
(arXiv:1606.00608, eq:II_Aiplusk1, lines 214--219 and eq. Ek, lines 220--223). -/
theorem transferMap_conj_of_intertwine {n : ℕ}
    (A : MPTensor α (Fin D)) (B : MPTensor α (Fin n))
    (V : Matrix (Fin D) (Fin n) ℂ) (hint : ∀ i : α, A i * V = V * B i)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    Kraus.mapLM (ι := α) (n := Fin D) A (V * X * Vᴴ)
      = V * Kraus.mapLM (ι := α) (n := Fin n) B X * Vᴴ := by
  rw [Kraus.transferMap_apply, Kraus.transferMap_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hstar : Vᴴ * (A i)ᴴ = (B i)ᴴ * Vᴴ := by
    calc Vᴴ * (A i)ᴴ
        = (A i * V)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (V * B i)ᴴ := by rw [hint i]
      _ = (B i)ᴴ * Vᴴ := Matrix.conjTranspose_mul _ _
  calc A i * (V * X * Vᴴ) * (A i)ᴴ
      = (A i * V) * (X * (Vᴴ * (A i)ᴴ)) := by simp only [Matrix.mul_assoc]
    _ = (V * B i) * (X * ((B i)ᴴ * Vᴴ)) := by rw [hint i, hstar]
    _ = V * (B i * X * (B i)ᴴ) * Vᴴ := by simp only [Matrix.mul_assoc]

/-- Eigenvalues of a corner transfer map are eigenvalues of the ambient
transfer map: if `V` is an isometry with `A i * V = V * B i` for every letter,
then every eigenvalue of `E_B` is an eigenvalue of `E_A`.

In particular the `p`-periodic vectors of arXiv:1606.00608, line 226 — the
peripheral eigenvectors of the block transfer maps — give eigenvectors of the
transfer map of the undecomposed tensor. -/
theorem hasEigenvalue_transferMap_of_intertwine {n : ℕ} (A : MPTensor α (Fin D))
    (B : MPTensor α (Fin n)) (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hint : ∀ i : α, A i * V = V * B i) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Kraus.mapLM (ι := α) (n := Fin n) B) μ) :
    Module.End.HasEigenvalue (Kraus.mapLM (ι := α) (n := Fin D) A) μ := by
  obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
  have hX_eq : Kraus.mapLM (ι := α) (n := Fin n) B X = μ • X :=
    Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp hX).1
  have hX_ne : X ≠ 0 := (Module.End.hasEigenvector_iff.mp hX).2
  refine hasEigenvalue_of_eigenvector_eq _ μ (V * X * Vᴴ) ?_ ?_
  · rw [transferMap_conj_of_intertwine A B V hint X, hX_eq,
      Matrix.mul_smul, Matrix.smul_mul]
  · intro h0
    apply hX_ne
    have h1 : Vᴴ * (V * X * Vᴴ) * V = X := by
      calc Vᴴ * (V * X * Vᴴ) * V
          = (Vᴴ * V) * X * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, h0, Matrix.mul_zero, Matrix.zero_mul]

/-- Perron--Frobenius eigenvalue of a nonzero irreducible tensor: the transfer
map of a nonzero irreducible tensor has a positive eigenvalue with a
positive-definite eigenvector (Wolf Theorem 6.3(2), specialized to transfer
maps).  This is the eigenvalue used for the spectral-radius normalization of
arXiv:1606.00608, lines 224--225. -/
theorem exists_posDef_transferMap_eigenvector_of_irreducible {n : ℕ}
    [NeZero n] (B : MPTensor α (Fin n)) (hIrr : Kraus.IsIrreducibleFamily B)
    (hB : ∃ i, B i ≠ 0) :
    ∃ (ρ : Matrix (Fin n) (Fin n) ℂ) (r : ℝ),
      ρ.PosDef ∧ 0 < r ∧ Kraus.mapLM (ι := α) (n := Fin n) B ρ = (r : ℂ) • ρ := by
  have hne : Kraus.mapLM (ι := α) (n := Fin n) B ≠ 0 := by
    simpa only using
      Kraus.mapLM_ne_zero_of_exists_ne_zero B hB
  obtain ⟨ρ, r, -, hr, hρ, hEig, -⟩ :=
    exists_posDef_eigenvector_of_irreducible_positive_of_ne_zero
      (Kraus.mapLM (ι := α) (n := Fin n) B) (Kraus.isPositiveMap_mapLM B)
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hIrr) hne
  exact ⟨ρ, r, hρ, hr, hEig⟩

/-- **Spectral normalization of an irreducible block** (arXiv:1606.00608,
lines 224--226): rescaling a nonzero irreducible tensor by the inverse square
root of the Perron--Frobenius eigenvalue of its transfer map yields a normal
tensor, provided the transfer map has no eigenvalue of modulus equal to, but
different from, that eigenvalue.

Rescaling the tensor by `r^{-1/2}` rescales the transfer map by `r⁻¹`, so the
positive-definite eigenvector becomes a fixed point. Irreducibility and Wolf
Theorem 6.3(4) (`spectralRadius_eq_of_posDef_eigenvector_of_positive`)
then identify its eigenvalue `1` with the spectral radius. The peripheral
eigenvalues are therefore the eigenvalues of modulus one; the uniqueness
hypothesis forces this set to be `{1}`. Together with irreducibility, these are
the normal-tensor conditions of arXiv:1606.00608, lines 233--235. -/
theorem isNormalTensor_invSqrt_smul_of_unique_peripheral {n : ℕ} [NeZero n]
    (B : MPTensor α (Fin n)) (hIrr : Kraus.IsIrreducibleFamily B)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) (hρ : ρ.PosDef) (hr : 0 < r)
    (hEig : Kraus.mapLM (ι := α) (n := Fin n) B ρ = (r : ℂ) • ρ)
    (huniq : ∀ μ : ℂ, Module.End.HasEigenvalue (Kraus.mapLM (ι := α) (n := Fin n) B) μ →
      ‖μ‖ = r → μ = (r : ℂ)) :
    IsNormalTensor (fun i => (((Real.sqrt r : ℝ) : ℂ))⁻¹ • B i) := by
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hsqrt_ne : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hc_ne : (((Real.sqrt r : ℝ) : ℂ))⁻¹ ≠ 0 := inv_ne_zero hsqrt_ne
  have hcc : (((Real.sqrt r : ℝ) : ℂ))⁻¹ *
      starRingEnd ℂ (((Real.sqrt r : ℝ) : ℂ))⁻¹ = (r : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr.le]
  have hmap : Kraus.mapLM (ι := α) (n := Fin n)
      (fun i => (((Real.sqrt r : ℝ) : ℂ))⁻¹ • B i)
      = (r : ℂ)⁻¹ • Kraus.mapLM (ι := α) (n := Fin n) B := by
    apply LinearMap.ext
    intro X
    rw [transferMap_smul, LinearMap.smul_apply, hcc]
  have hρ_ne : ρ ≠ 0 := (Matrix.PosDef.isUnit hρ).ne_zero
  have hfix : Kraus.mapLM (ι := α) (n := Fin n)
      (fun i => (((Real.sqrt r : ℝ) : ℂ))⁻¹ • B i) ρ = ρ := by
    rw [hmap, LinearMap.smul_apply, hEig, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  have hIrrScaled : Kraus.IsIrreducibleFamily
      (fun i => (((Real.sqrt r : ℝ) : ℂ))⁻¹ • B i) :=
    isIrreducibleFamily_smul hc_ne B hIrr
  refine ⟨hIrrScaled, ?_, ?_⟩
  · simpa using
      (spectralRadius_eq_of_posDef_eigenvector_of_positive
        (Kraus.mapLM (ι := α) (n := Fin n)
          (fun i => (((Real.sqrt r : ℝ) : ℂ))⁻¹ • B i))
        (Kraus.isPositiveMap_mapLM _)
        ρ 1 hρ (by norm_num) (by simpa using hfix))
  · refine isPrimitive_of_unique_norm_one _ ρ hfix hρ_ne ?_
    intro μ hμ hμnorm
    obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
    have hX_eq : Kraus.mapLM (ι := α) (n := Fin n)
        (fun i => (((Real.sqrt r : ℝ) : ℂ))⁻¹ • B i) X = μ • X :=
      Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp hX).1
    have hX_ne : X ≠ 0 := (Module.End.hasEigenvector_iff.mp hX).2
    have hBX : Kraus.mapLM (ι := α) (n := Fin n) B X = ((r : ℂ) * μ) • X := by
      have h1 : (r : ℂ)⁻¹ • Kraus.mapLM (ι := α) (n := Fin n) B X = μ • X := by
        rw [← LinearMap.smul_apply, ← hmap]
        exact hX_eq
      calc Kraus.mapLM (ι := α) (n := Fin n) B X
          = (r : ℂ) • ((r : ℂ)⁻¹ • Kraus.mapLM (ι := α) (n := Fin n) B X) := by
            rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
        _ = (r : ℂ) • (μ • X) := by rw [h1]
        _ = ((r : ℂ) * μ) • X := by rw [smul_smul]
    have hBμ : Module.End.HasEigenvalue
        (Kraus.mapLM (ι := α) (n := Fin n) B) ((r : ℂ) * μ) :=
      hasEigenvalue_of_eigenvector_eq _ _ X hBX hX_ne
    have hnorm : ‖(r : ℂ) * μ‖ = r := by
      rw [norm_mul, hμnorm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_left_cancel₀ hr_ne ((huniq _ hBμ hnorm).trans (mul_one (r : ℂ)).symm)

omit [Fintype α] in
/-- At positive length, a tensor whose letter matrices all vanish has vanishing
matrix product vector coefficients.  These are the zero blocks of
arXiv:1606.00608, eq:II_Aiplusk1, line 219. -/
private lemma mpv_eq_zero_of_letter_zero {n : ℕ} (B : MPTensor α (Fin n))
    (hB : ∀ i, B i = 0) {N : ℕ} (hN : 0 < N) (σ : Fin N → α) :
    mpv B σ = 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [mpv, coeff, List.ofFn_succ, Kraus.evalWord_cons, hB, Matrix.zero_mul,
    Matrix.trace_zero]

/-- **Spectrally normalized nonzero corners with their ambient isometries**
(arXiv:1606.00608, lines 214--230 and 253--255).

If `A` satisfies the invariant-projector closure condition and has no
nontrivial `p`-periodic vectors, then there are nonzero weights `μ k` and
normal tensors `blocks k` of positive bond dimensions summing to at most `D`
such that `A` and the direct sum `⊕ₖ μₖ blocksₖ` have equal matrix product
vector coefficients at every positive length.  This is the canonical form
`A^i = ⊕ₖ μₖ A_kⁱ` of eq:II_CF1 (lines 237--242) at the level of the generated
matrix product vectors, with the source convention `∑ₖ Dₖ ≤ D` that allows
zero blocks (eq:II_Aiplusk1, line 219).

The isometries of the irreducible decomposition are retained for every
nonzero corner. Their ranges are pairwise orthogonal, they intertwine `A` with
the weighted normal blocks, and the sum of their corners reconstructs each
letter of `A` exactly. The omitted orthogonal complement therefore carries
only the zero tensor.

Corners of `A` carrying the zero tensor cannot be rescaled to spectral radius
one and are omitted from the direct sum because they vanish at every positive
length. The positive-length convention is recorded in
`docs/paper-gaps/cpsv16_projector_closure_canonical_form.tex`. -/
theorem exists_normalTensor_blockDecomp_with_isometry_of_hasInvariantProjectorClosure
    (A : MPTensor α (Fin D)) (hClosure : HasInvariantProjectorClosure A)
    (hPer : HasNoPeriodicVectors A) :
    ∃ (r : ℕ) (dim : Fin r → ℕ) (μ : Fin r → ℂ)
      (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
      (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ),
      (∀ k, 0 < dim k) ∧
      (∀ k, (0 : ℂ) < μ k) ∧
      (∀ k, IsNormalTensor (blocks k)) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧
      (∀ k l, k ≠ l → (V k)ᴴ * V l = 0) ∧
      (∀ (k : Fin r) (i : α), A i * V k = V k * (μ k • blocks k i)) ∧
      (∀ (k : Fin r) (i : α), (V k)ᴴ * A i =
        (μ k • blocks k i) * (V k)ᴴ) ∧
      (∀ (k : Fin r) (i : α), μ k • blocks k i = (V k)ᴴ * A i * V k) ∧
      (∀ i : α, A i = ∑ k, V k * (μ k • blocks k i) * (V k)ᴴ) ∧
      SameMPV₂Pos A (toTensorFromBlocks (α := α) (μ := μ) blocks) ∧
      (∑ k, dim k) ≤ D := by
  classical
  obtain ⟨r₀, dim₀, blocks₀, V₀, hpos, hiso, hsum, horth, hint, hintStar,
    hcorner, hirr, hSame⟩ :=
    exists_irreducible_blockDecomp_with_isometry_of_hasInvariantProjectorClosure A hClosure
  have hPF : ∀ k : Fin r₀, (∃ i, blocks₀ k i ≠ 0) →
      ∃ (ρ : Matrix (Fin (dim₀ k)) (Fin (dim₀ k)) ℂ) (t : ℝ),
        ρ.PosDef ∧ 0 < t ∧
        Kraus.mapLM (ι := α) (n := Fin (dim₀ k)) (blocks₀ k) ρ = (t : ℂ) • ρ := by
    intro k hk
    have : NeZero (dim₀ k) := ⟨(hpos k).ne'⟩
    exact exists_posDef_transferMap_eigenvector_of_irreducible (blocks₀ k) (hirr k) hk
  choose ρf tf hρf htf hEigf using hPF
  -- Only the blocks carrying a nonzero tensor are kept; the others contribute zero to every sum.
  let κ := {k : Fin r₀ // ∃ i, blocks₀ k i ≠ 0}
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hκ {M : Type} [AddCommMonoid M] (f : Fin r₀ → M) :
      ∑ k with ∃ i, blocks₀ k i ≠ 0, f k = ∑ j, f (e j).val :=
    (Finset.sum_subtype _ (by simp) f).trans (e.sum_comp fun x : κ => f x.val).symm
  have hkeep {M : Type} [AddCommMonoid M] (f : Fin r₀ → M)
      (hf : ∀ k, (∀ i, blocks₀ k i = 0) → f k = 0) : ∑ k, f k = ∑ j, f (e j).val := by
    rw [← hκ, Finset.sum_filter_of_ne]
    exact fun k _ hne => by simpa using mt (hf k) hne
  let μ (x : κ) : ℂ := (Real.sqrt (tf x.val x.property) : ℂ)
  have hμpos (x : κ) : 0 < μ x :=
    Complex.zero_lt_real.mpr (Real.sqrt_pos.mpr (htf x.val x.property))
  have hrecover (x : κ) (i : α) : μ x • (μ x)⁻¹ • blocks₀ x.val i = blocks₀ x.val i :=
    smul_inv_smul₀ (hμpos x).ne' _
  refine ⟨Fintype.card κ, fun j => dim₀ (e j).val, fun j => μ (e j),
    fun j i => (μ (e j))⁻¹ • blocks₀ (e j).val i, fun j => V₀ (e j).val,
    fun j => hpos (e j).val, fun j => hμpos (e j), fun j => ?_, fun j => hiso (e j).val,
    fun j l hjl => horth _ _ fun h => hjl (e.injective (Subtype.ext h)), ?_, ?_, ?_, fun i => ?_,
    fun N hN σ => ?_, ?_⟩
  · have : NeZero (dim₀ (e j).val) := ⟨(hpos (e j).val).ne'⟩
    exact isNormalTensor_invSqrt_smul_of_unique_peripheral _ (hirr _) _ _
      (hρf _ (e j).property) (htf _ (e j).property) (hEigf _ (e j).property)
      (hPer _ _ _ _ (hiso _) (hint _) (hirr _) (hρf _ (e j).property) (htf _ (e j).property)
        (hEigf _ (e j).property))
  · intro j i
    rw [hrecover, hint]
  · intro j i
    rw [hrecover, hintStar]
  · intro j i
    rw [hrecover, hcorner]
  · simp_rw [hrecover]
    refine Eq.trans ?_ (hkeep (fun k => V₀ k * blocks₀ k i * (V₀ k)ᴴ) fun k hk => ?_)
    · simp_rw [← hint, Matrix.mul_assoc, ← Matrix.mul_sum, hsum, Matrix.mul_one]
    · rw [hk, Matrix.mul_zero, Matrix.zero_mul]
  · rw [mpv_eq_sum_of_sameMPV_toTensorFromBlocks_one A blocks₀ hSame σ,
      hkeep _ fun k hk => mpv_eq_zero_of_letter_zero (blocks₀ k) hk hN σ,
      mpv_toTensorFromBlocks_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mpv_smul, smul_eq_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hμpos (e j)).ne', one_pow,
      one_mul]
  · have hDim : ∑ k, dim₀ k = D := by
      have h := congrArg Matrix.trace hsum
      simp_rw [Matrix.trace_sum, Matrix.trace_mul_comm (V₀ _), hiso, Matrix.trace_one,
        Fintype.card_fin] at h
      exact_mod_cast h
    rw [← hκ]
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hDim.le

/-- **Sufficient condition for canonical form** (arXiv:1606.00608,
lines 253--255).

This is the positive-length matrix-product-vector consequence of
`exists_normalTensor_blockDecomp_with_isometry_of_hasInvariantProjectorClosure`.
It forgets the ambient isometries and the literal reconstruction. -/
theorem exists_normalTensor_blockDecomp_sameMPV₂Pos_of_hasInvariantProjectorClosure
    (A : MPTensor α (Fin D)) (hClosure : HasInvariantProjectorClosure A)
    (hPer : HasNoPeriodicVectors A) :
    ∃ (r : ℕ) (dim : Fin r → ℕ) (μ : Fin r → ℂ)
      (blocks : (k : Fin r) → MPTensor α (Fin (dim k))),
      SameMPV₂Pos A (toTensorFromBlocks (α := α) (μ := μ) blocks) ∧
      (∀ k, IsNormalTensor (blocks k)) ∧
      (∀ k, μ k ≠ 0) ∧
      (∀ k, 0 < dim k) ∧
      (∑ k, dim k) ≤ D := by
  obtain ⟨r, dim, μ, blocks, -, hdim, hμ, hNormal, -, -, -, -, -, -, hSame,
    hsum⟩ :=
    exists_normalTensor_blockDecomp_with_isometry_of_hasInvariantProjectorClosure
      A hClosure hPer
  exact ⟨r, dim, μ, blocks, hSame, hNormal, fun k => (hμ k).ne', hdim, hsum⟩

end MPSTensor
