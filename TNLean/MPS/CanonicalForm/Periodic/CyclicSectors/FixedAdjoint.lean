/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Transfer.Irreducible.DiagonalFixedPoint
import TNLean.MPS.Tensor.DirectSum.InvariantSubspaceDecomp
import TNLean.MPS.Transfer.Irreducible.BlockingInfrastructure
import QICLean.Channel.KrausMap.KrausCornerCompression
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Irreducible.CornerRestriction
import QICLean.Channel.Peripheral.Irreducible.IrreducibleChannel
import QICLean.Channel.Peripheral.Irreducible.LetterShift
import QICLean.Channel.Peripheral.Irreducible.SchwarzCovariance
import QICLean.Channel.Peripheral.Irreducible.SectorPrimitivity
import QICLean.Kraus.Transfer
import TNLean.MPS.Tensor.Defs
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Semigroup.CPClosure
import QICLean.Algebra.Hermitian.CornerCompression

/-!
# Cyclic-sector decompositions from fixed adjoint projections

This file defines the orbit-sum projection builder, proves supported-projection
compression to cyclic sectors (including positive-length MPV preservation), and
derives commuting-projection decompositions from orthogonal projections fixed by
the adjoint transfer map.

## Main declarations

* `orbitSumProjection`
* `exists_compressedTensor_of_supported_projection_with_letter_and_isometry`
* `exists_compressedTensor_of_supported_projection_pos_mpv`
* `commutes_letters_of_adjoint_fixed_projection`
* `exists_blockDecomp_of_adjoint_fixed_projections_with_letter_and_isometry`
* `offDiag_shift_of_adjoint_cyclic_shift`
* `eq_sum_offDiag_of_adjoint_cyclic_shift`
* `offDiag_shift_evalWord_of_adjoint_cyclic_shift`
* `MPSTensor.leftSectorTensor`, `MPSTensor.left_mul_evalWord_leftSectorTensor_of_commutes`: basic
  projection word lemmas for cyclic-sector decompositions.
* `MPSTensor.exists_blockDecomp_of_commuting_projections_with_letter_and_isometry`,
  `MPSTensor.exists_blockDecomp_of_commuting_projections_with_letter`: cyclic-sector decompositions
  from commuting projections.
* `pairwise_mul_zero_of_orthogonalProjection_sum_one`,
  `TNLean.MPS.CanonicalForm.preservesCorner_of_adjoint_fixed_projection`: sector irreducibility:
  projection orthogonality and
  corner preservation.

## References

* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, Appendix A]
* [De las Cuevas–Cirac–Schuch–Pérez-García, arXiv:1708.00029, eq:Aoffdiag]
* [Wolf, *Quantum Channels & Operations*, Chapter 6]
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder

section PeriodicBlockingAndCompression

open Matrix Finset Complex

namespace MPSTensor

/-! ## Orbit-sum projection builder (Lemma 2.4 lift pattern) -/

/-- Orbit sum `R = ∑_{l < m} (T^[l]) Q` used in the cyclic-sector lift. -/
noncomputable def orbitSumProjection {D m : ℕ} (T : MatrixEnd D) (Q : MatrixAlg D) :
    MatrixAlg D :=
  ∑ l : Fin m, (T ^ (l : ℕ)) Q

/-! ## Compression to cyclic sectors -/

variable {α : Type*} [Fintype α] {D : ℕ}

section Compression

/-- Compress a tensor supported on an orthogonal projection to the corresponding sector bond
space.  The compressed tensor has the same sector MPVs and inherits the left-canonical equation.
Moreover, the compression equivalence sends each compressed letter back to the
ambient supported letter.

The theorem also records the compression isomorphism from the compressed matrix
algebra onto the corner subspace.  This isomorphism intertwines the compressed
adjoint transfer map with the ambient adjoint transfer map restricted to the
corner.  The strengthened form returns a rectangular support isometry
V : ℂ^n → ℂ^D with Vᴴ V = 1, V Vᴴ = P, and φ(X) = V X Vᴴ. -/
theorem exists_compressedTensor_of_supported_projection_with_letter_and_isometry
    (A : MPTensor α (Fin D)) (P : MatrixAlg D)
    (hP : IsOrthogonalProjection P)
    (hSupp : ∀ i : α, P * A i * P = A i)
    (hTP : ∑ i : α, (A i)ᴴ * A i = P) :
    ∃ (n : ℕ) (C : MPTensor α (Fin n))
      (φ : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] cornerSubmodule P)
      (V : Matrix (Fin D) (Fin n) ℂ),
      ((n : ℂ) = Matrix.trace P) ∧
      (∑ i : α, (C i)ᴴ * C i = 1) ∧
      (∀ (N : ℕ) (σ : Fin N → α),
        mpv C σ = Matrix.trace (P * Kraus.evalWord A (List.ofFn σ))) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ,
        (φ (Kraus.mapLM (ι := α) (n := Fin n) (fun i => (C i)ᴴ) X)).val =
          Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) ((φ X).val)) ∧
      (∀ X Y : Matrix (Fin n) (Fin n) ℂ,
        (φ (X * Y)).val = (φ X).val * (φ Y).val) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, (φ Xᴴ).val = ((φ X).val)ᴴ) ∧
      (∀ i : α, (φ (C i)).val = A i) ∧
      Vᴴ * V = 1 ∧
      V * Vᴴ = P ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, (φ X).val = V * X * Vᴴ) := by
  obtain ⟨n, C, φ, V, hdim, hCtp, hIntertw, hMul, hStar, hLetter, hCompression,
    hVtV, hVVt, hφV⟩ :=
    Kraus.exists_corner_compression_of_supported_projection A P hP hSupp hTP
  have hPV : P * V = V := by
    rw [← hVVt, Matrix.mul_assoc, hVtV, Matrix.mul_one]
  have hIntertwineLetter : ∀ i : α, A i * V = V * C i := by
    intro i
    calc
      A i * V = (P * A i * P) * V := by rw [hSupp i]
      _ = P * A i * (P * V) := by rw [Matrix.mul_assoc (P * A i) P V]
      _ = P * A i * V := by rw [hPV]
      _ = (V * Vᴴ) * A i * V := by rw [hVVt]
      _ = V * (Vᴴ * A i * V) := by simp only [Matrix.mul_assoc]
      _ = V * C i := by rw [hCompression i]
  have hEvalCompression (w : List α) :
      Kraus.evalWord C w = Vᴴ * Kraus.evalWord A w * V := by
    calc
      Kraus.evalWord C w = 1 * Kraus.evalWord C w := (Matrix.one_mul _).symm
      _ = (Vᴴ * V) * Kraus.evalWord C w := by rw [hVtV]
      _ = Vᴴ * (V * Kraus.evalWord C w) := Matrix.mul_assoc _ _ _
      _ = Vᴴ * (Kraus.evalWord A w * V) := by
        rw [Kraus.evalWord_intertwine A C V hIntertwineLetter w]
      _ = Vᴴ * Kraus.evalWord A w * V := (Matrix.mul_assoc _ _ _).symm
  refine ⟨n, C, φ, V, hdim, hCtp, ?_, ?_, hMul, hStar, hLetter, hVtV, hVVt, hφV⟩
  · intro N σ
    let w := List.ofFn σ
    change Matrix.trace (Kraus.evalWord C w) = Matrix.trace (P * Kraus.evalWord A w)
    rw [hEvalCompression]
    calc
      Matrix.trace (Vᴴ * Kraus.evalWord A w * V) =
          Matrix.trace ((Kraus.evalWord A w * V) * Vᴴ) := by
            rw [Matrix.mul_assoc]
            exact Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Kraus.evalWord A w * P) := by rw [Matrix.mul_assoc, hVVt]
      _ = Matrix.trace (P * Kraus.evalWord A w) := Matrix.trace_mul_comm _ _
  · intro X
    simpa [Kraus.adjointMap, Kraus.transferMap_apply] using hIntertw X

end Compression

section CompressionPositiveMPV

/-- A supported-projection compression preserves MPVs at all positive lengths.

This is the usable replacement for a rectangular `SameMPV` statement:
compression changes the `N = 0` coefficient from `trace 1 = D` to `trace P`,
so exact all-length equality is false in general, but every positive-length MPV
is preserved. -/
theorem exists_compressedTensor_of_supported_projection_pos_mpv
    (A : MPTensor α (Fin D)) (P : MatrixAlg D)
    (hP : IsOrthogonalProjection P)
    (hSupp : ∀ i : α, P * A i * P = A i)
    (hTP : ∑ i : α, (A i)ᴴ * A i = P) :
    ∃ (n : ℕ) (C : MPTensor α (Fin n)),
      ((n : ℂ) = Matrix.trace P) ∧
      (∑ i : α, (C i)ᴴ * C i = 1) ∧
      (∀ {N : ℕ}, 0 < N → ∀ σ : Fin N → α, mpv A σ = mpv C σ) := by
  obtain ⟨dim, C, _φ, _V, hdim, hCtp, hCmpv, _hIntertwine, _hMul, _hStar, _hLetter,
    _hV_iso, _hV_range, _hEmbed⟩ :=
    exists_compressedTensor_of_supported_projection_with_letter_and_isometry A P hP hSupp hTP
  refine ⟨dim, C, hdim, hCtp, ?_⟩
  have hleft : ∀ i : α, P * A i = A i := by
    intro i
    calc
      P * A i = P * (P * A i * P) := by rw [hSupp i]
      _ = (P * P) * A i * P := by simp only [Matrix.mul_assoc]
      _ = P * A i * P := by rw [hP.2]
      _ = A i := by simpa [Matrix.mul_assoc] using hSupp i
  have hword :
      ∀ {w : List α}, w ≠ [] → P * Kraus.evalWord A w = Kraus.evalWord A w := by
    intro w hw
    cases w with
    | nil =>
        cases hw rfl
    | cons i w =>
        calc
          P * Kraus.evalWord A (i :: w) = P * (A i * Kraus.evalWord A w) := by rfl
          _ = (P * A i) * Kraus.evalWord A w := by rw [Matrix.mul_assoc]
          _ = A i * Kraus.evalWord A w := by rw [hleft i]
          _ = Kraus.evalWord A (i :: w) := by rfl
  intro N hN σ
  have hPw : P * Kraus.evalWord A (List.ofFn σ) = Kraus.evalWord A (List.ofFn σ) := by
    apply hword
    exact List.ne_nil_of_length_pos (by simpa only [List.length_ofFn] using hN)
  calc
    mpv A σ = Matrix.trace (Kraus.evalWord A (List.ofFn σ)) := by rfl
    _ = Matrix.trace (P * Kraus.evalWord A (List.ofFn σ)) :=
          congrArg Matrix.trace hPw.symm
    _ = mpv C σ := (hCmpv N σ).symm

end CompressionPositiveMPV

end MPSTensor

end PeriodicBlockingAndCompression

section Basic

/-!
## Basic projection word lemmas for cyclic-sector decompositions

This file contains the projection-word identities used throughout the
cyclic-sector normalization argument.

### Main declarations

* `leftSectorTensor`
* `left_mul_evalWord_leftSectorTensor_of_commutes`

### References

* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, Appendix A]
-/

open Matrix Finset Complex

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

section BasicProjectionWordLemmas

/-- Left-multiply every letter by `P`. -/
noncomputable def leftSectorTensor (P : MatrixAlg D) (A : MPTensor α (Fin D)) : MPTensor α
    (Fin D) :=
  fun i => P * A i

omit [Fintype α] in
lemma left_mul_evalWord_leftSectorTensor_of_commutes
    (P : MatrixAlg D) (A : MPTensor α (Fin D))
    (hPidem : P * P = P)
    (hComm : ∀ i : α, P * A i = A i * P) :
    ∀ w : List α,
      P * Kraus.evalWord (leftSectorTensor P A) w = P * Kraus.evalWord A w := by
  intro w
  induction w with
  | nil =>
      simp only [Kraus.evalWord]
  | cons i w ih =>
      simp only [leftSectorTensor, Kraus.evalWord]
      calc P * (P * A i * Kraus.evalWord (leftSectorTensor P A) w)
          = P * P * A i * Kraus.evalWord (leftSectorTensor P A) w := by
            simp only [Matrix.mul_assoc]
        _ = P * A i * Kraus.evalWord (leftSectorTensor P A) w := by rw [hPidem]
        _ = A i * (P * Kraus.evalWord (leftSectorTensor P A) w) := by
            rw [← Matrix.mul_assoc, hComm i, Matrix.mul_assoc]
        _ = A i * (P * Kraus.evalWord A w) := by rw [ih]
        _ = P * (A i * Kraus.evalWord A w) := by
            rw [← Matrix.mul_assoc, ← hComm i, Matrix.mul_assoc]

end BasicProjectionWordLemmas

end MPSTensor

end Basic

section CommutingProj

/-!
## Cyclic-sector decompositions from commuting projections

This file assembles the per-sector compression theorem into a direct-sum
decomposition when a left-canonical tensor commutes with a family of
orthogonal projections.

### Main declarations

* `exists_blockDecomp_of_commuting_projections_with_letter_and_isometry`
* `exists_blockDecomp_of_commuting_projections_with_letter`

### References

* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, Appendix A]
-/

open Matrix Finset Complex

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

section CommutingProjectionDecomposition

variable {m : ℕ}

/-- If a left-canonical tensor commutes with a family of orthogonal projections summing to `1`,
then it decomposes into compressed sectors whose direct-sum tensor is `SameMPV`-equivalent to the
original tensor. The compression isomorphism also sends each compressed sector
letter to the corresponding ambient corner P_k A_i P_k.

For each sector k, the compression isomorphism φ_k identifies the compressed
matrix algebra with the corner of P_k. Its intertwining identity identifies
the compressed adjoint transfer map with the sector adjoint transfer map on
that corner, so irreducibility and primitivity are preserved across the
compression. -/
theorem exists_blockDecomp_of_commuting_projections_with_letter_and_isometry
    (A : MPTensor α (Fin D))
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1)
    (hComm : ∀ k : Fin m, ∀ i : α, P k * A i = A i * P k) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor α (Fin (dim k)))
      (φ : (k : Fin m) →
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k))
      (V : (k : Fin m) → Matrix (Fin D) (Fin (dim k)) ℂ),
      (∀ k, ∑ i : α, (blocks k i)ᴴ * blocks k i = 1) ∧
      SameMPV A (toTensorFromBlocks (α := α) (μ := fun _ : Fin m => (1 : ℂ)) blocks) ∧
      (∀ k (N : ℕ) (σ : Fin N → α),
        mpv (blocks k) σ = (P k * Kraus.evalWord A (List.ofFn σ)).trace) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (Kraus.mapLM (ι := α) (n := Fin (dim k))
            (fun i => (blocks k i)ᴴ) X)).val =
          Kraus.mapLM (ι := α) (n := Fin D)
            (fun i => (P k * A i)ᴴ) ((φ k X).val)) ∧
      (∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (X * Y)).val = (φ k X).val * (φ k Y).val) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k Xᴴ).val = ((φ k X).val)ᴴ) ∧
      (∀ k (i : α), (φ k (blocks k i)).val = P k * A i * P k) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧
      (∀ k, V k * (V k)ᴴ = P k) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k X).val = V k * X * (V k)ᴴ) := by
  -- For each k, sector tensor P_k * A_i is P_k-supported
  have hSectorSupp : ∀ k i, P k * (P k * A i) * P k = P k * A i := by
    intro k i
    rw [← Matrix.mul_assoc (P k) (P k) _, (hPproj k).2,
      hComm k i, Matrix.mul_assoc, (hPproj k).2]
  -- TP condition for each sector
  have hSectorTP : ∀ k, ∑ i : α, (P k * A i)ᴴ * (P k * A i) = P k := by
    intro k
    have hterm : ∀ i, (P k * A i)ᴴ * (P k * A i) = (A i)ᴴ * A i * P k := by
      intro i
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P k)ᴴ (P k) (A i), (hPproj k).1.eq, (hPproj k).2]
      rw [hComm k i, ← Matrix.mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, hLeft, Matrix.one_mul]
  -- Apply compression to each sector
  choose dim blocks φ V hDim hTPblocks hMPVblocks hIntertwine hMul hStar hLetterRaw
    hV_iso hV_range hEmbed using fun k =>
    exists_compressedTensor_of_supported_projection_with_letter_and_isometry
      (fun i => P k * A i) (P k) (hPproj k) (hSectorSupp k) (hSectorTP k)
  -- Per-sector trace relation: mpv(blocks k) σ = tr(P_k · Kraus.evalWord A σ)
  have hSectorTrace : ∀ k (N : ℕ) (σ : Fin N → α),
      mpv (blocks k) σ = (P k * Kraus.evalWord A (List.ofFn σ)).trace := by
    intro k N σ
    rw [hMPVblocks k N σ]
    congr 1
    exact left_mul_evalWord_leftSectorTensor_of_commutes (P k) A (hPproj k).2 (hComm k) _
  have hLetter : ∀ k (i : α), (φ k (blocks k i)).val = P k * A i * P k := by
    intro k i
    calc
      (φ k (blocks k i)).val = P k * A i := hLetterRaw k i
      _ = P k * A i * P k := by
          calc
            P k * A i = A i * P k := hComm k i
            _ = A i * (P k * P k) := by rw [(hPproj k).2]
            _ = (A i * P k) * P k := by rw [Matrix.mul_assoc]
            _ = (P k * A i) * P k := by rw [← hComm k i]
  refine ⟨dim, blocks, φ, V, hTPblocks, ?_, hSectorTrace, hIntertwine, hMul, hStar,
    hLetter, hV_iso, hV_range, hEmbed⟩
  -- SameMPV follows from summing per-sector traces over the projection partition
  intro N σ
  rw [mpv_toTensorFromBlocks_eq_sum]; simp only [one_pow, one_smul]
  simp only [mpv, coeff]
  conv_lhs => rw [show Kraus.evalWord A (List.ofFn σ) = 1 * Kraus.evalWord A (List.ofFn σ) from by
    rw [Matrix.one_mul]]
  rw [show (1 : MatrixAlg D) = ∑ k : Fin m, P k from hPsum.symm]
  rw [Finset.sum_mul, Matrix.trace_sum]
  congr 1; ext k
  exact (hSectorTrace k N σ).symm

/-- If a left-canonical tensor commutes with a family of orthogonal projections summing to `1`,
then it decomposes into compressed sectors whose direct-sum tensor is `SameMPV`-equivalent to the
original tensor. The compression isomorphism also sends each compressed sector
letter to the corresponding ambient corner P_k A_i P_k.

This is the projection of
`exists_blockDecomp_of_commuting_projections_with_letter_and_isometry` that forgets
the support isometries. -/
theorem exists_blockDecomp_of_commuting_projections_with_letter
    (A : MPTensor α (Fin D))
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1)
    (hComm : ∀ k : Fin m, ∀ i : α, P k * A i = A i * P k) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor α (Fin (dim k)))
      (φ : (k : Fin m) →
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)),
      (∀ k, ∑ i : α, (blocks k i)ᴴ * blocks k i = 1) ∧
      SameMPV A (toTensorFromBlocks (α := α) (μ := fun _ : Fin m => (1 : ℂ)) blocks) ∧
      (∀ k (N : ℕ) (σ : Fin N → α),
        mpv (blocks k) σ = (P k * Kraus.evalWord A (List.ofFn σ)).trace) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (Kraus.mapLM (ι := α) (n := Fin (dim k))
            (fun i => (blocks k i)ᴴ) X)).val =
          Kraus.mapLM (ι := α) (n := Fin D)
            (fun i => (P k * A i)ᴴ) ((φ k X).val)) ∧
      (∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (X * Y)).val = (φ k X).val * (φ k Y).val) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k Xᴴ).val = ((φ k X).val)ᴴ) ∧
      (∀ k (i : α), (φ k (blocks k i)).val = P k * A i * P k) := by
  obtain ⟨dim, blocks, φ, _V, hTPblocks, hMPV, hSectorTrace, hIntertwine, hMul,
    hStar, hLetter, _hV_iso, _hV_range, _hEmbed⟩ :=
    exists_blockDecomp_of_commuting_projections_with_letter_and_isometry
      A P hPproj hPsum hLeft hComm
  exact ⟨dim, blocks, φ, hTPblocks, hMPV, hSectorTrace, hIntertwine, hMul, hStar,
    hLetter⟩

end CommutingProjectionDecomposition

end MPSTensor

end CommutingProj

section FixedAdjoint

open Matrix Finset Complex

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

section FixedAdjointProjection

/-- A fixed orthogonal projection for the adjoint blocked map commutes with every Kraus operator
of the blocked tensor. -/
theorem commutes_letters_of_adjoint_fixed_projection
    (A : MPTensor α (Fin D))
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1)
    {P : MatrixAlg D} (hP : IsOrthogonalProjection P)
    (hFix : Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) P = P) :
    ∀ i : α, P * A i = A i * P := by
  let K : α → MatrixAlg D := fun i => (A i)ᴴ
  have hTPK : Kraus.IsTP A := hLeft
  have hUnitalK : Kraus.IsUnital (ι := α) (n := Fin D) K :=
    Kraus.isUnital_conjTranspose (ι := α) (n := Fin D) (K := A) hTPK
  have hKFix : Kraus.map K P = P := by
    simpa [K, Kraus.map, Kraus.transferMap_apply] using hFix
  have hEq : Kraus.map K (Pᴴ * P) = (Kraus.map K P)ᴴ * Kraus.map K P := by
    calc
      Kraus.map K (Pᴴ * P) = Kraus.map K P := by
        simp only [hP.1.eq, hP.2]
      _ = P := hKFix
      _ = Pᴴ * P := by
        simp only [hP.1.eq, hP.2]
      _ = (Kraus.map K P)ᴴ * Kraus.map K P := by
        rw [hKFix]
  intro i
  have hComm := Kraus.kraus_commute_of_ks_equality (K := K) hUnitalK P hEq i
  rw [hKFix] at hComm
  simpa [K] using hComm

/-- Adjoint-fixed projections give compressed blocks, corner-letter identities, and support
isometries realizing the compression maps. -/
theorem exists_blockDecomp_of_adjoint_fixed_projections_with_letter_and_isometry
    {m : ℕ}
    (A : MPTensor α (Fin D))
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1)
    (hFix : ∀ k : Fin m,
      Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P k) = P k) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor α (Fin (dim k)))
      (φ : (k : Fin m) →
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k))
      (V : (k : Fin m) → Matrix (Fin D) (Fin (dim k)) ℂ),
      (∀ k, ∑ i : α, (blocks k i)ᴴ * blocks k i = 1) ∧
      SameMPV A (toTensorFromBlocks (α := α) (μ := fun _ : Fin m => (1 : ℂ)) blocks) ∧
      (∀ k (N : ℕ) (σ : Fin N → α),
        mpv (blocks k) σ = (P k * Kraus.evalWord A (List.ofFn σ)).trace) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (Kraus.mapLM (ι := α) (n := Fin (dim k))
            (fun i => (blocks k i)ᴴ) X)).val =
          Kraus.mapLM (ι := α) (n := Fin D)
            (fun i => (P k * A i)ᴴ) ((φ k X).val)) ∧
      (∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (X * Y)).val = (φ k X).val * (φ k Y).val) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k Xᴴ).val = ((φ k X).val)ᴴ) ∧
      (∀ k (i : α), (φ k (blocks k i)).val = P k * A i * P k) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧
      (∀ k, V k * (V k)ᴴ = P k) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k X).val = V k * X * (V k)ᴴ) := by
  have hComm : ∀ k : Fin m, ∀ i : α, P k * A i = A i * P k := by
    intro k i
    exact commutes_letters_of_adjoint_fixed_projection
        (A := A) hLeft (hP := hPproj k) (hFix := hFix k) i
  exact exists_blockDecomp_of_commuting_projections_with_letter_and_isometry
    A P hPproj hPsum hLeft hComm

end FixedAdjointProjection

section CyclicShiftOffDiagonal

/-!
## Off-diagonal grading from the adjoint cyclic shift

For a family of orthogonal projections `P : Fin m → M_D(ℂ)` summing to `1` and
shifted by the adjoint transfer map, `𝓔^*(P_{k+1}) = P_k`, the Kraus operators
`A_i` carry index `k` to index `k+1`:
`P_{k+1} · A_i = A_i · P_k`.  Summing over the orthogonal grading then gives the
off-diagonal reconstruction `A_i = ∑_u P_{u+1} · A_i · P_u`.  This is the
single-site off-diagonal decomposition of a periodic block in arXiv:1708.00029,
eq:Aoffdiag, in inverse-indexed form: the compressed-to-global bridge that the
cyclic transport step contracts.
-/

variable {m : ℕ}

/-- **Single-site off-diagonal grading from the adjoint cyclic shift.**

If the orthogonal projections `P` are shifted by the adjoint transfer map,
`𝓔^*(P_{k+1}) = P_k`, then each Kraus operator carries index `k` to `k+1`:
`P_{k+1} · A_i = A_i · P_k`.  This is the single-site analogue of the
fixed-projection commutation `commutes_letters_of_adjoint_fixed_projection`;
see arXiv:1708.00029, eq:Aoffdiag, in inverse-indexed form.

The companion statement `kraus_mul_cyclicProj` in
`TNLean/Channel/Peripheral/CyclicDecomposition/LetterShift.lean` derives the
same shift for the direct orientation from the resolution of the identity
$\sum_kP_k=1$ instead of the unitality used here; the two hypothesis sets
are incomparable, so the two statements coexist. -/
theorem offDiag_shift_of_adjoint_cyclic_shift [NeZero m]
    (A : MPTensor α (Fin D))
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1)
    {P : Fin m → MatrixAlg D}
    (hPproj : ∀ k, IsOrthogonalProjection (P k))
    (hShift : ∀ k, Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k)
    (k : Fin m) (i : α) :
    P (k + 1) * A i = A i * P k := by
  let K : α → MatrixAlg D := fun i => (A i)ᴴ
  have hTPK : Kraus.IsTP A := hLeft
  have hUnitalK : Kraus.IsUnital (ι := α) (n := Fin D) K :=
    Kraus.isUnital_conjTranspose (ι := α) (n := Fin D) (K := A) hTPK
  -- The adjoint transfer map agrees with the Kraus map of `K = Aᴴ`.
  have hKshift : Kraus.map K (P (k + 1)) = P k := by
    simpa [K, Kraus.map, Kraus.transferMap_apply] using hShift k
  -- `P (k + 1)` is fixed by `Xᴴ * X = X`, and `𝓔^*(P (k + 1)) = P k` is itself a
  -- projection, so the Kadison–Schwarz gap vanishes at `P (k + 1)`.
  have hEq : Kraus.map K ((P (k + 1))ᴴ * P (k + 1)) =
      (Kraus.map K (P (k + 1)))ᴴ * Kraus.map K (P (k + 1)) := by
    calc
      Kraus.map K ((P (k + 1))ᴴ * P (k + 1)) = Kraus.map K (P (k + 1)) := by
        simp only [(hPproj (k + 1)).1.eq, (hPproj (k + 1)).2]
      _ = P k := hKshift
      _ = (P k)ᴴ * P k := by
        simp only [(hPproj k).1.eq, (hPproj k).2]
      _ = (Kraus.map K (P (k + 1)))ᴴ * Kraus.map K (P (k + 1)) := by
        rw [hKshift]
  have hComm :=
    Kraus.kraus_commute_of_ks_equality (K := K) hUnitalK (P (k + 1)) hEq i
  -- `kraus_commute_of_ks_equality` yields `P (k+1) * (Aᵢ)ᴴ ᴴ = (Aᵢ)ᴴ ᴴ * 𝓔^*(P (k+1))`.
  rw [hKshift] at hComm
  simpa [K] using hComm

/-- **Off-diagonal reconstruction** `A_i = ∑_u P_{u+1} · A_i · P_u`.

With the projections summing to `1` and shifted by the adjoint transfer map, the
identity is graded into its single-site off-diagonal pieces.  See
arXiv:1708.00029, eq:Aoffdiag. -/
theorem eq_sum_offDiag_of_adjoint_cyclic_shift [NeZero m]
    (A : MPTensor α (Fin D))
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1)
    {P : Fin m → MatrixAlg D}
    (hPproj : ∀ k, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hShift : ∀ k, Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k)
    (i : α) :
    A i = ∑ u : Fin m, P (u + 1) * A i * P u := by
  have hShiftLetter := offDiag_shift_of_adjoint_cyclic_shift A hLeft hPproj hShift
  calc
    A i = A i * ∑ u : Fin m, P u := by rw [hPsum, Matrix.mul_one]
    _ = ∑ u : Fin m, A i * P u := by rw [Finset.mul_sum]
    -- Each summand carries index `u` to `u + 1` via the cyclic shift, and the
    -- right projector is recovered by idempotence: `P_{u+1}·Aᵢ·P_u = Aᵢ·P_u`.
    _ = ∑ u : Fin m, P (u + 1) * A i * P u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hShiftLetter u i, Matrix.mul_assoc, (hPproj u).2]

/-- **Telescoped off-diagonal shift across a word.**

The single-site grading `offDiag_shift_of_adjoint_cyclic_shift` accumulates one
step per letter: evaluating a word of length `ℓ` carries index `k` to
`k + ℓ·1` in `Fin m`.  This is the form contracted by the cyclic-transport step
of arXiv:1708.00029 (eq:Aoffdiag iterated across a block): for a length-`m`
word `ℓ·1 = 0`, recovering the same-index blocked commutation
`commutes_letters_of_adjoint_fixed_projection` for `Kraus.block A m`. -/
theorem offDiag_shift_evalWord_of_adjoint_cyclic_shift [NeZero m]
    (A : MPTensor α (Fin D))
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1)
    {P : Fin m → MatrixAlg D}
    (hPproj : ∀ k, IsOrthogonalProjection (P k))
    (hShift : ∀ k, Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k)
    (k : Fin m) (w : List α) :
    P (k + w.length • (1 : Fin m)) * Kraus.evalWord A w = Kraus.evalWord A w * P k := by
  induction w generalizing k with
  | nil => simp
  | cons a w ih =>
    have hShiftLetter := offDiag_shift_of_adjoint_cyclic_shift A hLeft hPproj hShift
    rw [Kraus.evalWord_cons, List.length_cons, add_smul, one_smul, ← add_assoc,
      ← Matrix.mul_assoc, hShiftLetter (k + w.length • (1 : Fin m)) a,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

end CyclicShiftOffDiagonal

end MPSTensor

end FixedAdjoint

section ProjectionOrtho

/-!
## Sector irreducibility: projection orthogonality and corner preservation

This file contains the general linear-algebra input for the
sector-irreducibility development. It proves pairwise orthogonality for
orthogonal projections summing to `1`, and it shows that an adjoint-fixed
orthogonal projection for a trace-preserving tensor yields an invariant corner
algebra.

### Main statements

* `pairwise_mul_zero_of_orthogonalProjection_sum_one` — orthogonal projections
  summing to `1` are pairwise orthogonal.
* `TNLean.MPS.CanonicalForm.preservesCorner_of_adjoint_fixed_projection` — an adjoint-fixed
  orthogonal
  projection yields a preserved corner algebra.

### Tags

matrix product states, orthogonal projections, invariant corners
-/

open Matrix Finset Complex

/-! ### Orthogonal-projection pairwise orthogonality -/

variable {D m : ℕ}

/-! ### Corner preservation from adjoint fixed projections -/

variable {α : Type*} [Fintype α]

/-- If an orthogonal projection `P` is fixed by the adjoint transfer map
`T†(·) = ∑ᵢ Aᵢ† · Aᵢ` of a TP tensor, then `T†` preserves the corner
algebra `P · M_D(ℂ) · P`.

The proof derives `[P, Aᵢ] = 0` from
`MPSTensor.commutes_letters_of_adjoint_fixed_projection`, then threads the
idempotent relation `P² = P` through the corner sandwich. -/
theorem TNLean.MPS.CanonicalForm.preservesCorner_of_adjoint_fixed_projection
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    {P : MatrixAlg D}
    (hP : IsOrthogonalProjection P)
    (hFix : Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) P = P) :
    PreservesCorner P (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) := by
  have hComm : ∀ i : α, P * A i = A i * P :=
    MPSTensor.commutes_letters_of_adjoint_fixed_projection (A := A) hTP (hP := hP) hFix
  have hCommAdj : ∀ i : α, P * (A i)ᴴ = (A i)ᴴ * P := by
    intro i
    have h := congrArg Matrix.conjTranspose (hComm i)
    simpa [Matrix.conjTranspose_mul, hP.1.eq] using h.symm
  intro X
  simp only [Kraus.transferMap_apply, Finset.mul_sum, Finset.sum_mul,
    Matrix.conjTranspose_conjTranspose]
  refine Finset.sum_congr rfl ?_
  intro i _
  calc
    P * ((A i)ᴴ * (P * X * P) * A i) * P
        = (P * (A i)ᴴ) * (P * X * P) * (A i * P) := by
            simp only [Matrix.mul_assoc]
    _ = ((A i)ᴴ * P) * (P * X * P) * (P * A i) := by
          rw [hCommAdj i, ← hComm i]
    _ = (A i)ᴴ * ((P * P) * X * P) * (P * A i) := by
          simp only [Matrix.mul_assoc]
    _ = (A i)ᴴ * (P * X * P) * (P * A i) := by
          simp only [Matrix.mul_assoc, hP.2]
    _ = (A i)ᴴ * (P * X * P) * A i := by
          calc
            (A i)ᴴ * (P * X * P) * (P * A i)
                = (A i)ᴴ * ((P * X * P) * P) * A i := by
                    simp only [Matrix.mul_assoc]
            _ = (A i)ᴴ * (P * X * P) * A i := by
                    simp only [Matrix.mul_assoc, hP.2]

end ProjectionOrtho
