/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import QICLean.Algebra.Hermitian.CornerCompression
public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Kraus.Blocking
public import TNLean.MPS.Tensor
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Irreducible.LetterShift
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Basic
import QICLean.Kraus.Transfer

/-!
# Periodicity removal by blocking

The general adjoint-eigenvalue and primitivity lemmas live in
`QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum`. This file specializes them to
`Matrix (Fin D) (Fin D) ℂ` equipped with the Frobenius inner product
(induced by the identity matrix) and to MPS transfer maps, and records the
word-level cyclic projection shift (`evalWord_mul_cyclicProj`).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace MPSTensor

open Matrix Finset Complex

section CyclicProjShift

open scoped Fin.NatCast

/-- **Word-level cyclic shift**: a word $A^w=K_{w_1}\cdots K_{w_\ell}$ of
length $\ell$ moves each cyclic projection back by $\ell$ steps,
$A^wP_k=P_{k-\ell}A^w$.  In particular a word of length $m$ commutes with
every cyclic projection. -/
theorem evalWord_mul_cyclicProj {r n m : ℕ} [NeZero m]
    (K : Fin r → MatrixAlg n) (P : Fin m → MatrixAlg n)
    (hproj : ∀ k, IsOrthogonalProjection (P k))
    (hsum : ∑ k : Fin m, P k = 1)
    (hcyclic : ∀ k : Fin m, Kraus.mapLM (ι := Fin r) (n := Fin n) K (P (k + 1)) = P k) :
    ∀ (w : List (Fin r)) (k : Fin m),
      Kraus.evalWord K w * P k = P (k - (w.length : Fin m)) * Kraus.evalWord K w := by
  have hcyclicLM : ∀ k : Fin m, Kraus.mapLM K (P (k + 1)) = P k := fun k => hcyclic k
  intro w
  induction w with
  | nil =>
    intro k
    simp
  | cons v w ih =>
    intro k
    have hstep : K v * P (k - (w.length : Fin m)) =
        P (k - (w.length : Fin m) - 1) * K v := by
      have := Kraus.kraus_mul_cyclicProj K P hproj hsum hcyclicLM v
        (k - (w.length : Fin m) - 1)
      rwa [sub_add_cancel] at this
    calc Kraus.evalWord K (v :: w) * P k
        = K v * (Kraus.evalWord K w * P k) := by rw [Kraus.evalWord_cons, Matrix.mul_assoc]
      _ = K v * (P (k - (w.length : Fin m)) * Kraus.evalWord K w) := by rw [ih k]
      _ = (K v * P (k - (w.length : Fin m))) * Kraus.evalWord K w := by
          rw [Matrix.mul_assoc]
      _ = P (k - (w.length : Fin m) - 1) * (K v * Kraus.evalWord K w) := by
          rw [hstep, Matrix.mul_assoc]
      _ = P (k - ((v :: w).length : Fin m)) * Kraus.evalWord K (v :: w) := by
          rw [Kraus.evalWord_cons]
          congr 2
          rw [List.length_cons, Nat.cast_add, Nat.cast_one, sub_sub]

end CyclicProjShift

/-!
## Frobenius adjoint of the transfer map

We equip `Matrix (Fin D) (Fin D) ℂ` with the Frobenius inner product coming from
`Matrix.toMatrixInnerProductSpace` with weight matrix `1`.

With this choice, the adjoint of `Kraus.mapLM A` is the transfer map of the
conjugate-transposed Kraus family `i ↦ (A i)ᴴ`.
-/

section TransferAdjoint

variable {α : Type*} [Fintype α] {D : ℕ}

noncomputable section

-- Frobenius norm / inner product from the weight matrix `1`.
local instance : NormedAddCommGroup (Matrix (Fin D) (Fin D) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (n := Fin D) (𝕜 := ℂ) (Fin D) 1
    (Matrix.PosDef.one (n := Fin D) (R := ℂ))

local instance : InnerProductSpace ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  Matrix.toMatrixInnerProductSpace (n := Fin D) (𝕜 := ℂ) (Fin D) 1
    (Matrix.PosDef.one (n := Fin D) (R := ℂ)).posSemidef


end

end TransferAdjoint

/-!
## Main theorem: periodicity removal by blocking

This is the maintained Appendix-A blocking argument. Starting from a
left-canonical / trace-preserving tensor, we pass to the
conjugate-transposed Kraus family, use the adjoint-fixed-point peripheral
closure theorem, then take a common power and transport primitivity back
across the adjoint.
-/

theorem exists_block_isPrimitive_of_TP_of_isIrreducibleFamily
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrrT : Kraus.IsIrreducibleFamily (ι := α) (n := Fin D) A)
    (hDpos : 0 < D) :
    ∃ p : ℕ, 0 < p ∧
      _root_.IsPrimitive
        (Kraus.mapLM (ι := (Fin p → α)) (n := Fin D)
          (Kraus.block A p)) := by
  classical
  -- Work with the conjugate-transposed Kraus family `K i = (A i)ᴴ`.
  let K : MPTensor α (Fin D) := fun i => (A i)ᴴ
  have hTP' : Kraus.IsTP A := hTP
  have h_unitalK : Kraus.IsUnital (ι := α) (n := Fin D) K :=
    Kraus.isUnital_conjTranspose (ι := α) (n := Fin D) (K := A) hTP'
  -- Irreducibility of `Kraus.mapLM K` from tensor-irreducibility of `A`.
  have hIrrK : IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) K) := by
    have hIrrAdj :=
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrrT).traceAdjointMap
        (Kraus.isPositiveMap_mapLM A)
    rw [Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose] at hIrrAdj
    exact hIrrAdj
  -- Root-of-unity peripheral eigenvalues for `Kraus.mapLM K`.
  let E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    Kraus.mapLM (ι := α) (n := Fin D) K
  have hOneE : E 1 = 1 := by
    simpa only [E, Kraus.mapLM_apply] using Kraus.map_one_of_isUnital K h_unitalK
  have hfin : (peripheralEigenvalues E).Finite := peripheralEigenvalues_finite (f := E)
  have hroot : ∀ μ ∈ hfin.toFinset, ∃ q : ℕ, 0 < q ∧ μ ^ q = 1 := by
    intro μ hμ
    exact SchwarzMap.peripheral_isRootOfUnity E (Kraus.isPositiveMap_mapLM K) hOneE
      (Kraus.mapLM_isSchwarzMap K h_unitalK) hIrrK (hfin.mem_toFinset.mp hμ)
  obtain ⟨p, hp_pos, hp_all⟩ :=
    exists_common_power_eq_one_of_finite (s := hfin.toFinset) hroot
  have hper : ∀ μ : ℂ, μ ∈ peripheralEigenvalues E → μ ^ p = 1 := by
    intro μ hμ
    have hμ_fin : μ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hμ
    exact hp_all μ hμ_fin
  -- `1` is a nonzero fixed point of `E` by unitality.
  have hfix_one : E (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    simpa only [E, K, Kraus.transferMap_apply, mul_one, conjTranspose_conjTranspose,
      Kraus.IsUnital] using h_unitalK
  have hone_ne : (1 : Matrix (Fin D) (Fin D) ℂ) ≠ 0 := by
    classical
    let i0 : Fin D := ⟨0, hDpos⟩
    intro h
    have hentry := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M i0 i0) h
    simp [i0] at hentry
  have hprim_pow_adj : peripheralEigenvalues (E ^ p) = {1} :=
    peripheralEigenvalues_pow_eq_singleton (E := E) (p := p) hp_pos hper 1 hfix_one hone_ne
  -- Turn primitivity of the adjoint power into primitivity of `(Kraus.mapLM A)^p`.
  -- We now bring in the Frobenius inner product so that `LinearMap.adjoint` makes sense.
  -- (All the channel/peripheral-spectrum lemmas above are independent of this choice.)
  -- Install the Frobenius inner product instances locally.
  have hM : (1 : Matrix (Fin D) (Fin D) ℂ).PosDef := by
    classical
    simpa only using (Matrix.PosDef.one (n := Fin D) (R := ℂ))
  let : NormedAddCommGroup (Matrix (Fin D) (Fin D) ℂ) :=
    Matrix.toMatrixNormedAddCommGroup (n := Fin D) (𝕜 := ℂ) (Fin D) 1 hM
  let : InnerProductSpace ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    Matrix.toMatrixInnerProductSpace (n := Fin D) (𝕜 := ℂ) (Fin D) 1 hM.posSemidef
  have hE_adj : E = (Kraus.mapLM (ι := α) (n := Fin D) A).adjoint := by
    -- `E = Kraus.mapLM (A†)` and use the lemma.
    simpa only using (Kraus.mapLM_conjTranspose_eq_adjoint (K := A))
  -- Rewrite `E ^ p` as the adjoint of `(Kraus.mapLM A) ^ p`.
  have hpow_adj : E ^ p = ((Kraus.mapLM (ι := α) (n := Fin D) A) ^ p).adjoint := by
    -- First rewrite `E` using `hE_adj`.
    rw [hE_adj]
    -- Reduce to the general identity `(F^p).adjoint = (F.adjoint)^p`.
    have hpow : (((Kraus.mapLM (ι := α) (n := Fin D) A) ^ p).adjoint) =
        ((Kraus.mapLM (ι := α) (n := Fin D) A).adjoint) ^ p := by
      -- `star` on `Module.End` is the adjoint.
      simpa only [LinearMap.star_eq_adjoint] using
        (star_pow (x := Kraus.mapLM (ι := α) (n := Fin D) A) (n := p))
    -- Rearrange to match the goal.
    simpa only using hpow.symm
  have hprim_adj : _root_.IsPrimitive (((Kraus.mapLM A) ^ p).adjoint) := by
    rw [_root_.isPrimitive_iff]
    -- `hprim_pow_adj` is exactly the peripheral eigenvalue statement.
    simpa only [hpow_adj] using hprim_pow_adj
  have hprim_pow : _root_.IsPrimitive ((Kraus.mapLM (ι := α) (n := Fin D) A) ^ p) :=
    -- Use invariance under adjoint.
    (IsPrimitive.adjoint_iff (E := (Kraus.mapLM (ι := α) (n := Fin D) A) ^ p)).1 hprim_adj
  refine ⟨p, hp_pos, ?_⟩
  -- Convert the power into a physical blocking.
  -- `Kraus.mapLM (Kraus.block A p) = (Kraus.mapLM A) ^ p`.
  -- Then use `hprim_pow`.
  simpa only [Kraus.transferMap_block (A := A) (L := p)] using hprim_pow

end MPSTensor
