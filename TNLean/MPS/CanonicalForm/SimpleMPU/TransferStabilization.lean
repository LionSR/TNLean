/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.PerronFrobenius.MatrixStabilization
public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import TNLean.MPS.Transfer.Scaling
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Channel.KrausMap.KrausMap

/-!
# Stabilization of the normalized MPU transfer matrix

The exact characteristic polynomial of the normalized transfer matrix is
`X ^ (D * D - 1) * (X - 1)`. Cayley--Hamilton therefore makes its
`(D * D - 1)`-st and `D * D`-th powers equal. The stabilized power is an
idempotent of trace one, hence a rank-one projector with normalized left and
right fixed witnesses.

## Main definitions

* `MPOTensor.IsMPU.normalizedTransferStabilization` gives stabilized rank-one
  data at exponent `max (D * D - 1) 1` for every positive bond dimension.

## Main results

* `MPOTensor.IsMPU.exists_normalized_transfer_stabilizes_to_rank_one` gives
  the source-shaped bounded stabilization theorem.
* `MPOTensor.IsMPU.normalized_transfer_power_eq_vecMulVec_of_reduced_cfii`
  identifies the stabilized power with the fixed pair supplied by chosen
  reduced canonical-form-II data.
* `MPOTensor.IsMPU.normalized_transfer_matrix_eq_one_fin_one` proves that the
  one-dimensional normalized transfer matrix is the identity.
* `MPOTensor.IsMPUCanonicalFormII.normalized_transfer_power_eq_vecMulVec` and
  `MPOTensor.IsMPUCanonicalFormII.vecMul_one_vec_transferMatrix` state the two
  equations of `Erightleft` for the ambient matrix the convention records, as a
  single power identity at the exponent `max (D * D - 1) 1` valid in every bond
  dimension.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, "Matrix Product Unitaries: Structure,
  Symmetries, and Topological Invariants", lines 397--409.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Polynomial

namespace MPOTensor

/-! ### Normalized MPU transfer stabilization -/

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- In bond dimension one, the normalized transfer matrix of an MPU is the identity.

Source: arXiv:1703.09188, lines 397--409, specialized to `D = 1`. -/
theorem IsMPU.normalized_transfer_matrix_eq_one_fin_one
    [Nonempty α] {U : MPTensor (α × α) (Fin 1)} (hU : IsMPU U) :
    transferMatrix (Kraus.mapLM (normalizedFlattening U)) = 1 := by
  let E := transferMatrix (Kraus.mapLM (normalizedFlattening U))
  have hchar : E.charpoly = X ^ (Fintype.card (Fin 1 × Fin 1) - 1) * (X - 1) := by
    simpa [E, Fintype.card_prod, Fintype.card_fin] using hU.normalizedFlattening_charpoly
  have hpow :=
    Matrix.pow_card_eq_pow_pred_of_charpoly_eq_X_pow_pred_mul_X_sub_one E hchar
  have hE : E = 1 := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hpow
  simpa [E] using hE

/-- For an MPU of any positive bond dimension `D`, the normalized transfer matrix
stabilizes at the explicit positive exponent `J = max (D * D - 1) 1`. Its stabilized
value is `|ρ)(Φ|`, with normalized left and right fixed witnesses, and every
power at least `J` has the same value.

Cayley--Hamilton applied to
`χ_E(X) = X^(D²-1)(X-1)` eliminates precisely the zero-primary component; no
ambient normality or diagonalizability is asserted.

Source: arXiv:1703.09188, lines 397--409. -/
noncomputable def IsMPU.normalizedTransferStabilization
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    Matrix.StabilizedRankOneData
      (transferMatrix (Kraus.mapLM (normalizedFlattening U))) (max (D * D - 1) 1) := by
  let E := transferMatrix (Kraus.mapLM (normalizedFlattening U))
  have ⟨hstep, htrace⟩ :
      E ^ (max (D * D - 1) 1 + 1) = E ^ max (D * D - 1) 1 ∧
        Matrix.trace (E ^ max (D * D - 1) 1) = 1 := by
    rcases lt_or_ge 1 D with hD | hD
    · have hDD : 4 ≤ D * D :=
        Nat.mul_le_mul (by omega : 2 ≤ D) (by omega : 2 ≤ D)
      have hmax : max (D * D - 1) 1 = D * D - 1 := max_eq_left (by omega)
      have hchar : E.charpoly = X ^ (Fintype.card (Fin D × Fin D) - 1) * (X - 1) := by
        simpa [E, Fintype.card_prod, Fintype.card_fin] using hU.normalizedFlattening_charpoly
      have hpow :=
        Matrix.pow_card_eq_pow_pred_of_charpoly_eq_X_pow_pred_mul_X_sub_one E hchar
      refine ⟨?_, hU.trace_transferMatrix_normalizedFlattening_pow_eq_one (by omega)⟩
      rw [hmax]
      simpa [Fintype.card_prod, Fintype.card_fin,
        Nat.sub_add_cancel (by omega : 1 ≤ D * D)] using hpow
    · obtain rfl : D = 1 := le_antisymm hD (NeZero.pos D)
      have hE : E = 1 := hU.normalized_transfer_matrix_eq_one_fin_one
      simp [hE]
  exact Matrix.StabilizedRankOneData.of_power_succ_eq (max (D * D - 1) 1) (max (D * D - 1) 1)
    (by omega) le_rfl hstep htrace

/-- Source-shaped unbundled form of normalized transfer stabilization:
there are normalized left/right fixed witnesses and a positive
`J ≤ D * D - 1` such that `E^J = |ρ)(Φ|` and all later powers equal this
rank-one projector.

The proof removes the zero-primary component by Cayley--Hamilton; it does not
infer ambient normality from bare `IsMPU`.

Source: arXiv:1703.09188, lines 397--409. -/
theorem IsMPU.exists_normalized_transfer_stabilizes_to_rank_one
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (hD : 1 < D) :
    ∃ J : ℕ, 0 < J ∧ J ≤ D * D - 1 ∧
      ∃ ρ Φ : Fin D × Fin D → ℂ,
        Φ ⬝ᵥ ρ = 1 ∧
        transferMatrix (Kraus.mapLM (normalizedFlattening U)) *ᵥ ρ = ρ ∧
        Matrix.vecMul Φ
          (transferMatrix (Kraus.mapLM (normalizedFlattening U))) = Φ ∧
        transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ J =
          Matrix.vecMulVec ρ Φ ∧
        ∀ k, J ≤ k →
          transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ k =
            transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ J := by
  let data := hU.normalizedTransferStabilization
  have hDD : 4 ≤ D * D := Nat.mul_le_mul (by omega : 2 ≤ D) (by omega : 2 ≤ D)
  have hle : data.exponent ≤ D * D - 1 := by
    have := data.exponent_le
    omega
  refine ⟨data.exponent, data.exponent_pos, hle,
    data.right, data.left, ?_, data.right_fixed, data.left_fixed,
    data.power_eq, data.stable⟩
  rw [dotProduct_comm]
  exact data.pairing_eq_one

/-- A chosen reduced canonical-form-II representative supplies the positive
right fixed matrix and identity left fixed vector that factor the exact stabilized
normalized transfer power.

The unique block and the equation transporting its normalized diagonal fixed
matrix into the ambient bond space are retained explicitly in the conclusion.
The ambient matrix is positive definite, but is not asserted to be diagonal.

**Scope restriction (full support):** This is the reduced-representative
route in arXiv:1703.09188, equation `Erightleft` (lines 269--280) and lines
397--405. See `docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem IsMPU.normalized_transfer_power_eq_vecMulVec_of_reduced_cfii
    [Nonempty α] [NeZero D] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (hD : 1 < D)
    (cfii : MPSTensor.CanonicalFormIIData (normalizedFlattening U))
    (hfull : ∑ k, cfii.toCanonicalFormData.dim k = D) :
    ∃ (k : Fin cfii.r)
      (Λ : Matrix (Fin (cfii.dim k)) (Fin (cfii.dim k)) ℂ)
      (ρ : Matrix (Fin D) (Fin D) ℂ),
      (∀ l : Fin cfii.r, l = k) ∧
      Λ.PosDef ∧ Λ.IsDiag ∧ Matrix.trace Λ = 1 ∧
      Kraus.mapLM (cfii.blocks k) Λ = Λ ∧
      ρ = cfii.ambientBlockInclusion k * Λ *
        (cfii.ambientBlockInclusion k)ᴴ ∧
      ρ.PosDef ∧ Matrix.trace ρ = 1 ∧
      Kraus.mapLM (normalizedFlattening U) ρ = ρ ∧
      Matrix.vecMul (1 : Matrix (Fin D) (Fin D) ℂ).vec
        (transferMatrix (Kraus.mapLM (normalizedFlattening U))) =
          (1 : Matrix (Fin D) (Fin D) ℂ).vec ∧
      transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ (D * D - 1) =
        Matrix.vecMulVec ρ.vec (1 : Matrix (Fin D) (Fin D) ℂ).vec := by
  classical
  let base := cfii.toCanonicalFormData
  have htrace (N : ℕ) (hN : 1 < N) :
      Matrix.trace (transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ N) = 1 :=
    hU.trace_transferMatrix_normalizedFlattening_pow_eq_one hN
  have hr : base.r = 1 := base.r_eq_one_of_shifted_transfer_trace htrace
  let k : Fin base.r := ⟨0, by omega⟩
  obtain ⟨Λ₀, hΛ₀, hΛ₀diag, hΛ₀fix⟩ := cfii.blocks_fixed_point k
  have : Nonempty (Fin (cfii.dim k)) := Fin.pos_iff_nonempty.mp (cfii.dim_pos k)
  let Λ := (Matrix.trace Λ₀)⁻¹ • Λ₀
  have hΛ : Λ.PosDef := hΛ₀.smul (inv_pos.mpr hΛ₀.trace_pos)
  have hΛtrace : Matrix.trace Λ = 1 := by
    simp [Λ, Matrix.trace_smul, hΛ₀.trace_pos.ne']
  have hΛfix : Kraus.mapLM (cfii.blocks k) Λ = Λ := by
    simp only [Λ, map_smul, hΛ₀fix]
  have hweight : cfii.weights k * starRingEnd ℂ (cfii.weights k) = 1 :=
    base.transferEigenvalue_eq_one htrace k
  -- The inclusion `V` of the unique block is unitary and intertwines the two tensors.
  let V := base.ambientBlockInclusion k
  have hV : Vᴴ * V = 1 := base.ambientBlockInclusion_conjTranspose_mul_self k
  have hV' : V * Vᴴ = 1 := base.ambientBlockInclusion_mul_conjTranspose_eq_one hr hfull k
  have hρtrace : Matrix.trace (V * Λ * Vᴴ) = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, hΛtrace]
  have hρfix : Kraus.mapLM (normalizedFlattening U) (V * Λ * Vᴴ) = V * Λ * Vᴴ := by
    rw [MPSTensor.transferMap_conj_of_intertwine (normalizedFlattening U)
      (fun i => cfii.weights k • cfii.blocks k i) V (base.mul_ambientBlockInclusion k) Λ,
      MPSTensor.transferMap_smul, hΛfix, hweight, one_smul]
  have hA (i) : normalizedFlattening U i = V * (cfii.weights k • cfii.blocks k i) * Vᴴ := by
    rw [← base.mul_ambientBlockInclusion k, Matrix.mul_assoc, hV', Matrix.mul_one]
  have hAleft : MPTensor.IsLeftCanonical (normalizedFlattening U) := by
    have h (i) : (normalizedFlattening U i)ᴴ * normalizedFlattening U i =
        V * ((cfii.blocks k i)ᴴ * cfii.blocks k i) * Vᴴ := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
      rw [← starRingEnd_apply, hweight, one_smul]
    change ∑ i, (normalizedFlattening U i)ᴴ * normalizedFlattening U i = 1
    rw [Finset.sum_congr rfl fun i _ => h i, ← Matrix.sum_mul, ← Matrix.mul_sum,
      cfii.blocks_left_canonical k, Matrix.mul_one, hV']
  have hleft := vecMul_vec_one_transferMatrix_eq_of_trace_preserving _
    (Kraus.isTracePreservingMap_mapLM_of_isTP (normalizedFlattening U) hAleft)
  have hpower := hU.normalizedTransferStabilization.power_eq_vec_mul_vec_of_fixed
    (V * Λ * Vᴴ).vec (1 : Matrix (Fin D) (Fin D) ℂ).vec
    (by rw [Matrix.vec_one_dotProduct_vec_eq_trace, hρtrace])
    (by rw [transferMatrix_mulVec_eq, hρfix]) hleft
  have hmax : max (D * D - 1) 1 = D * D - 1 := max_eq_left (by
    have := Nat.mul_le_mul hD hD
    omega)
  change transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ max (D * D - 1) 1 = _ at hpower
  rw [hmax] at hpower
  exact ⟨k, Λ, _, fun l => (Fin.subsingleton_iff_le_one.mpr (hr : cfii.r = 1).le).elim l k,
    hΛ, hΛ₀diag.smul _, hΛtrace, hΛfix, rfl,
    hΛ.mul_mul_conjTranspose_of_mul_conjTranspose_eq_one V hV', hρtrace, hρfix, hleft, hpower⟩

/-- Every power of the transfer matrix fixes the vectorization of a fixed point
of the underlying map. -/
private theorem transferMatrix_pow_mulVec_vec_of_fixed {D : ℕ}
    (T : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hfix : T ρ = ρ) (n : ℕ) :
    transferMatrix T ^ n *ᵥ ρ.vec = ρ.vec := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, transferMatrix_mulVec_eq, hfix, ih]

namespace IsMPUCanonicalFormII

variable {U : MPTensor (α × α) (Fin D)}

/-- The vectorized identity is a left fixed vector of the normalized transfer
matrix of an MPU in canonical form II: this is `(Φ|E = (Φ|`.

Source: arXiv:1703.09188, equation `Erightleft`, lines 269--281. -/
theorem vecMul_one_vec_transferMatrix (hU : IsMPUCanonicalFormII U) :
    Matrix.vecMul (1 : Matrix (Fin D) (Fin D) ℂ).vec
        (transferMatrix (Kraus.mapLM (normalizedFlattening U))) =
      (1 : Matrix (Fin D) (Fin D) ℂ).vec := by
  have := hU.neZero_bond
  have := hU.nonempty_phys
  rcases lt_or_ge 1 D with hD | hD
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΦ, -⟩ :=
      hU.isMPU.normalized_transfer_power_eq_vecMulVec_of_reduced_cfii hD hU.cfii
        hU.fullSupport_eq
    exact hΦ
  · obtain rfl : D = 1 := le_antisymm hD (NeZero.pos D)
    rw [hU.isMPU.normalized_transfer_matrix_eq_one_fin_one, Matrix.vecMul_one]

/-- The ambient right fixed matrix recorded by the canonical-form-II convention
is exactly the stabilized value of the normalized transfer matrix:
`E ^ J = |ρ)(Φ|` at the positive exponent `J = max (D² - 1) 1`.

The stabilized power is rank one with left factor `(Φ|`, so the trace-one fixed
matrix `ρ` recorded by the convention is the one the elimination of the
zero-primary component produces; no separate stabilized pair is supplied. The
exponent is `D² - 1` whenever `D > 1` and `1` in bond dimension one, where the
normalized transfer matrix is already the identity.

Source: arXiv:1703.09188, equation `Erightleft` (lines 269--281) and the Jordan
elimination of lines 397--405. -/
theorem normalized_transfer_power_eq_vecMulVec (hU : IsMPUCanonicalFormII U) :
    transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ max (D * D - 1) 1 =
      Matrix.vecMulVec hU.ρ.vec (1 : Matrix (Fin D) (Fin D) ℂ).vec := by
  have := hU.neZero_bond
  have := hU.nonempty_phys
  rcases lt_or_ge 1 D with hD | hD
  · obtain ⟨-, -, σ, -, -, -, -, -, -, -, -, -, -, hpower⟩ :=
      hU.isMPU.normalized_transfer_power_eq_vecMulVec_of_reduced_cfii hD hU.cfii
        hU.fullSupport_eq
    have hDD : 2 * 2 ≤ D * D :=
      Nat.mul_le_mul (by omega : 2 ≤ D) (by omega : 2 ≤ D)
    have hmax : max (D * D - 1) 1 = D * D - 1 := max_eq_left (by omega)
    have hfix :
        transferMatrix (Kraus.mapLM (normalizedFlattening U)) ^ (D * D - 1) *ᵥ
          hU.ρ.vec = hU.ρ.vec :=
      transferMatrix_pow_mulVec_vec_of_fixed _ hU.ρ_fixed _
    rw [hpower, Matrix.vecMulVec_mulVec, Matrix.vec_one_dotProduct_vec_eq_trace,
      hU.ρ_trace] at hfix
    simp only [MulOpposite.op_one, one_smul] at hfix
    rw [hmax, hpower, hfix]
  · obtain rfl : D = 1 := le_antisymm hD (NeZero.pos D)
    have hρ : hU.ρ = 1 := by
      have h := hU.ρ_trace
      ext i j
      fin_cases i
      fin_cases j
      simpa [Matrix.trace_fin_one, Matrix.one_apply] using h
    rw [hU.isMPU.normalized_transfer_matrix_eq_one_fin_one, hρ, one_pow]
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    fin_cases p₁
    fin_cases p₂
    fin_cases q₁
    fin_cases q₂
    simp [Matrix.vecMulVec_apply]

end IsMPUCanonicalFormII

end MPOTensor
