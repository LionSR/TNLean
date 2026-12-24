/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Periodic.LPDO
public import TNLean.MPS.RFP.CPSVCanonicalForm
public import TNLean.MPS.RFP.ResidualFamilySupport
public import TNLean.MPS.Tensor.Words.CyclicTrace
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse

/-!
# Density operators of canonical purification fixed points

The canonical spin-ancilla representatives give an expansion of the density
operator into mixed ancillary traces. A common residual isometry realizes
each mixed term as the image of a cyclic virtual bond operator under a tensor
power of one channel. The multiplicities enter through the effective weights
of the literal virtual direct sum.

Source: arXiv:1606.00608, equations `III_MPSRFP`, `PuriRFP` and `PuriRFP-BNT`.
The physical routing in the printed formulas is discussed in
`docs/paper-gaps/cpsv16_purification_rfp_definition.tex`.
-/

@[expose] public section

open Matrix MPTensor MPSTensor
open scoped Matrix BigOperators

namespace MPOTensor

/-- The amplitudes of the purification, with physical configurations as rows and environment
configurations as columns. -/
noncomputable def sectorPurificationAmplitude {d dK D : ℕ}
    (B : MPSTensor (d * dK) D) (N : ℕ) :
    Matrix (Fin N → Fin d) (Fin N → Fin dK) ℂ :=
  Matrix.of fun σ κ ↦ mpv B (fun n ↦ finProdFinEquiv (σ n, κ n))

/-- The ancillary trace of the outer product of two spin-ancilla matrix
product vectors. The two tensors may have different bond dimensions.

Source: arXiv:1606.00608, equation `PuriRFP-BNT`, lines 765–773. -/
noncomputable def purificationCrossDensity {d dK D E : ℕ}
    (B : MPSTensor (d * dK) D) (C : MPSTensor (d * dK) E) (N : ℕ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  sectorPurificationAmplitude B N * (sectorPurificationAmplitude C N)ᴴ

/-- The density expansion over the phase-class representatives of a canonical
purifier. The coefficient from each class is the sum of the powers of its
effective copy weights. The bra coefficient is conjugated before taking the
ancillary trace.

Source: arXiv:1606.00608, equations `III_MPSRFP` and `PuriRFP`,
lines 565–573 and 765–773. -/
theorem purificationDensity_eq_sum_copy_crossDensity {d dK D : ℕ}
    (A : Fin d → Fin dK → Matrix (Fin D) (Fin D) ℂ)
    {data : CanonicalFormData (purificationTensor A)}
    (ref : data.BNTRefinement) {N : ℕ} (hN : 0 < N) :
    let P := ref.representativeSectorDecomposition
    let m (j : Fin P.basisCount) : ℂ := ∑ q, (P.weight j q) ^ N
    purificationDensity A N =
      ∑ j : Fin P.basisCount, ∑ k : Fin P.basisCount,
        (m j * star (m k)) • purificationCrossDensity (P.basis j) (P.basis k) N := by
  intro P m
  have heq : SameMPV₂Pos (purificationTensor A) P.toTensor :=
    ref.sameMPV₂Pos_representativeSectorDecomposition
  have hAmp : purificationAmplitude A N =
      ∑ j : Fin P.basisCount, m j • sectorPurificationAmplitude (P.basis j) N := by
    ext σ κ
    simp only [purificationAmplitude, sectorPurificationAmplitude, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [heq N hN, P.mpv_toTensor_eq_sum_sectors]
    simp only [m, Finset.sum_mul]
  rw [purificationDensity_eq_mul_conjTranspose, hAmp, Matrix.conjTranspose_sum,
    Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, purificationCrossDensity, mul_comm]

/-- The one-site amplitudes of the residual tensor family. -/
noncomputable def residualPurificationSite {d dK g : ℕ} {dim : Fin g → ℕ}
    (U : (j : Fin g) → MPSTensor (d * dK) (dim j)) :
    Matrix (Fin d × Fin dK) (BlockEntryIndex dim) ℂ :=
  (residualFamilyPhysicalIsometryMatrix U).submatrix finProdFinEquiv id

private theorem residualPurificationSite_isometry {d dK g : ℕ} {dim : Fin g → ℕ}
    {U : (j : Fin g) → MPSTensor (d * dK) (dim j)} (hU : IsResidualIsometryFamily U) :
    (residualPurificationSite U)ᴴ * residualPurificationSite U = 1 := by
  rw [residualPurificationSite, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]
  exact hU.residualFamilyPhysicalIsometryMatrix_isometry

/-- The Kraus operator of the residual tensor family for the environment configuration `κ`. -/
noncomputable def residualPurificationKraus {d dK g : ℕ} {dim : Fin g → ℕ}
    (U : (j : Fin g) → MPSTensor (d * dK) (dim j)) {N : ℕ} (κ : Fin N → Fin dK) :
    Matrix (Fin N → Fin d) (Fin N → BlockEntryIndex dim) ℂ :=
  Matrix.of fun σ x ↦ ∏ n, residualPurificationSite U (σ n, κ n) (x n)

/-- Apply the common residual physical isometry at each site and trace all
ancillary sites. The Kraus label is the word of ancillary outcomes.
Source: arXiv:1606.00608, equation `PuriRFP-BNT`, lines 761–773. -/
noncomputable def residualPurificationChannel {d dK g : ℕ} {dim : Fin g → ℕ}
    (U : (j : Fin g) → MPSTensor (d * dK) (dim j)) (N : ℕ) :
    Matrix (Fin N → BlockEntryIndex dim) (Fin N → BlockEntryIndex dim) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  Kraus.mapLM (residualPurificationKraus U (N := N))

/-- The channel that applies the common residual isometry at each site and
traces all ancillary sites is trace-preserving and completely positive. -/
theorem residualPurificationChannel_isChannel {d dK g : ℕ} {dim : Fin g → ℕ}
    {U : (j : Fin g) → MPSTensor (d * dK) (dim j)}
    (hU : IsResidualIsometryFamily U) (N : ℕ) :
    IsChannel (residualPurificationChannel U N) := by
  apply Kraus.isChannel_mapLM
  ext x y
  let V := residualPurificationSite U
  have hGram (a b : BlockEntryIndex dim) :
      ∑ k : Fin dK, ∑ i : Fin d, star (V (i, k) a) * V (i, k) b = if a = b then 1 else 0 := by
    calc
      _ = ∑ i : Fin d, ∑ k : Fin dK, star (V (i, k) a) * V (i, k) b := Finset.sum_comm
      _ = ∑ p : Fin d × Fin dK, star (V p a) * V p b :=
        (Fintype.sum_prod_type (fun p : Fin d × Fin dK ↦ star (V p a) * V p b)).symm
      _ = _ := by
        have h := congrArg (fun M : Matrix (BlockEntryIndex dim) (BlockEntryIndex dim) ℂ ↦ M a b)
          (residualPurificationSite_isometry hU)
        simpa only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  let f (n : Fin N) (k : Fin dK) (i : Fin d) : ℂ :=
    star (V (i, k) (x n)) * V (i, k) (y n)
  calc
    _ = ∑ κ : Fin N → Fin dK, ∑ σ : Fin N → Fin d, ∏ n, f n (κ n) (σ n) := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        residualPurificationKraus, Matrix.of_apply, star_prod, Finset.prod_mul_distrib, f, V]
    _ = ∑ κ : Fin N → Fin dK, ∏ n, ∑ i, f n (κ n) i :=
      Finset.sum_congr rfl fun κ _ ↦ (Fintype.prod_sum (fun n i ↦ f n (κ n) i)).symm
    _ = ∏ n, ∑ k, ∑ i, f n k i := (Fintype.prod_sum (fun n k ↦ ∑ i, f n k i)).symm
    _ = _ := by
      simp only [f, hGram, Matrix.one_apply]
      by_cases h : x = y
      · subst y
        simp
      · obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
        rw [ite_eq_right h]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact ite_eq_right hi

/-- The block channel acts sitewise on a product input, as the tensor
power of the one-site composition of the residual isometry and ancillary
trace. Source: arXiv:1606.00608, equation `PuriRFP-BNT`, lines 765–773. -/
theorem residualPurificationChannel_piKronecker {d dK g N : ℕ} {dim : Fin g → ℕ}
    (U : (j : Fin g) → MPSTensor (d * dK) (dim j))
    (X : Fin N → Matrix (BlockEntryIndex dim) (BlockEntryIndex dim) ℂ) :
    residualPurificationChannel U N (Matrix.piKronecker X) =
      Matrix.piKronecker (fun n ↦ ancillaryTraceMap d dK (singleKrausMap
        (residualPurificationSite U) (X n))) := by
  let V := residualPurificationSite U
  let K (k : Fin dK) : Matrix (Fin d) (BlockEntryIndex dim) ℂ :=
    V.submatrix (fun i ↦ (i, k)) id
  have hK (κ : Fin N → Fin dK) :
      residualPurificationKraus U κ = Matrix.piKronecker (fun n ↦ K (κ n)) := rfl
  have hlocal (Y : Matrix (BlockEntryIndex dim) (BlockEntryIndex dim) ℂ) (i j : Fin d) :
      ancillaryTraceMap d dK (singleKrausMap V Y) i j =
        ∑ k : Fin dK, (K k * Y * (K k)ᴴ) i j := by
    change (∑ k : Fin dK, (V * Y * Vᴴ) (i, k) (j, k)) = _
    simp only [K, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  ext σ τ
  let F (n : Fin N) (k : Fin dK) : ℂ := (K k * X n * (K k)ᴴ) (σ n) (τ n)
  change (∑ κ : Fin N → Fin dK, residualPurificationKraus U κ * Matrix.piKronecker X *
    (residualPurificationKraus U κ)ᴴ) σ τ = _
  calc
    _ = ∑ κ : Fin N → Fin dK, ∏ n, F n (κ n) := by
      simp only [Matrix.sum_apply, hK, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul,
        Matrix.piKronecker_apply, F]
    _ = ∏ n, ∑ k, F n k := (Fintype.prod_sum F).symm
    _ = _ := by simp only [Matrix.piKronecker_apply, F, hlocal, V]

/-- The cyclic product of the virtual bond vectors of one phase class,
ordered by the two virtual indices at each site. -/
noncomputable def residualPurificationRingVector {g N : ℕ} [NeZero N] {dim : Fin g → ℕ}
    (j : Fin g) (ρj : Fin (dim j) → ℝ) (x : Fin N → BlockEntryIndex dim) : ℂ :=
  ∑ a : Fin N → Fin (dim j),
    if x = (fun n ↦ ⟨j, a n, a (n + 1)⟩) then ∏ n, (Real.sqrt (ρj (a n)) : ℂ) else 0

private theorem residualPurificationKraus_mulVec_ringVector {d dK g N : ℕ} [NeZero N]
    {dim : Fin g → ℕ} (U : (j : Fin g) → MPSTensor (d * dK) (dim j))
    (j : Fin g) (ρj : Fin (dim j) → ℝ) (κ : Fin N → Fin dK) (σ : Fin N → Fin d) :
    (residualPurificationKraus U κ *ᵥ residualPurificationRingVector j ρj) σ =
      mpv (fun i ↦ Matrix.diagonal (fun k ↦ (Real.sqrt (ρj k) : ℂ)) * U j i)
        (fun n ↦ finProdFinEquiv (σ n, κ n)) := by
  rw [mpv_eq, coeff_eq, trace_evalWord_eq_sum_cyclic]
  simp only [Matrix.mulVec, dotProduct, residualPurificationRingVector,
    residualPurificationKraus, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [residualPurificationSite, residualFamilyPhysicalIsometryMatrix, Matrix.submatrix_apply,
    Function.id_def, Matrix.diagonal_mul, Finset.prod_mul_distrib, mul_comm]

/-- The mixed ancillary-trace matrix of two representatives is the image of
their virtual bond outer product under the same channel, independently of
the two selected sectors. This is equation `PuriRFP-BNT` for the
square-root normalization of arXiv:1606.00608. -/
theorem purificationCrossDensity_eq_residualPurificationChannel {d dK g N : ℕ} [NeZero N]
    {dim : Fin g → ℕ} (B U : (j : Fin g) → MPSTensor (d * dK) (dim j))
    (X : (j : Fin g) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (Λ : (j : Fin g) → Fin (dim j) → ℝ)
    (hX : ∀ j, (X j).det ≠ 0)
    (hB : ∀ j i, B j i = X j *
      Matrix.diagonal (fun k ↦ (Real.sqrt (Λ j k) : ℂ)) * U j i * (X j)⁻¹)
    (j k : Fin g) :
    purificationCrossDensity (B j) (B k) N =
      residualPurificationChannel U N (vecMulVec (residualPurificationRingVector j (Λ j))
        (star (residualPurificationRingVector k (Λ k)))) := by
  have hAmplitude (l : Fin g) (σ : Fin N → Fin d) (κ : Fin N → Fin dK) :
      sectorPurificationAmplitude (B l) N σ κ =
        (residualPurificationKraus U κ *ᵥ residualPurificationRingVector l (Λ l)) σ := by
    rw [residualPurificationKraus_mulVec_ringVector]
    let S : Matrix (Fin (dim l)) (Fin (dim l)) ℂ :=
      Matrix.diagonal fun a ↦ (Real.sqrt (Λ l a) : ℂ)
    have hGauge : GaugeEquiv (fun i ↦ S * U l i) (B l) := by
      let G := Matrix.GeneralLinearGroup.mkOfDetNeZero (X l) (hX l)
      refine ⟨G, fun i ↦ ?_⟩
      rw [Matrix.GeneralLinearGroup.coe_inv]
      change B l i = X l * (S * U l i) * (X l)⁻¹
      rw [hB, Matrix.mul_assoc (X l)]
    exact (hGauge.sameMPV N _).symm
  let K := residualPurificationKraus (dK := dK) (N := N) U
  let x := residualPurificationRingVector (N := N) j (Λ j)
  let y := residualPurificationRingVector (N := N) k (Λ k)
  ext σ τ
  change (sectorPurificationAmplitude (B j) N * (sectorPurificationAmplitude (B k) N)ᴴ) σ τ =
    (∑ κ, K κ * vecMulVec x (star y) * (K κ)ᴴ) σ τ
  rw [Matrix.mul_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro κ _
  have hx : sectorPurificationAmplitude (B j) N σ κ = (K κ *ᵥ x) σ := hAmplitude j σ κ
  have hy : sectorPurificationAmplitude (B k) N τ κ = (K κ *ᵥ y) τ := hAmplitude k τ κ
  rw [Matrix.conjTranspose_apply, hx, hy, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rfl

/-- For a canonical spin-ancilla fixed point, the density operator is the
sum of the virtual bond outer products passed through the tensor powers
of a single spin channel. The effective copy weights have modulus one and
agree within each class.

Source: arXiv:1606.00608, equations `III_MPSRFP`, `PuriRFP` and
`PuriRFP-BNT`, in the literal virtual direct-sum form. See
`docs/paper-gaps/cpsv16_purification_rfp_definition.tex`. -/
theorem exists_purificationDensity_residualPurificationChannel {d dK D : ℕ}
    (A : Fin d → Fin dK → Matrix (Fin D) (Fin D) ℂ)
    {data : CanonicalFormData (purificationTensor A)}
    (ref : data.BNTRefinement) (hRFP : IsTransferIdempotent (purificationTensor A)) :
    let P := ref.representativeSectorDecomposition
    ∃ (Λ : (j : Fin P.basisCount) → Fin (P.basisDim j) → ℝ)
      (U : (j : Fin P.basisCount) → MPSTensor (d * dK) (P.basisDim j)),
      (∀ j a, 0 < Λ j a) ∧ (∀ j, ∑ a, Λ j a = 1) ∧ IsResidualIsometryFamily U ∧
      (∀ j q, ‖P.weight j q‖ = 1) ∧ (∀ j q q', P.weight j q = P.weight j q') ∧
      ∀ (N : ℕ) [NeZero N],
        let m (j : Fin P.basisCount) : ℂ := ∑ q, (P.weight j q) ^ N
        purificationDensity A N =
          ∑ j : Fin P.basisCount, ∑ k : Fin P.basisCount,
            (m j * star (m k)) • residualPurificationChannel U N
              (vecMulVec (residualPurificationRingVector j (Λ j))
                (star (residualPurificationRingVector k (Λ k)))) := by
  intro P
  obtain ⟨hw, hphase, X, Λ, U, hX, hpos, htr, hrec, hU⟩ :=
    ref.isTransferIdempotent_iff_copy_isometry.mp hRFP
  refine ⟨Λ, U, hpos, htr, hU, ?_, ?_, ?_⟩
  · intro j q
    change ‖data.weights (data.classCopyEquiv ⟨j, q⟩) *
      ref.copyPhase (data.classCopyEquiv ⟨j, q⟩)‖ = 1
    rw [norm_mul, hw, ref.copyPhaseNorm, one_mul]
  · intro j q q'
    exact hphase _ _ ((congrArg Sigma.fst (data.classCopy_classCopyEquiv j q)).trans
      (congrArg Sigma.fst (data.classCopy_classCopyEquiv j q')).symm)
  · intro N iN
    rw [purificationDensity_eq_sum_copy_crossDensity A ref (NeZero.pos N)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      congrArg (fun T ↦ _ • T)
        (purificationCrossDensity_eq_residualPurificationChannel
          P.basis U X Λ hX hrec j k)

end MPOTensor
