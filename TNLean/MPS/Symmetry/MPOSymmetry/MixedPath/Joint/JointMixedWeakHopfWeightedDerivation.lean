/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfWeightedAxioms
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointWeightedSliceAdjoint
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointFusionAdjoint
import QICLean.Kraus.NormalCommutant

/-!
# Derivation of weighted Frobenius reciprocity from raw fusion and action data

Derives `WeightedFrobeniusReciprocity` (and hence all 15 Böhm--Nill--Szlachányi C\*-weak-Hopf
axioms) automatically from unitary normal endpoint MPOs, periodic physical adjoint duality,
block-scalar endpoint physical Gram matrices `IsBlockScalarPhysicalGram`, and matching unit-channel
action `L`-matrices, without hand-supplied block weights `w`, unitary bond gauges `U`, reciprocity
matrices `M`, or endpoint phase factors `c`:

* `fusion_complete_of_unitary`: derives fusion completeness from column-unitary MPOs and isometric
  fusion maps.
* `exists_unitaryBondGauge_of_isPeriodicAdjointFamily`: upgrades periodic physical adjoint duality
  of unitary normal MPOs to unitary bond gauges via the four-term commutator trace identity.
* `exists_unitFusionCap_eq_smul_conjTranspose`: derives automatic unit-channel fusion cap alignment
  `WF a b e k_e (β, β') u = κ * Uᴴ β' β` with `|κ|² * χ a = 1`.
* `WeightedFrobeniusReciprocity.χ₀_eq_χ₁` and `.ofPosLeftEigenvector`: Dirichlet-energy weight
  transport to any positive common left eigenvector of `{B.M a}` without irreducibility.
* `WeightedFrobeniusReciprocity.ofBlockScalarGram`, `.ofPeriodicAdjoint`,
  `.ofFusionRingPeriodicAdjoint`, and `isBNSWeakHopfData_ofFusionRingPeriodicAdjoint`:
  constructors supplying the purely combinatorial Perron--Frobenius NIM-rep weights.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker ComplexOrder
open MPTensor
open MPOTensor (physicalAdjointTensor mulTensor actionLMatrix)

noncomputable section

namespace MPSTensor.MPOSymmetry

section UnitaryFusionAndGauge

variable {d r : ℕ} {χ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ}

/-- **Automatic unitary bond gauges from periodic physical adjoint duality of unitary normal MPOs.**
Upgrades `MPOTensor.IsPeriodicAdjointFamily.exists_boundaryGauge` to unitary gauges `U a` via the
four-term commutator trace identity
`∑_{i,j} Tr([O (dual a) (i,j), Wᴴ W]ᴴ [O (dual a) (i,j), Wᴴ W]) = 0`.
Source: GLM23, Section 5 and Appendix A. -/
theorem exists_unitaryBondGauge_of_isPeriodicAdjointFamily
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {dual : Fin r → Fin r}
    (hPer : MPOTensor.IsPeriodicAdjointFamily O dual) (hDual : Function.Involutive dual)
    (hDim : ∀ a, 0 < χ a) (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hO_row : ∀ a i j, ∑ k, O a (i, k) * (O a (j, k))ᴴ = if i = j then 1 else 0)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    (a : Fin r) :
    ∃ U : Matrix (Fin (χ a)) (Fin (χ (dual a))) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ i j, physicalAdjointTensor (O a) (i, j) = U * O (dual a) (i, j) * Uᴴ := by
  obtain ⟨V, W, hVW, hWV, hT, -⟩ := hPer.exists_boundaryGauge hDual hNorm hDim a
  let H : Matrix (Fin (χ (dual a))) (Fin (χ (dual a))) ℂ := Wᴴ * W
  have hH_herm : Hᴴ = H := by simp [H, Matrix.conjTranspose_mul]
  let B (i j : Fin d) := O (dual a) (i, j)
  let P (i j : Fin d) := physicalAdjointTensor (O a) (i, j)
  have hWB (i j : Fin d) : W * B i j = P i j * W := by
    dsimp only [P, B]; rw [hT i j, Matrix.mul_assoc, hVW, Matrix.mul_one]
  have hBW (i j : Fin d) : (B i j)ᴴ * Wᴴ = Wᴴ * (P i j)ᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (hWB i j)
  have hP_col (i : Fin d) : ∑ j : Fin d, (P i j)ᴴ * P i j = 1 := by
    ext u v
    have hs := congrArg star (congrFun (congrFun (hO_col a i i) u) v)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      ↓reduceIte, star_sum, star_mul', star_star, apply_ite star, star_one, star_zero] at hs ⊢
    simpa only [P, MPOTensor.physicalAdjointTensor_apply, Complex.star_def,
      Complex.conj_conj] using hs
  have hB_col_sum : ∑ i : Fin d, ∑ j : Fin d, (B i j)ᴴ * B i j = (d : ℂ) • 1 := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ j, ∑ i : Fin d, (B i j)ᴴ * B i j = 1 from fun j ↦ by
      simpa [B] using hO_col (dual a) j j]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  have hB_row_sum : ∑ i : Fin d, ∑ j : Fin d, B i j * (B i j)ᴴ = (d : ℂ) • 1 := by
    simp_rw [show ∀ i, ∑ j : Fin d, B i j * (B i j)ᴴ = 1 from fun i ↦ by
      simpa [B] using hO_row (dual a) i i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  have hT1 : ∑ i : Fin d, ∑ j : Fin d, Matrix.trace (H * (B i j)ᴴ * B i j * H) =
      (d : ℂ) * Matrix.trace (H * H) := by
    have h1 (i j : Fin d) : Matrix.trace (H * (B i j)ᴴ * B i j * H) =
        Matrix.trace (H * H * ((B i j)ᴴ * B i j)) := by
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    simp_rw [h1, ← Matrix.trace_sum, ← Matrix.mul_sum, hB_col_sum, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have hT4 : ∑ i : Fin d, ∑ j : Fin d, Matrix.trace ((B i j)ᴴ * H * H * B i j) =
      (d : ℂ) * Matrix.trace (H * H) := by
    have h1 (i j : Fin d) : Matrix.trace ((B i j)ᴴ * H * H * B i j) =
        Matrix.trace (H * H * (B i j * (B i j)ᴴ)) := by
      rw [Matrix.mul_assoc (B i j)ᴴ, Matrix.mul_assoc (B i j)ᴴ, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp_rw [h1, ← Matrix.trace_sum, ← Matrix.mul_sum, hB_row_sum, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have hT2 : ∑ i : Fin d, ∑ j : Fin d, Matrix.trace (H * (B i j)ᴴ * H * B i j) =
      (d : ℂ) * Matrix.trace (H * H) := by
    have h1 (i j : Fin d) :
        H * (B i j)ᴴ * H * B i j = Wᴴ * W * Wᴴ * ((P i j)ᴴ * P i j) * W := by
      dsimp only [H]
      calc Wᴴ * W * (B i j)ᴴ * (Wᴴ * W) * B i j
          = Wᴴ * W * ((B i j)ᴴ * Wᴴ) * (W * B i j) := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * W * (Wᴴ * (P i j)ᴴ) * (P i j * W) := by rw [hBW i j, hWB i j]
        _ = Wᴴ * W * Wᴴ * ((P i j)ᴴ * P i j) * W := by simp only [Matrix.mul_assoc]
    have hinner (i : Fin d) :
        ∑ j : Fin d, Matrix.trace (H * (B i j)ᴴ * H * B i j) = Matrix.trace (H * H) := by
      simp_rw [h1, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hP_col i, Matrix.mul_one]
      congr 1; simp only [H, Matrix.mul_assoc]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT3 : ∑ i : Fin d, ∑ j : Fin d, Matrix.trace ((B i j)ᴴ * H * B i j * H) =
      (d : ℂ) * Matrix.trace (H * H) := by
    simp_rw [show ∀ i j, Matrix.trace ((B i j)ᴴ * H * B i j * H) =
      Matrix.trace (H * (B i j)ᴴ * H * B i j) from fun i j ↦ by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
    exact hT2
  have hCommZero : ∑ i : Fin d, ∑ j : Fin d,
      Matrix.trace ((B i j * H - H * B i j)ᴴ * (B i j * H - H * B i j)) = 0 := by
    have hexp (i j : Fin d) :
        Matrix.trace ((B i j * H - H * B i j)ᴴ * (B i j * H - H * B i j)) =
          Matrix.trace (H * (B i j)ᴴ * B i j * H) - Matrix.trace (H * (B i j)ᴴ * H * B i j) -
            Matrix.trace ((B i j)ᴴ * H * B i j * H) +
              Matrix.trace ((B i j)ᴴ * H * H * B i j) := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.conjTranspose_mul (B i j) H, Matrix.conjTranspose_mul H (B i j), hH_herm]
      simp only [Matrix.trace_sub, Matrix.mul_assoc]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hT1, hT2, hT3, hT4]; ring
  have hComm : ∀ p : Fin d × Fin d, H * O (dual a) p = O (dual a) p * H := fun ⟨i, j⟩ ↦ by
    have hre := congrArg Complex.re hCommZero
    have hterm_re (i' j' : Fin d) :
        (Matrix.trace ((B i' j' * H - H * B i' j')ᴴ * (B i' j' * H - H * B i' j'))).re =
          ∑ u, ∑ v, ‖(B i' j' * H - H * B i' j') v u‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    simp only [Complex.re_sum, hterm_re, Complex.zero_re] at hre
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre i
      (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    refine (sub_eq_zero.mp (Matrix.ext fun v u ↦ ?_)).symm
    have hu := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hj u (Finset.mem_univ u)
    have hv := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hu v (Finset.mem_univ v)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  obtain ⟨lam, hlam⟩ := (hNorm (dual a)).eq_smul_one_of_commute hComm
  let u₀ : Fin (χ (dual a)) := ⟨0, hDim (dual a)⟩
  let rR : ℝ := ∑ v : Fin (χ a), ‖W v u₀‖ ^ 2
  have hlam_eq : lam = (rR : ℂ) := by
    have h0 := congrFun (congrFun hlam u₀) u₀
    simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h0
    exact h0.symm
  have hr_pos : 0 < rR := by
    have hne : ∃ v : Fin (χ a), W v u₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 := congrFun (congrFun hVW u₀) u₀
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun v _ ↦ by rw [hall v, mul_zero]] at h1
      simp at h1
    obtain ⟨v, hv⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv))
      (Finset.single_le_sum (fun v' _ ↦ sq_nonneg ‖W v' u₀‖) (Finset.mem_univ v))
  have hsr_ne : ((Real.sqrt rR : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr_pos).ne'
  let U : Matrix (Fin (χ a)) (Fin (χ (dual a))) ℂ := ((Real.sqrt rR : ℝ) : ℂ)⁻¹ • W
  have hUhU : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr_pos.le]
    change (rR : ℂ)⁻¹ • H = 1
    rw [hlam, hlam_eq, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
  have hUh_eq : Uᴴ = ((Real.sqrt rR : ℝ) : ℂ) • V := by
    calc Uᴴ = Uᴴ * (W * V) := by rw [hWV, Matrix.mul_one]
      _ = ((Real.sqrt rR : ℝ) : ℂ) • ((Uᴴ * U) * V) := by
          simp only [U, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hsr_ne,
            one_smul, Matrix.mul_assoc]
      _ = ((Real.sqrt rR : ℝ) : ℂ) • V := by rw [hUhU, Matrix.one_mul]
  refine ⟨U, ?_, hUhU, fun i j ↦ ?_⟩
  · rw [hUh_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hsr_ne, one_smul, hWV]
  · rw [hUh_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hsr_ne, one_smul, hT i j]

/-- **Automatic unit-channel fusion cap alignment.**
Under column-unitary normal MPOs, a unitary bond gauge `U` intertwining
`physicalAdjointTensor (O a)` with `O b`, a unit block `e`, and an isometric unit fusion channel
`k_e : Fin (N a b e)`, the fusion synthesis tensor automatically satisfies
`WF a b e k_e (β, β') u = κ * Uᴴ β' β` with `star κ * κ * χ a = 1`. Source: GLM23, Section 5. -/
theorem exists_unitFusionCap_eq_smul_conjTranspose
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {e : Fin r} (hχ_unit : χ e = 1)
    (hO_unit : ∀ i j : Fin d, O e (i, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {a b : Fin r}
    (hF : IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (k_e : Fin (N a b e)) (hIsoF : VF a b e k_e = (WF a b e k_e)ᴴ)
    {U : Matrix (Fin (χ a)) (Fin (χ b)) ℂ} (hU_mul : U * Uᴴ = 1) (hU_hmul : Uᴴ * U = 1)
    (hT : ∀ i j, physicalAdjointTensor (O a) (i, j) = U * O b (i, j) * Uᴴ) :
    ∃ κ : ℂ, star κ * κ * (χ a : ℂ) = 1 ∧
      ∀ (β : Fin (χ a)) (β' : Fin (χ b)) (u : Fin (χ e)),
        WF a b e k_e (finProdFinEquiv (β, β')) u = κ * Uᴴ β' β := by
  let u₀ : Fin (χ e) := ⟨0, by omega⟩
  have hu_eq : ∀ u : Fin (χ e), u = u₀ := fun u ↦ Fin.ext (by omega)
  let K : Matrix (Fin (χ a)) (Fin (χ b)) ℂ :=
    fun β β' ↦ WF a b e k_e (finProdFinEquiv (β, β')) u₀
  have hInter (i j : Fin d) :
      mulTensor (O a) (O b) (i, j) * WF a b e k_e = WF a b e k_e * O e (i, j) := by
    rw [hF.letter (i, j), Matrix.sum_mul, Finset.sum_eq_single (⟨e, k_e⟩ : Σ c, Fin (N a b c))]
    · rw [Matrix.mul_assoc, hF.retract ⟨e, k_e⟩, Matrix.mul_one]
    · intro q _ hq; rw [Matrix.mul_assoc, hF.orthogonal q ⟨e, k_e⟩ hq, Matrix.mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hKeq (i j : Fin d) :
      ∑ k : Fin d, O a (i, k) * K * (O b (k, j))ᵀ = if i = j then K else 0 := by
    ext α α'
    have h := congrFun (congrFun (hInter i j) (finProdFinEquiv (α, α'))) u₀
    have hRHS : (WF a b e k_e * O e (i, j)) (finProdFinEquiv (α, α')) u₀ =
        (if i = j then K else 0) α α' := by
      rw [hO_unit i j]; by_cases hij : i = j
      · subst hij; simp [K]
      · simp [hij]
    have hLHS : (mulTensor (O a) (O b) (i, j) * WF a b e k_e) (finProdFinEquiv (α, α')) u₀ =
        (∑ k : Fin d, O a (i, k) * K * (O b (k, j))ᵀ) α α' := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        MPOTensor.mulTensor_apply]
      have hmul_entry (β : Fin (χ a)) (β' : Fin (χ b)) :
          ((∑ k : Fin d, O a (i, k) ⊗ₖ O b (k, j)).submatrix
              finProdFinEquiv.symm finProdFinEquiv.symm)
            (finProdFinEquiv (α, α')) (finProdFinEquiv (β, β')) =
            ∑ k : Fin d, O a (i, k) α β * O b (k, j) α' β' := by
        simp [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
      simp_rw [hmul_entry]
      have h1 (β : Fin (χ a)) :
          (∑ β' : Fin (χ b), (∑ k : Fin d, O a (i, k) α β * O b (k, j) α' β') * K β β') =
            ∑ k : Fin d, ∑ β' : Fin (χ b), O a (i, k) α β * K β β' * O b (k, j) α' β' := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      change (∑ β : Fin (χ a), ∑ β' : Fin (χ b),
        (∑ k : Fin d, O a (i, k) α β * O b (k, j) α' β') * K β β') = _
      simp_rw [h1]; rw [Finset.sum_comm, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        by ring
    rw [← hLHS, h, hRHS]
  have hOb_T (k j : Fin d) :
      (O b (k, j))ᵀ = Uᵀ * (O a (j, k))ᴴ * U.map (starRingEnd ℂ) := by
    have h1 : O b (k, j) = Uᴴ * (O a (j, k)).map (starRingEnd ℂ) * U := by
      have hP : physicalAdjointTensor (O a) (k, j) = (O a (j, k)).map (starRingEnd ℂ) := by
        ext u v; simp [MPOTensor.physicalAdjointTensor_apply]
      calc O b (k, j) = (Uᴴ * U) * O b (k, j) * (Uᴴ * U) := by simp [hU_hmul]
        _ = Uᴴ * (U * O b (k, j) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (O a (j, k)).map (starRingEnd ℂ) * U := by rw [← hT k j, hP]
    have ht := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc] at ht
    simpa only [show ((O a (j, k)).map (starRingEnd ℂ))ᵀ = (O a (j, k))ᴴ from rfl,
      show Uᴴᵀ = U.map (starRingEnd ℂ) from rfl] using ht
  have hUm_Ut : U.map (starRingEnd ℂ) * Uᵀ = 1 := by
    rw [show U.map (starRingEnd ℂ) = Uᴴᵀ from rfl, ← Matrix.transpose_mul, hU_mul,
      Matrix.transpose_one]
  have hUt_Um : Uᵀ * U.map (starRingEnd ℂ) = 1 := by
    rw [show U.map (starRingEnd ℂ) = Uᴴᵀ from rfl, ← Matrix.transpose_mul, hU_hmul,
      Matrix.transpose_one]
  let M : Matrix (Fin (χ a)) (Fin (χ a)) ℂ := K * Uᵀ
  have hMeq (i j : Fin d) :
      ∑ k : Fin d, O a (i, k) * M * (O a (j, k))ᴴ = if i = j then M else 0 := by
    have h := congrArg (· * Uᵀ) (hKeq i j)
    simp only [Matrix.sum_mul] at h
    have hL : (∑ k : Fin d, O a (i, k) * K * (O b (k, j))ᵀ * Uᵀ) =
        ∑ k : Fin d, O a (i, k) * M * (O a (j, k))ᴴ :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hOb_T k j]; simp only [M, Matrix.mul_assoc, hUm_Ut, Matrix.mul_one]
    rw [hL] at h; by_cases hij : i = j <;> simpa [hij, M] using h
  have hComm : ∀ p : Fin d × Fin d, Mᴴ * O a p = O a p * Mᴴ := fun ⟨j, l⟩ ↦ by
    have h1 : M * (O a (j, l))ᴴ = (O a (j, l))ᴴ * M := by
      calc M * (O a (j, l))ᴴ
          = ∑ k : Fin d, (if l = k then (1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) else 0) * M *
              (O a (j, k))ᴴ := by
              rw [Fintype.sum_eq_single l (fun _ hlk ↦ by simp [Ne.symm hlk])]; simp
        _ = ∑ k : Fin d, (∑ i : Fin d, (O a (i, l))ᴴ * O a (i, k)) * M * (O a (j, k))ᴴ := by
              simp_rw [hO_col a]
        _ = ∑ i : Fin d, (O a (i, l))ᴴ * (∑ k : Fin d, O a (i, k) * M * (O a (j, k))ᴴ) := by
              simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]; exact Finset.sum_comm
        _ = (O a (j, l))ᴴ * M := by
              simp_rw [hMeq]
              rw [Fintype.sum_eq_single j (fun _ hij ↦ by simp [hij])]; simp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      (congrArg Matrix.conjTranspose h1).symm
  obtain ⟨μ, hμ⟩ := (hNorm a).eq_smul_one_of_commute hComm
  let κ : ℂ := star μ
  have hM_eq : M = κ • 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hμ
  have hK_eq : K = κ • U.map (starRingEnd ℂ) := by
    calc K = K * (Uᵀ * U.map (starRingEnd ℂ)) := by rw [hUt_Um, Matrix.mul_one]
      _ = M * U.map (starRingEnd ℂ) := by simp only [M, Matrix.mul_assoc]
      _ = κ • U.map (starRingEnd ℂ) := by rw [hM_eq, Matrix.smul_mul, Matrix.one_mul]
  have hCap (β : Fin (χ a)) (β' : Fin (χ b)) (u : Fin (χ e)) :
      WF a b e k_e (finProdFinEquiv (β, β')) u = κ * Uᴴ β' β := by
    rw [hu_eq u]
    simpa only [K, Matrix.smul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      Complex.star_def, smul_eq_mul] using congrFun (congrFun hK_eq β) β'
  refine ⟨κ, ?_, hCap⟩
  have hret := congrFun (congrFun (hF.retract ⟨e, k_e⟩) u₀) u₀
  rw [hIsoF, Matrix.mul_apply, Matrix.one_apply_eq, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type] at hret
  have hsum : (∑ β : Fin (χ a), ∑ β' : Fin (χ b),
        (WF a b e k_e)ᴴ u₀ (finProdFinEquiv (β, β')) *
          WF a b e k_e (finProdFinEquiv (β, β')) u₀) = star κ * κ * (χ a : ℂ) := by
    have h1 (β β') : (WF a b e k_e)ᴴ u₀ (finProdFinEquiv (β, β')) *
        WF a b e k_e (finProdFinEquiv (β, β')) u₀ = (star κ * κ) * (U β β' * (Uᴴ) β' β) := by
      simp only [Matrix.conjTranspose_apply, hCap β β' u₀, star_mul', star_star]; ring
    simp_rw [h1, ← Finset.mul_sum]; congr 1
    have htr : Matrix.trace (U * Uᴴ) = (χ a : ℂ) := by
      rw [hU_mul, Matrix.trace_one, Fintype.card_fin]
    simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply] using htr
  exact hsum.symm.trans hret

end UnitaryFusionAndGauge

namespace WeightedFrobeniusReciprocity

variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {B : JointMixedFusionBase r s d₀ d₁ D₀ D₁}

/-- Any `WeightedFrobeniusReciprocity B w` forces equal endpoint MPO bond dimensions
`B.χ₀ = B.χ₁`. -/
theorem χ₀_eq_χ₁ {w : Fin s → ℝ} (F : WeightedFrobeniusReciprocity B w) (a : Fin r) :
    B.χ₀ a = B.χ₁ a := by
  obtain ⟨x₀, -, -⟩ := B.hM_pos B.unit
  have hsum_pos : 0 < ∑ x : Fin s, (w x) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (F.hw x₀))
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (w x)) (Finset.mem_univ x₀))
  have hL : (B.χ₀ a : ℝ) * ∑ y, (w y) ^ 2 = ∑ x, ∑ y, (B.M a x y : ℝ) * w x * w y := by
    rw [Finset.mul_sum]
    have h1 (y : Fin s) : (B.χ₀ a : ℝ) * (w y) ^ 2 = (∑ x, (B.M a x y : ℝ) * w x) * w y := by
      rw [F.sum_M_mul_weight_left a y]; ring
    simp_rw [h1, Finset.sum_mul]; exact Finset.sum_comm
  have hR : (B.χ₁ a : ℝ) * ∑ x, (w x) ^ 2 = ∑ x, ∑ y, (B.M a x y : ℝ) * w x * w y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : (B.χ₁ a : ℝ) * (w x) ^ 2 = w x * ∑ y, (B.M a x y : ℝ) * w y := by
      rw [F.sum_M_mul_weight_right a x]; ring
    rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hsum_pos.ne' (hL.trans hR.symm))

/-- **Dirichlet-energy weight transport (no irreducibility assumed):** transports
`WeightedFrobeniusReciprocity B w₀` to any positive common left eigenvector `w` of `{B.M a}` with
eigenvalues `B.χ₀ a`, preserving `U₀, U₁, M₀, M₁, c` verbatim. Source: GLM23, Section 5. -/
def ofPosLeftEigenvector {w₀ : Fin s → ℝ} (F : WeightedFrobeniusReciprocity B w₀)
    (w : Fin s → ℝ) (hw : ∀ x, 0 < w x)
    (hEig : ∀ a y, ∑ x : Fin s, (B.M a x y : ℝ) * w x = (B.χ₀ a : ℝ) * w y) :
    WeightedFrobeniusReciprocity B w :=
  have hratio : ∀ (a : Fin r) (y x : Fin s), 0 < B.M a y x → w x / w y = w₀ x / w₀ y := by
    intro a y x hM
    have hE : ∑ u : Fin s, ∑ v : Fin s,
        (B.M a u v : ℝ) * w₀ u * w₀ v * (w u / w₀ u - w v / w₀ v) ^ 2 = 0 := by
      have hexp (u v : Fin s) :
          (B.M a u v : ℝ) * w₀ u * w₀ v * (w u / w₀ u - w v / w₀ v) ^ 2 =
            (w u) ^ 2 / w₀ u * ((B.M a u v : ℝ) * w₀ v) -
              2 * w v * ((B.M a u v : ℝ) * w u) +
              (w v) ^ 2 / w₀ v * ((B.M a u v : ℝ) * w₀ u) := by
        have hu := (F.hw u).ne'; have hv := (F.hw v).ne'; field_simp; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        F.sum_M_mul_weight_right a]
      have h1 : ∑ u, (w u) ^ 2 / w₀ u * ((B.χ₁ a : ℝ) * w₀ u) = (B.χ₀ a : ℝ) * ∑ u, (w u) ^ 2 := by
        rw [← F.χ₀_eq_χ₁ a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by field_simp [(F.hw u).ne']
      have h2 : ∑ u, ∑ v, 2 * w v * ((B.M a u v : ℝ) * w u) =
          2 * (B.χ₀ a : ℝ) * ∑ v, (w v) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.mul_sum, hEig a v]; ring
      have h3 : ∑ u, ∑ v, (w v) ^ 2 / w₀ v * ((B.M a u v : ℝ) * w₀ u) =
          (B.χ₀ a : ℝ) * ∑ v, (w v) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.mul_sum, F.sum_M_mul_weight_left a v]; field_simp [(F.hw v).ne']
      rw [h1, h2, h3]; ring
    have hnn (u v : Fin s) :
        0 ≤ (B.M a u v : ℝ) * w₀ u * w₀ v * (w u / w₀ u - w v / w₀ v) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (F.hw u).le) (F.hw v).le)
        (sq_nonneg _)
    have hy := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ hnn u v).mp hE y (Finset.mem_univ y)
    have hxy := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnn y v).mp hy x (Finset.mem_univ x)
    have hpos : 0 < (B.M a y x : ℝ) * w₀ y * w₀ x :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hM) (F.hw y)) (F.hw x)
    have hdiv : w y / w₀ y = w x / w₀ x :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hxy).resolve_left hpos.ne'))
    have hwy := (hw y).ne'; have hw₀y := (F.hw y).ne'; have hw₀x := (F.hw x).ne'
    rw [div_eq_div_iff hw₀y hw₀x] at hdiv; rw [div_eq_div_iff hwy hw₀y]; linarith
  { F with
    hw := hw
    hFrob₀ := fun a y x μ α r' k ↦ by
      rw [hratio a y x (Nat.zero_lt_of_lt μ.isLt)]; exact F.hFrob₀ a y x μ α r' k
    hFrob₁ := fun a y x μ α r' k ↦ by
      rw [hratio a y x (Nat.zero_lt_of_lt μ.isLt)]; exact F.hFrob₁ a y x μ α r' k }

/-- **Constructive `WeightedFrobeniusReciprocity` from block-scalar physical Gram and unitary
gauges:** derives `w = (D₀ · : ℝ)`, `hCompF₀/₁`, `hCompA₀/₁`, unitary reciprocity matrices
`M₀, M₁`, unit-modulus endpoint phases `c`, `hFrob₀/₁`, and `B.χ₀ = B.χ₁` automatically from raw
`B.hL`. Source: GLM23, Section 5. -/
def ofBlockScalarGram (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {γ₀ γ₁ : Fin s → ℝ}
    (k_e : ∀ a : Fin r, Fin (B.N a (B.dual a) B.unit))
    (hO₀_row : ∀ a i j, ∑ k, B.O₀ a (i, k) * (B.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₀_col : ∀ a i j, ∑ k, (B.O₀ a (k, i))ᴴ * B.O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁_row : ∀ a i j, ∑ k, B.O₁ a (i, k) * (B.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₁_col : ∀ a i j, ∑ k, (B.O₁ a (k, i))ᴴ * B.O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoF₀ : ∀ a b c μ, B.VF₀ a b c μ = (B.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, B.VF₁ a b c μ = (B.WF₁ a b c μ)ᴴ)
    (hIsoA₀ : ∀ a x y μ, B.VA₀ a x y μ = (B.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, B.VA₁ a x y μ = (B.WA₁ a x y μ)ᴴ)
    (hGram₀ : IsBlockScalarPhysicalGram B.A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram B.A₁ γ₁)
    (U₀ : ∀ a, Matrix (Fin (B.χ₀ a)) (Fin (B.χ₀ (B.dual a))) ℂ)
    (U₁ : ∀ a, Matrix (Fin (B.χ₁ a)) (Fin (B.χ₁ (B.dual a))) ℂ)
    (hU₀_mul : ∀ a, U₀ a * (U₀ a)ᴴ = 1) (hU₀_hmul : ∀ a, (U₀ a)ᴴ * U₀ a = 1)
    (hU₁_mul : ∀ a, U₁ a * (U₁ a)ᴴ = 1) (hU₁_hmul : ∀ a, (U₁ a)ᴴ * U₁ a = 1)
    (hT₀ : ∀ a i j,
      physicalAdjointTensor (B.O₀ a) (i, j) = U₀ a * B.O₀ (B.dual a) (i, j) * (U₀ a)ᴴ)
    (hT₁ : ∀ a i j,
      physicalAdjointTensor (B.O₁ a) (i, j) = U₁ a * B.O₁ (B.dual a) (i, j) * (U₁ a)ᴴ) :
    WeightedFrobeniusReciprocity B (fun x ↦ (D₀ x : ℝ)) :=
  have hd₀ : 0 < d₀ :=
    let ⟨x, _, _⟩ := B.hM_pos B.unit; hGram₀.alphabet_pos x (B.hD₀ x)
  have hd₁ : 0 < d₁ :=
    let ⟨x, _, _⟩ := B.hM_pos B.unit; hGram₁.alphabet_pos x (B.hD₁ x)
  have hCap₀' := fun a ↦ exists_unitFusionCap_eq_smul_conjTranspose B.hNorm₀ hO₀_col B.hχ₀_unit
    B.hO₀_unit (B.hF₀ a (B.dual a)) (k_e a) (hIsoF₀ a (B.dual a) B.unit (k_e a))
    (hU₀_mul a) (hU₀_hmul a) (hT₀ a)
  have hCap₁' := fun a ↦ exists_unitFusionCap_eq_smul_conjTranspose B.hNorm₁ hO₁_col B.hχ₁_unit
    B.hO₁_unit (B.hF₁ a (B.dual a)) (k_e a) (hIsoF₁ a (B.dual a) B.unit (k_e a))
    (hU₁_mul a) (hU₁_hmul a) (hT₁ a)
  let κ₀ : Fin r → ℂ := fun a ↦ (hCap₀' a).choose
  let κ₁ : Fin r → ℂ := fun a ↦ (hCap₁' a).choose
  have hκ₀_norm : ∀ a, star (κ₀ a) * κ₀ a * (B.χ₀ a : ℂ) = 1 := fun a ↦ (hCap₀' a).choose_spec.1
  have hκ₁_norm : ∀ a, star (κ₁ a) * κ₁ a * (B.χ₁ a : ℂ) = 1 := fun a ↦ (hCap₁' a).choose_spec.1
  let M₀ : ∀ a y x, Matrix (Fin (B.M a y x)) (Fin (B.M (B.dual a) x y)) ℂ :=
    fun a y x ↦ weightedSliceAdjointM (U₀ a) (B.WA₀ a) (B.VA₀ (B.dual a)) y x
  let M₁ : ∀ a y x, Matrix (Fin (B.M a y x)) (Fin (B.M (B.dual a) x y)) ℂ :=
    fun a y x ↦ weightedSliceAdjointM (U₁ a) (B.WA₁ a) (B.VA₁ (B.dual a)) y x
  have hM₀_mul (a y x) : M₀ a y x * (M₀ a y x)ᴴ = 1 :=
    weightedSliceAdjointM_mul_conjTranspose B.hD₀ hGram₀ (hO₀_col a) (hO₀_col (B.dual a))
      (hT₀ a) (B.hA₀ a) (B.hA₀ (B.dual a)) (hIsoA₀ a)
      (hIsoA₀ (B.dual a)) y x
  have hM₀_hmul (a y x) : (M₀ a y x)ᴴ * M₀ a y x = 1 :=
    weightedSliceAdjointM_conjTranspose_mul B.hD₀ hGram₀ (hO₀_col a) (hO₀_col (B.dual a))
      (hU₀_hmul a) (hT₀ a) (B.hA₀ a) (B.hA₀ (B.dual a)) (hIsoA₀ a) (hIsoA₀ (B.dual a)) y x
  have hM₁_hmul (a y x) : (M₁ a y x)ᴴ * M₁ a y x = 1 :=
    weightedSliceAdjointM_conjTranspose_mul B.hD₁ hGram₁ (hO₁_col a) (hO₁_col (B.dual a))
      (hU₁_hmul a) (hT₁ a) (B.hA₁ a) (B.hA₁ (B.dual a)) (hIsoA₁ a) (hIsoA₁ (B.dual a)) y x
  have hM_dual (a y x) : B.M a y x = B.M (B.dual a) x y :=
    card_action_dual_eq_of_blockScalarGram B.hD₀ hGram₀ (hO₀_col a) (hO₀_col (B.dual a))
      (hU₀_hmul a) (hT₀ a) (B.hA₀ a) (B.hA₀ (B.dual a)) (hIsoA₀ a) (hIsoA₀ (B.dual a)) y x
  let m_e (x : Fin s) : Fin (B.M B.unit x x) := ⟨0, by simp [B.hM_unit x x]⟩
  have hL_rel (a : Fin r) (y x : Fin s) :
      (κ₁ a * ((Real.sqrt ((D₁ y : ℝ) / (D₁ x : ℝ)) : ℝ) : ℂ)) • M₁ a y x =
        (κ₀ a * ((Real.sqrt ((D₀ y : ℝ) / (D₀ x : ℝ)) : ℝ) : ℂ)) • M₀ a y x := by
    have hsqrt_inv {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
        ((Real.sqrt ((q : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul,
        ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        show (q : ℝ) / p * (p / q) = 1 by
          have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
          have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
          field_simp, Real.sqrt_one, Complex.ofReal_one]
    ext μ ν
    have h0 := blockActionLMatrix_eq_smul_blockSliceAdjointM B.WF₀ B.VA₀ B.WA₀ a (B.dual a) B.unit
      B.hχ₀_unit x y (m_e x) (k_e a) (H := (U₀ a)ᴴ) (ρ := 1) (κ := κ₀ a)
      (fun μ' r' β l ↦ by rw [hIsoA₀ a y x μ', Matrix.conjTranspose_apply, one_mul])
      (B.hWA₀_unit x (m_e x)) (hCap₀' a).choose_spec.2 μ ν
    have h1 := blockActionLMatrix_eq_smul_blockSliceAdjointM B.WF₁ B.VA₁ B.WA₁ a (B.dual a) B.unit
      B.hχ₁_unit x y (m_e x) (k_e a) (H := (U₁ a)ᴴ) (ρ := 1) (κ := κ₁ a)
      (fun μ' r' β l ↦ by rw [hIsoA₁ a y x μ', Matrix.conjTranspose_apply, one_mul])
      (B.hWA₁_unit x (m_e x)) (hCap₁' a).choose_spec.2 μ ν
    have hEq := (congrFun (congrFun (B.hL a (B.dual a) x x) ⟨y, μ, ν⟩) ⟨B.unit, m_e x, k_e a⟩).symm
    rw [h1, h0, one_mul, one_mul] at hEq
    simp only [M₁, M₀, weightedSliceAdjointM, Matrix.smul_apply, smul_eq_mul]
    rw [mul_assoc (κ₁ a), ← mul_assoc ((Real.sqrt ((D₁ y : ℝ) / (D₁ x : ℝ)) : ℝ) : ℂ),
      hsqrt_inv (B.hD₁ x) (B.hD₁ y), one_mul,
      mul_assoc (κ₀ a), ← mul_assoc ((Real.sqrt ((D₀ y : ℝ) / (D₀ x : ℝ)) : ℝ) : ℂ),
      hsqrt_inv (B.hD₀ x) (B.hD₀ y), one_mul]
    exact hEq
  have hDim₁ : ∀ a, 0 < B.χ₁ a := fun a ↦ by
    by_contra h0; have h := hκ₁_norm a
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero] at h; exact zero_ne_one h
  have hratio_step (a : Fin r) (y x : Fin s) (hM : 0 < B.M a y x) :
      ((B.χ₀ a : ℝ) / (B.χ₁ a : ℝ)) * ((D₁ y : ℝ) / (D₁ x : ℝ)) = (D₀ y : ℝ) / (D₀ x : ℝ) := by
    let ν₀ : Fin (B.M (B.dual a) x y) := ⟨0, by rw [← hM_dual a y x]; exact hM⟩
    have hprod := congrArg (fun X ↦ (Xᴴ * X) ν₀ ν₀) (hL_rel a y x)
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hM₁_hmul, hM₀_hmul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_mul'] at hprod
    have hsr0 : star ((Real.sqrt ((D₀ y : ℝ) / (D₀ x : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt ((D₀ y : ℝ) / (D₀ x : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsr1 : star ((Real.sqrt ((D₁ y : ℝ) / (D₁ x : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt ((D₁ y : ℝ) / (D₁ x : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hsr0, hsr1] at hprod
    have hsq0 : ((Real.sqrt ((D₀ y : ℝ) / (D₀ x : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt ((D₀ y : ℝ) / (D₀ x : ℝ)) : ℝ) : ℂ) = (((D₀ y : ℝ) / (D₀ x : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hsq1 : ((Real.sqrt ((D₁ y : ℝ) / (D₁ x : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt ((D₁ y : ℝ) / (D₁ x : ℝ)) : ℝ) : ℂ) = (((D₁ y : ℝ) / (D₁ x : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hsimp : (star (κ₁ a) * κ₁ a) * (((D₁ y : ℝ) / (D₁ x : ℝ) : ℝ) : ℂ) =
        (star (κ₀ a) * κ₀ a) * (((D₀ y : ℝ) / (D₀ x : ℝ) : ℝ) : ℂ) := by
      rw [← hsq1, ← hsq0]; linear_combination hprod
    rw [eq_inv_of_mul_eq_one_left (hκ₀_norm a), eq_inv_of_mul_eq_one_left (hκ₁_norm a)] at hsimp
    have hχ₀ne : (B.χ₀ a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (B.hDim₀ a).ne'
    have hmul := congrArg ((B.χ₀ a : ℂ) * ·) hsimp
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hχ₀ne, one_mul] at hmul
    exact Complex.ofReal_injective (by simpa [div_eq_mul_inv] using hmul)
  have hχ₀_dual (a : Fin r) : B.χ₀ (B.dual a) = B.χ₀ a := Nat.cast_injective (R := ℂ) <| by
    have h := Matrix.trace_mul_comm (U₀ a) (U₀ a)ᴴ
    rw [hU₀_mul a, hU₀_hmul a] at h; simpa [Matrix.trace] using h.symm
  have hχ₁_dual (a : Fin r) : B.χ₁ (B.dual a) = B.χ₁ a := Nat.cast_injective (R := ℂ) <| by
    have h := Matrix.trace_mul_comm (U₁ a) (U₁ a)ᴴ
    rw [hU₁_mul a, hU₁_hmul a] at h; simpa [Matrix.trace] using h.symm
  have hχ_eq (a : Fin r) : B.χ₀ a = B.χ₁ a := by
    obtain ⟨y₀, x₀, hM⟩ := B.hM_pos a
    have hM' : 0 < B.M (B.dual a) x₀ y₀ := by rw [← hM_dual a y₀ x₀]; exact hM
    have h1 := hratio_step a y₀ x₀ hM
    have h2 := hratio_step (B.dual a) x₀ y₀ hM'
    rw [hχ₀_dual a, hχ₁_dual a] at h2
    have hD₀x : (D₀ x₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.hD₀ x₀).ne'
    have hD₀y : (D₀ y₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.hD₀ y₀).ne'
    have hD₁x : (D₁ x₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.hD₁ x₀).ne'
    have hD₁y : (D₁ y₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.hD₁ y₀).ne'
    have hsq : ((B.χ₀ a : ℝ) / (B.χ₁ a : ℝ)) ^ 2 = 1 := by
      have hmul1 : (D₁ y₀ : ℝ) / D₁ x₀ * (D₁ x₀ / D₁ y₀) = 1 := by field_simp
      have hmul0 : (D₀ y₀ : ℝ) / D₀ x₀ * (D₀ x₀ / D₀ y₀) = 1 := by field_simp
      calc ((B.χ₀ a : ℝ) / (B.χ₁ a : ℝ)) ^ 2
          = (B.χ₀ a : ℝ) / B.χ₁ a * ((D₁ y₀ : ℝ) / D₁ x₀) *
              ((B.χ₀ a : ℝ) / B.χ₁ a * ((D₁ x₀ : ℝ) / D₁ y₀)) := by
            rw [mul_mul_mul_comm, hmul1, mul_one, pow_two]
        _ = 1 := by rw [h1, h2, hmul0]
    have hpos : 0 < (B.χ₀ a : ℝ) / (B.χ₁ a : ℝ) :=
      div_pos (Nat.cast_pos.mpr (B.hDim₀ a)) (Nat.cast_pos.mpr (hDim₁ a))
    have hdiv1 : (B.χ₀ a : ℝ) / (B.χ₁ a : ℝ) = 1 :=
      (pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).mp hsq
    exact Nat.cast_injective (R := ℝ)
      ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (hDim₁ a).ne')).mp hdiv1)
  have hD_ratio (a : Fin r) (y x : Fin s) (hM : 0 < B.M a y x) :
      (D₁ x : ℝ) / (D₁ y : ℝ) = (D₀ x : ℝ) / (D₀ y : ℝ) := by
    have h := hratio_step a y x hM
    rw [hχ_eq a, div_self (Nat.cast_ne_zero.mpr (hDim₁ a).ne'), one_mul] at h
    simpa only [inv_div] using congrArg Inv.inv h
  let c : Fin r → ℂ := fun a ↦ (κ₁ a)⁻¹ * κ₀ a
  have hκ₁_ne (a : Fin r) : κ₁ a ≠ 0 := fun h0 ↦ by have h := hκ₁_norm a; simp [h0] at h
  have hc_unit (a : Fin r) : star (c a) * c a = 1 := by
    have hχ₀ne : (B.χ₀ a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (B.hDim₀ a).ne'
    calc star (c a) * c a = (star (κ₁ a) * κ₁ a)⁻¹ * (star (κ₀ a) * κ₀ a) := by
          simp only [c, star_mul', star_inv₀, mul_inv]; ring
      _ = (B.χ₁ a : ℂ) * (B.χ₀ a : ℂ)⁻¹ := by
          rw [eq_inv_of_mul_eq_one_left (hκ₁_norm a), inv_inv,
            eq_inv_of_mul_eq_one_left (hκ₀_norm a)]
      _ = 1 := by rw [← hχ_eq a, mul_inv_cancel₀ hχ₀ne]
  have hM₁_eq (a : Fin r) (y x : Fin s) : M₁ a y x = c a • M₀ a y x := by
    ext μ ν
    have hM : 0 < B.M a y x := Nat.zero_lt_of_lt μ.isLt
    have hDr : (D₁ y : ℝ) / (D₁ x : ℝ) = (D₀ y : ℝ) / (D₀ x : ℝ) := by
      simpa only [inv_div] using congrArg Inv.inv (hD_ratio a y x hM)
    have hrel := congrFun (congrFun (hL_rel a y x) μ) ν
    rw [hDr] at hrel; simp only [Matrix.smul_apply, smul_eq_mul] at hrel ⊢
    have hsr_ne : ((Real.sqrt ((D₀ y : ℝ) / (D₀ x : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (div_pos (Nat.cast_pos.mpr (B.hD₀ y)) (Nat.cast_pos.mpr (B.hD₀ x)))).ne'
    have h1 : κ₁ a * M₁ a y x μ ν = κ₀ a * M₀ a y x μ ν := by
      have := mul_right_cancel₀ hsr_ne (show M₁ a y x μ ν * κ₁ a * _ = M₀ a y x μ ν * κ₀ a * _ by
        linear_combination hrel)
      linear_combination this
    calc M₁ a y x μ ν = (κ₁ a)⁻¹ * (κ₁ a * M₁ a y x μ ν) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hκ₁_ne a), one_mul]
      _ = c a * M₀ a y x μ ν := by rw [h1, ← mul_assoc]
  { hw := fun x ↦ Nat.cast_pos.mpr (B.hD₀ x)
    hO₀_row := hO₀_row, hO₀_col := hO₀_col, hO₁_row := hO₁_row, hO₁_col := hO₁_col
    hCompF₀ := fusion_complete_of_unitary hd₀ hO₀_col B.hF₀ hIsoF₀
    hCompF₁ := fusion_complete_of_unitary hd₁ hO₁_col B.hF₁ hIsoF₁
    hIsoF₀ := hIsoF₀, hIsoF₁ := hIsoF₁
    hCompA₀ := fun a ↦ (actionGram_and_complete_of_blockScalarGram B.hD₀ hGram₀ (hO₀_col a)
      (B.hA₀ a)).2.2.2.2.2
    hCompA₁ := fun a ↦ (actionGram_and_complete_of_blockScalarGram B.hD₁ hGram₁ (hO₁_col a)
      (B.hA₁ a)).2.2.2.2.2
    hIsoA₀ := hIsoA₀, hIsoA₁ := hIsoA₁
    U₀ := U₀, U₁ := U₁
    hU₀_mul := hU₀_mul, hU₀_hmul := hU₀_hmul, hU₁_mul := hU₁_mul, hU₁_hmul := hU₁_hmul
    hT₀ := hT₀, hT₁ := hT₁, M₀ := M₀, M₁ := M₁
    hM₀_mul := hM₀_mul, hM₀_hmul := hM₀_hmul
    c := c, hc_unit := hc_unit, hM₁_eq := hM₁_eq
    hFrob₀ := fun a y x μ α r' k ↦ weightedSliceAdjointM_frob B.hD₀ hGram₀ (hO₀_col a)
      (hO₀_col (B.dual a)) (hT₀ a) (B.hA₀ a) (B.hA₀ (B.dual a)) y x μ α r' k
    hFrob₁ := fun a y x μ α r' k ↦ by
      rw [← hD_ratio a y x (Nat.zero_lt_of_lt μ.isLt)]
      exact weightedSliceAdjointM_frob B.hD₁ hGram₁ (hO₁_col a) (hO₁_col (B.dual a))
        (hT₁ a) (B.hA₁ a) (B.hA₁ (B.dual a)) y x μ α r' k }

/-- **Constructive `WeightedFrobeniusReciprocity` from periodic physical adjoint duality:**
eliminates hand-supplied unitary bond gauges `U₀, U₁` via
`exists_unitaryBondGauge_of_isPeriodicAdjointFamily`. Source: GLM23, Section 5. -/
def ofPeriodicAdjoint (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {γ₀ γ₁ : Fin s → ℝ}
    (hDual : Function.Involutive B.dual) (k_e : ∀ a : Fin r, Fin (B.N a (B.dual a) B.unit))
    (hO₀_row : ∀ a i j, ∑ k, B.O₀ a (i, k) * (B.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₀_col : ∀ a i j, ∑ k, (B.O₀ a (k, i))ᴴ * B.O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁_row : ∀ a i j, ∑ k, B.O₁ a (i, k) * (B.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₁_col : ∀ a i j, ∑ k, (B.O₁ a (k, i))ᴴ * B.O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoF₀ : ∀ a b c μ, B.VF₀ a b c μ = (B.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, B.VF₁ a b c μ = (B.WF₁ a b c μ)ᴴ)
    (hIsoA₀ : ∀ a x y μ, B.VA₀ a x y μ = (B.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, B.VA₁ a x y μ = (B.WA₁ a x y μ)ᴴ)
    (hGram₀ : IsBlockScalarPhysicalGram B.A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram B.A₁ γ₁)
    (hPer₀ : MPOTensor.IsPeriodicAdjointFamily B.O₀ B.dual)
    (hPer₁ : MPOTensor.IsPeriodicAdjointFamily B.O₁ B.dual) :
    WeightedFrobeniusReciprocity B (fun x ↦ (D₀ x : ℝ)) :=
  have hDim₁ : ∀ a, 0 < B.χ₁ a := fun a ↦ by
    by_contra h0
    have hχ0 : B.χ₁ a = 0 := Nat.eq_zero_of_not_pos h0
    have hu1 : 0 < B.χ₁ B.unit := by rw [B.hχ₁_unit]; exact Nat.zero_lt_one
    have hret := congrFun (congrFun ((B.hF₁ a (B.dual a)).retract ⟨B.unit, k_e a⟩)
      ⟨0, hu1⟩) ⟨0, hu1⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hret
    have hempty : B.χ₁ a * B.χ₁ (B.dual a) = 0 := by rw [hχ0, zero_mul]
    rw [← (finCongr hempty).symm.sum_comp] at hret; simp at hret
  have hU₀ := fun a ↦ exists_unitaryBondGauge_of_isPeriodicAdjointFamily hPer₀ hDual B.hDim₀
    B.hNorm₀ hO₀_row hO₀_col a
  have hU₁ := fun a ↦ exists_unitaryBondGauge_of_isPeriodicAdjointFamily hPer₁ hDual hDim₁
    B.hNorm₁ hO₁_row hO₁_col a
  ofBlockScalarGram B k_e hO₀_row hO₀_col hO₁_row hO₁_col hIsoF₀ hIsoF₁ hIsoA₀ hIsoA₁
    hGram₀ hGram₁ (fun a ↦ (hU₀ a).choose) (fun a ↦ (hU₁ a).choose)
    (fun a ↦ (hU₀ a).choose_spec.1) (fun a ↦ (hU₀ a).choose_spec.2.1)
    (fun a ↦ (hU₁ a).choose_spec.1) (fun a ↦ (hU₁ a).choose_spec.2.1)
    (fun a ↦ (hU₀ a).choose_spec.2.2) (fun a ↦ (hU₁ a).choose_spec.2.2)

/-- **Constructive `WeightedFrobeniusReciprocity` with purely combinatorial Perron--Frobenius
NIM-rep weights:** given `MPOTensor.IsFusionRing B.N B.unit B.dual` and periodic adjoint duality
of unitary normal MPOs under `IsBlockScalarPhysicalGram`, derives `WeightedFrobeniusReciprocity`
for `w t = ∑ c, ∑ x, perronFrobeniusDim B.N c * M c x t` with zero hand-supplied weights, gauges,
reciprocity intertwiners, or phase factors. Source: GLM23, Section 5. -/
def ofFusionRingPeriodicAdjoint (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {γ₀ γ₁ : Fin s → ℝ}
    (hN : MPOTensor.IsFusionRing B.N B.unit B.dual)
    (hO₀_row : ∀ a i j, ∑ k, B.O₀ a (i, k) * (B.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₀_col : ∀ a i j, ∑ k, (B.O₀ a (k, i))ᴴ * B.O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁_row : ∀ a i j, ∑ k, B.O₁ a (i, k) * (B.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₁_col : ∀ a i j, ∑ k, (B.O₁ a (k, i))ᴴ * B.O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoF₀ : ∀ a b c μ, B.VF₀ a b c μ = (B.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, B.VF₁ a b c μ = (B.WF₁ a b c μ)ᴴ)
    (hIsoA₀ : ∀ a x y μ, B.VA₀ a x y μ = (B.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, B.VA₁ a x y μ = (B.WA₁ a x y μ)ᴴ)
    (hGram₀ : IsBlockScalarPhysicalGram B.A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram B.A₁ γ₁)
    (hPer₀ : MPOTensor.IsPeriodicAdjointFamily B.O₀ B.dual)
    (hPer₁ : MPOTensor.IsPeriodicAdjointFamily B.O₁ B.dual) :
    WeightedFrobeniusReciprocity B
      (fun t ↦ ∑ c, ∑ x, MPOTensor.perronFrobeniusDim B.N c * (B.M c x t : ℝ)) :=
  let k_e (a : Fin r) : Fin (B.N a (B.dual a) B.unit) :=
    ⟨0, by rw [hN.apply_unit a (B.dual a)]; simp⟩
  let F₀ := ofPeriodicAdjoint B hN.dual_dual k_e hO₀_row hO₀_col hO₁_row hO₁_col
    hIsoF₀ hIsoF₁ hIsoA₀ hIsoA₁ hGram₀ hGram₁ hPer₀ hPer₁
  let w : Fin s → ℝ := fun t ↦ ∑ c, ∑ x, MPOTensor.perronFrobeniusDim B.N c * (B.M c x t : ℝ)
  have hχ_pf (a : Fin r) : MPOTensor.perronFrobeniusDim B.N a = (B.χ₀ a : ℝ) := by
    refine MPOTensor.perronFrobeniusDim_eq_of_pos_right_eigenvector
      (fun c ↦ Nat.cast_pos.mpr (B.hDim₀ c)) fun b ↦ ?_
    have htr := congrArg Matrix.trace (F₀.hCompF₀ a b)
    simp only [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
    have hLHS : ∑ c : Fin r, ∑ μ : Fin (B.N a b c),
        Matrix.trace (B.WF₀ a b c μ * B.VF₀ a b c μ) =
        ∑ c : Fin r, (B.N a b c : ℂ) * (B.χ₀ c : ℂ) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h1 (μ : Fin (B.N a b c)) :
          Matrix.trace (B.WF₀ a b c μ * B.VF₀ a b c μ) = (B.χ₀ c : ℂ) := by
        rw [Matrix.trace_mul_comm, (B.hF₀ a b).retract ⟨c, μ⟩, Matrix.trace_one, Fintype.card_fin]
      simp [h1]
    rw [hLHS, Nat.cast_mul] at htr
    exact_mod_cast (show (∑ c : Fin r, (B.N a b c : ℂ) * (B.χ₀ c : ℂ)) =
      (B.χ₀ a : ℂ) * (B.χ₀ b : ℂ) from htr)
  have hcard (a b : Fin r) (x y : Fin s) :
      ∑ c : Fin r, B.M c x y * B.N a b c = ∑ z : Fin s, B.M a z y * B.M b x z := by
    have hinv := MPOTensor.actionLMatrix_inverse B.VF₀ B.WF₀ B.VA₀ B.WA₀ B.hF₀ B.hA₀
      hGram₀.isNormal B.hD₀ a b x y Nat.one_pos B.hSpan₀
    have htr := Matrix.trace_mul_comm (actionLMatrix B.WF₀ B.VA₀ B.WA₀ a b x y)
      (MPOTensor.inverseActionLMatrix B.VF₀ B.VA₀ B.WA₀ a b x y)
    rw [hinv.1, hinv.2, Matrix.trace_one, Matrix.trace_one] at htr
    have hnat : Fintype.card (MPOTensor.FusionActionMultiplicity B.N B.M a b x y) =
        Fintype.card (MPOTensor.SequentialActionMultiplicity B.M a b x y) :=
      Nat.cast_injective (R := ℂ) htr.symm
    simpa only [MPOTensor.FusionActionMultiplicity, MPOTensor.SequentialActionMultiplicity,
      Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] using hnat
  have hw_pos (t : Fin s) : 0 < w t := by
    have h1 : MPOTensor.perronFrobeniusDim B.N B.unit * (B.M B.unit t t : ℝ) = 1 := by
      rw [hN.perronFrobeniusDim_unit, B.hM_unit t t]; simp
    exact lt_of_lt_of_le (by linarith) ((Finset.single_le_sum
      (f := fun x ↦ MPOTensor.perronFrobeniusDim B.N B.unit * (B.M B.unit x t : ℝ))
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (Finset.mem_univ t)).trans
      (Finset.single_le_sum (f := fun c ↦ ∑ x, MPOTensor.perronFrobeniusDim B.N c * (B.M c x t : ℝ))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (Finset.mem_univ B.unit)))
  have hEig (a : Fin r) (t : Fin s) : ∑ x : Fin s, (B.M a x t : ℝ) * w x = (B.χ₀ a : ℝ) * w t := by
    rw [← hχ_pf a]
    have hsum_dc (f : Fin r) :
        (∑ c, MPOTensor.perronFrobeniusDim B.N c * (B.N a c f : ℝ)) =
          MPOTensor.perronFrobeniusDim B.N a * MPOTensor.perronFrobeniusDim B.N f := by
      have hch := (hN.isFusionCharacter_perronFrobeniusDim.2 (B.dual a) f).symm
      rw [hN.perronFrobeniusDim_dual] at hch
      exact (Finset.sum_congr rfl fun c _ ↦ by rw [hN.frobenius_left a c f, mul_comm]).trans hch
    calc ∑ x, (B.M a x t : ℝ) * w x
        = ∑ c, ∑ u, MPOTensor.perronFrobeniusDim B.N c *
            ∑ f, (B.M f u t : ℝ) * (B.N a c f : ℝ) := by
          simp only [w, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm.trans <|
            Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.mul_sum, show (∑ x, (B.M a x t : ℝ) *
              (MPOTensor.perronFrobeniusDim B.N c * (B.M c u x : ℝ))) =
              MPOTensor.perronFrobeniusDim B.N c * ∑ x, (B.M a x t : ℝ) * (B.M c u x : ℝ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
          exact congrArg _ (by exact_mod_cast (hcard a c u t).symm)
      _ = ∑ f, ∑ u, (∑ c, MPOTensor.perronFrobeniusDim B.N c * (B.N a c f : ℝ)) *
            (B.M f u t : ℝ) := by
          simp_rw [Finset.mul_sum]
          exact ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl
            fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans Finset.sum_comm).trans <|
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
                Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
      _ = MPOTensor.perronFrobeniusDim B.N a * w t := by
          simp_rw [hsum_dc, w, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  F₀.ofPosLeftEigenvector w hw_pos hEig

end WeightedFrobeniusReciprocity

/-- **All 15 Böhm--Nill--Szlachányi C\*-weak-Hopf axioms directly from fusion-ring periodic adjoint
duality and block-scalar endpoint physical Gram matrices**, with zero hand-supplied weights,
unitary bond gauges, reciprocity intertwiners, or phase factors.
Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Section 5 and Appendix B. -/
theorem isBNSWeakHopfData_ofFusionRingPeriodicAdjoint
    {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁)
    {γ₀ γ₁ : Fin s → ℝ} (hN : MPOTensor.IsFusionRing B.N B.unit B.dual)
    (hO₀_row : ∀ a i j, ∑ k, B.O₀ a (i, k) * (B.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₀_col : ∀ a i j, ∑ k, (B.O₀ a (k, i))ᴴ * B.O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁_row : ∀ a i j, ∑ k, B.O₁ a (i, k) * (B.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₁_col : ∀ a i j, ∑ k, (B.O₁ a (k, i))ᴴ * B.O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoF₀ : ∀ a b c μ, B.VF₀ a b c μ = (B.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, B.VF₁ a b c μ = (B.WF₁ a b c μ)ᴴ)
    (hIsoA₀ : ∀ a x y μ, B.VA₀ a x y μ = (B.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, B.VA₁ a x y μ = (B.WA₁ a x y μ)ᴴ)
    (hGram₀ : IsBlockScalarPhysicalGram B.A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram B.A₁ γ₁)
    (hPer₀ : MPOTensor.IsPeriodicAdjointFamily B.O₀ B.dual)
    (hPer₁ : MPOTensor.IsPeriodicAdjointFamily B.O₁ B.dual) :
    let F := WeightedFrobeniusReciprocity.ofFusionRingPeriodicAdjoint B hN hO₀_row hO₀_col
      hO₁_row hO₁_col hIsoF₀ hIsoF₁ hIsoA₀ hIsoA₁ hGram₀ hGram₁ hPer₀ hPer₁
    let W := JointMixedFusionData.ofWeightedFrobeniusReciprocity F
    IsBNSWeakHopfData W.boundaryStar W.weakHopfRepresentation.pullThrough
      W.weakHopfRepresentation.integral :=
  JointMixedFusionData.weakHopfAxioms_of_weightedFrobeniusReciprocity
    (WeightedFrobeniusReciprocity.ofFusionRingPeriodicAdjoint B hN hO₀_row hO₀_col
      hO₁_row hO₁_col hIsoF₀ hIsoF₁ hIsoA₀ hIsoA₁ hGram₀ hGram₁ hPer₀ hPer₁)

end MPSTensor.MPOSymmetry
