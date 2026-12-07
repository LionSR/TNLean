/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointFusionGramWhitening
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionWeightedWeakHopfRealization

/-!
# Automatic periodic physical adjoint closure and fusion-Gram extraction from action L-matrices

Establishes the single-endpoint structural consequences of column-unitary normal MPOs and raw
(non-isometric) fusion and action decompositions:

* `exists_unitaryBondGauge_of_fusionRing_unitary`: derives two-sided unitary bond gauges
  intertwining `physicalAdjointTensor (O a)` with `O (dual a)` — and hence
  `MPOTensor.IsPeriodicAdjointFamily O dual` — directly from column-unitary normal MPOs with a
  unit block and a raw unit fusion channel `Fin (N a (dual a) unit)`.
* `isUnitaryMultiBlockLSymbol_actionLMatrix_of_nonisometric`: Gram-square-root whitening of both
  raw fusion and raw action intertwiners yields isometric maps and a unitary `actionLMatrix`.
* `fusionGramMatrix_eq_actionLMatrix_gram`: under isometric action maps, `fusionGramMatrix WF` is
  recovered entrywise from `(actionLMatrix WF VA WA)ᴴ * actionLMatrix WF VA WA`.
* `supportWhitening_smul_sq`: positive scalar scaling law for `Matrix.PosSemidef.supportWhitening`
  on positive-definite matrices (`H₁ = t^2 • H₀ → H₁^{-1/2} = t⁻¹ • H₀^{-1/2}`).

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Sections 3 and 5 (`REsubmission.tex`,
  lines 517--605 and 1580--1777).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix BigOperators Kronecker ComplexOrder
open MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (actTensor mulTensor physicalAdjointTensor actionLMatrix
  kronId idKron mulTensorAssocMatrix mulTensorAssocInvMatrix
  fusionThenActionSynthesis sequentialActionAnalysis)

noncomputable section

namespace MPSTensor.MPOSymmetry

section AutomaticPeriodicAdjoint

variable {d r : ℕ} {χ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ}

private theorem mul_eq_one_comm_of_equiv {m n : ℕ} (e : Fin m ≃ Fin n)
    {A : Matrix (Fin n) (Fin m) ℂ} {B : Matrix (Fin m) (Fin n) ℂ} (hBA : B * A = 1) :
    A * B = 1 := by
  let A' : Matrix (Fin m) (Fin m) ℂ := fun i j ↦ A (e i) j
  let B' : Matrix (Fin m) (Fin m) ℂ := fun i j ↦ B i (e j)
  have h1 : B' * A' = 1 := by
    ext i j
    change ∑ k : Fin m, B i (e k) * A (e k) j = if i = j then 1 else 0
    rw [e.sum_comp (fun x ↦ B i x * A x j)]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hBA i) j
  have h2 : A' * B' = 1 := mul_eq_one_comm.mp h1
  ext p q
  obtain ⟨i, rfl⟩ := e.surjective p
  obtain ⟨j, rfl⟩ := e.surjective q
  have h2ij := congrFun (congrFun h2 i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h2ij
  simpa [A', B', Matrix.mul_apply, Matrix.one_apply] using h2ij

private theorem le_of_left_inv_matrix {m n : ℕ} {V : Matrix (Fin n) (Fin m) ℂ}
    (hV : Vᴴ * V = 1) : m ≤ n := by
  have hinj : Function.Injective (Matrix.mulVecLin V) := fun x y hxy ↦ by
    have h1 := congrArg (Vᴴ *ᵥ ·) hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hV] using h1
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- **Automatic periodic physical adjoint closure from fusion-ring unitarity.**
Given column-unitary normal MPOs `O a` with a unit block (`χ unit = 1`, `O unit = δ 1`), an
involution `dual`, raw (non-isometric) exact biorthogonal fusion `hF`, and a unit fusion channel
`k_e a : Fin (N a (dual a) unit)` for every `a`, derives both:
1. two-sided unitary bond gauges `U a` intertwining `physicalAdjointTensor (O a)` with `O (dual a)`,
2. `MPOTensor.IsPeriodicAdjointFamily O dual`.
Source: GLM23, Section 5 and Appendix A. -/
theorem exists_unitaryBondGauge_of_fusionRing_unitary
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {unit : Fin r} {dual : Fin r → Fin r}
    (hDual : Function.Involutive dual)
    (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    (hχ_unit : χ unit = 1)
    (hO_unit : ∀ i j : Fin d, O unit (i, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (k_e : ∀ a : Fin r, Fin (N a (dual a) unit)) :
    (∀ a : Fin r, ∃ U : Matrix (Fin (χ a)) (Fin (χ (dual a))) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ i j, physicalAdjointTensor (O a) (i, j) = U * O (dual a) (i, j) * Uᴴ) ∧
    MPOTensor.IsPeriodicAdjointFamily O dual := by
  have hO_row : ∀ a i j, ∑ k, O a (i, k) * (O a (j, k))ᴴ = if i = j then 1 else 0 :=
    fun a ↦ (rowUnitary_iff_colUnitary (O := O a)).mpr (hO_col a)
  let u₀ : Fin (χ unit) := ⟨0, by omega⟩
  have hIso (a : Fin r) :
      ∃ V : Matrix (Fin (χ (dual a))) (Fin (χ a)) ℂ,
        Vᴴ * V = 1 ∧
        ∀ i j, V * physicalAdjointTensor (O a) (i, j) = O (dual a) (i, j) * V := by
    let b := dual a
    let K : Matrix (Fin (χ a)) (Fin (χ b)) ℂ :=
      fun β β' ↦ WF a b unit (k_e a) (finProdFinEquiv (β, β')) u₀
    have hInter (i j : Fin d) :
        mulTensor (O a) (O b) (i, j) * WF a b unit (k_e a) =
          WF a b unit (k_e a) * O unit (i, j) := by
      rw [(hF a b).letter (i, j), Matrix.sum_mul,
        Finset.sum_eq_single (⟨unit, k_e a⟩ : Σ c, Fin (N a b c))]
      · rw [Matrix.mul_assoc, (hF a b).retract ⟨unit, k_e a⟩, Matrix.mul_one]
      · intro q _ hq
        rw [Matrix.mul_assoc, (hF a b).orthogonal q ⟨unit, k_e a⟩ hq, Matrix.mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hKeq (i j : Fin d) :
        ∑ k : Fin d, O a (i, k) * K * (O b (k, j))ᵀ = if i = j then K else 0 := by
      ext α α'
      have h := congrFun (congrFun (hInter i j) (finProdFinEquiv (α, α'))) u₀
      have hRHS : (WF a b unit (k_e a) * O unit (i, j)) (finProdFinEquiv (α, α')) u₀ =
          (if i = j then K else 0) α α' := by
        rw [hO_unit i j]; by_cases hij : i = j
        · subst hij; simp [K]
        · simp [hij]
      have hLHS : (mulTensor (O a) (O b) (i, j) * WF a b unit (k_e a))
            (finProdFinEquiv (α, α')) u₀ =
          (∑ k : Fin d, O a (i, k) * K * (O b (k, j))ᵀ) α α' := by
        rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
          MPOTensor.mulTensor_apply]
        have hmul (β : Fin (χ a)) (β' : Fin (χ b)) :
            ((∑ k : Fin d, O a (i, k) ⊗ₖ O b (k, j)).submatrix
                finProdFinEquiv.symm finProdFinEquiv.symm)
              (finProdFinEquiv (α, α')) (finProdFinEquiv (β, β')) =
              ∑ k : Fin d, O a (i, k) α β * O b (k, j) α' β' := by
          simp [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
        simp_rw [hmul]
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
        exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← hLHS, h, hRHS]
    have hKadj (l j : Fin d) : K * (O b (l, j))ᵀ = (O a (j, l))ᴴ * K := by
      calc K * (O b (l, j))ᵀ
          = ∑ k : Fin d, (if l = k then (1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) else 0) * K *
              (O b (k, j))ᵀ := by
              rw [Finset.sum_eq_single l (fun _ _ hlk ↦ by simp [Ne.symm hlk]) (by simp)]; simp
        _ = ∑ k : Fin d, (∑ i : Fin d, (O a (i, l))ᴴ * O a (i, k)) * K * (O b (k, j))ᵀ := by
              simp_rw [hO_col a]
        _ = ∑ i : Fin d, (O a (i, l))ᴴ * (∑ k : Fin d, O a (i, k) * K * (O b (k, j))ᵀ) := by
              simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]; exact Finset.sum_comm
        _ = (O a (j, l))ᴴ * K := by
              simp_rw [hKeq]
              rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij]) (by simp)]; simp
    have hKinter (l j : Fin d) :
        Kᵀ * physicalAdjointTensor (O a) (l, j) = O b (l, j) * Kᵀ := by
      have ht := (congrArg Matrix.transpose (hKadj l j)).symm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at ht
      have hP : ((O a (j, l))ᴴ)ᵀ = physicalAdjointTensor (O a) (l, j) := by
        ext u v; simp [MPOTensor.physicalAdjointTensor_apply, Matrix.conjTranspose_apply]
      simpa only [hP] using ht
    have hMb_col : ∑ p : Fin d × Fin d, (O b p)ᴴ * O b p = (d : ℂ) • 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [show ∀ j, ∑ i : Fin d, (O b (i, j))ᴴ * O b (i, j) = 1 from fun j ↦ by
        simpa using hO_col b j j]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    have hPa_col : ∑ p : Fin d × Fin d,
        (physicalAdjointTensor (O a) p)ᴴ * physicalAdjointTensor (O a) p = (d : ℂ) • 1 := by
      rw [Fintype.sum_prod_type]
      have h1 (i : Fin d) : ∑ j : Fin d,
          (physicalAdjointTensor (O a) (i, j))ᴴ * physicalAdjointTensor (O a) (i, j) = 1 := by
        ext u v
        have hs := congrArg star (congrFun (congrFun (hO_col a i i) u) v)
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          ↓reduceIte, star_sum, star_mul', star_star, apply_ite star, star_one, star_zero] at hs ⊢
        simpa only [MPOTensor.physicalAdjointTensor_apply, Complex.star_def,
          Complex.conj_conj] using hs
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    have hPa_row : ∑ p : Fin d × Fin d,
        physicalAdjointTensor (O a) p * (physicalAdjointTensor (O a) p)ᴴ = (d : ℂ) • 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have h1 (j : Fin d) : ∑ i : Fin d,
          physicalAdjointTensor (O a) (i, j) * (physicalAdjointTensor (O a) (i, j))ᴴ = 1 := by
        ext u v
        have hs := congrArg star (congrFun (congrFun (hO_row a j j) u) v)
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          ↓reduceIte, star_sum, star_mul', star_star, apply_ite star, star_one, star_zero] at hs ⊢
        simpa only [MPOTensor.physicalAdjointTensor_apply, Complex.star_def,
          Complex.conj_conj] using hs
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    let X : Matrix (Fin (χ a)) (Fin (χ a)) ℂ := (Kᵀ)ᴴ * Kᵀ
    have hCommP : ∀ p : Fin d × Fin d,
        X * physicalAdjointTensor (O a) p = physicalAdjointTensor (O a) p * X :=
      conjTranspose_mul_commute_of_doubleSum hMb_col hPa_col hPa_row Kᵀ (fun ⟨l, j⟩ ↦ hKinter l j)
    have hCommO : ∀ q : Fin d × Fin d, X.map (starRingEnd ℂ) * O a q =
        O a q * X.map (starRingEnd ℂ) := fun ⟨j, i⟩ ↦ by
      ext u v
      have h := congrArg (starRingEnd ℂ) (congrFun (congrFun (hCommP (i, j)) u) v)
      simpa only [Matrix.mul_apply, Matrix.map_apply, MPOTensor.physicalAdjointTensor_apply,
        map_sum, map_mul, Complex.star_def, Complex.conj_conj] using h
    obtain ⟨lam, hlam⟩ := (hNorm a).eq_smul_one_of_commute hCommO
    have hX : X = star lam • 1 := by
      have hm := congrArg (Matrix.map · (starRingEnd ℂ)) hlam
      have hXX : (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X := by ext u v; simp
      rw [hXX] at hm; rw [hm]; ext u v; by_cases huv : u = v <;> simp [huv]
    have hKne : ∃ β₀ β₁, K β₀ β₁ ≠ 0 := by
      by_contra hall; push Not at hall
      have hret := congrFun (congrFun ((hF a b).retract ⟨unit, k_e a⟩) u₀) u₀
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hret
      have hz : (∑ p : Fin (χ a * χ b), VF a b unit (k_e a) u₀ p * WF a b unit (k_e a) p u₀) =
          0 := by
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun β' _ ↦ by
          change VF a b unit (k_e a) u₀ (finProdFinEquiv (β, β')) * K β β' = 0
          rw [hall β β', mul_zero]
      rw [hz] at hret; exact zero_ne_one hret
    obtain ⟨β₀, β₁, hKβ⟩ := hKne
    let rR : ℝ := ∑ β' : Fin (χ b), ‖K β₀ β'‖ ^ 2
    have hlam_eq : star lam = (rR : ℂ) := by
      have h0 := congrFun (congrFun hX β₀) β₀
      simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h0
      exact h0.symm
    have hr_pos : 0 < rR :=
      lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hKβ))
        (Finset.single_le_sum (f := fun β' ↦ ‖K β₀ β'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ β₁))
    let V : Matrix (Fin (χ b)) (Fin (χ a)) ℂ := ((Real.sqrt rR : ℝ) : ℂ)⁻¹ • Kᵀ
    refine ⟨V, ?_, fun i j ↦ ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀,
        Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hr_pos.le]
      change (rR : ℂ)⁻¹ • X = 1
      rw [hX, hlam_eq, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
    · simp only [V, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg (((Real.sqrt rR : ℝ) : ℂ)⁻¹ • ·) (hKinter i j)
  have hχ_dual (a : Fin r) : χ a = χ (dual a) := by
    obtain ⟨V₁, hV₁, -⟩ := hIso a
    obtain ⟨V₂, hV₂, -⟩ := hIso (dual a)
    exact Nat.le_antisymm (le_of_left_inv_matrix hV₁)
      (by simpa only [hDual a] using le_of_left_inv_matrix hV₂)
  have hU : ∀ a : Fin r, ∃ U : Matrix (Fin (χ a)) (Fin (χ (dual a))) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ i j, physicalAdjointTensor (O a) (i, j) = U * O (dual a) (i, j) * Uᴴ := fun a ↦ by
    obtain ⟨V, hVhV, hVinter⟩ := hIso a
    have hVVh : V * Vᴴ = 1 := mul_eq_one_comm_of_equiv (finCongr (hχ_dual a)) hVhV
    refine ⟨Vᴴ, by simpa using hVhV, by simpa using hVVh, fun i j ↦ ?_⟩
    calc physicalAdjointTensor (O a) (i, j)
        = (Vᴴ * V) * physicalAdjointTensor (O a) (i, j) := by rw [hVhV, Matrix.one_mul]
      _ = Vᴴ * (V * physicalAdjointTensor (O a) (i, j)) := by rw [Matrix.mul_assoc]
      _ = Vᴴ * (O (dual a) (i, j) * V) := by rw [hVinter i j]
      _ = Vᴴ * O (dual a) (i, j) * (Vᴴ)ᴴ := by simp [Matrix.mul_assoc]
  refine ⟨hU, fun a L _ ↦ ?_⟩
  obtain ⟨U, hUUh, hUhU, hT⟩ := hU a
  rw [MPOTensor.mpo_eq_of_conj hUUh hUhU (fun i j ↦ (hT i j).symm) L]
  ext σ τ; rw [MPOTensor.mpo_physicalAdjointTensor]; rfl

end AutomaticPeriodicAdjoint

section SingleEndpointAndGramComparison

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- **Automatic unitarity of `actionLMatrix` after whitening raw non-isometric fusion and action.**
On a single endpoint with column-unitary normal pairwise distinct MPOs `O` and
`IsBlockScalarPhysicalGram A γ`, whitening raw `(VF, WF)` via `orthonormalizeFusion` and raw
`(VA, WA)` via `orthonormalizeBlockAction` produces isometric fusion and action intertwiners whose
`actionLMatrix` is unitary (`IsUnitaryMultiBlockLSymbol`). Source: GLM23, Sections 3 and 5. -/
theorem isUnitaryMultiBlockLSymbol_actionLMatrix_of_nonisometric
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hd : 0 < d) (hDim : ∀ a, 0 < χ a) (hD : ∀ x, 0 < D x)
    (hNorm : ∀ a, Kraus.IsNormal (O a)) (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    (hGram : IsBlockScalarPhysicalGram A γ)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    {unit : Fin r} (hχ_unit : χ unit = 1)
    (hM_unit : ∀ x y : Fin s, M unit x y = if x = y then 1 else 0)
    (hVA_unit : ∀ x μ r' k α,
      VA unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA_unit : ∀ x μ α k r',
      WA unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0) :
    let VF' := orthonormalizeFusionVF hd hDim hNorm hDistinct hO_col hF
    let WF' := orthonormalizeFusionWF hd hDim hNorm hDistinct hO_col hF
    let G := actionWhiteningGauge hD hGram hO_col hA
    let VA' := blockMultGaugeAnalysis G VA
    let WA' := blockMultGaugeSynthesis G WA
    (∀ a b c μ, VF' a b c μ = (WF' a b c μ)ᴴ) ∧
    (∀ a x y μ, VA' a x y μ = (WA' a x y μ)ᴴ) ∧
    IsUnitaryMultiBlockLSymbol (actionLMatrix WF' VA' WA') := by
  obtain ⟨hF', hIsoF'⟩ := orthonormalizeFusion hd hDim hNorm hDistinct hO_col hF
  obtain ⟨hA', hIsoA', -, -, -⟩ := orthonormalizeBlockAction hD hGram hO_col
    (orthonormalizeFusionWF hd hDim hNorm hDistinct hO_col hF) hA hχ_unit hM_unit
    hVA_unit hWA_unit
  exact ⟨hIsoF', hIsoA', isUnitaryMultiBlockLSymbol_actionLMatrix_of_isometric hF' hA'
    hGram.isNormal hD Nat.one_pos hGram.wordTupleSpanTop_one hIsoF' hIsoA'⟩

/-- **Fusion Gram matrix recovery from `actionLMatrix` under isometric actions.**
When `VA = WAᴴ` (with column-unitary normal distinct `O` and `IsBlockScalarPhysicalGram A γ`),
every entry of `fusionGramMatrix WF a b c` equals the corresponding diagonal-block entry of
`(actionLMatrix WF VA WA a b x y)ᴴ * actionLMatrix WF VA WA a b x y` for any witness
`k : Fin (M c x y)`. Source: GLM23, Sections 3 and 5. -/
theorem fusionGramMatrix_eq_actionLMatrix_gram
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hd : 0 < d) (hDim : ∀ a, 0 < χ a) (hD : ∀ x, 0 < D x)
    (hNorm : ∀ a, Kraus.IsNormal (O a)) (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    (hGram : IsBlockScalarPhysicalGram A γ)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (hIsoA : ∀ a x y μ, VA a x y μ = (WA a x y μ)ᴴ)
    (a b c : Fin r) (x y : Fin s) (k : Fin (M c x y)) (μ₁ μ₂ : Fin (N a b c)) :
    fusionGramMatrix WF a b c μ₁ μ₂ =
      ((actionLMatrix WF VA WA a b x y)ᴴ * actionLMatrix WF VA WA a b x y)
        ⟨c, k, μ₁⟩ ⟨c, k, μ₂⟩ := by
  have hGrF := fusionGram_and_inversion_of_unitary hd hDim hNorm hDistinct hO_col hF
  have hCompA (a' : Fin r) (x' : Fin s) :
      ∑ y' : Fin s, ∑ i : Fin (M a' x' y'), WA a' x' y' i * VA a' x' y' i = 1 :=
    (actionGram_and_complete_of_blockScalarGram hD hGram (hO_col a') (hA a')).2.2.2.2.2 x'
  have hkron_adj {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (k' : ℕ) :
      (kronId X k')ᴴ = kronId Xᴴ k' := by
    ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [kronId, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero,
      eq_comm]
  have hid_adj {m n : ℕ} (k' : ℕ) (X : Matrix (Fin m) (Fin n) ℂ) :
      (idKron k' X)ᴴ = idKron k' Xᴴ := by
    ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [idKron, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero,
      eq_comm]
  have hassoc_adj : (mulTensorAssocInvMatrix (χ a) (χ b) (D x))ᴴ =
      mulTensorAssocMatrix (χ a) (χ b) (D x) := by
    ext p q
    simp only [mulTensorAssocInvMatrix, mulTensorAssocMatrix, Matrix.conjTranspose_apply,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      apply_ite star, star_one, star_zero, eq_comm, Equiv.eq_symm_apply]
  let S (y' : Fin s) (p : MPOTensor.SequentialActionMultiplicity M a b x y') :
      Matrix (Fin (D y')) (Fin (χ a * χ b * D x)) ℂ :=
    sequentialActionAnalysis VA a b x (MPOTensor.sequentialActionPathEquiv a b x ⟨y', p⟩)
  have hSeqComp : ∑ y' : Fin s, ∑ p : MPOTensor.SequentialActionMultiplicity M a b x y',
      (S y' p)ᴴ * S y' p = 1 := by
    let P := mulTensorAssocMatrix (χ a) (χ b) (D x)
    let Pi := mulTensorAssocInvMatrix (χ a) (χ b) (D x)
    have hterm (y' z : Fin s) (i : Fin (M a z y')) (j : Fin (M b x z)) :
        (S y' ⟨z, i, j⟩)ᴴ * S y' ⟨z, i, j⟩ =
          P * idKron (χ a) (WA b x z j) * (WA a z y' i * VA a z y' i) *
            idKron (χ a) (VA b x z j) * Pi := by
      dsimp only [S, MPOTensor.sequentialActionPathEquiv, Equiv.coe_fn_mk, sequentialActionAnalysis]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hassoc_adj, hid_adj, hIsoA a z y' i,
        hIsoA b x z j, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc, P, Pi]
    have h1 : (∑ y' : Fin s, ∑ p : MPOTensor.SequentialActionMultiplicity M a b x y',
          (S y' p)ᴴ * S y' p) =
        ∑ z : Fin s, ∑ j : Fin (M b x z),
          P * idKron (χ a) (WA b x z j) *
            (∑ y' : Fin s, ∑ i : Fin (M a z y'), WA a z y' i * VA a z y' i) *
            idKron (χ a) (VA b x z j) * Pi := by
      simp_rw [Fintype.sum_sigma, Fintype.sum_prod_type, hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp_rw [show ∀ y', ∑ i : Fin (M a z y'), ∑ j : Fin (M b x z),
          P * idKron (χ a) (WA b x z j) * (WA a z y' i * VA a z y' i) *
            idKron (χ a) (VA b x z j) * Pi =
          ∑ j : Fin (M b x z), ∑ i : Fin (M a z y'),
            P * idKron (χ a) (WA b x z j) * (WA a z y' i * VA a z y' i) *
              idKron (χ a) (VA b x z j) * Pi from fun _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.sum_mul, Matrix.mul_sum]
    have hid_mul (z : Fin s) (j : Fin (M b x z)) :
        idKron (χ a) (WA b x z j) * idKron (χ a) (VA b x z j) =
          idKron (χ a) (WA b x z j * VA b x z j) := by
      ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [idKron, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single u₁ (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
      by_cases h : u₁ = v₁ <;> simp [h]
    have hid_sum : ∑ z : Fin s, ∑ j : Fin (M b x z),
        idKron (χ a) (WA b x z j * VA b x z j) =
        idKron (χ a) (∑ z : Fin s, ∑ j : Fin (M b x z), WA b x z j * VA b x z j) := by
      ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      simp [idKron, Matrix.sum_apply, Finset.mul_sum]
    have hid1 : idKron (χ a) (1 : Matrix (Fin (χ b * D x)) (Fin (χ b * D x)) ℂ) = 1 := by
      ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;>
        simp [idKron, Matrix.one_apply, h1, h2]
    rw [h1]
    simp_rw [hCompA a, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (idKron (χ a) _),
      hid_mul, ← Matrix.mul_assoc P]
    simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [hid_sum, hCompA b x, hid1, Matrix.mul_one]
    exact MPOTensor.mulTensorAssocMatrix_mul_invMatrix (χ a) (χ b) (D x)
  let F1 : Matrix (Fin (χ a * χ b * D x)) (Fin (D y)) ℂ :=
    fusionThenActionSynthesis WF WA a b x ⟨⟨c, μ₁⟩, ⟨y, k⟩⟩
  let F2 : Matrix (Fin (χ a * χ b * D x)) (Fin (D y)) ℂ :=
    fusionThenActionSynthesis WF WA a b x ⟨⟨c, μ₂⟩, ⟨y, k⟩⟩
  have hLHS : F1ᴴ * F2 = fusionGramMatrix WF a b c μ₁ μ₂ • 1 := by
    have hkron_mul : kronId (WF a b c μ₁)ᴴ (D x) * kronId (WF a b c μ₂) (D x) =
        kronId ((WF a b c μ₁)ᴴ * WF a b c μ₂) (D x) := by
      ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [kronId, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.mul_apply]
      rw [Finset.sum_comm, Finset.sum_eq_single u₂ (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
      by_cases h : u₂ = v₂ <;> simp [h]
    have hkron_smul (z : ℂ) :
        kronId (z • (1 : Matrix (Fin (χ c)) (Fin (χ c)) ℂ)) (D x) =
          z • (1 : Matrix (Fin (χ c * D x)) (Fin (χ c * D x)) ℂ) := by
      ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [kronId, h1, h2]
    calc F1ᴴ * F2
        = (WA c x y k)ᴴ * (kronId (WF a b c μ₁)ᴴ (D x) * kronId (WF a b c μ₂) (D x)) *
            WA c x y k := by
            simp only [F1, F2, fusionThenActionSynthesis, Matrix.conjTranspose_mul, hkron_adj,
              Matrix.mul_assoc]
      _ = (WA c x y k)ᴴ * (fusionGramMatrix WF a b c μ₁ μ₂ •
            (1 : Matrix (Fin (χ c * D x)) (Fin (χ c * D x)) ℂ)) * WA c x y k := by
            rw [hkron_mul, hGrF.2.1 a b c μ₁ μ₂, hkron_smul]
      _ = fusionGramMatrix WF a b c μ₁ μ₂ • ((WA c x y k)ᴴ * WA c x y k) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = fusionGramMatrix WF a b c μ₁ μ₂ • 1 := by
            rw [← hIsoA c x y k, (hA c x).retract ⟨y, k⟩]
  have hRHS : F1ᴴ * F2 =
      ((actionLMatrix WF VA WA a b x y)ᴴ * actionLMatrix WF VA WA a b x y)
        ⟨c, k, μ₁⟩ ⟨c, k, μ₂⟩ • 1 := by
    have hstep : F1ᴴ * F2 = ∑ y' : Fin s, ∑ p : MPOTensor.SequentialActionMultiplicity M a b x y',
        (S y' p * F1)ᴴ * (S y' p * F2) := by
      let I : Matrix (Fin (χ a * χ b * D x)) (Fin (χ a * χ b * D x)) ℂ := 1
      calc F1ᴴ * F2 = F1ᴴ * I * F2 := by rw [Matrix.mul_one]
        _ = F1ᴴ * (∑ y' : Fin s, ∑ p : MPOTensor.SequentialActionMultiplicity M a b x y',
              (S y' p)ᴴ * S y' p) * F2 := by rw [hSeqComp]
        _ = _ := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hstep, Finset.sum_eq_single y]
    · have hp (p : MPOTensor.SequentialActionMultiplicity M a b x y) :
          (S y p * F1)ᴴ * (S y p * F2) =
            (star (actionLMatrix WF VA WA a b x y p ⟨c, k, μ₁⟩) *
              actionLMatrix WF VA WA a b x y p ⟨c, k, μ₂⟩) • 1 := by
        have h1 : S y p * F1 = actionLMatrix WF VA WA a b x y p ⟨c, k, μ₁⟩ • 1 :=
          MPOTensor.actionLMatrix_cross VF WF VA WA hF hA hGram.isNormal hD a b x y p ⟨c, k, μ₁⟩
        have h2 : S y p * F2 = actionLMatrix WF VA WA a b x y p ⟨c, k, μ₂⟩ • 1 :=
          MPOTensor.actionLMatrix_cross VF WF VA WA hF hA hGram.isNormal hD a b x y p ⟨c, k, μ₂⟩
        rw [h1, h2, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm]
      simp_rw [hp, ← Finset.sum_smul]
      rfl
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hz : S y' p * F1 = 0 :=
        MPSTensor.rectangularIntertwiner_eq_zero_of_wordTupleSpanTop
          hGram.wordTupleSpanTop_one y' y hy' (S y' p * F1)
          (fun i ↦ (MPOTensor.sequentialAction_isBiorthogonal VA WA hA a b x).cross_intertwines
            (MPOTensor.fusionThenAction_isBiorthogonal VF WF VA WA hF hA a b x)
            (MPOTensor.sequentialActionPathEquiv a b x ⟨y', p⟩)
            (MPOTensor.fusionActionPathEquiv a b x ⟨y, ⟨c, k, μ₁⟩⟩) i)
      rw [hz, Matrix.conjTranspose_zero, Matrix.zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h0 := congrFun (congrFun (hLHS.symm.trans hRHS) ⟨0, hD y⟩) ⟨0, hD y⟩
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h0

end SingleEndpointAndGramComparison

section PositiveDefiniteScaling

private theorem posDef_eq_of_sq_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hsq : A * A = B * B) : A = B := by
  let C : Matrix (Fin n) (Fin n) ℂ := A - B
  have hC_herm : Cᴴ = C := by
    dsimp only [C]; rw [Matrix.conjTranspose_sub, hA.isHermitian.eq, hB.isHermitian.eq]
  have hACCB : A * C + C * B = 0 := by
    dsimp only [C]; rw [Matrix.mul_sub, Matrix.sub_mul, hsq]; abel
  have htr : Matrix.trace (Cᴴ * A * C) + Matrix.trace (Cᴴ * B * C) = 0 := by
    have h1 : Matrix.trace (C * (A * C + C * B)) = 0 := by
      rw [hACCB, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_add, Matrix.trace_add] at h1
    have h2 : Matrix.trace (C * (C * B)) = Matrix.trace (Cᴴ * B * C) := by
      rw [Matrix.trace_mul_comm, hC_herm]
    simpa only [Matrix.mul_assoc, h2, hC_herm] using h1
  have hre := congrArg Complex.re htr
  have hdiag (P : Matrix (Fin n) (Fin n) ℂ) :
      (Matrix.trace (Cᴴ * P * C)).re =
        ∑ j : Fin n, (star (fun i ↦ C i j) ⬝ᵥ (P *ᵥ fun i ↦ C i j)).re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg Complex.re ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [Complex.add_re, Complex.zero_re, hdiag A, hdiag B, ← Finset.sum_add_distrib] at hre
  have hnonneg (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosDef) (v : Fin n → ℂ) :
      0 ≤ (star v ⬝ᵥ (P *ᵥ v)).re := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (Complex.lt_def.mp (hP.dotProduct_mulVec_pos hv)).1.le
  refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
    add_nonneg (hnonneg A hA _) (hnonneg B hB _)).mp hre j (Finset.mem_univ j)
  have hAj : (star (fun k ↦ C k j) ⬝ᵥ (A *ᵥ fun k ↦ C k j)).re = 0 :=
    le_antisymm (by linarith [hnonneg B hB (fun k ↦ C k j)]) (hnonneg A hA _)
  have hcol : (fun k ↦ C k j) = 0 := by
    by_contra hne
    exact (Complex.lt_def.mp (hA.dotProduct_mulVec_pos hne)).1.ne' (by simpa using hAj)
  exact congrFun hcol i

/-- Positive scalar scaling law for `Matrix.PosSemidef.supportWhitening`:
if `H₁ = t^2 • H₀` with `t > 0` and both matrices are positive definite, then
`H₁^{-1/2} = t⁻¹ • H₀^{-1/2}`. -/
theorem supportWhitening_smul_sq {n : ℕ} {H₀ H₁ : Matrix (Fin n) (Fin n) ℂ}
    (h₀ : H₀.PosDef) (h₁ : H₁.PosDef) {t : ℝ} (ht : 0 < t)
    (hEq : H₁ = ((t ^ 2 : ℝ) : ℂ) • H₀) :
    h₁.posSemidef.supportWhitening = ((t⁻¹ : ℝ) : ℂ) • h₀.posSemidef.supportWhitening := by
  let S₀ := h₀.posSemidef.supportWhitening
  let S₁ := h₁.posSemidef.supportWhitening
  have hinv {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
      H * (hH.posSemidef.supportWhitening * hH.posSemidef.supportWhitening) = 1 := by
    have h1 := congrArg (hH.posSemidef.supportWhiteningInv * ·)
      (hH.posSemidef.supportWhitening_mul_self_mul_supportWhitening.trans hH.supportProj_eq_one)
    simp only [← Matrix.mul_assoc, hH.posSemidef.supportWhiteningInv_mul_supportWhitening,
      Matrix.one_mul, Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc, h1, hH.posSemidef.supportWhiteningInv_mul_supportWhitening]
  have hS₀_sq : S₀ * S₀ = H₀⁻¹ := (Matrix.inv_eq_right_inv (hinv h₀)).symm
  have hS₁_sq : S₁ * S₁ = H₁⁻¹ := (Matrix.inv_eq_right_inv (hinv h₁)).symm
  have hH₁_inv : H₁⁻¹ = (((t⁻¹) ^ 2 : ℝ) : ℂ) • H₀⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hS₀_sq, hinv h₀, ← Complex.ofReal_mul,
      ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, Complex.ofReal_one, one_smul]
  have hsq : S₁ * S₁ = (((t⁻¹ : ℝ) : ℂ) • S₀) * (((t⁻¹ : ℝ) : ℂ) • S₀) := by
    rw [hS₁_sq, hH₁_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hS₀_sq,
      ← Complex.ofReal_mul, sq]
  have hPos_smul : (((t⁻¹ : ℝ) : ℂ) • S₀).PosDef := by
    have hEqSmul : ((t⁻¹ : ℝ) : ℂ) • S₀ = t⁻¹ • S₀ :=
      Matrix.ext fun _ _ ↦ Complex.real_smul.symm
    rw [hEqSmul]; exact h₀.posSemidef.supportWhitening_posDef.smul (inv_pos.mpr ht)
  exact posDef_eq_of_sq_eq h₁.posSemidef.supportWhitening_posDef hPos_smul hsq

end PositiveDefiniteScaling

end MPSTensor.MPOSymmetry
