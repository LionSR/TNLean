/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfRealization

/-!
# Multiplicity Gram-matrix characterization of multi-block slice-adjoint alignment

Generalizes and sharply characterizes the proportional-to-adjoint action-map hypothesis used to
derive `DualBlockEndpointGaugeData` (and hence `JointMixedFusionData`) from matching unit-channel
`MPOTensor.actionLMatrix` at arbitrary action multiplicities `M a y x ≥ 1`:

1. **Matrix-Gram `actionLMatrix` factorization (`blockActionLMatrix_eq_mul_blockSliceAdjointM`):**
   whenever the action analysis maps lie in the span of the adjoint synthesis maps via a
   multiplicity matrix `R : Matrix (Fin (M a y x)) (Fin (M a y x)) ℂ`
   (`VA a y x μ = ∑ μ', R μ μ' • (WA a y x μ')ᴴ`), the unit-channel `actionLMatrix` equals
   `κ * (R * blockSliceAdjointM H (WA a) (VA b) y x)`.
2. **Exact necessity and sufficiency (`blockSliceAdjointM_eq_smul_iff_gram_eq_smul`):** under the
   joint scalar physical Gram condition with dimension-preserving non-empty transitions, square
   multiplicities `M a y x = M b x y`, unit-channel fusion caps (`κ₀, κ₁ ≠ 0`), and matching
   unit-channel `actionLMatrix` (`L₁ = η • L₀`, `η ≠ 0`), proportionality
   `blockSliceAdjointM₁ y x = c • blockSliceAdjointM₀ y x` holds **if and only if** the two
   endpoints have proportional multiplicity Gram matrices `R₁ = ((κ₁ * c)⁻¹ * (η * κ₀)) • R₀`
   (assuming `R₀` is left-invertible for the reverse direction).
3. **Weakened constructive builders (`dualBlockEndpointGaugeData_of_blockActionLMatrix_gram`,
   `JointMixedFusionData.ofBlockActionLMatrixGram`):** replace scalar proportional-to-adjoint
   action maps (`R = ρ • 1`) by arbitrary shared left-invertible multiplicity Gram matrices
   `R a y x` up to per-label nonzero scalars (capturing arbitrary shared non-unitary multiplicity
   gauge distortions `G * Gᴴ`).
4. **Sharp multiplicity-two witness
   (`exists_multTwo_matching_actionLMatrix_not_blockSliceAdjointM_smul`):** an explicit `m = 2`,
   `s = 1`, `D₀ = D₁ = 1`, `χ₀ = χ₁ = 2` pair using `S₀ = 1` and the complex orthogonal
   non-unitary matrix `S₁ = [[5/3, 4i/3], [-4i/3, 5/3]]` satisfies joint scalar physical Gram,
   exact biorthogonal actions, `G = H = 1`, unit-channel fusion cap `κ = 1`, and identical
   unit-channel `actionLMatrix` (`L₀ = L₁ = 1`), yet `blockSliceAdjointM₁ ≠ c • blockSliceAdjointM₀`
   for every `c : ℂ`.

Source context: Garre-Rubio--Lootens--Molnár, `arXiv:2203.12563v3`, Section 5,
`REsubmission.tex`, lines 517--552, 1600--1631, and 1690--1777; see
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`.
-/

open scoped Matrix BigOperators
open MPOTensor

noncomputable section

namespace MPSTensor.MPOSymmetry

section BlockGramActionLMatrix

variable {r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- **Matrix-Gram unit-channel `actionLMatrix` factorization.**
If the action analysis maps of label `a` satisfy the multiplicity-matrix relation
`VA a y x μ = ∑ μ', R μ μ' • (WA a y x μ')ᴴ` for any matrix `R`, then under unit-channel identity
action and fusion-cap alignment `WF a b e k_e (β, β') u = κ * H β' β`, the raw unit-channel
`actionLMatrix` equals `κ * (R * blockSliceAdjointM H (WA a) (VA b) y x)`.
Source: GLM23, `arXiv:2203.12563v3`, lines 517--552 and 1600--1631. -/
theorem blockActionLMatrix_eq_mul_blockSliceAdjointM
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a b e : Fin r) (he : χ e = 1) (x y : Fin s)
    (m_e : Fin (M e x x)) (k_e : Fin (N a b e))
    {H : Matrix (Fin (χ b)) (Fin (χ a)) ℂ} {κ : ℂ}
    (R : Matrix (Fin (M a y x)) (Fin (M a y x)) ℂ)
    (hGramRel : ∀ μ r' β l,
      VA a y x μ r' (finProdFinEquiv (β, l)) =
        ∑ μ' : Fin (M a y x), R μ μ' * star (WA a y x μ' (finProdFinEquiv (β, l)) r'))
    (hUnit : ∀ (u : Fin (χ e)) (k r' : Fin (D x)),
      WA e x x m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap : ∀ (β : Fin (χ a)) (β' : Fin (χ b)) (u : Fin (χ e)),
      WF a b e k_e (finProdFinEquiv (β, β')) u = κ * H β' β)
    (μ : Fin (M a y x)) (ν : Fin (M b x y)) :
    actionLMatrix WF VA WA a b x x ⟨y, μ, ν⟩ ⟨e, m_e, k_e⟩ =
      κ * (R * blockSliceAdjointM H (WA a) (VA b) y x) μ ν := by
  have huniq : ∀ u : Fin (χ e), u = ⟨0, by omega⟩ := fun u ↦ Fin.ext (by omega)
  rw [actionLMatrix, Matrix.mul_apply]
  change (D x : ℂ)⁻¹ * ∑ r' : Fin (D x), ∑ p : Fin (χ a * χ b * D x),
      sequentialActionAnalysis VA a b x ⟨⟨y, ν⟩, x, μ⟩ r' p *
      fusionThenActionSynthesis WF WA a b x ⟨⟨e, k_e⟩, x, m_e⟩ p r' = _
  have hreindex (r' : Fin (D x)) :
      ∑ p : Fin (χ a * χ b * D x),
          sequentialActionAnalysis VA a b x ⟨⟨y, ν⟩, x, μ⟩ r' p *
          fusionThenActionSynthesis WF WA a b x ⟨⟨e, k_e⟩, x, m_e⟩ p r' =
        ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ k : Fin (D x),
          (∑ l : Fin (D y),
            VA a y x μ r' (finProdFinEquiv (β, l)) *
              VA b x y ν l (finProdFinEquiv (β', k))) *
          (∑ u : Fin (χ e),
            WF a b e k_e (finProdFinEquiv (β, β')) u *
              WA e x x m_e (finProdFinEquiv (u, k)) r') := by
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin (χ a * χ b) × Fin (D x) ≃ Fin (χ a * χ b * D x)),
      Fintype.sum_prod_type,
      ← Equiv.sum_comp (finProdFinEquiv : Fin (χ a) × Fin (χ b) ≃ Fin (χ a * χ b)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sequentialActionAnalysis_apply, fusionThenActionSynthesis_apply]
  simp_rw [hreindex]
  have hcollapse (r' : Fin (D x)) (β : Fin (χ a)) (β' : Fin (χ b)) :
      ∑ k : Fin (D x),
          (∑ l : Fin (D y),
            VA a y x μ r' (finProdFinEquiv (β, l)) *
              VA b x y ν l (finProdFinEquiv (β', k))) *
          (∑ u : Fin (χ e),
            WF a b e k_e (finProdFinEquiv (β, β')) u *
              WA e x x m_e (finProdFinEquiv (u, k)) r') =
        ∑ μ' : Fin (M a y x), ∑ l : Fin (D y),
          κ * R μ μ' *
            (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
              star (WA a y x μ' (finProdFinEquiv (β, l)) r')) := by
    have hu (k : Fin (D x)) :
        ∑ u : Fin (χ e),
            WF a b e k_e (finProdFinEquiv (β, β')) u *
              WA e x x m_e (finProdFinEquiv (u, k)) r' =
          if k = r' then κ * H β' β else 0 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [hCap, hUnit]; split_ifs <;> simp
      · intro u _ hu; exact (hu (huniq u)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hu, mul_ite, mul_zero]
    rw [Finset.sum_eq_single r']
    · simp only [↓reduceIte, Finset.sum_mul]
      simp_rw [hGramRel, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · intro k _ hkr; simp [hkr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hcollapse]
  have hpull :
      ∑ r' : Fin (D x), ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ μ' : Fin (M a y x), ∑ l : Fin (D y),
          κ * R μ μ' *
            (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
              star (WA a y x μ' (finProdFinEquiv (β, l)) r')) =
        ∑ μ' : Fin (M a y x), (κ * R μ μ') *
          ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ l : Fin (D y), ∑ r' : Fin (D x),
            VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
              star (WA a y x μ' (finProdFinEquiv (β, l)) r') := by
    have h1 (r' : Fin (D x)) :
        ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ μ' : Fin (M a y x), ∑ l : Fin (D y),
            κ * R μ μ' *
              (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                star (WA a y x μ' (finProdFinEquiv (β, l)) r')) =
          ∑ μ' : Fin (M a y x), ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ l : Fin (D y),
            κ * R μ μ' *
              (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                star (WA a y x μ' (finProdFinEquiv (β, l)) r')) := by
      have h2 (β : Fin (χ a)) :
          ∑ β' : Fin (χ b), ∑ μ' : Fin (M a y x), ∑ l : Fin (D y),
              κ * R μ μ' *
                (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                  star (WA a y x μ' (finProdFinEquiv (β, l)) r')) =
            ∑ μ' : Fin (M a y x), ∑ β' : Fin (χ b), ∑ l : Fin (D y),
              κ * R μ μ' *
                (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                  star (WA a y x μ' (finProdFinEquiv (β, l)) r')) := Finset.sum_comm
      simp_rw [h2]; exact Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm
  rw [hpull, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ' _ ↦ ?_
  rw [blockSliceAdjointM]; ring

/-- **Sharp characterization of `blockSliceAdjointM` proportionality under matching unit-channel
`actionLMatrix`.**
When `M a y x = M b x y` and both endpoints obey the joint scalar physical Gram condition with
dimension-preserving transitions, unit-channel fusion caps (`κ₀, κ₁ ≠ 0`), matching unit-channel
`actionLMatrix` (`L₁ = η • L₀`, `η ≠ 0`), and multiplicity Gram relations `VA_p = R_p • WA_pᴴ`
with `R₀` left-invertible (`R₀L * R₀ = 1`), the coupling matrices satisfy
`blockSliceAdjointM₁ y x = c • blockSliceAdjointM₀ y x` **if and only if** the multiplicity Gram
matrices are proportional with `R₁ = ((κ₁ * c)⁻¹ * (η * κ₀)) • R₀`.
Source: GLM23, `arXiv:2203.12563v3`, lines 517--552 and 1600--1631. -/
theorem blockSliceAdjointM_eq_smul_iff_gram_eq_smul
    {d₀ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    (hD₀ : ∀ z, 0 < D₀ z)
    {A₀ : ∀ z : Fin s, MPSTensor d₀ (D₀ z)} {lam₀ : ℂ} (hlam₀ : lam₀ ≠ 0)
    (hGram₀ : (jointPhysicalMatrix A₀)ᴴ * jointPhysicalMatrix A₀ = lam₀ • 1)
    {O₀ : ∀ a, MPOTensor d₀ (χ₀ a)}
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (a b e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1) (x y : Fin s)
    (hMsq : M a y x = M b x y) (m_e : Fin (M e x x)) (k_e : Fin (N a b e))
    (h₀a : ∀ z, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ z))
      (fun q : (w : Fin s) × Fin (M a z w) ↦ A₀ q.1)
      (fun q ↦ VA₀ a z q.1 q.2) (fun q ↦ WA₀ a z q.1 q.2))
    (h₀b : ∀ z, IsBiorthogonalDecomposition (actTensor (O₀ b) (A₀ z))
      (fun q : (w : Fin s) × Fin (M b z w) ↦ A₀ q.1)
      (fun q ↦ VA₀ b z q.1 q.2) (fun q ↦ WA₀ b z q.1 q.2))
    {G₀ : Matrix (Fin (χ₀ a)) (Fin (χ₀ b)) ℂ} {H₀ : Matrix (Fin (χ₀ b)) (Fin (χ₀ a)) ℂ}
    {H₁ : Matrix (Fin (χ₁ b)) (Fin (χ₁ a)) ℂ}
    (hHG₀ : H₀ * G₀ = 1)
    (hT₀ : ∀ i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ * O₀ b (i, j) * H₀)
    (hDimEq₀ : 0 < M b x y → D₀ y = D₀ x)
    {κ₀ κ₁ η c : ℂ} (hκ₀ : κ₀ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hη : η ≠ 0) (hc : c ≠ 0)
    (R₀ R₀L R₁ : Matrix (Fin (M a y x)) (Fin (M a y x)) ℂ) (hR₀L : R₀L * R₀ = 1)
    (hRel₀ : ∀ μ r' β l,
      VA₀ a y x μ r' (finProdFinEquiv (β, l)) =
        ∑ μ', R₀ μ μ' * star (WA₀ a y x μ' (finProdFinEquiv (β, l)) r'))
    (hRel₁ : ∀ μ r' β l,
      VA₁ a y x μ r' (finProdFinEquiv (β, l)) =
        ∑ μ', R₁ μ μ' * star (WA₁ a y x μ' (finProdFinEquiv (β, l)) r'))
    (hUnit₀ : ∀ (u : Fin (χ₀ e)) (k r' : Fin (D₀ x)),
      WA₀ e x x m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hUnit₁ : ∀ (u : Fin (χ₁ e)) (k r' : Fin (D₁ x)),
      WA₁ e x x m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap₀ : ∀ (β : Fin (χ₀ a)) (β' : Fin (χ₀ b)) (u : Fin (χ₀ e)),
      WF₀ a b e k_e (finProdFinEquiv (β, β')) u = κ₀ * H₀ β' β)
    (hCap₁ : ∀ (β : Fin (χ₁ a)) (β' : Fin (χ₁ b)) (u : Fin (χ₁ e)),
      WF₁ a b e k_e (finProdFinEquiv (β, β')) u = κ₁ * H₁ β' β)
    (hLmatch : ∀ (μ : Fin (M a y x)) (ν : Fin (M b x y)),
      actionLMatrix WF₁ VA₁ WA₁ a b x x ⟨y, μ, ν⟩ ⟨e, m_e, k_e⟩ =
        η * actionLMatrix WF₀ VA₀ WA₀ a b x x ⟨y, μ, ν⟩ ⟨e, m_e, k_e⟩) :
    blockSliceAdjointM H₁ (WA₁ a) (VA₁ b) y x =
        c • blockSliceAdjointM H₀ (WA₀ a) (VA₀ b) y x ↔
      R₁ = ((κ₁ * c)⁻¹ * (η * κ₀)) • R₀ := by
  let M₀ := blockSliceAdjointM H₀ (WA₀ a) (VA₀ b) y x
  let M₁ := blockSliceAdjointM H₁ (WA₁ a) (VA₁ b) y x
  have hMat : κ₁ • (R₁ * M₁) = (η * κ₀) • (R₀ * M₀) := by
    ext μ ν
    have h0 := blockActionLMatrix_eq_mul_blockSliceAdjointM WF₀ VA₀ WA₀ a b e he₀ x y m_e k_e
      R₀ hRel₀ hUnit₀ hCap₀ μ ν
    have h1 := blockActionLMatrix_eq_mul_blockSliceAdjointM WF₁ VA₁ WA₁ a b e he₁ x y m_e k_e
      R₁ hRel₁ hUnit₁ hCap₁ μ ν
    have hm := hLmatch μ ν
    rw [h1, h0] at hm
    simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc] using hm
  constructor
  · intro hM
    have hMN₀ : M₀ᵀ * blockSliceAdjointN G₀ (VA₀ a) (WA₀ b) y x = 1 :=
      blockSliceAdjointM_transpose_mul_blockSliceAdjointN hD₀ hlam₀ hGram₀ hHG₀ hT₀ h₀a h₀b
        y x hDimEq₀
    let eM : Fin (M a y x) ≃ Fin (M b x y) := finCongr hMsq
    let M₀sq : Matrix (Fin (M a y x)) (Fin (M a y x)) ℂ := M₀.submatrix id eM
    let N₀sq : Matrix (Fin (M a y x)) (Fin (M a y x)) ℂ :=
      (blockSliceAdjointN G₀ (VA₀ a) (WA₀ b) y x).submatrix id eM
    have hsq : M₀sqᵀ * N₀sq = 1 := by
      ext i j
      have h := congrFun (congrFun hMN₀ (eM i)) (eM j)
      simpa only [M₀sq, N₀sq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.one_apply, Equiv.apply_eq_iff_eq] using h
    have hright : M₀sq * N₀sqᵀ = 1 := by
      have hcomm := mul_eq_one_comm.mp hsq
      have ht := congrArg Matrix.transpose hcomm
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using ht
    have hMatSq : (κ₁ * c) • (R₁ * M₀sq) = (η * κ₀) • (R₀ * M₀sq) := by
      ext i j
      have h := congrFun (congrFun hMat i) (eM j)
      dsimp only [M₁, M₀] at h
      rw [hM, Matrix.mul_smul, smul_smul] at h
      simpa only [M₀sq, M₀, Matrix.smul_apply, Matrix.mul_apply, Matrix.submatrix_apply,
        id_eq, smul_eq_mul] using h
    have hcancel := congrArg (fun X ↦ (κ₁ * c)⁻¹ • (X * N₀sqᵀ)) hMatSq
    have hkc : κ₁ * c ≠ 0 := mul_ne_zero hκ₁ hc
    simp only [Matrix.smul_mul, Matrix.mul_assoc, hright, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hkc, one_smul] at hcancel
    exact hcancel
  · intro hR
    rw [hR, Matrix.smul_mul, smul_smul] at hMat
    have hkc : κ₁ * c ≠ 0 := mul_ne_zero hκ₁ hc
    have hcoeff : κ₁ * ((κ₁ * c)⁻¹ * (η * κ₀)) = c⁻¹ * (η * κ₀) := by
      field_simp [hκ₁, hc]
    rw [hcoeff] at hMat
    have hmul := congrArg (fun X ↦ (c⁻¹ * (η * κ₀))⁻¹ • (R₀L * X)) hMat
    have hne : c⁻¹ * (η * κ₀) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hc) (mul_ne_zero hη hκ₀)
    have hηκ₀ : η * κ₀ ≠ 0 := mul_ne_zero hη hκ₀
    have hcoef2 : (c⁻¹ * (η * κ₀))⁻¹ * (η * κ₀) = c := by
      field_simp [hc, hη, hκ₀]
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hR₀L, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hne, one_smul, hcoef2] at hmul
    exact hmul

/-- **Weakened constructive `DualBlockEndpointGaugeData` from shared left-invertible multiplicity
Gram matrices.**
Replaces the scalar proportional-to-adjoint hypothesis (`VA = ρ • WAᴴ`) of
`dualBlockEndpointGaugeData_of_blockActionLMatrix` with any shared left-invertible multiplicity
Gram matrices `R y x` up to nonzero scalars `ρ₀, ρ₁`, allowing arbitrary shared non-unitary
multiplicity gauge distortions `G * Gᴴ`.
Source: GLM23, `arXiv:2203.12563v3`, lines 517--552 and 1600--1631. -/
def dualBlockEndpointGaugeData_of_blockActionLMatrix_gram
    {d₀ d₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (jointPhysicalMatrix A₀)ᴴ * jointPhysicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (jointPhysicalMatrix A₁)ᴴ * jointPhysicalMatrix A₁ = lam₁ • 1)
    {O₀ : ∀ a, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a, MPOTensor d₁ (χ₁ a)}
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (a b e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
    (m_e : ∀ x, Fin (M e x x)) (k_e : Fin (N a b e))
    (h₀a : ∀ y, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ y))
      (fun q : (x : Fin s) × Fin (M a y x) ↦ A₀ q.1)
      (fun q ↦ VA₀ a y q.1 q.2) (fun q ↦ WA₀ a y q.1 q.2))
    (h₀b : ∀ x, IsBiorthogonalDecomposition (actTensor (O₀ b) (A₀ x))
      (fun q : (y : Fin s) × Fin (M b x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ b x q.1 q.2) (fun q ↦ WA₀ b x q.1 q.2))
    (h₁a : ∀ y, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ y))
      (fun q : (x : Fin s) × Fin (M a y x) ↦ A₁ q.1)
      (fun q ↦ VA₁ a y q.1 q.2) (fun q ↦ WA₁ a y q.1 q.2))
    (h₁b : ∀ x, IsBiorthogonalDecomposition (actTensor (O₁ b) (A₁ x))
      (fun q : (y : Fin s) × Fin (M b x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ b x q.1 q.2) (fun q ↦ WA₁ b x q.1 q.2))
    {G₀ : Matrix (Fin (χ₀ a)) (Fin (χ₀ b)) ℂ} {H₀ : Matrix (Fin (χ₀ b)) (Fin (χ₀ a)) ℂ}
    {G₁ : Matrix (Fin (χ₁ a)) (Fin (χ₁ b)) ℂ} {H₁ : Matrix (Fin (χ₁ b)) (Fin (χ₁ a)) ℂ}
    (hGH₀ : G₀ * H₀ = 1) (hHG₀ : H₀ * G₀ = 1)
    (hGH₁ : G₁ * H₁ = 1) (hHG₁ : H₁ * G₁ = 1)
    (hT₀ : ∀ i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ * O₀ b (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor (O₁ a) (i, j) = G₁ * O₁ b (i, j) * H₁)
    (hDimEq₀ : ∀ y x, 0 < M b x y → D₀ y = D₀ x)
    (hDimEq₁ : ∀ y x, 0 < M b x y → D₁ y = D₁ x)
    {ρ₀ κ₀ ρ₁ κ₁ η : ℂ} (hρ₀ : ρ₀ ≠ 0) (hκ₀ : κ₀ ≠ 0)
    (hρ₁ : ρ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hη : η ≠ 0)
    (R RL : ∀ y x, Matrix (Fin (M a y x)) (Fin (M a y x)) ℂ)
    (hRL : ∀ y x, RL y x * R y x = 1)
    (hGramRel₀ : ∀ y x μ r' β l,
      VA₀ a y x μ r' (finProdFinEquiv (β, l)) =
        ∑ μ', (ρ₀ • R y x) μ μ' * star (WA₀ a y x μ' (finProdFinEquiv (β, l)) r'))
    (hGramRel₁ : ∀ y x μ r' β l,
      VA₁ a y x μ r' (finProdFinEquiv (β, l)) =
        ∑ μ', (ρ₁ • R y x) μ μ' * star (WA₁ a y x μ' (finProdFinEquiv (β, l)) r'))
    (hUnit₀ : ∀ x (u : Fin (χ₀ e)) (k r' : Fin (D₀ x)),
      WA₀ e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hUnit₁ : ∀ x (u : Fin (χ₁ e)) (k r' : Fin (D₁ x)),
      WA₁ e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap₀ : ∀ (β : Fin (χ₀ a)) (β' : Fin (χ₀ b)) (u : Fin (χ₀ e)),
      WF₀ a b e k_e (finProdFinEquiv (β, β')) u = κ₀ * H₀ β' β)
    (hCap₁ : ∀ (β : Fin (χ₁ a)) (β' : Fin (χ₁ b)) (u : Fin (χ₁ e)),
      WF₁ a b e k_e (finProdFinEquiv (β, β')) u = κ₁ * H₁ β' β)
    (hLmatch : ∀ (y x : Fin s) (μ : Fin (M a y x)) (ν : Fin (M b x y)),
      actionLMatrix WF₁ VA₁ WA₁ a b x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e⟩ =
        η * actionLMatrix WF₀ VA₀ WA₀ a b x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e⟩) :
    DualBlockEndpointGaugeData (O₀ a) (O₀ b) (O₁ a) (O₁ b)
      (VA₀ a) (VA₀ b) (VA₁ a) (VA₁ b) (WA₀ a) (WA₀ b) (WA₁ a) (WA₁ b) := by
  have h1ne : ρ₁ * κ₁ ≠ 0 := mul_ne_zero hρ₁ hκ₁
  have h0ne : ρ₀ * κ₀ ≠ 0 := mul_ne_zero hρ₀ hκ₀
  let c : ℂ := (ρ₁ * κ₁)⁻¹ * (η * (ρ₀ * κ₀))
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero h1ne) (mul_ne_zero hη h0ne)
  refine dualBlockEndpointGaugeData_of_jointScalarGram_of_smul hD₀ hD₁ hlam₀ hlam₁
    hGram₀ hGram₁ h₀a h₀b h₁a h₁b hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hDimEq₀ hDimEq₁ hc fun y x ↦ ?_
  have hMat : (ρ₁ * κ₁) • (R y x * blockSliceAdjointM H₁ (WA₁ a) (VA₁ b) y x) =
      (η * (ρ₀ * κ₀)) • (R y x * blockSliceAdjointM H₀ (WA₀ a) (VA₀ b) y x) := by
    ext μ ν
    have hL₀ := blockActionLMatrix_eq_mul_blockSliceAdjointM WF₀ VA₀ WA₀ a b e he₀ x y
      (m_e x) k_e (ρ₀ • R y x) (hGramRel₀ y x) (hUnit₀ x) hCap₀ μ ν
    have hL₁ := blockActionLMatrix_eq_mul_blockSliceAdjointM WF₁ VA₁ WA₁ a b e he₁ x y
      (m_e x) k_e (ρ₁ • R y x) (hGramRel₁ y x) (hUnit₁ x) hCap₁ μ ν
    have hEq := hLmatch y x μ ν
    rw [hL₁, hL₀] at hEq
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hEq ⊢
    linear_combination hEq
  have hmul := congrArg (fun X ↦ (ρ₁ * κ₁)⁻¹ • (RL y x * X)) hMat
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hRL y x, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ h1ne, one_smul] at hmul
  exact hmul

/-- Construct `JointMixedFusionData` from `JointMixedFusionBase` and shared left-invertible
multiplicity Gram matrices `R a y x`, weakening `JointMixedFusionData.ofBlockActionLMatrix`
beyond scalar proportional-to-adjoint action maps. Source: GLM23, Section 5. -/
def JointMixedFusionData.ofBlockActionLMatrixGram {d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {lam₀ lam₁ : ℂ}
    {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ} {G₀ : ∀ a, Matrix (Fin (B.χ₀ a)) (Fin (B.χ₀ (B.dual a))) ℂ}
    {H₀ : ∀ a, Matrix (Fin (B.χ₀ (B.dual a))) (Fin (B.χ₀ a)) ℂ}
    {G₁ : ∀ a, Matrix (Fin (B.χ₁ a)) (Fin (B.χ₁ (B.dual a))) ℂ}
    {H₁ : ∀ a, Matrix (Fin (B.χ₁ (B.dual a))) (Fin (B.χ₁ a)) ℂ} (hlam₀ : lam₀ ≠ 0)
    (hlam₁ : lam₁ ≠ 0) (hGram₀ : (jointPhysicalMatrix B.A₀)ᴴ * jointPhysicalMatrix B.A₀ = lam₀ • 1)
    (hGram₁ : (jointPhysicalMatrix B.A₁)ᴴ * jointPhysicalMatrix B.A₁ = lam₁ • 1)
    (k_e : ∀ a, Fin (B.N a (B.dual a) B.unit)) (hGH₀ : ∀ a, G₀ a * H₀ a = 1)
    (hHG₀ : ∀ a, H₀ a * G₀ a = 1) (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
    (hT₀ : ∀ a i j, physicalAdjointTensor (B.O₀ a) (i, j) = G₀ a * B.O₀ (B.dual a) (i, j) * H₀ a)
    (hT₁ : ∀ a i j, physicalAdjointTensor (B.O₁ a) (i, j) = G₁ a * B.O₁ (B.dual a) (i, j) * H₁ a)
    (hDimEq₀ : ∀ a y x, 0 < B.M a x y → D₀ y = D₀ x)
    (hDimEq₁ : ∀ a y x, 0 < B.M a x y → D₁ y = D₁ x) (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0)
    (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
    (R RL : ∀ a y x, Matrix (Fin (B.M a y x)) (Fin (B.M a y x)) ℂ)
    (hRL : ∀ a y x, RL a y x * R a y x = 1)
    (hGramRel₀ : ∀ a y x μ r' β l,
      B.VA₀ a y x μ r' (finProdFinEquiv (β, l)) =
        ∑ μ', (ρ₀ a • R a y x) μ μ' * star (B.WA₀ a y x μ' (finProdFinEquiv (β, l)) r'))
    (hGramRel₁ : ∀ a y x μ r' β l,
      B.VA₁ a y x μ r' (finProdFinEquiv (β, l)) =
        ∑ μ', (ρ₁ a • R a y x) μ μ' * star (B.WA₁ a y x μ' (finProdFinEquiv (β, l)) r'))
    (hCap₀ : ∀ a β β' w,
      B.WF₀ a (B.dual a) B.unit (k_e a) (finProdFinEquiv (β, β')) w = κ₀ a * H₀ a β' β)
    (hCap₁ : ∀ a β β' w,
      B.WF₁ a (B.dual a) B.unit (k_e a) (finProdFinEquiv (β, β')) w = κ₁ a * H₁ a β' β) :
    JointMixedFusionData r s d₀ d₁ D₀ D₁ :=
  let m_e (x : Fin s) : Fin (B.M B.unit x x) := ⟨0, by simp [B.hM_unit x x]⟩
  { toJointMixedFusionBase := B
    dualGauge := fun a ↦ dualBlockEndpointGaugeData_of_blockActionLMatrix_gram B.hD₀ B.hD₁ hlam₀
      hlam₁ hGram₀ hGram₁ B.WF₀ B.WF₁ B.VA₀ B.WA₀ B.VA₁ B.WA₁ a (B.dual a) B.unit B.hχ₀_unit
      B.hχ₁_unit m_e (k_e a) (B.hA₀ a) (B.hA₀ (B.dual a)) (B.hA₁ a) (B.hA₁ (B.dual a))
      (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a) (hDimEq₀ (B.dual a))
      (hDimEq₁ (B.dual a)) (hρ₀ a) (hκ₀ a) (hρ₁ a) (hκ₁ a) one_ne_zero (R a) (RL a) (hRL a)
      (hGramRel₀ a) (hGramRel₁ a) (fun x ↦ B.hWA₀_unit x (m_e x)) (fun x ↦ B.hWA₁_unit x (m_e x))
      (hCap₀ a) (hCap₁ a) (fun y x μ ν ↦ by simpa only [one_mul]
        using (congrFun (congrFun (B.hL a (B.dual a) x x) ⟨y, μ, ν⟩) ⟨B.unit, m_e x, k_e a⟩).symm) }

end BlockGramActionLMatrix

section MultiplicityTwoObstruction

/-- Complex orthogonal non-unitary `2 × 2` matrix `S = [[5/3, 4i/3], [-4i/3, 5/3]]` satisfying
`Sᵀ * S = 1` and `Sᴴ = S`, witnessing that matching unit-channel `actionLMatrix` at multiplicity
`m = 2` does not force `blockSliceAdjointM₁ = c • blockSliceAdjointM₀` without proportional
multiplicity Gram matrices. -/
private def complexOrthogonalTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(5 : ℂ) / 3, (4 : ℂ) * Complex.I / 3; -(4 : ℂ) * Complex.I / 3, (5 : ℂ) / 3]

private theorem complexOrthogonalTwo_transpose_mul :
    complexOrthogonalTwoᵀ * complexOrthogonalTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexOrthogonalTwo, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

private theorem complexOrthogonalTwo_mul_transpose :
    complexOrthogonalTwo * complexOrthogonalTwoᵀ = 1 :=
  mul_eq_one_comm.mp complexOrthogonalTwo_transpose_mul

private abbrev multTwoχ : Fin 2 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

private abbrev multTwoN : Fin 2 → Fin 2 → Fin 2 → ℕ
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1
  | _, _, _ => 0

private abbrev multTwoM : Fin 2 → Fin 1 → Fin 1 → ℕ
  | ⟨0, _⟩, _, _ => 1
  | ⟨1, _⟩, _, _ => 2

private def multTwoWF :
    ∀ a b c : Fin 2, Fin (multTwoN a b c) →
      Matrix (Fin (multTwoχ a * multTwoχ b)) (Fin (multTwoχ c)) ℂ
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, p, _ =>
      let q := finProdFinEquiv.symm p
      if q.1 = q.2 then 1 else 0
  | ⟨0, _⟩, _, _, k, _, _ => Fin.elim0 k
  | ⟨1, _⟩, ⟨0, _⟩, _, k, _, _ => Fin.elim0 k
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, k, _, _ => Fin.elim0 k

private def multTwoVA (S : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (a : Fin 2) (x y : Fin 1), Fin (multTwoM a x y) →
      Matrix (Fin 1) (Fin (multTwoχ a * 1)) ℂ
  | ⟨0, _⟩, _, _, _, _, _ => 1
  | ⟨1, _⟩, _, _, μ, _, p => Sᵀ μ (finProdFinEquiv.symm p).1

private def multTwoWA (S : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (a : Fin 2) (x y : Fin 1), Fin (multTwoM a x y) →
      Matrix (Fin (multTwoχ a * 1)) (Fin 1) ℂ
  | ⟨0, _⟩, _, _, _, _, _ => 1
  | ⟨1, _⟩, _, _, μ, p, _ => S (finProdFinEquiv.symm p).1 μ

/-- **Sharp multiplicity-two necessity witness for proportional multiplicity Gram matrices.**
There exist `s = 1`, `r = 2` (`0` = unit, `1` = self-dual label of multiplicity `m = 2`),
`D₀ = D₁ = 1`, `d₀ = d₁ = 1`, `χ₀ = χ₁ = ![1, 2]` satisfying joint scalar physical Gram
(`λ₀ = λ₁ = 1`), exact biorthogonal actions, `physicalAdjointTensor (O_p 1) = O_p 1` with
`G = H = 1`, unit-channel fusion cap `WF 1 1 0 = Hᵀ` (`κ = 1`), and **identical** unit-channel
`actionLMatrix` (`L₀ = L₁ = 1`), yet `blockSliceAdjointM₁ ≠ c • blockSliceAdjointM₀` for every
`c : ℂ` (because the two multiplicity Gram matrices `R₀ = 1` and `R₁ = S⁻²` are not
proportional). Source context: GLM23, Section 5;
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`. -/
theorem exists_multTwo_matching_actionLMatrix_not_blockSliceAdjointM_smul :
    let χ : Fin 2 → ℕ := multTwoχ
    let D : Fin 1 → ℕ := fun _ ↦ 1
    let N : Fin 2 → Fin 2 → Fin 2 → ℕ := multTwoN
    let M : Fin 2 → Fin 1 → Fin 1 → ℕ := multTwoM
    ∃ (A : ∀ x : Fin 1, MPSTensor 1 (D x))
      (O : ∀ a : Fin 2, MPOTensor 1 (χ a))
      (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
      (VA₀ VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
      (WA₀ WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
      (jointPhysicalMatrix A)ᴴ * jointPhysicalMatrix A =
        (1 : ℂ) • (1 : Matrix (Fin (jointPhysicalDim D)) (Fin (jointPhysicalDim D)) ℂ) ∧
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin 1) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2)) ∧
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin 1) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2)) ∧
      (∀ i j, physicalAdjointTensor (O 1) (i, j) = (1 : Matrix (Fin (χ 1)) (Fin (χ 1)) ℂ) *
        O 1 (i, j) * (1 : Matrix (Fin (χ 1)) (Fin (χ 1)) ℂ)) ∧
      (∀ (μ ν : Fin (M 1 0 0)),
        actionLMatrix WF VA₁ WA₁ 1 1 0 0 ⟨0, μ, ν⟩ ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ =
          actionLMatrix WF VA₀ WA₀ 1 1 0 0 ⟨0, μ, ν⟩ ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) ∧
      (∀ c : ℂ,
        blockSliceAdjointM (1 : Matrix (Fin (χ 1)) (Fin (χ 1)) ℂ) (WA₁ 1) (VA₁ 1) 0 0 ≠
          c • blockSliceAdjointM (1 : Matrix (Fin (χ 1)) (Fin (χ 1)) ℂ) (WA₀ 1) (VA₀ 1) 0 0) := by
  let A : ∀ _ : Fin 1, MPSTensor 1 1 := fun _ _ _ _ ↦ 1
  let O : ∀ a : Fin 2, MPOTensor 1 (multTwoχ a) := fun _ _ ↦ 1
  let VA₀ := multTwoVA (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let WA₀ := multTwoWA (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let VA₁ := multTwoVA complexOrthogonalTwo
  let WA₁ := multTwoWA complexOrthogonalTwo
  have hBiorth (S : Matrix (Fin 2) (Fin 2) ℂ) (hST : Sᵀ * S = 1) (hTS : S * Sᵀ = 1)
      (a : Fin 2) (x : Fin 1) :
      IsBiorthogonalDecomposition (actTensor (O a) (A x))
        (fun q : (y : Fin 1) × Fin (multTwoM a x y) ↦ A q.1)
        (fun q ↦ multTwoVA S a x q.1 q.2) (fun q ↦ multTwoWA S a x q.1 q.2) := by
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · refine ⟨fun ⟨y, μ⟩ ↦ ?_, fun ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ h ↦ ?_, fun i ↦ ?_⟩
      · have hy : y = 0 := Subsingleton.elim y 0; subst hy
        have hμ : μ = 0 := Subsingleton.elim μ 0; subst hμ
        ext r s; rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
        simp [multTwoVA, multTwoWA, Matrix.mul_apply]
      · exact (h (by rw [Subsingleton.elim y₁ y₂, Subsingleton.elim μ₁ μ₂])).elim
      · have hi : i = 0 := Subsingleton.elim i 0; subst hi
        ext u v
        obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective u
        obtain ⟨⟨β, l⟩, rfl⟩ := finProdFinEquiv.surjective v
        rw [Subsingleton.elim α 0, Subsingleton.elim k 0,
          Subsingleton.elim β 0, Subsingleton.elim l 0]
        simp only [actTensor, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma,
          Fintype.sum_unique, Fin.default_eq_zero]
        simp [O, A, multTwoVA, multTwoWA]
    · refine ⟨fun ⟨y, μ⟩ ↦ ?_, fun ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ h ↦ ?_, fun i ↦ ?_⟩
      · have hy : y = 0 := Subsingleton.elim y 0; subst hy
        ext r s; rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
        rw [Matrix.mul_apply,
          ← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin (2 * 1)), Fintype.sum_prod_type]
        have hmul := congrFun (congrFun hST μ) μ
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
        simpa only [multTwoVA, multTwoWA, Equiv.symm_apply_apply, Fintype.sum_unique,
          Fin.default_eq_zero, Matrix.one_apply_eq] using hmul
      · have hy₁ : y₁ = 0 := Subsingleton.elim y₁ 0; subst hy₁
        have hy₂ : y₂ = 0 := Subsingleton.elim y₂ 0; subst hy₂
        ext r s; rw [Subsingleton.elim r 0, Subsingleton.elim s 0]
        have hne : μ₁ ≠ μ₂ := fun he ↦ h (by subst he; rfl)
        rw [Matrix.mul_apply,
          ← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin 1 ≃ Fin (2 * 1)), Fintype.sum_prod_type]
        have hmul := congrFun (congrFun hST μ₁) μ₂
        rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at hmul
        simpa only [multTwoVA, multTwoWA, Equiv.symm_apply_apply, Fintype.sum_unique,
          Fin.default_eq_zero, Matrix.zero_apply] using hmul
      · have hi : i = 0 := Subsingleton.elim i 0; subst hi
        ext u v
        obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective u
        obtain ⟨⟨β, l⟩, rfl⟩ := finProdFinEquiv.surjective v
        rw [Subsingleton.elim k 0, Subsingleton.elim l 0]
        have hmul := congrFun (congrFun hTS α) β
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        simp only [actTensor, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma,
          Fintype.sum_unique, Fin.default_eq_zero]
        simpa only [O, A, multTwoVA, multTwoWA, Equiv.symm_apply_apply, Matrix.one_apply, mul_one,
          Matrix.transpose_apply] using hmul.symm
  refine ⟨A, O, multTwoWF, VA₀, VA₁, WA₀, WA₁, ?_,
    hBiorth 1 (by simp) (by simp),
    hBiorth complexOrthogonalTwo complexOrthogonalTwo_transpose_mul
      complexOrthogonalTwo_mul_transpose, ?_, ?_, ?_⟩
  · have hdim : jointPhysicalDim (fun _ : Fin 1 ↦ 1) = 1 := by simp [jointPhysicalDim]
    ext i j
    have hi : i = ⟨0, hdim.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, hdim.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi; subst hj
    simp [jointPhysicalMatrix, A, Matrix.mul_apply]
  · intro i j; ext α β; fin_cases α <;> fin_cases β <;> simp [physicalAdjointTensor, O]
  · intro μ ν
    have hL (S : Matrix (Fin 2) (Fin 2) ℂ) :
        actionLMatrix multTwoWF (multTwoVA S) (multTwoWA S) 1 1 0 0 ⟨0, μ, ν⟩
            ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩ = (Sᵀ * S) μ ν := by
      rw [actionLMatrix, Nat.cast_one, inv_one, one_mul, Matrix.trace]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply]
      rw [Fintype.sum_unique, Fin.default_eq_zero]
      change ∑ p : Fin (2 * 2 * 1),
          sequentialActionAnalysis (multTwoVA S) 1 1 0 ⟨⟨0, ν⟩, 0, μ⟩ 0 p *
          fusionThenActionSynthesis multTwoWF (multTwoWA S) 1 1 0
            ⟨⟨0, ⟨0, by decide⟩⟩, 0, ⟨0, by decide⟩⟩ p 0 = (Sᵀ * S) μ ν
      rw [← Equiv.sum_comp (finProdFinEquiv : Fin (2 * 2) × Fin 1 ≃ Fin (2 * 2 * 1)),
        Fintype.sum_prod_type,
        ← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin (2 * 2)), Fintype.sum_prod_type]
      simp_rw [sequentialActionAnalysis_apply, fusionThenActionSynthesis_apply]
      simp only [Fintype.sum_unique, multTwoVA, multTwoWA, multTwoWF,
        Equiv.symm_apply_apply, mul_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply]
      fin_cases μ <;> fin_cases ν <;> simp
    rw [hL complexOrthogonalTwo, hL 1, complexOrthogonalTwo_transpose_mul]; simp
  · intro c hc
    have h01 := congrFun (congrFun hc (0 : Fin 2)) (1 : Fin 2)
    have hM0_01 :
        blockSliceAdjointM (1 : Matrix (Fin 2) (Fin 2) ℂ) (WA₀ 1) (VA₀ 1) 0 0
          (0 : Fin 2) (1 : Fin 2) = 0 := by
      simp [blockSliceAdjointM, WA₀, VA₀, multTwoVA, multTwoWA, Equiv.symm_apply_apply,
        Fin.sum_univ_two]
    have hM1_01 :
        blockSliceAdjointM (1 : Matrix (Fin 2) (Fin 2) ℂ) (WA₁ 1) (VA₁ 1) 0 0
          (0 : Fin 2) (1 : Fin 2) = (40 : ℂ) * Complex.I / 9 := by
      simp only [blockSliceAdjointM, WA₁, VA₁, multTwoVA, multTwoWA, Equiv.symm_apply_apply,
        Nat.cast_one, inv_one, one_mul, Fintype.sum_unique, Fin.sum_univ_two,
        Matrix.one_apply, Matrix.transpose_apply, complexOrthogonalTwo]
      norm_num
      ring
    simp only [Matrix.smul_apply, smul_eq_mul, hM0_01, mul_zero, hM1_01] at h01
    have hnum : (40 : ℂ) * Complex.I / 9 ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)
    exact hnum h01

end MultiplicityTwoObstruction

end MPSTensor.MPOSymmetry
