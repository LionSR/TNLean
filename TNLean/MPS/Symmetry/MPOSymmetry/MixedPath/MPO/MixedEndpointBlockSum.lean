/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BlockSeparation.TraceSeparation
import TNLean.MPS.Operator.Fusion.BoundaryZipper
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointFusionAdjoint
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPONormality

/-!
# Block-sum assembly and one-site spanning for the active mixed common MPO

Assembles the block-sum action, bond-permutation equivalence, polar support MPO,
unit-block sector matrix-unit formula, and simultaneous one-site spanning lemmas
needed to build the active-space weak-Hopf realization in
`MixedActiveWeakHopfRealization`.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5,
  `REsubmission.tex`, lines 1584--1692; Appendix B, lines 2463--2466.
-/

open scoped Matrix BigOperators ComplexOrder

open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPSTensor.MPOSymmetry

/-! ### Block-sum action assembly and mixed bond permutation -/

section BlockSumHelpers

variable {r d D D₀ D₁ : ℕ}

/-- Permute `⨁_a (ℂ^{χ₀ a} ⊕ ℂ^{χ₁ a})` onto `(⨁_a ℂ^{χ₀ a}) ⊕ (⨁_a ℂ^{χ₁ a})`. -/
def mixedBlockSumEquiv (χ₀ χ₁ : Fin r → ℕ) :
    ((a : Fin r) × Fin (χ₀ a + χ₁ a)) ≃ Fin ((∑ a, χ₀ a) + (∑ a, χ₁ a)) :=
  ((Equiv.sigmaCongrRight fun _ => finSumFinEquiv.symm).trans
    (Equiv.sigmaSumDistrib (fun a => Fin (χ₀ a)) (fun a => Fin (χ₁ a)))).trans
    ((Equiv.sumCongr finSigmaFinEquiv finSigmaFinEquiv).trans finSumFinEquiv)

@[simp]
theorem mixedBlockSumEquiv_symm_inl (χ₀ χ₁ : Fin r → ℕ) (a : Fin r) (α : Fin (χ₀ a)) :
    (mixedBlockSumEquiv χ₀ χ₁).symm (finSumFinEquiv (.inl (finSigmaFinEquiv ⟨a, α⟩))) =
      ⟨a, finSumFinEquiv (.inl α)⟩ := by
  simp [mixedBlockSumEquiv, Equiv.sigmaCongrRight, Sigma.map]

@[simp]
theorem mixedBlockSumEquiv_symm_inr (χ₀ χ₁ : Fin r → ℕ) (a : Fin r) (β : Fin (χ₁ a)) :
    (mixedBlockSumEquiv χ₀ χ₁).symm (finSumFinEquiv (.inr (finSigmaFinEquiv ⟨a, β⟩))) =
      ⟨a, finSumFinEquiv (.inr β)⟩ := by
  simp [mixedBlockSumEquiv, Equiv.sigmaCongrRight, Sigma.map]

/-- Embed multiplicity-one endpoint analysis maps `V a 0` into `MPOTensor.blockSum O`. -/
def blockSumActionAnalysis {χ : Fin r → ℕ}
    (V : ∀ a : Fin r, Fin 1 → Matrix (Fin D) (Fin (χ a * D)) ℂ) :
    Fin r → Matrix (Fin D) (Fin ((∑ a, χ a) * D)) ℂ := fun a s z =>
  let p := finProdFinEquiv.symm z; let q := finSigmaFinEquiv.symm p.1
  if h : q.1 = a then V a 0 s (finProdFinEquiv (h ▸ q.2, p.2)) else 0

/-- Embed multiplicity-one endpoint synthesis maps `W a 0` into `MPOTensor.blockSum O`. -/
def blockSumActionSynthesis {χ : Fin r → ℕ}
    (W : ∀ a : Fin r, Fin 1 → Matrix (Fin (χ a * D)) (Fin D) ℂ) :
    Fin r → Matrix (Fin ((∑ a, χ a) * D)) (Fin D) ℂ := fun a z r' =>
  let p := finProdFinEquiv.symm z; let q := finSigmaFinEquiv.symm p.1
  if h : q.1 = a then W a 0 (finProdFinEquiv (h ▸ q.2, p.2)) r' else 0

@[simp]
theorem blockSumActionAnalysis_apply {χ : Fin r → ℕ}
    (V : ∀ a : Fin r, Fin 1 → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (a b : Fin r) (s l : Fin D) (β : Fin (χ b)) :
    blockSumActionAnalysis V a s (finProdFinEquiv (finSigmaFinEquiv ⟨b, β⟩, l)) =
      if h : b = a then V a 0 s (finProdFinEquiv (h ▸ β, l)) else 0 := by
  dsimp only [blockSumActionAnalysis]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp]
theorem blockSumActionSynthesis_apply {χ : Fin r → ℕ}
    (W : ∀ a : Fin r, Fin 1 → Matrix (Fin (χ a * D)) (Fin D) ℂ)
    (a b : Fin r) (α : Fin (χ b)) (k r' : Fin D) :
    blockSumActionSynthesis W a (finProdFinEquiv (finSigmaFinEquiv ⟨b, α⟩, k)) r' =
      if h : b = a then W a 0 (finProdFinEquiv (h ▸ α, k)) r' else 0 := by
  dsimp only [blockSumActionSynthesis]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Exact multiplicity-one actions on `A` assemble into an exact `Fin r`-multiplicity
action of `MPOTensor.blockSum O` on `A`. -/
theorem isBiorthogonalDecomposition_actTensor_blockSum {χ : Fin r → ℕ}
    (O : ∀ a : Fin r, MPOTensor d (χ a)) (A : MPSTensor d D)
    (V : ∀ a : Fin r, Fin 1 → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (W : ∀ a : Fin r, Fin 1 → Matrix (Fin (χ a * D)) (Fin D) ℂ)
    (h : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O a) A)
      (fun _ : Fin 1 => A) (V a) (W a)) :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum O) A)
      (fun _ : Fin r => A) (blockSumActionAnalysis V) (blockSumActionSynthesis W) where
  retract a := by
    ext r' s
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single a]
    · simp only [blockSumActionAnalysis_apply, blockSumActionSynthesis_apply, ↓reduceDIte]
      simpa only [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] using
        congrFun (congrFun ((h a).retract 0) r') s
    · intro b _ hba
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  orthogonal a b hab := by
    ext r' s
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by
        by_cases hca : c = a
        · subst hca; simp [hab]
        · simp [hca]
  letter i := by
    ext x y
    obtain ⟨⟨u, k⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨v, l⟩, rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective u
    obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective v
    have hL : MPOTensor.actTensor (MPOTensor.blockSum O) A i
        (finProdFinEquiv (finSigmaFinEquiv ⟨a, α⟩, k))
        (finProdFinEquiv (finSigmaFinEquiv ⟨b, β⟩, l)) =
        if hab : a = b then
          MPOTensor.actTensor (O a) A i (finProdFinEquiv (α, k))
            (finProdFinEquiv (hab ▸ β, l))
        else 0 := by
      simp only [MPOTensor.actTensor, MPOTensor.blockSum, Matrix.sum_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
      by_cases hab : a = b
      · subst hab; simp [Matrix.blockDiagonal'_apply_eq]
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hab, hab]
    rw [hL, Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceDIte]
      rw [Finset.sum_eq_single a]
      · have hl := congrFun (congrFun ((h a).letter i) (finProdFinEquiv (α, k)))
          (finProdFinEquiv (β, l))
        simp only [Matrix.sum_apply, Fin.sum_univ_one, Matrix.mul_apply, Finset.sum_mul] at hl ⊢
        simpa only [blockSumActionAnalysis_apply, blockSumActionSynthesis_apply, ↓reduceDIte]
          using hl
      · intro c _ hca; simp [Matrix.mul_apply, Ne.symm hca]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp only [hab, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hca : a = c
      · subst hca; simp [Matrix.mul_apply, Ne.symm hab]
      · simp [Matrix.mul_apply, hca]

/-- Polar support compression commutes with unweighted MPO block sums. -/
theorem polarSupportMPO_blockSum {χ : Fin r → ℕ}
    (A : MPSTensor d D) (O : ∀ a : Fin r, MPOTensor d (χ a)) :
    polarSupportMPO A (MPOTensor.blockSum O) =
      MPOTensor.blockSum (fun a => polarSupportMPO A (O a)) := by
  funext ⟨i, j⟩
  ext x y
  obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  simp only [polarSupportMPO, changePhysicalBasis, MPOTensor.physicalSlice, MPOTensor.blockSum,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.blockDiagonal'_apply_eq, changePhysicalBasis, MPOTensor.physicalSlice,
      Matrix.mul_apply]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hab]

/-- Reindexing the block diagonal of `mixedEndpointMPO`s along `mixedBlockSumEquiv`
equals the `mixedEndpointMPO` of the total block-sum endpoint operators with
`blockSumActionAnalysis` / `blockSumActionSynthesis`. -/
theorem reindex_blockDiagonal_mixedEndpointMPO {χ₀ χ₁ : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin 1 → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin 1 → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin 1 → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin 1 → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ) :
    (fun ik =>
      Matrix.reindex (mixedBlockSumEquiv χ₀ χ₁) (mixedBlockSumEquiv χ₀ χ₁)
        (Matrix.blockDiagonal' fun a =>
          mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) ik)) =
      mixedEndpointMPO (MPOTensor.blockSum T₀) (MPOTensor.blockSum T₁)
        (blockSumActionAnalysis VA₀) (blockSumActionAnalysis VA₁)
        (blockSumActionSynthesis WA₀) (blockSumActionSynthesis WA₁) := by
  funext ⟨i, j⟩
  obtain ⟨⟨r', s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
  ext x y
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective y
  rcases u with u | u <;> rcases v with v | v <;>
    obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective u <;>
    obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective v <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, mixedBlockSumEquiv_symm_inl,
      mixedBlockSumEquiv_symm_inr, mixedEndpointMPO_physicalEquiv, Equiv.symm_apply_apply] <;>
    (by_cases hab : a = b
     · subst hab
       rw [Matrix.blockDiagonal'_apply_eq]
       rcases r' with r' | r' <;> rcases s with s | s <;> rcases k with k | k <;>
         rcases l with l | l <;>
         simp [mixedEndpointMPOLetter, MPOTensor.blockSum, Matrix.blockDiagonal'_apply_eq]
     · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
       rcases r' with r' | r' <;> rcases s with s | s <;> rcases k with k | k <;>
         rcases l with l | l <;>
         simp [mixedEndpointMPOLetter, MPOTensor.blockSum,
           Matrix.blockDiagonal'_apply_ne _ _ _ hab, hab])

/-- The central virtual boundary projector selecting label `a : Fin r` inside the
mixed block-sum bond space `Fin ((∑ b, χ₀ b) + (∑ b, χ₁ b))`. -/
def mixedBlockSelector (χ₀ χ₁ : Fin r → ℕ) (a : Fin r) :
    Matrix (Fin ((∑ b, χ₀ b) + (∑ b, χ₁ b))) (Fin ((∑ b, χ₀ b) + (∑ b, χ₁ b))) ℂ :=
  Matrix.reindex (mixedBlockSumEquiv χ₀ χ₁) (mixedBlockSumEquiv χ₀ χ₁)
    (Matrix.sigmaBlockInclusion (fun b ↦ Fin (χ₀ b + χ₁ b)) a *
      (Matrix.sigmaBlockInclusion (fun b ↦ Fin (χ₀ b + χ₁ b)) a)ᴴ)

/-- Closing the reindexed block-sum MPO with `mixedBlockSelector χ₀ χ₁ a` recovers
the periodic operator of label `a`, at every chain length `N`. -/
theorem mpoWithBoundary_mixedBlockSelector {e : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    (M : ∀ a : Fin r, MPOTensor e (χ₀ a + χ₁ a)) (a : Fin r) (N : ℕ) :
    MPOTensor.mpoWithBoundary
        (fun ik => Matrix.reindex (mixedBlockSumEquiv χ₀ χ₁) (mixedBlockSumEquiv χ₀ χ₁)
          (Matrix.blockDiagonal' fun b => M b ik))
        (mixedBlockSelector χ₀ χ₁ a) N =
      MPOTensor.mpo (M a) N := by
  let e2 := mixedBlockSumEquiv χ₀ χ₁
  let E := Matrix.sigmaBlockInclusion (fun b ↦ Fin (χ₀ b + χ₁ b)) a
  have heval : ∀ (w₁ w₂ : List (Fin e)),
      MPOTensor.evalWord
          (fun ik => Matrix.reindex e2 e2 (Matrix.blockDiagonal' fun b => M b ik)) w₁ w₂ =
        Matrix.reindex e2 e2
          (Matrix.blockDiagonal' fun b => MPOTensor.evalWord (M b) w₁ w₂) := by
    intro w₁ w₂
    induction w₁ generalizing w₂ with
    | nil =>
      cases w₂ with
      | nil =>
        simp only [MPOTensor.evalWord, Matrix.reindex_apply]
        rw [show (Matrix.blockDiagonal' fun _ : Fin r => (1 : Matrix _ _ ℂ)) = 1 from
          Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]
      | cons _ _ =>
        ext i j; simp [MPOTensor.evalWord, Matrix.reindex_apply, Matrix.blockDiagonal'_apply]
    | cons x xs ih =>
      cases w₂ with
      | nil =>
        ext i j; simp [MPOTensor.evalWord, Matrix.reindex_apply, Matrix.blockDiagonal'_apply]
      | cons y ys =>
        simp only [MPOTensor.evalWord, ih ys]
        exact (Matrix.reindexLinearEquiv_mul ℂ ℂ e2 e2 e2 _ _).trans
          (congrArg (Matrix.reindex e2 e2) (Matrix.blockDiagonal'_mul _ _).symm)
  ext σ τ
  change Matrix.trace (mixedBlockSelector χ₀ χ₁ a *
      MPOTensor.evalWord
        (fun ik => Matrix.reindex e2 e2 (Matrix.blockDiagonal' fun b => M b ik))
        (List.ofFn σ) (List.ofFn τ)) =
    Matrix.trace (MPOTensor.evalWord (M a) (List.ofFn σ) (List.ofFn τ))
  rw [heval]
  let B := fun b => MPOTensor.evalWord (M b) (List.ofFn σ) (List.ofFn τ)
  change Matrix.trace (Matrix.reindexLinearEquiv ℂ ℂ e2 e2 (E * Eᴴ) *
      Matrix.reindexLinearEquiv ℂ ℂ e2 e2 (Matrix.blockDiagonal' B)) = Matrix.trace (B a)
  rw [Matrix.reindexLinearEquiv_mul ℂ ℂ e2 e2 e2]
  simp only [Matrix.coe_reindexLinearEquiv, Matrix.trace_reindex]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.sigmaBlockInclusion_compression]

/-- Reindexing the action-multiplicity index `Fin m₁ ≃ Fin m₂` leaves `mixedEndpointMPO`
unchanged. -/
theorem mixedEndpointMPO_eq_reindex_mult {χ₀ χ₁ m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m₂ → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m₂ → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m₂ → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m₂ → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ) :
    mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ =
      mixedEndpointMPO T₀ T₁ (V₀ ∘ e) (V₁ ∘ e) (W₀ ∘ e) (W₁ ∘ e) := by
  funext ⟨i, j⟩
  obtain ⟨⟨r', s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
  simp only [mixedEndpointMPO_physicalEquiv]
  ext α β
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases r' with r' | r' <;> rcases s with s | s <;> rcases k with k | k <;>
    rcases l with l | l <;> rcases α with α | α <;> rcases β with β | β
  all_goals try rfl
  · exact (e.sum_comp fun μ ↦
      W₀ μ (finProdFinEquiv (α, k)) r' * V₁ μ s (finProdFinEquiv (β, l))).symm
  · exact (e.sum_comp fun μ ↦
      W₁ μ (finProdFinEquiv (α, k)) r' * V₀ μ s (finProdFinEquiv (β, l))).symm

/-- Embed dependent-multiplicity endpoint analysis maps `V a μ` (`μ : Fin (m a)`) into
`MPOTensor.blockSum O` with total multiplicity `∑ a, m a`. -/
def blockSumMultiplicityAnalysis {χ m : Fin r → ℕ}
    (V : ∀ a : Fin r, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ) :
    Fin (∑ a, m a) → Matrix (Fin D) (Fin ((∑ a, χ a) * D)) ℂ := fun q s z =>
  let aμ := finSigmaFinEquiv.symm q
  let p := finProdFinEquiv.symm z; let bβ := finSigmaFinEquiv.symm p.1
  if h : bβ.1 = aμ.1 then V aμ.1 aμ.2 s (finProdFinEquiv (h ▸ bβ.2, p.2)) else 0

/-- Embed dependent-multiplicity endpoint synthesis maps `W a μ` (`μ : Fin (m a)`) into
`MPOTensor.blockSum O` with total multiplicity `∑ a, m a`. -/
def blockSumMultiplicitySynthesis {χ m : Fin r → ℕ}
    (W : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ) :
    Fin (∑ a, m a) → Matrix (Fin ((∑ a, χ a) * D)) (Fin D) ℂ := fun q z r' =>
  let aμ := finSigmaFinEquiv.symm q
  let p := finProdFinEquiv.symm z; let bα := finSigmaFinEquiv.symm p.1
  if h : bα.1 = aμ.1 then W aμ.1 aμ.2 (finProdFinEquiv (h ▸ bα.2, p.2)) r' else 0

@[simp]
theorem blockSumMultiplicityAnalysis_apply {χ m : Fin r → ℕ}
    (V : ∀ a : Fin r, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (a b : Fin r) (μ : Fin (m a)) (s l : Fin D) (β : Fin (χ b)) :
    blockSumMultiplicityAnalysis V (finSigmaFinEquiv ⟨a, μ⟩) s
        (finProdFinEquiv (finSigmaFinEquiv ⟨b, β⟩, l)) =
      if h : b = a then V a μ s (finProdFinEquiv (h ▸ β, l)) else 0 := by
  dsimp only [blockSumMultiplicityAnalysis]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp]
theorem blockSumMultiplicitySynthesis_apply {χ m : Fin r → ℕ}
    (W : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ)
    (a b : Fin r) (μ : Fin (m a)) (α : Fin (χ b)) (k r' : Fin D) :
    blockSumMultiplicitySynthesis W (finSigmaFinEquiv ⟨a, μ⟩)
        (finProdFinEquiv (finSigmaFinEquiv ⟨b, α⟩, k)) r' =
      if h : b = a then W a μ (finProdFinEquiv (h ▸ α, k)) r' else 0 := by
  dsimp only [blockSumMultiplicitySynthesis]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Exact dependent-multiplicity actions on `A` assemble into an exact
`Fin (∑ a, m a)`-multiplicity action of `MPOTensor.blockSum O` on `A`. -/
theorem isBiorthogonalDecomposition_actTensor_blockSum_multiplicity {χ m : Fin r → ℕ}
    (O : ∀ a : Fin r, MPOTensor d (χ a)) (A : MPSTensor d D)
    (V : ∀ a : Fin r, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (W : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ)
    (h : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O a) A)
      (fun _ : Fin (m a) => A) (V a) (W a)) :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum O) A)
      (fun _ : Fin (∑ a, m a) => A)
      (blockSumMultiplicityAnalysis V) (blockSumMultiplicitySynthesis W) where
  retract q := by
    obtain ⟨⟨a, μ⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    ext r' s
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single a]
    · simp only [blockSumMultiplicityAnalysis_apply, blockSumMultiplicitySynthesis_apply,
        ↓reduceDIte]
      simpa only [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] using
        congrFun (congrFun ((h a).retract μ) r') s
    · intro b _ hba
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  orthogonal q₁ q₂ hq := by
    obtain ⟨⟨a₁, μ₁⟩, rfl⟩ := finSigmaFinEquiv.surjective q₁
    obtain ⟨⟨a₂, μ₂⟩, rfl⟩ := finSigmaFinEquiv.surjective q₂
    ext r' s
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    by_cases ha : a₁ = a₂
    · subst ha
      have hμ : μ₁ ≠ μ₂ := fun hμ => hq (by rw [hμ])
      rw [Finset.sum_eq_single a₁]
      · simp only [blockSumMultiplicityAnalysis_apply, blockSumMultiplicitySynthesis_apply,
          ↓reduceDIte]
        simpa only [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] using
          congrFun (congrFun ((h a₁).orthogonal μ₁ μ₂ hμ) r') s
      · intro c _ hca
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hca]
      · intro ha'; exact (ha' (Finset.mem_univ a₁)).elim
    · exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by
          by_cases hca : c = a₁
          · subst hca; simp [ha]
          · simp [hca]
  letter i := by
    ext x y
    obtain ⟨⟨u, k⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨v, l⟩, rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective u
    obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective v
    have hL : MPOTensor.actTensor (MPOTensor.blockSum O) A i
        (finProdFinEquiv (finSigmaFinEquiv ⟨a, α⟩, k))
        (finProdFinEquiv (finSigmaFinEquiv ⟨b, β⟩, l)) =
        if hab : a = b then
          MPOTensor.actTensor (O a) A i (finProdFinEquiv (α, k))
            (finProdFinEquiv (hab ▸ β, l))
        else 0 := by
      simp only [MPOTensor.actTensor, MPOTensor.blockSum, Matrix.sum_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
      by_cases hab : a = b
      · subst hab; simp [Matrix.blockDiagonal'_apply_eq]
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hab, hab]
    rw [hL, Matrix.sum_apply, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceDIte]
      rw [Finset.sum_eq_single a]
      · have hl := congrFun (congrFun ((h a).letter i) (finProdFinEquiv (α, k)))
          (finProdFinEquiv (β, l))
        simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul] at hl ⊢
        simpa only [blockSumMultiplicityAnalysis_apply, blockSumMultiplicitySynthesis_apply,
          ↓reduceDIte] using hl
      · intro c _ hca
        exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.mul_apply, Ne.symm hca]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    · simp only [hab, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases hca : a = c
      · subst hca; simp [Matrix.mul_apply, Ne.symm hab]
      · simp [Matrix.mul_apply, hca]

/-- The multiplicity sum of a block-sum synthesis and analysis map within one block. -/
private theorem sum_blockSumMultiplicity_mul_same {χ χ' m : Fin r → ℕ}
    (W : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ)
    (V : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ' a * D₁)) ℂ)
    (a : Fin r) (α : Fin (χ a)) (β : Fin (χ' a)) (k r' : Fin D₀) (s l : Fin D₁) :
    ∑ μ, blockSumMultiplicitySynthesis W μ (finProdFinEquiv (finSigmaFinEquiv ⟨a, α⟩, k)) r' *
        blockSumMultiplicityAnalysis V μ s (finProdFinEquiv (finSigmaFinEquiv ⟨a, β⟩, l)) =
      ∑ μ, W a μ (finProdFinEquiv (α, k)) r' * V a μ s (finProdFinEquiv (β, l)) := by
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp
  · intro c _ hca; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hca]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- The multiplicity sum of a block-sum synthesis and analysis map across two blocks vanishes. -/
private theorem sum_blockSumMultiplicity_mul_ne {χ χ' m : Fin r → ℕ}
    (W : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ)
    (V : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ' a * D₁)) ℂ)
    {a b : Fin r} (hab : a ≠ b) (α : Fin (χ a)) (β : Fin (χ' b)) (k r' : Fin D₀)
    (s l : Fin D₁) :
    ∑ μ, blockSumMultiplicitySynthesis W μ (finProdFinEquiv (finSigmaFinEquiv ⟨a, α⟩, k)) r' *
        blockSumMultiplicityAnalysis V μ s (finProdFinEquiv (finSigmaFinEquiv ⟨b, β⟩, l)) = 0 := by
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ => ?_
  by_cases hca : a = c
  · subst hca; simp [Ne.symm hab]
  · simp [hca]

/-- Reindexing the block diagonal of dependent-multiplicity `mixedEndpointMPO`s along
`mixedBlockSumEquiv` equals the `mixedEndpointMPO` of the total block-sum endpoint operators with
`blockSumMultiplicityAnalysis` / `blockSumMultiplicitySynthesis`. -/
theorem reindex_blockDiagonal_mixedEndpointMPO_multiplicity {χ₀ χ₁ m : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ) :
    (fun ik =>
      Matrix.reindex (mixedBlockSumEquiv χ₀ χ₁) (mixedBlockSumEquiv χ₀ χ₁)
        (Matrix.blockDiagonal' fun a =>
          mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) ik)) =
      mixedEndpointMPO (MPOTensor.blockSum T₀) (MPOTensor.blockSum T₁)
        (blockSumMultiplicityAnalysis VA₀) (blockSumMultiplicityAnalysis VA₁)
        (blockSumMultiplicitySynthesis WA₀) (blockSumMultiplicitySynthesis WA₁) := by
  funext ⟨i, j⟩
  obtain ⟨⟨r', s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
  ext x y
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective y
  rcases u with u | u <;> rcases v with v | v <;>
    obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective u <;>
    obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective v <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, mixedBlockSumEquiv_symm_inl,
      mixedBlockSumEquiv_symm_inr, mixedEndpointMPO_physicalEquiv, Equiv.symm_apply_apply]
  all_goals
    by_cases hab : a = b
    · subst hab
      rw [Matrix.blockDiagonal'_apply_eq]
      rcases r' with r' | r' <;> rcases s with s | s <;> rcases k with k | k <;>
        rcases l with l | l <;>
        simp only [mixedEndpointMPOLetter, MPOTensor.blockSum, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq,
          sum_blockSumMultiplicity_mul_same]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
      rcases r' with r' | r' <;> rcases s with s | s <;> rcases k with k | k <;>
        rcases l with l | l <;>
        simp only [mixedEndpointMPOLetter, MPOTensor.blockSum, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.blockDiagonal'_apply_ne _ _ _ hab, sum_blockSumMultiplicity_mul_ne _ _ hab]

end BlockSumHelpers

/-! ### Unit-block matrix-unit structure and simultaneous spanning -/

section UnitBlockAndSpan

variable {d D D₀ D₁ χ₀ χ₁ : ℕ}

/-- Polar compression of an identity MPO on an injective state tensor is still the
identity MPO on `Fin (D * D)`. -/
theorem polarSupportMPO_identity {A : MPSTensor d D} (hA : Kraus.IsInjective A)
    {T : MPOTensor d χ₀} (hT : ∀ i j : Fin d, T (i, j) = if i = j then 1 else 0)
    (i j : Fin (D * D)) :
    polarSupportMPO A T (i, j) = if i = j then 1 else 0 := by
  have hiso : (polarIsoMatrix A)ᴴ * polarIsoMatrix A = 1 :=
    MPSTensor.isIsometry_polarIsoMatrix_of_isInjective hA
  ext α β
  simp only [polarSupportMPO, changePhysicalBasis, MPOTensor.physicalSlice, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_star, hT, Matrix.ite_apply, Matrix.one_apply,
    Matrix.zero_apply]
  have hmul :
      (∑ x : Fin d, (∑ k : Fin d, star (polarIsoMatrix A k i) *
          (if k = x then (if α = β then (1 : ℂ) else 0) else 0)) * polarIsoMatrix A x j) =
        ((polarIsoMatrix A)ᴴ * polarIsoMatrix A) i j * (if α = β then 1 else 0) := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.conjTranspose_apply]
    split_ifs <;> ring
  rw [hmul, hiso, Matrix.one_apply]
  split_ifs <;> simp

/-- Sector-indicator index into `Fin χ₀ ⊕ Fin χ₁` for a unit block (`χ₀ = χ₁ = 1`). -/
def unitSectorSide (hχ₀ : 0 < χ₀) (hχ₁ : 0 < χ₁) :
    Fin D₀ ⊕ Fin D₁ → Fin χ₀ ⊕ Fin χ₁
  | .inl _ => .inl ⟨0, hχ₀⟩
  | .inr _ => .inr ⟨0, hχ₁⟩

/-- On the unit block (`χ₀ = χ₁ = 1`, identity endpoint MPOs and identity action
maps), each active mixed letter is a diagonal `2 × 2` matrix unit selecting the
physical sector pair `(side r, side s)`. -/
theorem mixedEndpointMPO_unitBlock_apply
    {T₀ : MPOTensor (D₀ * D₀) χ₀} {T₁ : MPOTensor (D₁ * D₁) χ₁}
    {VA₀ : Fin 1 → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {VA₁ : Fin 1 → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {WA₀ : Fin 1 → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {WA₁ : Fin 1 → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    (hχ₀ : χ₀ = 1) (hχ₁ : χ₁ = 1)
    (hT₀ : ∀ i j, T₀ (i, j) = if i = j then 1 else 0)
    (hT₁ : ∀ i j, T₁ (i, j) = if i = j then 1 else 0)
    (hVA₀ : ∀ r k α, VA₀ 0 r (finProdFinEquiv (α, k)) = if r = k then 1 else 0)
    (hWA₀ : ∀ α k r, WA₀ 0 (finProdFinEquiv (α, k)) r = if k = r then 1 else 0)
    (hVA₁ : ∀ r k α, VA₁ 0 r (finProdFinEquiv (α, k)) = if r = k then 1 else 0)
    (hWA₁ : ∀ α k r, WA₁ 0 (finProdFinEquiv (α, k)) r = if k = r then 1 else 0)
    (r s : Fin D₀ ⊕ Fin D₁) (j : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    mixedEndpointMPO T₀ T₁ VA₀ VA₁ WA₀ WA₁ (mixedEndpointPhysicalEquiv D₀ D₁ (r, s), j) =
      if mixedEndpointPhysicalEquiv D₀ D₁ (r, s) = j then
        Matrix.single
          (finSumFinEquiv (unitSectorSide (by omega : 0 < χ₀) (by omega : 0 < χ₁) r))
          (finSumFinEquiv (unitSectorSide (by omega : 0 < χ₀) (by omega : 0 < χ₁) s)) 1
      else 0 := by
  subst hχ₀; subst hχ₁
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [mixedEndpointMPO_physicalEquiv, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rcases r with r | r <;> rcases s with s | s <;> rcases k with k | k <;> rcases l with l | l <;>
    rcases a with a | a <;> rcases b with b | b <;>
    simp only [mixedEndpointMPOLetter, unitSectorSide, Fin.sum_univ_one, hT₀, hT₁, hVA₀, hWA₀,
      hVA₁, hWA₁, Fin.eq_zero a, Fin.eq_zero b, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false, ↓reduceIte,
      Matrix.zero_apply, eq_comm]
  all_goals split_ifs <;> simp_all [Fin.ext_iff]

/-- For a singleton family (`r = 1`), simultaneous one-site spanning of the active
mixed operator follows automatically from endpoint injectivity at `m = 1`. -/
theorem wordTupleSpanTop_mixedEndpointMPO_singleton
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (V₀ : Fin 1 → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin 1 → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin 1 → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin 1 → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hT₀ : Kraus.IsInjective T₀) (hT₁ : Kraus.IsInjective T₁)
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀) (fun _ : Fin 1 => A₀) V₀ W₀)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁) (fun _ : Fin 1 => A₁) V₁ W₁) :
    MPSTensor.WordTupleSpanTop
      (fun _ : Fin 1 => mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁) 1 := by
  have hinj := isInjective_mixedEndpointMPO_of_multiplicity_one T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁
    hT₀ hT₁ hA₀ hA₁ h₀ h₁
  apply top_unique
  intro M _
  have hM0 : M 0 ∈ Submodule.span ℂ (Set.range (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁)) := by
    rw [hinj]; exact Submodule.mem_top
  rw [show M = fun _ : Fin 1 => M 0 from funext fun a => by rw [Fin.eq_zero a]]
  generalize M 0 = N at hM0
  induction hM0 using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨ik, rfl⟩ := hX
    exact Submodule.subset_span ⟨fun _ => ik, funext fun a => by
      simp [MPSTensor.wordTuple, List.ofFn_succ]⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => exact Submodule.smul_mem _ c hx

/-- Sufficient condition for simultaneous one-site spanning of a multi-block
multiplicity-one active mixed family: simultaneous spanning of the two endpoint
families together with simultaneous spanning of the four action-slice families. -/
theorem wordTupleSpanTop_mixedEndpointMPO_of_sliceSpan {r : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin 1 → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin 1 → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin 1 → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin 1 → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hSpan₀ : MPSTensor.WordTupleSpanTop T₀ 1)
    (hSpan₁ : MPSTensor.WordTupleSpanTop T₁ 1)
    (hW₀ : Submodule.span ℂ
      (Set.range fun p : Fin D₀ × Fin D₀ => fun a (α : Fin (χ₀ a)) =>
        WA₀ a 0 (finProdFinEquiv (α, p.1)) p.2) = ⊤)
    (hV₁ : Submodule.span ℂ
      (Set.range fun p : Fin D₁ × Fin D₁ => fun a (β : Fin (χ₁ a)) =>
        VA₁ a 0 p.1 (finProdFinEquiv (β, p.2))) = ⊤)
    (hW₁ : Submodule.span ℂ
      (Set.range fun p : Fin D₁ × Fin D₁ => fun a (α : Fin (χ₁ a)) =>
        WA₁ a 0 (finProdFinEquiv (α, p.1)) p.2) = ⊤)
    (hV₀ : Submodule.span ℂ
      (Set.range fun p : Fin D₀ × Fin D₀ => fun a (β : Fin (χ₀ a)) =>
        VA₀ a 0 p.1 (finProdFinEquiv (β, p.2))) = ⊤) :
    MPSTensor.WordTupleSpanTop
      (fun a => mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) 1 := by
  classical
  apply Matrix.eq_top_of_pi_trace_separating
  intro Δ hΔ
  have htr : ∀ i j,
      (∑ a, (Δ a * mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) (i, j)).trace) =
        0 := fun i j =>
    hΔ _ (Submodule.subset_span ⟨fun _ => (i, j), funext fun a => by
      simp [MPSTensor.wordTuple, List.ofFn_succ]⟩)
  have hlin0 {U : Type} [AddCommGroup U] [Module ℂ U] {sU : Set U}
      (f : U →ₗ[ℂ] ℂ) (hsU : Submodule.span ℂ sU = ⊤) (hf : ∀ u ∈ sU, f u = 0) (u : U) :
      f u = 0 := by
    have hu : u ∈ Submodule.span ℂ sU := hsU ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem x hx => exact hf x hx
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  have hbilin0 {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
      {sU : Set U} {sV : Set V} (B : U →ₗ[ℂ] V →ₗ[ℂ] ℂ)
      (hsU : Submodule.span ℂ sU = ⊤) (hsV : Submodule.span ℂ sV = ⊤)
      (hB : ∀ u ∈ sU, ∀ v ∈ sV, B u v = 0) (u : U) (v : V) : B u v = 0 :=
    hlin0 (B.flip v) hsU (fun x hx => hlin0 (B x) hsV (fun y hy => hB x hx y hy) v) u
  have hdiag_zero {χ : Fin r → ℕ} (M_block : ∀ a, Matrix (Fin (χ a)) (Fin (χ a)) ℂ)
      {sU : Set (∀ a, Matrix (Fin (χ a)) (Fin (χ a)) ℂ)} (hsU : Submodule.span ℂ sU = ⊤)
      (hM : ∀ X ∈ sU, (∑ a, ∑ α, ∑ β, M_block a α β * X a β α) = 0) (a : Fin r)
      (α β : Fin (χ a)) : M_block a α β = 0 := by
    let φ : (∀ a, Matrix (Fin (χ a)) (Fin (χ a)) ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun X => ∑ a, ∑ α, ∑ β, M_block a α β * X a β α
        map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp [mul_left_comm, Finset.mul_sum] }
    have h := hlin0 φ hsU hM (fun b => if h : b = a then h ▸ Matrix.single β α (1 : ℂ) else 0)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [Finset.sum_eq_single a] at h
    · simpa [Matrix.single_apply, ite_and] using h
    · intro b _ hb; simp [hb]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hcross_zero {χA χB : Fin r → ℕ} (M_block : ∀ a, Matrix (Fin (χB a)) (Fin (χA a)) ℂ)
      {sA : Set (∀ a, Fin (χA a) → ℂ)} {sB : Set (∀ a, Fin (χB a) → ℂ)}
      (hsA : Submodule.span ℂ sA = ⊤) (hsB : Submodule.span ℂ sB = ⊤)
      (hM : ∀ u ∈ sA, ∀ v ∈ sB, (∑ a, ∑ β, ∑ α, M_block a β α * (u a α * v a β)) = 0)
      (a : Fin r) (β : Fin (χB a)) (α : Fin (χA a)) : M_block a β α = 0 := by
    let B : (∀ a, Fin (χA a) → ℂ) →ₗ[ℂ] (∀ a, Fin (χB a) → ℂ) →ₗ[ℂ] ℂ :=
      LinearMap.mk₂ ℂ
        (fun u v => ∑ a, ∑ β, ∑ α, M_block a β α * (u a α * v a β))
        (fun _ _ _ => by simp [add_mul, mul_add, Finset.sum_add_distrib])
        (fun _ _ _ => by
          simpa [Finset.mul_sum] using Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
            fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
        (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
        (fun _ _ _ => by
          simpa [Finset.mul_sum] using Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
            fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have h := hbilin0 B hsA hsB hM
      (fun b => if h : b = a then h ▸ Pi.single α (1 : ℂ) else 0)
      (fun b => if h : b = a then h ▸ Pi.single β (1 : ℂ) else 0)
    simp only [B, LinearMap.mk₂_apply] at h
    rw [Finset.sum_eq_single a] at h
    · simpa [Pi.single_apply] using h
    · intro b _ hb; simp [hb]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have htr_sum {X : ∀ a, Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ} {f : Fin r → ℂ}
      (h1 : ∀ a, f a = (Δ a * X a).trace) (h2 : (∑ a, (Δ a * X a).trace) = 0) : (∑ a, f a) = 0 :=
    (Finset.sum_congr rfl fun a _ => h1 a).trans h2
  have h00 := hdiag_zero (fun a α β => Δ a (finSumFinEquiv (.inl α)) (finSumFinEquiv (.inl β)))
    hSpan₀ <| by
      rintro _ ⟨w, rfl⟩
      obtain ⟨⟨r', s⟩, hr⟩ := finProdFinEquiv.surjective (w 0).1
      obtain ⟨⟨k, l⟩, hk⟩ := finProdFinEquiv.surjective (w 0).2
      refine htr_sum (fun a => ?_) (htr (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r', .inl s))
        (mixedEndpointPhysicalEquiv D₀ D₁ (.inl k, .inl l)))
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Matrix.one_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
        mixedEndpointMPOLetter, MPSTensor.wordTuple, List.ofFn_succ, hr, hk]
  have h11 := hdiag_zero (fun a α β => Δ a (finSumFinEquiv (.inr α)) (finSumFinEquiv (.inr β)))
    hSpan₁ <| by
      rintro _ ⟨w, rfl⟩
      obtain ⟨⟨r', s⟩, hr⟩ := finProdFinEquiv.surjective (w 0).1
      obtain ⟨⟨k, l⟩, hk⟩ := finProdFinEquiv.surjective (w 0).2
      refine htr_sum (fun a => ?_) (htr (mixedEndpointPhysicalEquiv D₀ D₁ (.inr r', .inr s))
        (mixedEndpointPhysicalEquiv D₀ D₁ (.inr k, .inr l)))
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Matrix.one_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
        mixedEndpointMPOLetter, MPSTensor.wordTuple, List.ofFn_succ, hr, hk]
  have h10 := hcross_zero (fun a β α => Δ a (finSumFinEquiv (.inr β)) (finSumFinEquiv (.inl α)))
    hW₀ hV₁ <| by
      rintro _ ⟨⟨k, r'⟩, rfl⟩ _ ⟨⟨s, l⟩, rfl⟩
      refine htr_sum (fun a => ?_) (htr (mixedEndpointPhysicalEquiv D₀ D₁ (.inl r', .inr s))
        (mixedEndpointPhysicalEquiv D₀ D₁ (.inl k, .inr l)))
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
        mixedEndpointMPOLetter]
  have h01 := hcross_zero (fun a α β => Δ a (finSumFinEquiv (.inl α)) (finSumFinEquiv (.inr β)))
    hW₁ hV₀ <| by
      rintro _ ⟨⟨k, r'⟩, rfl⟩ _ ⟨⟨s, l⟩, rfl⟩
      refine htr_sum (fun a => ?_) (htr (mixedEndpointPhysicalEquiv D₀ D₁ (.inr r', .inl s))
        (mixedEndpointPhysicalEquiv D₀ D₁ (.inr k, .inl l)))
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
        mixedEndpointMPOLetter]
  funext a; ext x y
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rcases x with x | x <;> rcases y with y | y
  · exact h00 a x y
  · exact h01 a x y
  · exact h10 a x y
  · exact h11 a x y

end UnitBlockAndSpan

end MPSTensor.MPOSymmetry
