/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.BlockMixedMPO
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Algebra.Unitary.MatrixCoordinateInclusion
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Sector-block-diagonal two-site interactions on periodic rings

When local physical configurations decompose into disjoint sectors `x : Fin s` of dimensions `n x`,
a two-site interaction `sectorBlockInteraction h` that acts as `h x` on each diagonal sector pair
`(x, x)` and as the identity penalty `1` on every off-diagonal pair `(x₀, x₁)` (`x₀ ≠ x₁`)
preserves the sector sequence `cfgSector n σ : Fin N → Fin s` of every ring configuration.

On any ring of length `N ≥ 2`:

* the canonical two-site parent interaction of a sector-separated block-diagonal MPS tensor
  `toTensorFromBlocks (fun _ => 1) (sectorTensor B)` equals `sectorBlockInteraction` of the
  per-block canonical two-site parent interactions;
* the periodic kernel of `(translationInvariant N (sectorBlockInteraction h)).hamiltonian` is the
  orthogonal direct sum of the sector-embedded single-block periodic kernels;
* any uniform lower bound `δ ≤ 1` on the nonzero eigenvalues of all single-block ring Hamiltonians
  transfers verbatim to the assembled ring Hamiltonian, since every non-constant sector sequence
  crosses a sector boundary and incurs energy at least `1`.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, `REsubmission.tex`, lines
1690–1692 and 1726–1777.
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder InnerProductSpace

open ManyBody.Interaction (translationInvariant)

namespace MPSTensor.MPOSymmetry

section SectorBlockInteraction

variable {s : ℕ} {n : Fin s → ℕ}

/-- The embedding of configurations in sector `x` into the direct-sum physical configuration space
of length `N`. -/
def sectorEmbedCfgEmb (n : Fin s → ℕ) (x : Fin s) (N : ℕ) :
    Cfg (n x) N ↪ Cfg (∑ y, n y) N where
  toFun σ i := finSigmaFinEquiv ⟨x, σ i⟩
  inj' σ τ h := by
    funext i
    have hi := congrFun h i
    exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective hi)).2

/-- The coordinate inclusion matrix placing configurations in sector `x` into the direct-sum
configuration space of length `N`. -/
noncomputable def sectorEmbedMatrix (n : Fin s → ℕ) (x : Fin s) (N : ℕ) :
    Matrix (Cfg (∑ y, n y) N) (Cfg (n x) N) ℂ :=
  Matrix.coordinateInclusion (sectorEmbedCfgEmb n x N)

/-- The sector sequence of a configuration on `N` sites. -/
def cfgSector (n : Fin s → ℕ) {N : ℕ} (σ : Cfg (∑ y, n y) N) : Fin N → Fin s :=
  fun i => (finSigmaFinEquiv.symm (σ i)).1

/-- The diagonal projection onto off-diagonal two-site sector pairs `(x₀, x₁)` with `x₀ ≠ x₁`. -/
noncomputable def sectorOffDiagProj (n : Fin s → ℕ) :
    Matrix (Cfg (∑ y, n y) 2) (Cfg (∑ y, n y) 2) ℂ :=
  Matrix.diagonal fun σ =>
    if (finSigmaFinEquiv.symm (σ 0)).1 = (finSigmaFinEquiv.symm (σ 1)).1 then 0 else 1

/-- The block-diagonal two-site interaction acting as `h x` inside each diagonal sector `(x, x)`
and as the identity penalty `1` on every off-diagonal sector pair `(x₀, x₁)` with `x₀ ≠ x₁`. -/
noncomputable def sectorBlockInteraction
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ) :
    Matrix (Cfg (∑ y, n y) 2) (Cfg (∑ y, n y) 2) ℂ :=
  sectorOffDiagProj n + ∑ x : Fin s, sectorEmbedMatrix n x 2 * h x * (sectorEmbedMatrix n x 2)ᴴ

private theorem toEuclideanLin_mul_rect_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) (v : EuclideanSpace ℂ γ) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  apply PiLp.ext
  intro i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private theorem sectorEmbedCfgEmb_apply (x : Fin s) (N : ℕ) (σ : Cfg (n x) N) (i : Fin N) :
    sectorEmbedCfgEmb n x N σ i = finSigmaFinEquiv ⟨x, σ i⟩ := rfl

private theorem sectorEmbedMatrix_apply (x : Fin s) (N : ℕ)
    (σ : Cfg (∑ y, n y) N) (τ : Cfg (n x) N) :
    sectorEmbedMatrix n x N σ τ = if σ = sectorEmbedCfgEmb n x N τ then 1 else 0 := rfl

private theorem cfgSector_sectorEmbedCfgEmb (x : Fin s) {N : ℕ} (σ₀ : Cfg (n x) N) :
    cfgSector n (sectorEmbedCfgEmb n x N σ₀) = fun _ => x := by
  funext i
  simp [cfgSector, sectorEmbedCfgEmb_apply]

private theorem exists_sectorEmbedCfgEmb_iff {x : Fin s} {N : ℕ} (σ : Cfg (∑ y, n y) N) :
    (∃ σ₀, σ = sectorEmbedCfgEmb n x N σ₀) ↔ cfgSector n σ = fun _ => x := by
  constructor
  · rintro ⟨σ₀, rfl⟩
    exact cfgSector_sectorEmbedCfgEmb x σ₀
  · intro hsec
    refine ⟨fun i => (congrFun hsec i) ▸ (finSigmaFinEquiv.symm (σ i)).2, ?_⟩
    funext i
    have hi : (finSigmaFinEquiv.symm (σ i)).1 = x := congrFun hsec i
    change σ i = finSigmaFinEquiv ⟨x, hi ▸ (finSigmaFinEquiv.symm (σ i)).2⟩
    conv_lhs => rw [← finSigmaFinEquiv.apply_symm_apply (σ i)]
    congr 1
    cases hi
    rfl

private theorem sectorEmbedMatrix_conjTranspose_mul_self (x : Fin s) (N : ℕ) :
    (sectorEmbedMatrix n x N)ᴴ * sectorEmbedMatrix n x N = 1 :=
  Matrix.coordinateInclusion_isometry _

private theorem sectorEmbedMatrix_conjTranspose_mul_ne {x y : Fin s} (hxy : x ≠ y)
    {N : ℕ} (hN : 0 < N) :
    (sectorEmbedMatrix n x N)ᴴ * sectorEmbedMatrix n y N = 0 := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorEmbedMatrix_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  by_cases h1 : ρ = sectorEmbedCfgEmb n x N σ
  · subst h1
    have hne : sectorEmbedCfgEmb n x N σ ≠ sectorEmbedCfgEmb n y N τ := by
      intro heq
      have h0 := congrFun heq ⟨0, hN⟩
      exact hxy (congrArg Sigma.fst (finSigmaFinEquiv.injective h0))
    simp [hne]
  · simp [h1]

private theorem sectorEmbedMatrix_mul_conjTranspose_apply (x : Fin s) (N : ℕ)
    (σ τ : Cfg (∑ y, n y) N) :
    (sectorEmbedMatrix n x N * (sectorEmbedMatrix n x N)ᴴ) σ τ =
      if σ = τ ∧ cfgSector n σ = fun _ => x then 1 else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorEmbedMatrix_apply]
  by_cases hσ : cfgSector n σ = fun _ => x
  · obtain ⟨σ₀, rfl⟩ := (exists_sectorEmbedCfgEmb_iff σ).mpr hσ
    rw [Finset.sum_eq_single σ₀]
    · simp only [↓reduceIte, one_mul, hσ, and_true]
      by_cases hστ : sectorEmbedCfgEmb n x N σ₀ = τ
      · subst hστ; simp
      · simp [hστ, Ne.symm hστ]
    · intro ρ _ hρ
      have hne : sectorEmbedCfgEmb n x N σ₀ ≠ sectorEmbedCfgEmb n x N ρ :=
        fun h => hρ ((sectorEmbedCfgEmb n x N).injective h).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hσ, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    have hne : σ ≠ sectorEmbedCfgEmb n x N ρ :=
      fun h => hσ ((exists_sectorEmbedCfgEmb_iff σ).mp ⟨ρ, h⟩)
    simp [hne]

private theorem sectorOffDiagProj_add_sum_embed_eq_one :
    sectorOffDiagProj n +
      ∑ x : Fin s, sectorEmbedMatrix n x 2 * (sectorEmbedMatrix n x 2)ᴴ = 1 := by
  classical
  ext σ τ
  simp only [Matrix.add_apply, Matrix.sum_apply, sectorOffDiagProj, Matrix.diagonal_apply,
    sectorEmbedMatrix_mul_conjTranspose_apply, Matrix.one_apply]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [↓reduceIte, true_and]
    by_cases h01 : (finSigmaFinEquiv.symm (σ 0)).1 = (finSigmaFinEquiv.symm (σ 1)).1
    · simp only [h01, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (finSigmaFinEquiv.symm (σ 0)).1]
      · have hfun : cfgSector n σ = fun _ => (finSigmaFinEquiv.symm (σ 0)).1 := by
          funext i; fin_cases i
          · rfl
          · exact h01.symm
        simp [hfun]
      · intro x _ hx
        have hne : cfgSector n σ ≠ fun _ => x := fun h => hx (congrFun h 0).symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [h01, ↓reduceIte]
      have hzero : ∑ x : Fin s, (if cfgSector n σ = fun _ => x then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : cfgSector n σ ≠ fun _ => x := fun h =>
          h01 ((congrFun h 0).trans (congrFun h 1).symm)
        simp [hne]
      rw [hzero, add_zero]
  · simp [hστ]

private theorem sectorEmbed_sandwich_apply
    (x : Fin s) (M : Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ) (σ τ : Cfg (∑ y, n y) 2) :
    (sectorEmbedMatrix n x 2 * M * (sectorEmbedMatrix n x 2)ᴴ) σ τ =
      ∑ η : Cfg (n x) 2, ∑ ρ : Cfg (n x) 2,
        sectorEmbedMatrix n x 2 σ η * M η ρ * star (sectorEmbedMatrix n x 2 τ ρ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem sectorBlockInteraction_apply_embed
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    (x : Fin s) (σ₀ τ₀ : Cfg (n x) 2) :
    sectorBlockInteraction h (sectorEmbedCfgEmb n x 2 σ₀) (sectorEmbedCfgEmb n x 2 τ₀) =
      h x σ₀ τ₀ := by
  classical
  simp only [sectorBlockInteraction, Matrix.add_apply, Matrix.sum_apply, sectorOffDiagProj,
    Matrix.diagonal_apply]
  have h01 : (finSigmaFinEquiv.symm (sectorEmbedCfgEmb n x 2 σ₀ 0)).1 =
      (finSigmaFinEquiv.symm (sectorEmbedCfgEmb n x 2 σ₀ 1)).1 := by
    change (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨x, σ₀ 0⟩)).1 =
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨x, σ₀ 1⟩)).1
    simp
  simp only [h01, ↓reduceIte, ite_self, zero_add]
  rw [Finset.sum_eq_single x]
  · rw [sectorEmbed_sandwich_apply, Finset.sum_eq_single σ₀]
    · rw [Finset.sum_eq_single τ₀]
      · simp [sectorEmbedMatrix_apply]
      · intro ρ _ hρ
        simp [sectorEmbedMatrix_apply, hρ.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro η _ hη
      refine Finset.sum_eq_zero fun ρ _ => ?_
      simp [sectorEmbedMatrix_apply, hη.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro y _ hyx
    rw [sectorEmbed_sandwich_apply]
    refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun ρ _ => ?_
    have hne : sectorEmbedCfgEmb n x 2 σ₀ ≠ sectorEmbedCfgEmb n y 2 η := by
      intro heq
      exact hyx (congrArg Sigma.fst (finSigmaFinEquiv.injective (congrFun heq 0))).symm
    simp [sectorEmbedMatrix_apply, hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem sectorBlockInteraction_apply_of_ne_sector
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    {σ τ : Cfg (∑ y, n y) 2} (hne : cfgSector n σ ≠ cfgSector n τ) :
    sectorBlockInteraction h σ τ = 0 := by
  classical
  have hστ : σ ≠ τ := fun heq => hne (heq ▸ rfl)
  simp only [sectorBlockInteraction, Matrix.add_apply, Matrix.sum_apply, sectorOffDiagProj,
    Matrix.diagonal_apply, hστ, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [sectorEmbed_sandwich_apply]
  refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun ρ _ => ?_
  by_cases hσ : σ = sectorEmbedCfgEmb n x 2 η
  · subst hσ
    have hτ : τ ≠ sectorEmbedCfgEmb n x 2 ρ := by
      intro heq; subst heq
      exact hne ((cfgSector_sectorEmbedCfgEmb x η).trans (cfgSector_sectorEmbedCfgEmb x ρ).symm)
    simp [sectorEmbedMatrix_apply, hτ]
  · simp [sectorEmbedMatrix_apply, hσ]

private theorem sectorBlockInteraction_apply_offDiag
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    {σ τ : Cfg (∑ y, n y) 2}
    (hoff : (finSigmaFinEquiv.symm (σ 0)).1 ≠ (finSigmaFinEquiv.symm (σ 1)).1) :
    sectorBlockInteraction h σ τ = if σ = τ then 1 else 0 := by
  classical
  simp only [sectorBlockInteraction, Matrix.add_apply, Matrix.sum_apply, sectorOffDiagProj,
    Matrix.diagonal_apply, hoff, ↓reduceIte]
  have hzero : ∑ x : Fin s,
      (sectorEmbedMatrix n x 2 * h x * (sectorEmbedMatrix n x 2)ᴴ) σ τ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [sectorEmbed_sandwich_apply]
    refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun ρ _ => ?_
    have hne : σ ≠ sectorEmbedCfgEmb n x 2 η := by
      intro heq; subst heq
      have hsec := cfgSector_sectorEmbedCfgEmb x η
      exact hoff ((congrFun hsec 0).trans (congrFun hsec 1).symm)
    simp [sectorEmbedMatrix_apply, hne]
  rw [hzero, add_zero]

/-- `sectorBlockInteraction h` is positive semidefinite whenever every block interaction `h x`
is positive semidefinite. -/
theorem posSemidef_sectorBlockInteraction
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    (hpsd : ∀ x, (h x).PosSemidef) :
    (sectorBlockInteraction h).PosSemidef := by
  have hoff : (sectorOffDiagProj n).PosSemidef := by
    rw [sectorOffDiagProj, Matrix.posSemidef_diagonal_iff]
    intro σ; split_ifs <;> norm_num
  have hsum : (∑ x : Fin s,
      sectorEmbedMatrix n x 2 * h x * (sectorEmbedMatrix n x 2)ᴴ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun x _ =>
      Matrix.nonneg_iff_posSemidef.mpr ((hpsd x).mul_mul_conjTranspose_same _))
  exact hoff.add hsum

/-- `sectorBlockInteraction` is monotone in the family of block interactions. -/
theorem sectorBlockInteraction_mono
    {h k : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ}
    (hle : ∀ x, h x ≤ k x) :
    sectorBlockInteraction h ≤ sectorBlockInteraction k := by
  rw [Matrix.le_iff]
  have hsub : sectorBlockInteraction k - sectorBlockInteraction h =
      ∑ x : Fin s, sectorEmbedMatrix n x 2 * (k x - h x) * (sectorEmbedMatrix n x 2)ᴴ := by
    simp only [sectorBlockInteraction, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun x _ =>
    Matrix.nonneg_iff_posSemidef.mpr ((Matrix.le_iff.mp (hle x)).mul_mul_conjTranspose_same _))

/-- For any family of blocks placed in disjoint physical sectors, the canonical two-site parent
interaction of the assembled tensor equals `sectorBlockInteraction` of the per-block canonical
two-site parent interactions. -/
theorem toMatrix'_parentInteraction_toTensorFromBlocks_sectorTensor
    {D : Fin s → ℕ} (B : ∀ x, MPSTensor (n x) (D x)) :
    LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (fun _ => 1) (sectorTensor B)) 2) =
      sectorBlockInteraction fun x => LinearMap.toMatrix' (parentInteraction (B x) 2) := by
  classical
  let T := toTensorFromBlocks (fun _ => 1) (sectorTensor B)
  let G : Submodule ℂ (EuclideanSpace ℂ (Cfg (∑ y, n y) 2)) :=
    (groundSpace T 2).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  let Gx (x : Fin s) : Submodule ℂ (EuclideanSpace ℂ (Cfg (n x) 2)) :=
    (groundSpace (B x) 2).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap
  let Px (x : Fin s) : Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ :=
    (Gx x).starProjectionMatrix
  let P : Matrix (Cfg (∑ y, n y) 2) (Cfg (∑ y, n y) 2) ℂ :=
    ∑ x : Fin s, sectorEmbedMatrix n x 2 * Px x * (sectorEmbedMatrix n x 2)ᴴ
  have hPx_lin (x : Fin s) :
      Matrix.toEuclideanLin (Px x) = (Gx x).starProjection.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have hone_lin {m : ℕ} :
      Matrix.toEuclideanLin (1 : Matrix (Cfg m 2) (Cfg m 2) ℂ) = LinearMap.id :=
    LinearMap.ext fun v => Matrix.toEuclideanLin_one_apply v
  have hPx_eq (x : Fin s) :
      LinearMap.toMatrix' (parentInteraction (B x) 2) = 1 - Px x := by
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one, map_sub, hone_lin,
      hPx_lin]
    rfl
  have hRHS : sectorBlockInteraction (fun x => LinearMap.toMatrix' (parentInteraction (B x) 2)) =
      1 - P := by
    simp only [sectorBlockInteraction, hPx_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Finset.sum_sub_distrib, P]
    rw [← add_sub_assoc, sectorOffDiagProj_add_sum_embed_eq_one]
  have hP_symm : (Matrix.toEuclideanLin P).IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    change Pᴴ = P
    simp only [P, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hPxh : (Px x).IsHermitian := by
      rw [← Matrix.isSymmetric_toEuclideanLin_iff, hPx_lin]
      intro u w
      exact Submodule.inner_starProjection_left_eq_right (Gx x) u w
    rw [hPxh.eq]
  have hP_idem : Matrix.toEuclideanLin P ∘ₗ Matrix.toEuclideanLin P = Matrix.toEuclideanLin P := by
    have hmul : P * P = P := by
      simp only [P, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hterm : ∑ y : Fin s,
          sectorEmbedMatrix n y 2 * Px y * (sectorEmbedMatrix n y 2)ᴴ *
            (sectorEmbedMatrix n x 2 * Px x * (sectorEmbedMatrix n x 2)ᴴ) =
          sectorEmbedMatrix n x 2 * Px x * (sectorEmbedMatrix n x 2)ᴴ *
            (sectorEmbedMatrix n x 2 * Px x * (sectorEmbedMatrix n x 2)ᴴ) := by
        refine Finset.sum_eq_single x (fun y _ hyx => ?_) (fun h => (h (Finset.mem_univ _)).elim)
        calc sectorEmbedMatrix n y 2 * Px y * (sectorEmbedMatrix n y 2)ᴴ *
                (sectorEmbedMatrix n x 2 * Px x * (sectorEmbedMatrix n x 2)ᴴ)
            = sectorEmbedMatrix n y 2 * Px y *
                ((sectorEmbedMatrix n y 2)ᴴ * sectorEmbedMatrix n x 2) *
                Px x * (sectorEmbedMatrix n x 2)ᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by
                rw [sectorEmbedMatrix_conjTranspose_mul_ne hyx (by decide : 0 < 2),
                  Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [hterm]
      have hPx2 : Px x * Px x = Px x := by
        apply Matrix.toEuclideanLin.injective
        rw [Matrix.toEuclideanLin_mul, hPx_lin]
        ext v
        exact congrArg (fun w : EuclideanSpace ℂ (Cfg (n x) 2) => w _)
          (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem (Gx x) v))
      calc sectorEmbedMatrix n x 2 * Px x * (sectorEmbedMatrix n x 2)ᴴ *
              (sectorEmbedMatrix n x 2 * Px x * (sectorEmbedMatrix n x 2)ᴴ)
          = sectorEmbedMatrix n x 2 * Px x *
              ((sectorEmbedMatrix n x 2)ᴴ * sectorEmbedMatrix n x 2) *
              Px x * (sectorEmbedMatrix n x 2)ᴴ := by simp only [Matrix.mul_assoc]
        _ = sectorEmbedMatrix n x 2 * (Px x * Px x) * (sectorEmbedMatrix n x 2)ᴴ := by
              rw [sectorEmbedMatrix_conjTranspose_mul_self, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = sectorEmbedMatrix n x 2 * Px x * (sectorEmbedMatrix n x 2)ᴴ := by rw [hPx2]
    rw [← Matrix.toEuclideanLin_mul, hmul]
  have hT_prod (x : Fin s) (t₀ t₁ : Fin (n x))
      (X : Matrix (Fin (∑ y, D y)) (Fin (∑ y, D y)) ℂ) :
      Matrix.trace (T (finSigmaFinEquiv ⟨x, t₀⟩) * T (finSigmaFinEquiv ⟨x, t₁⟩) * X) =
        Matrix.trace (B x t₀ * B x t₁ *
          (X.submatrix (fun a => finSigmaFinEquiv ⟨x, a⟩)
            (fun b => finSigmaFinEquiv ⟨x, b⟩))) := by
    let X' := Matrix.reindex finSigmaFinEquiv.symm finSigmaFinEquiv.symm X
    have hX : X = Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv X' := by simp [X']
    have hblock (t : Fin (n x)) :
        T (finSigmaFinEquiv ⟨x, t⟩) =
          Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
            (Matrix.blockDiagonal' fun y =>
              (1 : ℂ) • sectorTensor B y (finSigmaFinEquiv ⟨x, t⟩)) := rfl
    rw [hblock t₀, hblock t₁, hX, ← Matrix.reindex_mul, ← Matrix.reindex_mul,
      Matrix.trace_reindex, ← Matrix.blockDiagonal'_mul, Matrix.trace_blockDiagonal'_mul]
    rw [Finset.sum_eq_single x]
    · simp only [one_smul, sectorTensor_self]
      congr 2
      ext a b
      simp [X']
    · intro y _ hyx
      simp only [one_smul, sectorTensor_of_ne B (Ne.symm hyx), Matrix.zero_mul, Matrix.trace_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hT_prod_off (σ : Cfg (∑ y, n y) 2)
      (hoff : (finSigmaFinEquiv.symm (σ 0)).1 ≠ (finSigmaFinEquiv.symm (σ 1)).1) :
      T (σ 0) * T (σ 1) = 0 := by
    let p₀ := finSigmaFinEquiv.symm (σ 0)
    let p₁ := finSigmaFinEquiv.symm (σ 1)
    have hσ0 : σ 0 = finSigmaFinEquiv p₀ := (finSigmaFinEquiv.apply_symm_apply _).symm
    have hσ1 : σ 1 = finSigmaFinEquiv p₁ := (finSigmaFinEquiv.apply_symm_apply _).symm
    rw [hσ0, hσ1]
    change Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv _ *
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv _ = 0
    rw [← Matrix.reindex_mul, ← Matrix.blockDiagonal'_mul]
    have hzero : (Matrix.blockDiagonal' fun k =>
        ((1 : ℂ) • sectorTensor B k (finSigmaFinEquiv p₀)) *
          ((1 : ℂ) • sectorTensor B k (finSigmaFinEquiv p₁))) = 0 := by
      ext ⟨y₁, a₁⟩ ⟨y₂, a₂⟩
      simp only [Matrix.blockDiagonal'_apply, Matrix.zero_apply, one_smul]
      split_ifs with h12
      · subst h12
        by_cases h0 : p₀.1 = y₁
        · have h1 : p₁.1 ≠ y₁ := fun h => hoff (h0.trans h.symm)
          rw [sectorTensor_of_ne B h1, Matrix.mul_zero]; rfl
        · rw [sectorTensor_of_ne B h0, Matrix.zero_mul]; rfl
      · rfl
    rw [hzero]
    ext a b
    rfl
  have hrange : LinearMap.range (Matrix.toEuclideanLin P) = G := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hsum : Matrix.toEuclideanLin P v =
          ∑ x : Fin s, Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)
            (Matrix.toEuclideanLin (Px x)
              (Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)ᴴ v)) := by
        simp only [P, map_sum, LinearMap.sum_apply, toEuclideanLin_mul_rect_apply]
      rw [hsum]
      refine Submodule.sum_mem _ fun x _ => ?_
      have hmem : Matrix.toEuclideanLin (Px x)
          (Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)ᴴ v) ∈ Gx x := by
        rw [hPx_lin]; exact Submodule.coe_mem _
      rcases hmem with ⟨_, ⟨Yx, rfl⟩, hy⟩
      let X : Matrix (Fin (∑ y, D y)) (Fin (∑ y, D y)) ℂ :=
        Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
          (Matrix.blockDiagonal' fun y => if h : y = x then h ▸ Yx else 0)
      refine ⟨groundSpaceMap T 2 X, ⟨X, rfl⟩, ?_⟩
      apply PiLp.ext
      intro σ
      change (groundSpaceMap T 2 X) σ =
        (Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)
          (Matrix.toEuclideanLin (Px x)
            (Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)ᴴ v))) σ
      rw [← hy]
      by_cases hσ : cfgSector n σ = fun _ => x
      · obtain ⟨σ₀, rfl⟩ := (exists_sectorEmbedCfgEmb_iff σ).mpr hσ
        have hLHS : groundSpaceMap T 2 X (sectorEmbedCfgEmb n x 2 σ₀) =
            groundSpaceMap (B x) 2 Yx σ₀ := by
          simp only [groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero,
            Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one,
            sectorEmbedCfgEmb_apply]
          rw [hT_prod]
          congr 2
          ext a b
          simp [X, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hLHS]
        change groundSpaceMap (B x) 2 Yx σ₀ =
          ∑ ρ : Cfg (n x) 2, sectorEmbedMatrix n x 2 (sectorEmbedCfgEmb n x 2 σ₀) ρ *
            groundSpaceMap (B x) 2 Yx ρ
        rw [Finset.sum_eq_single σ₀]
        · simp [sectorEmbedMatrix_apply]
        · intro ρ _ hρ
          simp [sectorEmbedMatrix_apply, hρ.symm]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hRHS0 : (Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)
            ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap (groundSpaceMap (B x) 2 Yx))) σ = 0 := by
          change ∑ ρ : Cfg (n x) 2, sectorEmbedMatrix n x 2 σ ρ *
            groundSpaceMap (B x) 2 Yx ρ = 0
          refine Finset.sum_eq_zero fun ρ _ => ?_
          have hne : σ ≠ sectorEmbedCfgEmb n x 2 ρ :=
            fun heq => hσ ((exists_sectorEmbedCfgEmb_iff σ).mp ⟨ρ, heq⟩)
          simp [sectorEmbedMatrix_apply, hne]
        rw [hRHS0]
        simp only [groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero,
          Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one]
        by_cases h01 : (finSigmaFinEquiv.symm (σ 0)).1 = (finSigmaFinEquiv.symm (σ 1)).1
        · let y := (finSigmaFinEquiv.symm (σ 0)).1
          have hsecy : cfgSector n σ = fun _ => y := by
            funext i; fin_cases i
            · rfl
            · exact h01.symm
          have hyx : y ≠ x := fun hy => hσ (by rw [hsecy, hy])
          obtain ⟨σ₀, hσeq⟩ := (exists_sectorEmbedCfgEmb_iff σ).mpr hsecy
          rw [hσeq]
          change Matrix.trace (T (finSigmaFinEquiv ⟨y, σ₀ 0⟩) *
            T (finSigmaFinEquiv ⟨y, σ₀ 1⟩) * X) = 0
          rw [hT_prod]
          have hsub0 : X.submatrix (fun a => finSigmaFinEquiv ⟨y, a⟩)
              (fun b => finSigmaFinEquiv ⟨y, b⟩) = 0 := by
            ext a b
            simp [X, Matrix.reindex_apply, Matrix.submatrix_apply, hyx]
          rw [hsub0, Matrix.mul_zero, Matrix.trace_zero]
        · rw [hT_prod_off σ h01, Matrix.zero_mul, Matrix.trace_zero]
    · rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
      refine ⟨(WithLp.linearEquiv 2 ℂ _).symm (groundSpaceMap T 2 X), ?_⟩
      apply PiLp.ext
      intro σ
      have hPapply : Matrix.toEuclideanLin P ((WithLp.linearEquiv 2 ℂ _).symm
          (groundSpaceMap T 2 X)) =
          ∑ x : Fin s, Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)
            (Matrix.toEuclideanLin (Px x)
              (Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)ᴴ
                ((WithLp.linearEquiv 2 ℂ _).symm (groundSpaceMap T 2 X)))) := by
        simp only [P, map_sum, LinearMap.sum_apply, toEuclideanLin_mul_rect_apply]
      rw [hPapply]
      have hfix (x : Fin s) :
          Matrix.toEuclideanLin (Px x)
            (Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)ᴴ
              ((WithLp.linearEquiv 2 ℂ _).symm (groundSpaceMap T 2 X))) =
          Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)ᴴ
            ((WithLp.linearEquiv 2 ℂ _).symm (groundSpaceMap T 2 X)) := by
        rw [hPx_lin]
        change (Gx x).starProjection _ = _
        rw [Submodule.starProjection_eq_self_iff]
        let Xx := X.submatrix (fun a => finSigmaFinEquiv ⟨x, a⟩)
          (fun b => finSigmaFinEquiv ⟨x, b⟩)
        refine ⟨groundSpaceMap (B x) 2 Xx, ⟨Xx, rfl⟩, ?_⟩
        apply PiLp.ext
        intro σ₀
        change groundSpaceMap (B x) 2 Xx σ₀ =
          ∑ ρ : Cfg (∑ y, n y) 2, (sectorEmbedMatrix n x 2)ᴴ σ₀ ρ * groundSpaceMap T 2 X ρ
        rw [Finset.sum_eq_single (sectorEmbedCfgEmb n x 2 σ₀)]
        · simp only [Matrix.conjTranspose_apply, sectorEmbedMatrix_apply, ↓reduceIte, star_one,
            one_mul, groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
            Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one, sectorEmbedCfgEmb_apply]
          exact (hT_prod x (σ₀ 0) (σ₀ 1) X).symm
        · intro ρ _ hρ
          simp [Matrix.conjTranspose_apply, sectorEmbedMatrix_apply, hρ]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simp_rw [hfix]
      have hsumE : (∑ x : Fin s, Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)
            (Matrix.toEuclideanLin (sectorEmbedMatrix n x 2)ᴴ
              ((WithLp.linearEquiv 2 ℂ _).symm (groundSpaceMap T 2 X)))) =
          Matrix.toEuclideanLin (∑ x : Fin s,
            sectorEmbedMatrix n x 2 * (sectorEmbedMatrix n x 2)ᴴ)
            ((WithLp.linearEquiv 2 ℂ _).symm (groundSpaceMap T 2 X)) := by
        simp only [map_sum, LinearMap.sum_apply, toEuclideanLin_mul_rect_apply]
      rw [hsumE]
      have hsum_eq : ∑ x : Fin s, sectorEmbedMatrix n x 2 * (sectorEmbedMatrix n x 2)ᴴ =
          1 - sectorOffDiagProj n :=
        eq_sub_of_add_eq' sectorOffDiagProj_add_sum_embed_eq_one
      rw [hsum_eq]
      change ((1 - sectorOffDiagProj n) *ᵥ groundSpaceMap T 2 X) σ = groundSpaceMap T 2 X σ
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have hoff0 : (sectorOffDiagProj n *ᵥ groundSpaceMap T 2 X) σ = 0 := by
        simp only [sectorOffDiagProj, Matrix.mulVec_diagonal]
        split_ifs with h01
        · simp
        · simp only [one_mul, groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero,
            Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one]
          rw [hT_prod_off σ h01, Matrix.zero_mul, Matrix.trace_zero]
      rw [hoff0, sub_zero]
  have hP_proj : Matrix.toEuclideanLin P = G.starProjection.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    change Matrix.toEuclideanLin P v = G.starProjection v
    have hmem : Matrix.toEuclideanLin P v ∈ G := hrange ▸ LinearMap.mem_range_self _ v
    have hdiff : v - Matrix.toEuclideanLin P v ∈ Gᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [← hrange] at hu
      rcases hu with ⟨w, rfl⟩
      rw [inner_sub_right, hP_symm w (Matrix.toEuclideanLin P v),
        ← LinearMap.comp_apply, hP_idem, hP_symm w v, sub_self]
    have h1 := Submodule.starProjection_eq_self_iff.mpr hmem
    have h2 : G.starProjection (v - Matrix.toEuclideanLin P v) = 0 := by
      apply ext_inner_left ℂ
      intro w
      rw [inner_zero_right, ← Submodule.inner_starProjection_left_eq_right]
      exact (Submodule.mem_orthogonal _ _).mp hdiff _ (Submodule.starProjection_apply_mem G w)
    have h3 : G.starProjection v - G.starProjection (Matrix.toEuclideanLin P v) = 0 := by
      rw [← map_sub, h2]
    rw [h1, sub_eq_zero] at h3
    exact h3.symm
  rw [hRHS]
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one, map_sub, hone_lin,
    hP_proj]
  rfl

/-- Every non-constant sequence on a ring of length `N ≥ 2` has two adjacent entries that differ. -/
private theorem exists_ne_ring_succ_of_not_const {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {f : Fin N → Fin s} (hnc : ¬ ∃ x : Fin s, f = fun _ => x) :
    ∃ i : Fin N, f i ≠ f (i + 1) := by
  by_contra hall
  push Not at hall
  have hconst : ∀ k : ℕ, (hk : k < N) → f ⟨k, hk⟩ = f ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hk' : k < N := by omega
        have hstep := hall ⟨k, hk'⟩
        have hadd : (⟨k, hk'⟩ : Fin N) + 1 = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          have h1 : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < N)
          change (k + (1 : Fin N).val) % N = k + 1
          rw [h1, Nat.mod_eq_of_lt hk]
        rw [hadd] at hstep
        exact hstep.symm.trans (ih hk')
  exact hnc ⟨f ⟨0, by omega⟩, funext fun i => hconst i.val i.isLt⟩

/-- Every ring translate of `sectorBlockInteraction h` preserves the sector sequence of
configurations. -/
private theorem translationInvariant_sectorBlockInteraction_term_apply_of_ne_sector
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N)
    {σ τ : Cfg (∑ y, n y) N} (hne : cfgSector n σ ≠ cfgSector n τ) :
    (translationInvariant N (sectorBlockInteraction h)).term i σ τ = 0 := by
  rw [ManyBody.Interaction.translationInvariant_term_of_le _ hN, ManyBody.placeAlong_apply]
  split_ifs with hout
  · apply sectorBlockInteraction_apply_of_ne_sector
    intro heq
    apply hne
    funext v
    by_cases hv : ∃ u : Fin 2, ManyBody.ringWindow hN i u = v
    · rcases hv with ⟨u, rfl⟩
      exact congrFun heq u
    · push Not at hv
      change (finSigmaFinEquiv.symm (σ v)).1 = (finSigmaFinEquiv.symm (τ v)).1
      rw [hout v hv]
  · rfl

/-- On configurations inside one constant sector `x`, the ring Hamiltonian of
`sectorBlockInteraction h` restricts entrywise to the single-block ring Hamiltonian of `h x`. -/
private theorem hamiltonian_translationInvariant_sectorBlockInteraction_apply_embed
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : Fin s) (σ₀ τ₀ : Cfg (n x) N) :
    (translationInvariant N (sectorBlockInteraction h)).hamiltonian
        (sectorEmbedCfgEmb n x N σ₀) (sectorEmbedCfgEmb n x N τ₀) =
      (translationInvariant N (h x)).hamiltonian σ₀ τ₀ := by
  change (∑ i : Fin N, (translationInvariant N (sectorBlockInteraction h)).term i)
      (sectorEmbedCfgEmb n x N σ₀) (sectorEmbedCfgEmb n x N τ₀) =
    (∑ i : Fin N, (translationInvariant N (h x)).term i) σ₀ τ₀
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ManyBody.Interaction.translationInvariant_term_of_le _ hN,
    ManyBody.Interaction.translationInvariant_term_of_le _ hN,
    ManyBody.placeAlong_apply, ManyBody.placeAlong_apply]
  have hcond : (∀ v, (∀ u, ManyBody.ringWindow hN i u ≠ v) →
        sectorEmbedCfgEmb n x N σ₀ v = sectorEmbedCfgEmb n x N τ₀ v) ↔
      (∀ v, (∀ u, ManyBody.ringWindow hN i u ≠ v) → σ₀ v = τ₀ v) := by
    refine forall_congr' fun v => imp_congr_right fun _ => ?_
    constructor
    · intro hEq
      exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective hEq)).2
    · intro hEq; simp [sectorEmbedCfgEmb_apply, hEq]
  by_cases h1 : ∀ v, (∀ u, ManyBody.ringWindow hN i u ≠ v) → σ₀ v = τ₀ v
  · rw [ite_eq_left (hcond.mpr h1), ite_eq_left h1]
    exact sectorBlockInteraction_apply_embed h x _ _
  · rw [ite_eq_right (fun h' => h1 (hcond.mp h')), ite_eq_right h1]

/-- If `cfgSector n σ` changes across bond `(i, i + 1)`, the `i`-th ring term of
`sectorBlockInteraction h` acts as the identity on row `σ`. -/
private theorem translationInvariant_sectorBlockInteraction_term_apply_offDiag
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {i : Fin N}
    {σ τ : Cfg (∑ y, n y) N} (hoff : cfgSector n σ i ≠ cfgSector n σ (i + 1)) :
    (translationInvariant N (sectorBlockInteraction h)).term i σ τ = if σ = τ then 1 else 0 := by
  rw [ManyBody.Interaction.translationInvariant_term_of_le _ hN, ManyBody.placeAlong_apply]
  have h0 : ManyBody.ringWindow hN i 0 = i := by
    change i + Fin.castLE hN (0 : Fin 2) = i
    apply Fin.ext
    change (i.val + 0) % N = i.val
    rw [add_zero, Nat.mod_eq_of_lt i.isLt]
  have h1 : ManyBody.ringWindow hN i 1 = i + 1 := by
    change i + Fin.castLE hN (1 : Fin 2) = i + 1
    apply Fin.ext
    have h1val : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < N)
    change (i.val + 1) % N = (i.val + (1 : Fin N).val) % N
    rw [h1val]
  by_cases hout : ∀ v, (∀ u, ManyBody.ringWindow hN i u ≠ v) → σ v = τ v
  · rw [ite_eq_left hout]
    have hoff' : (finSigmaFinEquiv.symm (σ (ManyBody.ringWindow hN i 0))).1 ≠
        (finSigmaFinEquiv.symm (σ (ManyBody.ringWindow hN i 1))).1 := by
      rwa [h0, h1]
    rw [sectorBlockInteraction_apply_offDiag h hoff']
    refine if_congr ?_ rfl rfl
    constructor
    · intro hwin
      funext v
      by_cases hv : ∃ u : Fin 2, ManyBody.ringWindow hN i u = v
      · rcases hv with ⟨u, rfl⟩; exact congrFun hwin u
      · push Not at hv; exact hout v hv
    · intro heq; subst heq; rfl
  · rw [ite_eq_right hout]
    have hne : σ ≠ τ := fun heq => hout (fun _ _ => heq ▸ rfl)
    rw [ite_eq_right hne]

/-- Exact orthogonal decomposition of the periodic kernel of `sectorBlockInteraction h` on any ring
of length `N ≥ 2`: it is the supremum of the sector-embedded single-block periodic kernels. -/
theorem ker_hamiltonian_translationInvariant_sectorBlockInteraction
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    (hpsd : ∀ x, (h x).PosSemidef) {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    LinearMap.ker (Matrix.toEuclideanLin
      (translationInvariant N (sectorBlockInteraction h)).hamiltonian) =
      ⨆ x : Fin s, (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N (h x)).hamiltonian)).map
        (Matrix.toEuclideanLin (sectorEmbedMatrix n x N)) := by
  classical
  let H := (translationInvariant N (sectorBlockInteraction h)).hamiltonian
  let Hx (x : Fin s) := (translationInvariant N (h x)).hamiltonian
  have hH_psd : H.PosSemidef :=
    ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant
      (posSemidef_sectorBlockInteraction h hpsd)
  have hH_term_psd (i : Fin N) :
      ((translationInvariant N (sectorBlockInteraction h)).term i).PosSemidef := by
    rw [ManyBody.Interaction.translationInvariant_term_of_le _ hN]
    exact ManyBody.posSemidef_placeAlong _ (posSemidef_sectorBlockInteraction h hpsd)
  have hH_block {σ τ : Cfg (∑ y, n y) N} (hne : cfgSector n σ ≠ cfgSector n τ) :
      H σ τ = 0 := by
    change (∑ i : Fin N, (translationInvariant N (sectorBlockInteraction h)).term i) σ τ = 0
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ =>
      translationInvariant_sectorBlockInteraction_term_apply_of_ne_sector h hN i hne
  have hH_mul_embed (x : Fin s) :
      H * sectorEmbedMatrix n x N = sectorEmbedMatrix n x N * Hx x := by
    ext σ τ₀
    simp only [Matrix.mul_apply, sectorEmbedMatrix_apply]
    rw [Finset.sum_eq_single (sectorEmbedCfgEmb n x N τ₀)]
    · simp only [↓reduceIte, mul_one]
      by_cases hσ : cfgSector n σ = fun _ => x
      · obtain ⟨σ₀, rfl⟩ := (exists_sectorEmbedCfgEmb_iff σ).mpr hσ
        rw [Finset.sum_eq_single σ₀]
        · simp only [↓reduceIte, one_mul]
          exact hamiltonian_translationInvariant_sectorBlockInteraction_apply_embed h hN x σ₀ τ₀
        · intro ρ _ hρ; simp [hρ.symm]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hne_sec : cfgSector n σ ≠ cfgSector n (sectorEmbedCfgEmb n x N τ₀) := by
          rw [cfgSector_sectorEmbedCfgEmb]; exact hσ
        rw [hH_block hne_sec]
        symm
        refine Finset.sum_eq_zero fun ρ _ => ?_
        have hne : σ ≠ sectorEmbedCfgEmb n x N ρ :=
          fun heq => hσ ((exists_sectorEmbedCfgEmb_iff σ).mp ⟨ρ, heq⟩)
        simp [hne]
    · intro ρ _ hρ; simp [hρ]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  apply le_antisymm
  · intro v hv
    have hv_off (σ : Cfg (∑ y, n y) N) (hnc : ¬ ∃ x : Fin s, cfgSector n σ = fun _ => x) :
        v σ = 0 := by
      obtain ⟨i, hi⟩ := exists_ne_ring_succ_of_not_const hN hnc
      have hterm0 : Matrix.toEuclideanLin
          ((translationInvariant N (sectorBlockInteraction h)).term i) v = 0 :=
        (ManyBody.Interaction.mem_ker_toEuclideanLin_hamiltonian_iff hH_term_psd).mp hv i
      have hrow := congrArg (fun w : EuclideanSpace ℂ (Cfg (∑ y, n y) N) => w σ) hterm0
      change ∑ τ, (translationInvariant N (sectorBlockInteraction h)).term i σ τ * v τ = 0 at hrow
      simp_rw [translationInvariant_sectorBlockInteraction_term_apply_offDiag h hN hi] at hrow
      simpa using hrow
    have hv_decomp : v = ∑ x : Fin s, Matrix.toEuclideanLin (sectorEmbedMatrix n x N)
        (Matrix.toEuclideanLin (sectorEmbedMatrix n x N)ᴴ v) := by
      have hsum_eq : (∑ y : Fin s, Matrix.toEuclideanLin (sectorEmbedMatrix n y N)
            (Matrix.toEuclideanLin (sectorEmbedMatrix n y N)ᴴ v)) =
          Matrix.toEuclideanLin (∑ y : Fin s,
            sectorEmbedMatrix n y N * (sectorEmbedMatrix n y N)ᴴ) v := by
        simp only [map_sum, LinearMap.sum_apply, toEuclideanLin_mul_rect_apply]
      rw [hsum_eq]
      apply PiLp.ext
      intro σ
      change v σ = ((∑ y : Fin s, sectorEmbedMatrix n y N * (sectorEmbedMatrix n y N)ᴴ) *ᵥ
        v.ofLp) σ
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
        sectorEmbedMatrix_mul_conjTranspose_apply]
      rw [Finset.sum_comm]
      by_cases hconst : ∃ x : Fin s, cfgSector n σ = fun _ => x
      · rcases hconst with ⟨x, hx⟩
        have hsum_single : ∑ y : Fin s, ∑ τ : Cfg (∑ z, n z) N,
            (if σ = τ ∧ cfgSector n σ = fun _ => y then (1 : ℂ) else 0) * v.ofLp τ =
            ∑ τ : Cfg (∑ z, n z) N,
              (if σ = τ ∧ cfgSector n σ = fun _ => x then (1 : ℂ) else 0) * v.ofLp τ := by
          refine Finset.sum_eq_single x (fun y _ hyx => ?_) (fun h => (h (Finset.mem_univ _)).elim)
          refine Finset.sum_eq_zero fun τ _ => ?_
          have hne : cfgSector n σ ≠ fun _ => y := by
            rw [hx]; intro hEq; exact hyx (congrFun hEq 0).symm
          simp [hne]
        rw [hsum_single, Finset.sum_eq_single σ]
        · simp [hx]
        · intro τ _ hτ; simp [Ne.symm hτ]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [hv_off σ hconst]
        symm
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun τ _ => ?_
        have hne : cfgSector n σ ≠ fun _ => y := fun heq => hconst ⟨y, heq⟩
        simp [hne]
    rw [hv_decomp]
    refine Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem x ?_
    refine ⟨Matrix.toEuclideanLin (sectorEmbedMatrix n x N)ᴴ v, ?_, rfl⟩
    change Matrix.toEuclideanLin (Hx x) (Matrix.toEuclideanLin (sectorEmbedMatrix n x N)ᴴ v) = 0
    have hcomm : Hx x * (sectorEmbedMatrix n x N)ᴴ = (sectorEmbedMatrix n x N)ᴴ * H := by
      have hadj := congrArg Matrix.conjTranspose (hH_mul_embed x)
      have hHh : Hᴴ = H := hH_psd.isHermitian
      have hHxh : (Hx x)ᴴ = Hx x :=
        (ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant (hpsd x)).isHermitian
      simpa only [Matrix.conjTranspose_mul, hHh, hHxh] using hadj.symm
    rw [← toEuclideanLin_mul_rect_apply, hcomm, toEuclideanLin_mul_rect_apply,
      LinearMap.mem_ker.mp hv, map_zero]
  · refine iSup_le fun x => ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.mem_ker]
    change Matrix.toEuclideanLin H (Matrix.toEuclideanLin (sectorEmbedMatrix n x N) w) = 0
    rw [← toEuclideanLin_mul_rect_apply, hH_mul_embed, toEuclideanLin_mul_rect_apply,
      LinearMap.mem_ker.mp hw, map_zero]

/-- Uniform spectral gap transfer for `sectorBlockInteraction h`: if every single-block ring
Hamiltonian has all nonzero eigenvalues at least `δ` (with `δ ≤ 1`), then every nonzero
eigenvalue of the ring Hamiltonian of `sectorBlockInteraction h` is at least `δ`. -/
theorem forall_hasEigenvalue_hamiltonian_translationInvariant_sectorBlockInteraction
    (h : ∀ x : Fin s, Matrix (Cfg (n x) 2) (Cfg (n x) 2) ℂ)
    (hpsd : ∀ x, (h x).PosSemidef) {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {δ : ℝ} (hδ1 : δ ≤ 1)
    (hgap : ∀ x : Fin s, ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      (translationInvariant N (h x)).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      (translationInvariant N (sectorBlockInteraction h)).hamiltonian) μ →
      μ = 0 ∨ (δ : ℂ) ≤ μ := by
  classical
  let H := (translationInvariant N (sectorBlockInteraction h)).hamiltonian
  let Hx (x : Fin s) := (translationInvariant N (h x)).hamiltonian
  have hH_psd : H.PosSemidef :=
    ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant
      (posSemidef_sectorBlockInteraction h hpsd)
  have hH_term_psd (i : Fin N) :
      ((translationInvariant N (sectorBlockInteraction h)).term i).PosSemidef := by
    rw [ManyBody.Interaction.translationInvariant_term_of_le _ hN]
    exact ManyBody.posSemidef_placeAlong _ (posSemidef_sectorBlockInteraction h hpsd)
  have hH_block {σ τ : Cfg (∑ y, n y) N} (hne : cfgSector n σ ≠ cfgSector n τ) :
      H σ τ = 0 := by
    change (∑ i : Fin N, (translationInvariant N (sectorBlockInteraction h)).term i) σ τ = 0
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ =>
      translationInvariant_sectorBlockInteraction_term_apply_of_ne_sector h hN i hne
  refine (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    hH_psd.isHermitian).forall_hasEigenvalue_of_re_inner ?_
  intro v hv
  let vf (f : Fin N → Fin s) : EuclideanSpace ℂ (Cfg (∑ y, n y) N) :=
    WithLp.toLp 2 fun σ => if cfgSector n σ = f then v σ else 0
  have hv_sum : v = ∑ f : Fin N → Fin s, vf f := by
    apply PiLp.ext
    intro σ
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (cfgSector n σ)]
    · simp [vf]
    · intro f _ hf; simp [vf, Ne.symm hf]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hH_vf_supp (f : Fin N → Fin s) (σ : Cfg (∑ y, n y) N) (hσ : cfgSector n σ ≠ f) :
      Matrix.toEuclideanLin H (vf f) σ = 0 := by
    change ∑ τ, H σ τ * (vf f) τ = 0
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ : cfgSector n τ = f
    · rw [hH_block (by rw [hτ]; exact hσ), zero_mul]
    · simp [vf, hτ]
  have hnorm_sq : ‖v‖ ^ 2 = ∑ f : Fin N → Fin s, ‖vf f‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (cfgSector n σ)]
    · simp [vf]
    · intro f _ hf; simp [vf, Ne.symm hf]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hinner_split : (⟪v, Matrix.toEuclideanLin H v⟫_ℂ).re =
      ∑ f : Fin N → Fin s, (⟪vf f, Matrix.toEuclideanLin H (vf f)⟫_ℂ).re := by
    have hc : ⟪v, Matrix.toEuclideanLin H v⟫_ℂ =
        ∑ f : Fin N → Fin s, ⟪vf f, Matrix.toEuclideanLin H (vf f)⟫_ℂ := by
      conv_lhs => rw [hv_sum]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [inner_sum, Finset.sum_eq_single f]
      · intro g _ hgf
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_cases hσ : cfgSector n σ = f
        · rw [hH_vf_supp g σ (by rw [hσ]; exact Ne.symm hgf), zero_mul]
        · simp [vf, hσ]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hc, Complex.re_sum]
  rw [hnorm_sq, Finset.mul_sum, hinner_split]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases hconst : ∃ x : Fin s, f = fun _ => x
  · rcases hconst with ⟨x, rfl⟩
    let wx : EuclideanSpace ℂ (Cfg (n x) N) :=
      Matrix.toEuclideanLin (sectorEmbedMatrix n x N)ᴴ v
    have hvf_eq : vf (fun _ => x) = Matrix.toEuclideanLin (sectorEmbedMatrix n x N) wx := by
      apply PiLp.ext
      intro σ
      have hcomp : Matrix.toEuclideanLin (sectorEmbedMatrix n x N) wx =
          Matrix.toEuclideanLin (sectorEmbedMatrix n x N * (sectorEmbedMatrix n x N)ᴴ) v := by
        rw [toEuclideanLin_mul_rect_apply]
      rw [hcomp]
      change (if cfgSector n σ = fun _ => x then v σ else 0) =
        ((sectorEmbedMatrix n x N * (sectorEmbedMatrix n x N)ᴴ) *ᵥ v.ofLp) σ
      simp only [Matrix.mulVec, dotProduct, sectorEmbedMatrix_mul_conjTranspose_apply]
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hτ; simp [Ne.symm hτ]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hwx_orth : wx ∈ (LinearMap.ker (Matrix.toEuclideanLin (Hx x)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu_ker : Matrix.toEuclideanLin (sectorEmbedMatrix n x N) u ∈
          LinearMap.ker (Matrix.toEuclideanLin H) := by
        rw [ker_hamiltonian_translationInvariant_sectorBlockInteraction h hpsd hN]
        exact Submodule.mem_iSup_of_mem x ⟨u, hu, rfl⟩
      have h0 : ⟪Matrix.toEuclideanLin (sectorEmbedMatrix n x N) u, v⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hv _ hu_ker
      simpa only [wx, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right] using h0
    have hHx_symm : (Matrix.toEuclideanLin (Hx x)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant (hpsd x)).isHermitian
    have hwx_gap := hHx_symm.mul_norm_sq_le_re_inner_of_forall_hasEigenvalue (hgap x) hwx_orth
    have hnorm_eq : ‖vf (fun _ => x)‖ ^ 2 = ‖wx‖ ^ 2 := by
      rw [hvf_eq]
      have hinner_eq : ⟪Matrix.toEuclideanLin (sectorEmbedMatrix n x N) wx,
          Matrix.toEuclideanLin (sectorEmbedMatrix n x N) wx⟫_ℂ = ⟪wx, wx⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← toEuclideanLin_mul_rect_apply, sectorEmbedMatrix_conjTranspose_mul_self,
          Matrix.toEuclideanLin_one_apply]
      have hsq : ((‖Matrix.toEuclideanLin (sectorEmbedMatrix n x N) wx‖ ^ 2 : ℝ) : ℂ) =
          ((‖wx‖ ^ 2 : ℝ) : ℂ) := by
        simpa [inner_self_eq_norm_sq_to_K] using hinner_eq
      exact Complex.ofReal_injective hsq
    have hquad_eq : ⟪vf (fun _ => x), Matrix.toEuclideanLin H (vf (fun _ => x))⟫_ℂ =
        ⟪wx, Matrix.toEuclideanLin (Hx x) wx⟫_ℂ := by
      rw [hvf_eq, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← toEuclideanLin_mul_rect_apply, ← toEuclideanLin_mul_rect_apply]
      have hEHE : (sectorEmbedMatrix n x N)ᴴ * H * sectorEmbedMatrix n x N = Hx x := by
        ext σ₀ τ₀
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorEmbedMatrix_apply]
        rw [Finset.sum_eq_single (sectorEmbedCfgEmb n x N τ₀)]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (sectorEmbedCfgEmb n x N σ₀)]
          · simp only [↓reduceIte, star_one, one_mul]
            exact hamiltonian_translationInvariant_sectorBlockInteraction_apply_embed h hN x σ₀ τ₀
          · intro ρ _ hρ; simp [hρ]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro ρ _ hρ; simp [hρ]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hEHE]
    rw [hnorm_eq, hquad_eq]
    exact hwx_gap
  · obtain ⟨i, hi⟩ := exists_ne_ring_succ_of_not_const hN hconst
    have hterm_id : Matrix.toEuclideanLin
        ((translationInvariant N (sectorBlockInteraction h)).term i) (vf f) = vf f := by
      apply PiLp.ext
      intro σ
      change ∑ τ, (translationInvariant N (sectorBlockInteraction h)).term i σ τ * (vf f) τ =
        (vf f) σ
      by_cases hσ : cfgSector n σ = f
      · have hoff : cfgSector n σ i ≠ cfgSector n σ (i + 1) := by rwa [hσ]
        simp_rw [translationInvariant_sectorBlockInteraction_term_apply_offDiag h hN hoff]
        simp
      · simp only [vf, hσ, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ _ => ?_
        by_cases hτ : cfgSector n τ = f
        · rw [translationInvariant_sectorBlockInteraction_term_apply_of_ne_sector h hN i
            (by rw [hτ]; exact hσ), zero_mul]
        · simp [hτ]
    have hsum_ge : (⟪vf f, Matrix.toEuclideanLin
        ((translationInvariant N (sectorBlockInteraction h)).term i) (vf f)⟫_ℂ).re ≤
        (⟪vf f, Matrix.toEuclideanLin H (vf f)⟫_ℂ).re := by
      have hle : (translationInvariant N (sectorBlockInteraction h)).term i ≤ H := by
        rw [Matrix.le_iff]
        have hdiff : H - (translationInvariant N (sectorBlockInteraction h)).term i =
            ∑ j ∈ Finset.univ.erase i,
              (translationInvariant N (sectorBlockInteraction h)).term j := by
          change ∑ j : Fin N, (translationInvariant N (sectorBlockInteraction h)).term j - _ = _
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
        rw [hdiff]
        exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ =>
          Matrix.nonneg_iff_posSemidef.mpr (hH_term_psd j))
      have hle_op := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hle
      have hre := hle_op.re_inner_nonneg_right (vf f)
      simp only [LinearMap.sub_apply, inner_sub_right, map_sub, RCLike.re_to_complex,
        sub_nonneg] at hre
      exact hre
    rw [hterm_id] at hsum_ge
    have hself : (⟪vf f, vf f⟫_ℂ).re = ‖vf f‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← map_pow, Complex.coe_algebraMap, Complex.ofReal_re]
    rw [hself] at hsum_ge
    exact (mul_le_mul_of_nonneg_right hδ1 (sq_nonneg _)).trans (by simpa using hsum_ge)

end SectorBlockInteraction

end MPSTensor.MPOSymmetry
