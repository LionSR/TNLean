/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointAdjointObstruction
import TNLean.MPS.Operator.Boundary.WeakHopfRepresentation
import TNLean.MPS.Operator.Boundary.BlockBoundarySelector

/-!
# Active-space weak-Hopf realization obstruction for the mixed `ℤ₂` family

`MixedWeakHopfRealizationObstruction` rules out a literal weak-Hopf realization on the
enlarged physical space whenever unused physical summands exist. Here we prove the sharper
**active-space obstruction**: even on the nine-dimensional active physical space alone (with no
unused physical summands), the complete `ℤ₂` mixed MPO family built from the unitary on-site
endpoints of `MixedEndpointAdjointObstruction` (where `F = L = 1`, both endpoints are injective
and unitary, and the only missing hypothesis is scalar physical Gram / dual-gauge star data)
admits no `MPOTensor.WeakHopfRepresentation`.

Indeed, any `WeakHopfRepresentation` has an adjoint-closed arbitrary-boundary range at every
length (`NonunitalWeakHopfRepresentation.exists_conjTranspose_mpoWithBoundary_eq`). For the full
active `ℤ₂` block sum `T_e ⊕ T_g`, the identity block `T_e` is strictly diagonal in the physical
basis and therefore contributes zero to off-diagonal two-site entries, while the generator block
`T_g = mixedMPO` has asymmetric off-diagonal corner entries `2` and `-4` for the same boundary
coefficient `Y 1 0`. Consequently neither `mixedMPO` nor `blockSum ![T_e, T_g]` has an
adjoint-closed two-site boundary range, showing that the star / `DualEndpointGaugeData` input in
`JointActiveSingleBlockWeakHopf` is genuinely necessary on the active space itself.

Documented in `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References

* Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1600–1631, and Appendix B.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open scoped Matrix BigOperators
open MPOTensor

namespace MPSTensor.MPOSymmetry.MixedEndpointAdjointObstruction

/-- The identity block `T_e` of the active nine-dimensional `ℤ₂` mixed MPO family, built from the
identity MPOs on the two endpoints with trivial action intertwiners. -/
def activeIdentityMPO : MPOTensor 9 2 :=
  mixedEndpointMPO (D₀ := 2) (D₁ := 1) (idTensor 4) (idTensor 1)
    (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)

/-- The complete `ℤ₂` mixed MPO family `(T_e, T_g)` on the nine-dimensional active physical
space. -/
def activeMixedZ2Family : Fin 2 → MPOTensor 9 2 := ![activeIdentityMPO, mixedMPO]

/-- The unweighted direct sum `T_e ⊕ T_g` of the active `ℤ₂` mixed MPO family, with bond
dimension `4 = 2 + 2`. -/
def activeMixedZ2 : MPOTensor 9 (∑ _ : Fin 2, 2) :=
  MPOTensor.blockSum activeMixedZ2Family

private theorem activeIdentityMPO_eq_zero_of_ne {i j : Fin 9} (hij : i ≠ j) :
    activeIdentityMPO (i, j) = 0 := by
  obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv 2 1).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv 2 1).surjective j
  have hne : (r, s) ≠ (k, l) := fun h ↦ hij (congrArg (mixedEndpointPhysicalEquiv 2 1) h)
  ext α β
  obtain ⟨α', rfl⟩ := (finSumFinEquiv (m := 1) (n := 1)).surjective α
  obtain ⟨β', rfl⟩ := (finSumFinEquiv (m := 1) (n := 1)).surjective β
  simp only [activeIdentityMPO, mixedEndpointMPO, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.zero_apply]
  cases r <;> cases s <;> cases k <;> cases l <;> cases α' <;> cases β' <;>
    simp only [mixedEndpointMPOLetter, idTensor, Fin.sum_univ_one, Matrix.one_apply,
      finProdFinEquiv, Equiv.coe_fn_mk]
  · rename_i r₀ s₀ k₀ l₀ α₀ β₀
    have hneq : (⟨(s₀ : ℕ) + 2 * (r₀ : ℕ), by omega⟩ : Fin 4) ≠
        ⟨(l₀ : ℕ) + 2 * (k₀ : ℕ), by omega⟩ := by
      intro h; apply hne
      have hv : (s₀ : ℕ) + 2 * (r₀ : ℕ) = (l₀ : ℕ) + 2 * (k₀ : ℕ) := congrArg Fin.val h
      have hr : r₀ = k₀ := Fin.ext (by omega)
      have hs : s₀ = l₀ := Fin.ext (by omega)
      simp [hr, hs]
    simp [hneq]
  · rename_i r₀ s₁ k₀ l₁ α₀ β₁
    have hrk : k₀ ≠ r₀ := by
      intro h; apply hne
      have hs : s₁ = l₁ := Subsingleton.elim s₁ l₁
      simp [h, hs]
    simp [hrk]
  · rename_i r₁ s₀ k₁ l₀ α₁ β₀
    have hsl : s₀ ≠ l₀ := by
      intro h; apply hne
      have hr : r₁ = k₁ := Subsingleton.elim r₁ k₁
      simp [hr, h]
    simp [hsl]
  · rename_i r₁ s₁ k₁ l₁ _ _
    exfalso; apply hne
    simp [Subsingleton.elim r₁ k₁, Subsingleton.elim s₁ l₁]

private theorem mpoWithBoundary_activeIdentityMPO_two_offdiag
    (Y : Matrix (Fin 2) (Fin 2) ℂ) {σ τ : Fin 2 → Fin 9} (h : σ 1 ≠ τ 1) :
    mpoWithBoundary activeIdentityMPO Y 2 σ τ = 0 := by
  change Matrix.trace (Y * evalWord activeIdentityMPO (List.ofFn σ) (List.ofFn τ)) = 0
  have h0 : activeIdentityMPO (σ 1, τ 1) = 0 := activeIdentityMPO_eq_zero_of_ne h
  simp [List.ofFn_succ, evalWord, h0]

private theorem mixedMPO_boundary_entries_offdiag (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    mpoWithBoundary mixedMPO Y 2 ![0, 2] ![0, 5] = 2 * Y 1 0 ∧
    mpoWithBoundary mixedMPO Y 2 ![0, 5] ![0, 2] = -4 * Y 1 0 := by
  have h00 : mixedMPO (0, 0) = Matrix.single 0 0 1 := mixedMPO_letters.1
  have h25 : mixedMPO (2, 5) = Matrix.single 0 1 2 := mixedMPO_letters.2.2.1
  have h52 : mixedMPO (5, 2) = Matrix.single 0 1 (-4) := mixedMPO_letters.2.2.2.1
  constructor
  · change Matrix.trace (Y * (mixedMPO (0, 0) * (mixedMPO (2, 5) * 1))) = _
    rw [h00, h25, Matrix.mul_one, Matrix.single_mul_single_same, one_mul, Matrix.trace_mul_single]
    exact mul_comm _ _
  · change Matrix.trace (Y * (mixedMPO (0, 0) * (mixedMPO (5, 2) * 1))) = _
    rw [h00, h52, Matrix.mul_one, Matrix.single_mul_single_same, one_mul, Matrix.trace_mul_single]
    exact mul_comm _ _

private theorem mpoWithBoundary_blockSum_eq_sum {d r : ℕ} {dim : Fin r → ℕ}
    (O : (a : Fin r) → MPOTensor d (dim a))
    (Y : Matrix (Fin (∑ a : Fin r, dim a)) (Fin (∑ a : Fin r, dim a)) ℂ) (N : ℕ) :
    mpoWithBoundary (MPOTensor.blockSum O) Y N =
      ∑ a : Fin r, mpoWithBoundary (O a)
        (Matrix.of fun p q : Fin (dim a) ↦
          Y (finSigmaFinEquiv ⟨a, p⟩) (finSigmaFinEquiv ⟨a, q⟩)) N := by
  ext σ τ
  rw [Matrix.sum_apply]
  change Matrix.trace (Y * evalWord (MPOTensor.blockSum O) (List.ofFn σ) (List.ofFn τ)) =
    ∑ a : Fin r, Matrix.trace
      ((Matrix.of fun p q : Fin (dim a) ↦
          Y (finSigmaFinEquiv ⟨a, p⟩) (finSigmaFinEquiv ⟨a, q⟩)) *
        evalWord (O a) (List.ofFn σ) (List.ofFn τ))
  rw [evalWord_blockSum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro b _ hba
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hba,
      mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- The active `ℤ₂` mixed MPO direct sum `T_e ⊕ T_g` does not have an adjoint-closed two-site
boundary range, even though both endpoints are injective and unitary with `F = L = 1`.
Source context: arXiv:2203.12563v3, Section 5, lines 1600–1631;
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
theorem not_activeMixedZ2_adjoint_closed :
    ¬ (∀ X : Matrix (Fin (∑ _ : Fin 2, 2)) (Fin (∑ _ : Fin 2, 2)) ℂ,
      ∃ Y : Matrix (Fin (∑ _ : Fin 2, 2)) (Fin (∑ _ : Fin 2, 2)) ℂ,
        (mpoWithBoundary activeMixedZ2 X 2)ᴴ = mpoWithBoundary activeMixedZ2 Y 2) := by
  intro h
  let Xg : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  let X : Matrix (Fin (∑ _ : Fin 2, 2)) (Fin (∑ _ : Fin 2, 2)) ℂ :=
    Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
      (Matrix.blockDiagonal' ![0, Xg])
  obtain ⟨Y, hY⟩ := h X
  have hXeq : mpoWithBoundary activeMixedZ2 X 2 = mpoWithBoundary mixedMPO Xg 2 := by
    rw [activeMixedZ2, mpoWithBoundary_blockSum_eq_sum, Fin.sum_univ_two]
    have h0 : Matrix.of (fun p q : Fin 2 ↦
        X (finSigmaFinEquiv ⟨(0 : Fin 2), p⟩) (finSigmaFinEquiv ⟨0, q⟩)) = 0 := by
      ext p q
      simp [X, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    have h1 : Matrix.of (fun p q : Fin 2 ↦
        X (finSigmaFinEquiv ⟨(1 : Fin 2), p⟩) (finSigmaFinEquiv ⟨1, q⟩)) = Xg := by
      ext p q
      simp [X, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    have hm0 : mpoWithBoundary activeIdentityMPO 0 2 = 0 := by
      ext σ τ
      change Matrix.trace (0 * evalWord activeIdentityMPO (List.ofFn σ) (List.ofFn τ)) = 0
      simp
    rw [h0, h1]
    change mpoWithBoundary activeIdentityMPO 0 2 + mpoWithBoundary mixedMPO Xg 2 =
      mpoWithBoundary mixedMPO Xg 2
    rw [hm0, zero_add]
  let Ye : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun p q : Fin 2 ↦
    Y (finSigmaFinEquiv ⟨(0 : Fin 2), p⟩) (finSigmaFinEquiv ⟨0, q⟩)
  let Yg : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun p q : Fin 2 ↦
    Y (finSigmaFinEquiv ⟨(1 : Fin 2), p⟩) (finSigmaFinEquiv ⟨1, q⟩)
  have hYeq : mpoWithBoundary activeMixedZ2 Y 2 =
      mpoWithBoundary activeIdentityMPO Ye 2 + mpoWithBoundary mixedMPO Yg 2 := by
    rw [activeMixedZ2, mpoWithBoundary_blockSum_eq_sum, Fin.sum_univ_two]
    rfl
  rw [hXeq, hYeq] at hY
  have h25 := congrArg (fun M ↦ M ![0, 2] ![0, 5]) hY
  have h52 := congrArg (fun M ↦ M ![0, 5] ![0, 2]) hY
  have hne25 : (![(0 : Fin 9), 2] : Fin 2 → Fin 9) 1 ≠ ![(0 : Fin 9), 5] 1 := by decide
  have hne52 : (![(0 : Fin 9), 5] : Fin 2 → Fin 9) 1 ≠ ![(0 : Fin 9), 2] 1 := by decide
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply,
    mpoWithBoundary_activeIdentityMPO_two_offdiag Ye hne25,
    mpoWithBoundary_activeIdentityMPO_two_offdiag Ye hne52, zero_add,
    (mixedMPO_boundary_entries_offdiag Xg).1, (mixedMPO_boundary_entries_offdiag Xg).2,
    (mixedMPO_boundary_entries_offdiag Yg).1, (mixedMPO_boundary_entries_offdiag Yg).2] at h25 h52
  norm_num [Xg] at h25 h52
  have hre25 := congrArg Complex.re h25
  have hre52 := congrArg Complex.re h52
  simp at hre25 hre52
  linarith

/-- **Active-space weak-Hopf obstruction (single generator):** no `WeakHopfRepresentation` on the
nine-dimensional active physical space has `mixedMPO` as its tensor.
Documented in `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
theorem not_exists_weakHopfRepresentation_mixedMPO
    (H : Type*) [Ring H] [Algebra ℂ H] [Coalgebra ℂ H] [StarRing H] [StarModule ℂ H] :
    ¬ ∃ W : WeakHopfRepresentation H 9 2, W.tensor = mixedMPO := by
  rintro ⟨W, hW⟩
  apply not_mixed_adjoint_closed
  intro X
  obtain ⟨Y, hY⟩ := W.exists_conjTranspose_mpoWithBoundary_eq X
  exact ⟨Y, by simpa only [hW] using hY 2⟩

/-- **Active-space weak-Hopf obstruction (complete `ℤ₂` family):** even on the nine-dimensional
active physical space with no zero physical summands, no `WeakHopfRepresentation` realizes the
complete `ℤ₂` mixed MPO direct sum `activeMixedZ2 = T_e ⊕ T_g`. This shows that the star /
`DualEndpointGaugeData` (or scalar-Gram) hypothesis of `MixedWeakHopfConstruction` is genuinely
necessary on the active space itself.
Documented in `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
theorem not_exists_weakHopfRepresentation_activeMixedZ2
    (H : Type*) [Ring H] [Algebra ℂ H] [Coalgebra ℂ H] [StarRing H] [StarModule ℂ H] :
    ¬ ∃ W : WeakHopfRepresentation H 9 (∑ _ : Fin 2, 2), W.tensor = activeMixedZ2 := by
  rintro ⟨W, hW⟩
  apply not_activeMixedZ2_adjoint_closed
  intro X
  obtain ⟨Y, hY⟩ := W.exists_conjTranspose_mpoWithBoundary_eq X
  exact ⟨Y, by simpa only [hW] using hY 2⟩

end MPSTensor.MPOSymmetry.MixedEndpointAdjointObstruction
