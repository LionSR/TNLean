/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfOneSite

/-!
# Weighted multi-block joint mixed-path MPO and boundary weak-Hopf representation

Constructs `weightedJointMixedMPO B w` on `JointMixedPhysical d₀ d₁ D₀ D₁` for positive block
weights `w : Fin s → ℝ` (`∀ x, 0 < w x`), overcoming the unweighted trace obstruction of
`JointMixedWeakHopfObstruction` on non-invertible unequal-dimension module categories while leaving
the boundary pre-bialgebra `(B, m_B, 1_B, Δ_B, ε_B)` unchanged.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
-/

set_option maxSynthPendingDepth 3

open scoped Matrix BigOperators Kronecker TensorProduct ComplexOrder
open MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (PreBialgebraBoundaryStar PreBialgebraDual CompleteZipperFusionFamily
  physicalAdjointTensor WeakHopfRepresentation mulTensor)
open MPOTensor.CompleteZipperFusionFamily (WordBoundaryPreBialgebra wordBoundaryAntipodeLike
  wordBoundaryAntipodeLike_apply boundaryStarOfWordGauge_singleLetter
  boundaryStarOfWordGauge_wordLetter)
open MPOTensor.CompleteZipperFusionFamily.WordBoundaryPreBialgebra (toBoundarySpaceAlgEquiv)

noncomputable section

namespace MPSTensor.MPOSymmetry

/-- Positive physical weight on `JointMixedPhysical`: `1` on `00`/`11`, `w x` on `01`/`10`.
Source: GLM23, §5. -/
def jointPhysWeight {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ} (w : Fin s → ℝ) :
    JointMixedPhysical d₀ d₁ D₀ D₁ → ℝ
  | .inl _ | .inr (.inr (.inr _)) => 1
  | .inr (.inl ⟨x, _, _⟩) | .inr (.inr (.inl ⟨x, _, _⟩)) => w x

/-- Positivity of `jointPhysWeight w` from positivity of the block weights `w`. -/
theorem jointPhysWeight_pos {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ} {w : Fin s → ℝ}
    (hw : ∀ x, 0 < w x) (p : JointMixedPhysical d₀ d₁ D₀ D₁) :
    0 < jointPhysWeight w p := by
  rcases p with _ | ⟨x, _, _⟩ | ⟨x, _, _⟩ | _ <;> simp [jointPhysWeight, hw]

private def jointPhysSector {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ} :
    JointMixedPhysical d₀ d₁ D₀ D₁ → Fin 4
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr (.inl _)) => 2 | .inr (.inr (.inr _)) => 3

section WeightAux
variable {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ} {w : Fin s → ℝ}

private abbrev jDim (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) := jointMixedPhysicalDim d₀ d₁ D₀ D₁

/-- Diagonal physical rescaling factor `√(w(q) / w(p))` for `weightedJointMixedMPO`.
Source: GLM23, arXiv:2203.12563v3, Section 5. -/
abbrev jointWeightScale (w : Fin s → ℝ) (p q : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) : ℂ :=
  ((Real.sqrt (jointPhysWeight w ((Fintype.equivFin _).symm q) /
    jointPhysWeight w ((Fintype.equivFin _).symm p)) : ℝ) : ℂ)

private theorem jointWeightScale_mul (hw : ∀ x, 0 < w x) (p k q) :
    jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) w p k *
      jointWeightScale w k q = jointWeightScale w p q := by
  have hp := jointPhysWeight_pos hw ((Fintype.equivFin _).symm p)
  have hk := jointPhysWeight_pos hw ((Fintype.equivFin _).symm k)
  simp only [jointWeightScale, ← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hk.le hp.le)]
  congr 2; field_simp [hp.ne', hk.ne']

private theorem jointWeightScale_ne_zero (hw : ∀ x, 0 < w x) (p q) :
    jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) w p q ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (div_pos (jointPhysWeight_pos hw _) (jointPhysWeight_pos hw _))).ne'

private theorem sqrt_div_mul_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((Real.sqrt (a / b) : ℝ) : ℂ) * ((Real.sqrt (a / b) : ℝ) : ℂ) = ((a / b : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg ha.le hb.le)]
end WeightAux

section WeightedMPO
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}

private abbrev unwMPO (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (a : Fin r) :=
  jointMixedMPO (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a) (B.WA₀ a) (B.WA₁ a)

/-- Diagonally rescaled multi-block common MPO on `JointMixedPhysical` with positive block weights
`w : Fin s → ℝ`. Reduces to `jointMixedMPO` when `w ≡ 1`. Source: GLM23, §5. -/
def weightedJointMixedMPO (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) (a : Fin r) :
    MPOTensor (jDim d₀ d₁ D₀ D₁) (B.χ₀ a + B.χ₁ a) :=
  fun pq ↦ jointWeightScale w pq.1 pq.2 • unwMPO B a pq

/-- For constant unit weights `w ≡ 1`, `weightedJointMixedMPO` equals `jointMixedMPO`. -/
@[simp] theorem weightedJointMixedMPO_one (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (a : Fin r) :
    weightedJointMixedMPO B (fun _ ↦ 1) a = unwMPO B a := by
  funext ⟨p, q⟩
  have h1 (u : JointMixedPhysical d₀ d₁ D₀ D₁) : jointPhysWeight (fun _ ↦ 1) u = 1 := by
    rcases u with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rfl
  simp [weightedJointMixedMPO, jointWeightScale, h1]

private theorem weightedMPO_entry (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ)
    (a p q α β) : weightedJointMixedMPO B w a (Fintype.equivFin _ p, Fintype.equivFin _ q)
      (finSumFinEquiv α) (finSumFinEquiv β) = ((Real.sqrt (jointPhysWeight w q /
        jointPhysWeight w p) : ℝ) : ℂ) * jointMixedMPOLetter (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a)
        (B.WA₀ a) (B.WA₁ a) p q α β := by
  simp [weightedJointMixedMPO, unwMPO, jointWeightScale, jointMixedMPO_equivFin]

private theorem weightedMPO_zero_of_sector_ne (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁)
    (w : Fin s → ℝ) (a : Fin r) {p q : JointMixedPhysical d₀ d₁ D₀ D₁}
    (hne : jointPhysSector p ≠ jointPhysSector q) :
    weightedJointMixedMPO B w a (Fintype.equivFin _ p, Fintype.equivFin _ q) = 0 := by
  ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y; rw [weightedMPO_entry, Matrix.zero_apply]
  rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
    first | exact (hne rfl).elim | simp [jointMixedMPOLetter]

private theorem weightedJointMixedMPO_blockOp {L : ℕ} (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁)
    (w : Fin s → ℝ) (a : Fin r) (u v : Fin L → Fin (jDim d₀ d₁ D₀ D₁)) :
    (weightedJointMixedMPO B w a).blockOp L (u, v) =
      (∏ t : Fin L, jointWeightScale w (u t) (v t)) • (unwMPO B a).blockOp L (u, v) := by
  induction L with | zero => simp [blockOp_apply] | succ L ih =>
    rw [blockOp_succ_apply, blockOp_succ_apply, Fin.prod_univ_succ, weightedJointMixedMPO,
      ih (u ∘ Fin.succ) (v ∘ Fin.succ), Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl

private theorem span_top_of_nonzero_rescaling {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    {f g : ι → E} {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) (hfg : ∀ i, f i = c i • g i)
    (hg : Submodule.span ℂ (Set.range g) = ⊤) : Submodule.span ℂ (Set.range f) = ⊤ :=
  top_unique fun _ _ ↦ Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; have h := (Submodule.span ℂ (Set.range f)).smul_mem (c i)⁻¹
      (Submodule.subset_span ⟨i, rfl⟩)
    rwa [hfg i, smul_smul, inv_mul_cancel₀ (hc i), one_smul] at h) (hg.symm ▸ Submodule.mem_top)

/-- Exact fusion biorthogonality of `weightedJointMixedMPO B w` with the unchanged fusion maps. -/
theorem isBiorthogonalDecomposition_weightedJointMixedMPO_fusion
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) (a b : Fin r) :
    IsBiorthogonalDecomposition
      (mulTensor (weightedJointMixedMPO B w a) (weightedJointMixedMPO B w b))
      (fun q : Σ c, Fin (B.N a b c) ↦ weightedJointMixedMPO B w q.1)
      (fun q ↦ mixedEndpointMPOFusionAnalysis (B.VF₀ a b q.1 q.2) (B.VF₁ a b q.1 q.2))
      (fun q ↦ mixedEndpointMPOFusionSynthesis (B.WF₀ a b q.1 q.2) (B.WF₁ a b q.1 q.2)) := by
  have hU := isBiorthogonalDecomposition_jointMixedMPO_fusion B.O₀ B.O₁ B.A₀ B.A₁ B.VF₀ B.WF₀
    B.VA₀ B.WA₀ B.VF₁ B.WF₁ B.VA₁ B.WA₁ B.hF₀ B.hA₀ B.hF₁ B.hA₁ B.hSpan₀ B.hSpan₁ B.hD₀ B.hD₁
    a b (B.hL a b)
  refine ⟨hU.retract, hU.orthogonal, fun ⟨p, q⟩ ↦ ?_⟩
  rw [show mulTensor (weightedJointMixedMPO B w a) (weightedJointMixedMPO B w b) (p, q) =
      jointWeightScale w p q • mulTensor (unwMPO B a) (unwMPO B b) (p, q) by
    ext x y; simp only [mulTensor, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, weightedJointMixedMPO, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← jointWeightScale_mul hw p k q]; ring,
    hU.letter (p, q), Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [weightedJointMixedMPO, unwMPO]

/-- Normality of `weightedJointMixedMPO B w a` for every label `a` and positive weights `w`. -/
theorem isNormal_weightedJointMixedMPO (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ}
    (hw : ∀ x, 0 < w x) (a : Fin r) : Kraus.IsNormal (weightedJointMixedMPO B w a) := by
  obtain ⟨L, hL, hI⟩ := isNormal_jointMixedMPO_of_isNormal (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a)
    (B.WA₀ a) (B.WA₁ a) B.hD₀ B.hD₁ (B.hM_pos a) (B.hNorm₀ a) (B.hNorm₁ a)
    (fun x y μ ↦ (B.hA₀ a x).retract ⟨y, μ⟩) (fun x y μ ↦ (B.hA₁ a x).retract ⟨y, μ⟩)
    (fun x y μ ν h ↦ (B.hA₀ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (by simpa using h))
    (fun x y μ ν h ↦ (B.hA₁ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (by simpa using h))
  exact ⟨L, hL, span_top_of_nonzero_rescaling
    (c := fun f : Fin L → Fin (jDim d₀ d₁ D₀ D₁) × Fin (jDim d₀ d₁ D₀ D₁) ↦
      ∏ t, jointWeightScale w (f t).1 (f t).2)
    (fun _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ jointWeightScale_ne_zero hw _ _)
    (fun f ↦ by
      simpa only [blockOp_apply] using
        weightedJointMixedMPO_blockOp B w a (fun t ↦ (f t).1) (fun t ↦ (f t).2)) hI⟩

/-- Pairwise block distinctness `BlocksNotGaugePhaseEquiv` of `weightedJointMixedMPO B w`. -/
theorem blocksNotGaugePhaseEquiv_weightedJointMixedMPO (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁)
    {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) : BlocksNotGaugePhaseEquiv (weightedJointMixedMPO B w) := by
  intro a b hab hdim ⟨X, ζ, hζ, hX⟩; let P := Fin (jDim d₀ d₁ D₀ D₁) × Fin (jDim d₀ d₁ D₀ D₁)
  have gen {n m : ℕ} (h : n = m) (c : P → ℂ) (T : MPTensor P (Fin n)) (i : P) :
      cast (congr_arg (fun k ↦ MPTensor P (Fin k)) h) (fun j ↦ c j • T j) i =
        c i • cast (congr_arg (fun k ↦ MPTensor P (Fin k)) h) T i := by subst h; rfl
  refine blocksNotGaugePhaseEquiv_jointMixedMPO_of_left B.O₀ B.O₁ B.VA₀ B.VA₁ B.WA₀ B.WA₁
    B.hNorm₀ B.hDistinct₀ a b hab hdim ⟨X, ζ, hζ, fun ⟨p, q⟩ ↦ ?_⟩
  have h := hX (p, q); rw [weightedJointMixedMPO, show cast (congr_arg (fun k ↦ MPTensor P (Fin k))
      hdim) (weightedJointMixedMPO B w a) (p, q) = _ from gen hdim (fun pq : P ↦
      jointWeightScale w pq.1 pq.2) (unwMPO B a) (p, q), Matrix.mul_smul, Matrix.smul_mul,
    smul_comm ζ] at h; exact smul_right_injective _ (jointWeightScale_ne_zero hw p q) h

/-- Simultaneous finite-length word spanning of `weightedJointMixedMPO B w`. -/
theorem exists_positive_wordTupleSpanTop_weightedJointMixedMPO
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop (weightedJointMixedMPO B w) L := by
  obtain ⟨L, hL, hS⟩ := exists_positive_wordTupleSpanTop_jointMixedMPO B.O₀ B.O₁ B.VA₀ B.VA₁
    B.WA₀ B.WA₁ B.hD₀ B.hD₁ B.hM_pos B.hDim₀ B.hNorm₀ B.hNorm₁
    (fun a x y μ ↦ (B.hA₀ a x).retract ⟨y, μ⟩) (fun a x y μ ↦ (B.hA₁ a x).retract ⟨y, μ⟩)
    (fun a x y μ ν h ↦ (B.hA₀ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (by simpa using h))
    (fun a x y μ ν h ↦ (B.hA₁ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (by simpa using h)) B.hDistinct₀
  exact ⟨L, hL, span_top_of_nonzero_rescaling (fun _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      jointWeightScale_ne_zero hw _ _) (fun f ↦ funext fun a ↦
      weightedJointMixedMPO_blockOp B w a (fun t ↦ (f t).1) (fun t ↦ (f t).2)) hS⟩
end WeightedMPO

/-- Weighted multi-block dual-pair slice-adjoint gauge data for `weightedJointMixedMPO B w`.
Reduces to `DualBlockEndpointGaugeData` when `w ≡ 1`. Source: GLM23, Section 5. -/
structure WeightedDualBlockEndpointGaugeData {d₀ d₁ s χ₀ χ₀' χ₁ χ₁' : ℕ}
    {D₀ D₁ : Fin s → ℕ} {M M' : Fin s → Fin s → ℕ} (w : Fin s → ℝ)
    (T₀ : MPOTensor d₀ χ₀) (T₀' : MPOTensor d₀ χ₀') (T₁ : MPOTensor d₁ χ₁) (T₁' : MPOTensor d₁ χ₁')
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₀ y)) (Fin (χ₀' * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (V₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₁ y)) (Fin (χ₁' * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₀' * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (W₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₁' * D₁ x)) (Fin (D₁ y)) ℂ) where
  (G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ) (H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ)
  (G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ) (H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ)
  (M₀ N₀ M₁ N₁ : ∀ y x, Matrix (Fin (M y x)) (Fin (M' x y)) ℂ) (c : ℂ) (hc : c ≠ 0)
  (hGH₀ : G₀ * H₀ = 1) (hHG₀ : H₀ * G₀ = 1) (hGH₁ : G₁ * H₁ = 1) (hHG₁ : H₁ * G₁ = 1)
  (hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀)
  (hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁)
  (hW₀ : ∀ y x μ α r' k, star (W₀ y x μ (finProdFinEquiv (α, r')) k) =
    ∑ ν, M₀ y x μ ν * ∑ α', G₀ α α' * W₀' x y ν (finProdFinEquiv (α', k)) r')
  (hW₁ : ∀ y x μ α r' k, star (W₁ y x μ (finProdFinEquiv (α, r')) k) =
    ∑ ν, M₁ y x μ ν * ∑ α', G₁ α α' * W₁' x y ν (finProdFinEquiv (α', k)) r')
  (hV₀ : ∀ y x μ β l s', star (V₀ y x μ l (finProdFinEquiv (β, s'))) =
    ∑ ν, N₀ y x μ ν * ∑ β', V₀' x y ν s' (finProdFinEquiv (β', l)) * H₀ β' β)
  (hV₁ : ∀ y x μ β l s', star (V₁ y x μ l (finProdFinEquiv (β, s'))) =
    ∑ ν, N₁ y x μ ν * ∑ β', V₁' x y ν s' (finProdFinEquiv (β', l)) * H₁ β' β)
  (hMN₀₁ : ∀ y x, (M₀ y x)ᵀ * N₁ y x = (((w x / w y : ℝ) : ℂ) * c⁻¹) • 1)
  (hMN₁₀ : ∀ y x, (M₁ y x)ᵀ * N₀ y x = (((w x / w y : ℝ) : ℂ) * c) • 1)

/-- Weighted gauge-covariant physical-adjoint similarity for `weightedJointMixedMPO B w`. -/
theorem physicalAdjointTensor_weightedJointMixedMPO_of_gauge {r s d₀ d₁ : ℕ}
    {D₀ D₁ : Fin s → ℕ} (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ}
    (hw : ∀ x, 0 < w x) (a : Fin r)
    (g : WeightedDualBlockEndpointGaugeData w (B.O₀ a) (B.O₀ (B.dual a)) (B.O₁ a)
      (B.O₁ (B.dual a)) (B.VA₀ a) (B.VA₀ (B.dual a)) (B.VA₁ a) (B.VA₁ (B.dual a))
      (B.WA₀ a) (B.WA₀ (B.dual a)) (B.WA₁ a) (B.WA₁ (B.dual a))) (i j) :
    physicalAdjointTensor (weightedJointMixedMPO B w a) (i, j) =
      mixedEndpointBondGauge g.G₀ g.G₁ g.c * weightedJointMixedMPO B w (B.dual a) (i, j) *
        mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ := by
  obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
  obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j
  by_cases hsec : jointPhysSector p = jointPhysSector q
  · ext α β; obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
    obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
    have hcr {m m' n₀ n₁ n₀' n₁' : ℕ} {f : Fin m' → Fin n₀' → ℂ} {g' : Fin m' → Fin n₁' → ℂ}
        {P : Matrix (Fin n₀) (Fin n₀') ℂ} {Q : Matrix (Fin n₁') (Fin n₁) ℂ}
        {M N : Matrix (Fin m) (Fin m') ℂ} {κ : ℂ} (hMN : Mᵀ * N = κ • 1) (α β) :
        ∑ μ, (∑ ν, M μ ν * ∑ α', P α α' * f ν α') * (∑ ν', N μ ν' * ∑ β', g' ν' β' * Q β' β) =
          κ * ∑ β', ∑ α', ∑ ν, P α α' * (f ν α' * g' ν β') * Q β' β := by
      change (M *ᵥ fun ν ↦ ∑ α', P α α' * f ν α') ⬝ᵥ (N *ᵥ fun ν ↦ ∑ β', g' ν β' * Q β' β) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hMN,
        Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]; congr 1
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrt (x y) : ((Real.sqrt (w y / w x) : ℝ) : ℂ) * ((w x / w y : ℝ) : ℂ) =
        ((Real.sqrt (w x / w y) : ℝ) : ℂ) := by
      rw [← sqrt_div_mul_self (hw x) (hw y), ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (div_nonneg (hw y).le (hw x).le),
        show w y / w x * (w x / w y) = 1 by field_simp [(hw x).ne', (hw y).ne'],
        Real.sqrt_one, Complex.ofReal_one, one_mul]
    change star (weightedJointMixedMPO B w a (Fintype.equivFin _ q, Fintype.equivFin _ p)
      (finSumFinEquiv α) (finSumFinEquiv β)) = _
    rw [weightedMPO_entry, mixedEndpointBondGauge, mixedEndpointBondGauge, weightedJointMixedMPO,
      unwMPO, Matrix.mul_smul, Matrix.smul_mul, jointMixedMPO_equivFin, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
    simp only [Matrix.smul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal, jointWeightScale, Matrix.mul_apply,
      Fintype.sum_sum_type]
    rcases p with p₀ | ⟨y, r', s'⟩ | ⟨y, r', s'⟩ | p₁ <;>
      rcases q with q₀ | ⟨x, k, l⟩ | ⟨x, k, l⟩ | q₁ <;>
      first | (simp [jointPhysSector] at hsec; done) |
        (rcases α with α | α <;> rcases β with β | β <;> simp only [jointMixedMPOLetter,
          jointPhysWeight, div_one, Real.sqrt_one, Complex.ofReal_one, one_mul, map_zero, mul_zero,
          zero_mul, Finset.sum_const_zero, add_zero, zero_add, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum])
    · simpa only [physicalAdjointTensor, Matrix.map_apply, Matrix.mul_apply, Finset.sum_mul,
        Complex.star_def] using congrFun (congrFun (g.hT₀ p₀ q₀) α) β
    · rw [map_sum]; simp_rw [map_mul, ← Complex.star_def, g.hW₀, g.hV₁]
      rw [hcr (g.hMN₀₁ y x) α β, ← mul_assoc, ← mul_assoc, hrt x y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).trans <|
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).trans <|
          Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [map_sum]; simp_rw [map_mul, ← Complex.star_def, g.hW₁, g.hV₀]
      rw [hcr (g.hMN₁₀ y x) α β, ← mul_assoc, ← mul_assoc, hrt x y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).trans <|
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).trans <|
          Finset.sum_congr rfl fun _ _ ↦ by ring
    · have h1 := congrFun (congrFun (g.hT₁ p₁ q₁) α) β
      simp only [physicalAdjointTensor, Matrix.mul_apply, Finset.sum_mul, Complex.star_def] at h1
      rw [h1]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        linear_combination (g.G₁ α _ * B.O₁ (B.dual a) (p₁, q₁) _ _ * g.H₁ _ β) *
          (mul_inv_cancel₀ g.hc).symm
  · change (weightedJointMixedMPO B w a (Fintype.equivFin _ q, Fintype.equivFin _ p)).map
      (starRingEnd ℂ) = _
    rw [weightedMPO_zero_of_sector_ne B w a (Ne.symm hsec),
      weightedMPO_zero_of_sector_ne B w (B.dual a) hsec]; simp

/-- Full weighted multi-block (`s ≥ 1`) fusion, unit-block, positive block-weight, and weighted
dual-gauge data for `weightedJointMixedMPO`. Source: GLM23, Section 5. -/
structure WeightedJointMixedFusionData (r s d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) extends
    JointMixedFusionBase r s d₀ d₁ D₀ D₁ where
  (w : Fin s → ℝ) (hw : ∀ x, 0 < w x)
  dualGauge : ∀ a, WeightedDualBlockEndpointGaugeData w
    (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a)) (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
    (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))

namespace WeightedJointMixedFusionData
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (W : WeightedJointMixedFusionData r s d₀ d₁ D₀ D₁)

/-- Weighted common operator tensor for label `a : Fin r`. -/
def weightedMPO (a : Fin r) : MPOTensor (jDim d₀ d₁ D₀ D₁) (W.χ₀ a + W.χ₁ a) :=
  weightedJointMixedMPO W.toJointMixedFusionBase W.w a

/-- Underlying unweighted common operator tensor for label `a : Fin r`. -/
def unweightedMPO (a : Fin r) : MPOTensor (jDim d₀ d₁ D₀ D₁) (W.χ₀ a + W.χ₁ a) :=
  unwMPO W.toJointMixedFusionBase a

private abbrev fusV (a b c μ) := mixedEndpointMPOFusionAnalysis (W.VF₀ a b c μ) (W.VF₁ a b c μ)
private abbrev fusW (a b c μ) := mixedEndpointMPOFusionSynthesis (W.WF₀ a b c μ) (W.WF₁ a b c μ)

/-- Exact fusion decomposition of `W.weightedMPO`. -/
theorem weightedMPO_fusion (a b : Fin r) :
    IsBiorthogonalDecomposition (mulTensor (W.weightedMPO a) (W.weightedMPO b))
      (fun q : Σ c, Fin (W.N a b c) ↦ W.weightedMPO q.1)
      (fun q ↦ W.fusV a b q.1 q.2) (fun q ↦ W.fusW a b q.1 q.2) :=
  isBiorthogonalDecomposition_weightedJointMixedMPO_fusion W.toJointMixedFusionBase W.hw a b

/-- Existence of a positive common simultaneous word-spanning length for `W.weightedMPO`. -/
theorem exists_positive_wordTupleSpanTop : ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop W.weightedMPO L :=
  exists_positive_wordTupleSpanTop_weightedJointMixedMPO W.toJointMixedFusionBase W.hw

/-- Chosen positive simultaneous word-spanning length of `W.weightedMPO`. -/
def spanLength : ℕ := W.exists_positive_wordTupleSpanTop.choose

/-- Positivity of `W.spanLength`. -/
theorem spanLength_pos : 0 < W.spanLength := W.exists_positive_wordTupleSpanTop.choose_spec.1

/-- Simultaneous word-spanning property of `W.weightedMPO` at length `W.spanLength`. -/
theorem wordTupleSpanTop : WordTupleSpanTop W.weightedMPO W.spanLength :=
  W.exists_positive_wordTupleSpanTop.choose_spec.2

/-- Length-`W.spanLength` blocked complete zipper fusion family of `W.weightedMPO`. -/
@[reducible] def blockedFusionFamily : CompleteZipperFusionFamily (Fin r)
    (Fin W.spanLength → Fin (jDim d₀ d₁ D₀ D₁)) :=
  CompleteZipperFusionFamily.ofWordSpan W.spanLength_pos (fun a ↦ Nat.add_pos_left (W.hDim₀ a) _)
    W.fusV W.fusW W.weightedMPO_fusion W.wordTupleSpanTop

/-- Boundary counit witness supported on `W.unit` as the `2 × 2` all-ones matrix. -/
def counitWitness : W.blockedFusionFamily.BoundarySpace :=
  fun c ↦ if c = W.unit then Matrix.of (fun _ _ ↦ (1 : ℂ)) else 0

/-- Single-site right-sector projection compatibility of `W.weightedMPO`. -/
theorem weightedMPO_mul_mixedSectorProj (a : Fin r) (i j) (b : Bool) :
    W.weightedMPO a (i, j) * mixedSectorProj W.χ₀ W.χ₁ b a =
      if jointPhysRightSide ((Fintype.equivFin _).symm i) = b then
        W.weightedMPO a (i, j) else 0 := by
  simp only [weightedMPO, weightedJointMixedMPO, unwMPO, Matrix.smul_mul]
  rw [jointMixedMPO_mul_mixedSectorProj]; split_ifs <;> simp

/-- Single-site left-sector projection compatibility of `W.weightedMPO`. -/
theorem mixedSectorProj_mul_weightedMPO (a : Fin r) (i j) (b : Bool) :
    mixedSectorProj W.χ₀ W.χ₁ b a * W.weightedMPO a (i, j) =
      if jointPhysLeftSide ((Fintype.equivFin _).symm j) = b then
        W.weightedMPO a (i, j) else 0 := by
  simp only [weightedMPO, weightedJointMixedMPO, unwMPO, Matrix.mul_smul]
  rw [mixedSectorProj_mul_jointMixedMPO]; split_ifs <;> simp

private theorem blockOp_eq_zero_of_not_compatible (a : Fin r) {L : ℕ} (hL : 0 < L)
    {u v : Fin L → Fin (jDim d₀ d₁ D₀ D₁)}
    (huv : ¬ IsJointChainCompatible d₀ d₁ D₀ D₁ u ∨ ¬ IsJointChainCompatible d₀ d₁ D₀ D₁ v) :
    (W.weightedMPO a).blockOp L (u, v) = 0 := by
  let S := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm; let T := W.weightedMPO a
  have hside {i j x y} (h : T (i, j) x y ≠ 0) : ((finSumFinEquiv.symm x).isRight =
      jointPhysLeftSide (S i) ∧ (finSumFinEquiv.symm y).isRight = jointPhysRightSide (S i)) ∧
      ((finSumFinEquiv.symm x).isRight = jointPhysLeftSide (S j) ∧
       (finSumFinEquiv.symm y).isRight = jointPhysRightSide (S j)) := by
    obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
    obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
    simp only [T, S, weightedMPO, weightedMPO_entry, Equiv.symm_apply_apply] at h ⊢
    rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
      first | (simp [jointMixedMPOLetter] at h; done) | (cases x <;> cases y <;>
        simp [jointMixedMPOLetter, jointPhysLeftSide, jointPhysRightSide] at h ⊢)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'; induction n with
  | zero => exact (huv.elim (· fun t ↦ t.elim0) (· fun t ↦ t.elim0)).elim
  | succ n ih =>
    have hsp (w : Fin (n + 2) → _) (hw : ¬ IsJointChainCompatible d₀ d₁ D₀ D₁ w) :
        jointPhysRightSide (S (w 0)) ≠ jointPhysLeftSide (S (w 1)) ∨
          ¬ IsJointChainCompatible d₀ d₁ D₀ D₁ (w ∘ Fin.succ) := by
      by_contra h; push Not at h
      exact hw fun ⟨t, _⟩ ↦ by cases t with | zero => exact h.1 | succ t => exact h.2 ⟨t, by omega⟩
    rw [blockOp_succ_apply]
    rcases huv.elim (fun hu ↦ (hsp u hu).imp Or.inl Or.inl)
        (fun hv ↦ (hsp v hv).imp Or.inr Or.inr) with h0 | ht
    · rw [blockOp_succ_apply, ← Matrix.mul_assoc]
      simp only [Function.comp_apply, Fin.succ_zero_eq_one]
      rw [show T (u 0, v 0) * T (u 1, v 1) = 0 from Matrix.ext fun x y ↦ by
        rw [Matrix.mul_apply, Matrix.zero_apply]; exact Fintype.sum_eq_zero _ fun z ↦
          by_contra fun h ↦ h0.elim
            (· ((hside (left_ne_zero_of_mul h)).1.2.symm.trans
              (hside (right_ne_zero_of_mul h)).1.1))
            (· ((hside (left_ne_zero_of_mul h)).2.2.symm.trans
              (hside (right_ne_zero_of_mul h)).2.1)), Matrix.zero_mul]
    · rw [ih (Nat.succ_pos n) ht, Matrix.mul_zero]

private theorem weightedMPO_unit_apply (i j : Fin (jDim d₀ d₁ D₀ D₁)) :
    W.weightedMPO W.unit (i, j) = if i = j then Matrix.single
      (jointUnitSideBond W.hχ₀_unit W.hχ₁_unit (jointPhysLeftSide ((Fintype.equivFin _).symm i)))
      (jointUnitSideBond W.hχ₀_unit W.hχ₁_unit (jointPhysRightSide ((Fintype.equivFin _).symm i)))
      1 else 0 := by
  obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
  obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j
  by_cases hsec : jointPhysSector p = jointPhysSector q
  · ext a b; obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    have hcs {DA DB : Fin s → ℕ} {cA cB}
        {W' : ∀ x y, Fin (W.M W.unit x y) → Matrix (Fin (cA * DA x)) (Fin (DA y)) ℂ}
        {V' : ∀ x y, Fin (W.M W.unit x y) → Matrix (Fin (DB y)) (Fin (cB * DB x)) ℂ}
        (hW' : ∀ x μ (α : Fin cA) (k r' : Fin (DA x)),
          W' x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
        (hV' : ∀ x μ (r' k : Fin (DB x)) (α : Fin cB),
          V' x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
        (x y r' s' k l α β) : ((Real.sqrt (W.w x / W.w y) : ℝ) : ℂ) * (∑ μ, W' x y μ
          (finProdFinEquiv (α, k)) r' * V' x y μ s' (finProdFinEquiv (β, l))) =
          if (⟨y, r', s'⟩ : (z : Fin s) × Fin (DA z) × Fin (DB z)) = ⟨x, k, l⟩ then 1 else 0 := by
      by_cases hxy : x = y
      · subst hxy; rw [div_self (W.hw x).ne', Real.sqrt_one, Complex.ofReal_one, one_mul,
          ← (finCongr (show W.M W.unit x x = 1 by simp [W.hM_unit])).symm.sum_comp,
          Fin.sum_univ_one, hW', hV']; split_ifs <;> simp_all
      · rw [← (finCongr (show W.M W.unit x y = 0 by simp [W.hM_unit, hxy])).symm.sum_comp]
        simp [Ne.symm hxy]
    have h1 {m : ℕ} (hm : m = 1) (x : Fin m) : x = ⟨0, hm ▸ Nat.zero_lt_one⟩ := Fin.ext (by omega)
    rw [weightedMPO, weightedMPO_entry]; simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
      first | (simp [jointPhysSector] at hsec; done) |
        (rcases a with a | a <;> rcases b with b | b <;>
          simp only [jointMixedMPOLetter, jointPhysWeight, jointPhysLeftSide, jointPhysRightSide,
            jointUnitSideBond, div_one, Real.sqrt_one, Complex.ofReal_one, one_mul, mul_zero,
            hcs W.hWA₀_unit W.hVA₁_unit, hcs W.hWA₁_unit W.hVA₀_unit, W.hO₀_unit, W.hO₁_unit,
            h1 W.hχ₀_unit, h1 W.hχ₁_unit, Matrix.ite_apply, Matrix.one_apply, Matrix.zero_apply,
            Matrix.single_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
            Bool.false_eq_true, and_self, and_false, false_and, ↓reduceIte, ite_self])
  · rw [ite_eq_right (by simpa using fun h ↦ hsec (congrArg jointPhysSector h))]
    exact weightedMPO_zero_of_sector_ne W.toJointMixedFusionBase W.w W.unit hsec

/-- Unit-block word evaluation on `W.weightedMPO`: diagonal matrix unit on compatible words. -/
theorem weightedMPO_unit_blockOp {L : ℕ} (hL : 0 < L)
    (u v : Fin L → Fin (jDim d₀ d₁ D₀ D₁)) :
    (W.weightedMPO W.unit).blockOp L (u, v) =
      if u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u then Matrix.single
        (jointUnitSideBond W.hχ₀_unit W.hχ₁_unit
          (jointPhysLeftSide ((Fintype.equivFin _).symm (u ⟨0, hL⟩))))
        (jointUnitSideBond W.hχ₀_unit W.hχ₁_unit
          (jointPhysRightSide ((Fintype.equivFin _).symm (u ⟨L - 1, Nat.sub_lt hL one_pos⟩)))) 1
      else 0 := by
  let S := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'; induction k with
  | zero =>
    rw [blockOp_one, W.weightedMPO_unit_apply]
    simp only [show IsJointChainCompatible d₀ d₁ D₀ D₁ u from fun t ↦ t.elim0, and_true,
      show u 0 = v 0 ↔ u = v from ⟨fun h ↦ funext fun i ↦ Fin.eq_zero i ▸ h, (congrFun · 0)⟩]; rfl
  | succ k ih =>
    rw [blockOp_succ_apply, W.weightedMPO_unit_apply,
      ih (Nat.succ_pos k) (u ∘ Fin.succ) (v ∘ Fin.succ)]
    have h01 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).succ = 1 := rfl
    have hc : IsJointChainCompatible d₀ d₁ D₀ D₁ u ↔ (jointPhysRightSide (S (u 0)) =
        jointPhysLeftSide (S (u 1)) ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ (u ∘ Fin.succ)) :=
      ⟨fun h ↦ ⟨h ⟨0, by omega⟩, fun ⟨t, _⟩ ↦ h ⟨t + 1, by omega⟩⟩, fun ⟨h0, ht⟩ ⟨t, _⟩ ↦ by
        cases t with | zero => exact h0 | succ t => exact ht ⟨t, by omega⟩⟩
    by_cases h3 : u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u
    · obtain ⟨rfl, hu⟩ := h3; dsimp only [S] at hc
      simp only [hu, (hc.1 hu).2, ↓reduceIte, and_self, Function.comp_apply, h01, (hc.1 hu).1,
        Matrix.single_mul_single_same, one_mul]; rfl
    · simp only [h3, ↓reduceIte]; split_ifs with h1 h2
      · exact Matrix.single_mul_single_of_ne _ _ _ _ (fun e ↦ h3
          ⟨funext (Fin.cases h1 (congrFun h2.1)), hc.2 ⟨by
            have e' := finSumFinEquiv.injective e; simp only [Function.comp_apply, h01] at e'
            cases hR : jointPhysRightSide (S (u 0)) <;> cases hL' : jointPhysLeftSide (S (u 1)) <;>
              simp [S, hR, hL'] at e' ⊢, h2.2⟩⟩) _
      all_goals simp

/-- Trace pairing with `W.counitWitness` on any positive-length `blockOp` word. -/
theorem counitWitness_blockOp {n : ℕ} (hn : 0 < n)
    (u v : Fin n → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    W.blockedFusionFamily.tracePairing W.counitWitness
        (fun c ↦ (W.weightedMPO c).blockOp n (u, v)) =
      if u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u then 1 else 0 := by
  rw [CompleteZipperFusionFamily.tracePairing_apply,
    Fintype.sum_eq_single W.unit fun _ h ↦ by simp [counitWitness, h]]
  simp only [counitWitness, ↓reduceIte, W.weightedMPO_unit_blockOp hn u v]
  split_ifs <;> simp [Matrix.trace_mul_single]

private theorem tracePairing_letter (u v : Fin W.spanLength → Fin (jDim d₀ d₁ D₀ D₁)) :
    W.blockedFusionFamily.tracePairing W.counitWitness (W.blockedFusionFamily.letter u v) =
      if u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u then 1 else 0 :=
  W.counitWitness_blockOp W.spanLength_pos u v

/-- Generalized left word-counit contraction on `W.blockedFusionFamily`. -/
theorem counitWitness_word_left (u v : Fin W.spanLength → Fin (jDim d₀ d₁ D₀ D₁)) :
    (∑ w, W.blockedFusionFamily.tracePairing W.counitWitness
        (W.blockedFusionFamily.letter u w) • W.blockedFusionFamily.letter w v) =
      W.blockedFusionFamily.letter u v := by
  simp_rw [W.tracePairing_letter]; rw [Fintype.sum_eq_single u fun _ h ↦ by simp [Ne.symm h]]
  by_cases hu : IsJointChainCompatible d₀ d₁ D₀ D₁ u; · simp [hu]
  simp only [hu, and_false, ↓reduceIte, zero_smul]
  exact funext fun a ↦ (W.blockOp_eq_zero_of_not_compatible a W.spanLength_pos (.inl hu)).symm

/-- Generalized right word-counit contraction on `W.blockedFusionFamily`. -/
theorem counitWitness_word_right (u v : Fin W.spanLength → Fin (jDim d₀ d₁ D₀ D₁)) :
    (∑ w, W.blockedFusionFamily.tracePairing W.counitWitness
        (W.blockedFusionFamily.letter w v) • W.blockedFusionFamily.letter u w) =
      W.blockedFusionFamily.letter u v := by
  simp_rw [W.tracePairing_letter]; rw [Fintype.sum_eq_single v fun _ h ↦ by simp [h]]
  by_cases hv : IsJointChainCompatible d₀ d₁ D₀ D₁ v; · simp [hv]
  simp only [hv, and_false, ↓reduceIte, zero_smul]
  exact funext fun a ↦ (W.blockOp_eq_zero_of_not_compatible a W.spanLength_pos (.inr hv)).symm

/-- Single-site counit evaluation across all of `JointMixedPhysical`. -/
theorem counitWitness_singleLetter (i k : Fin (jDim d₀ d₁ D₀ D₁)) :
    W.blockedFusionFamily.tracePairing W.counitWitness (fun c ↦ W.weightedMPO c (i, k)) =
      if i = k then 1 else 0 := by
  simpa only [blockOp_one, show IsJointChainCompatible d₀ d₁ D₀ D₁ (fun _ : Fin 1 ↦ i) from
    fun t ↦ t.elim0, and_true, funext_iff, Fin.forall_fin_one] using
    W.counitWitness_blockOp (by decide : 0 < 1) (fun _ ↦ i) (fun _ ↦ k)

/-- Word-level row orthonormality of the unit block relative to `W.counitWitness`. -/
theorem unitBlock_wordRowOrthonormal (u v : Fin W.spanLength → Fin (jDim d₀ d₁ D₀ D₁)) :
    (∑ w, W.blockedFusionFamily.tensor W.unit (u, w) *
        (W.blockedFusionFamily.tensor W.unit (v, w))ᴴ).trace =
      W.blockedFusionFamily.tracePairing W.counitWitness (W.blockedFusionFamily.letter u v) := by
  rw [W.tracePairing_letter]; change (∑ w, (W.weightedMPO W.unit).blockOp W.spanLength (u, w) *
    ((W.weightedMPO W.unit).blockOp W.spanLength (v, w))ᴴ).trace = _
  simp_rw [W.weightedMPO_unit_blockOp W.spanLength_pos]; split_ifs with huv
  · obtain ⟨rfl, hu⟩ := huv; rw [Fintype.sum_eq_single u fun _ h ↦ by simp [Ne.symm h]]
    simp [hu, Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.trace]
  · rw [Fintype.sum_eq_zero _ fun w ↦ by
      split_ifs with h1 h2; · exact (huv ⟨h1.1.trans h2.1.symm, h1.2⟩).elim
      all_goals simp, Matrix.trace_zero]

/-- Weighted boundary star involution `σ_w` on the unchanged boundary pre-bialgebra.
Source: GLM23, Section 5; BNS Def. 2.1. -/
def boundaryStar : PreBialgebraBoundaryStar (W.blockedFusionFamily.WordBoundaryPreBialgebra
    (W.blockedFusionFamily.tracePairing W.counitWitness)
    W.counitWitness_word_left W.counitWitness_word_right) :=
  CompleteZipperFusionFamily.boundaryStarOfWordGauge W.spanLength_pos
    (fun a ↦ Nat.add_pos_left (W.hDim₀ a) _) W.fusV W.fusW W.weightedMPO_fusion W.wordTupleSpanTop
    (W.blockedFusionFamily.tracePairing W.counitWitness) W.counitWitness_word_left
    W.counitWitness_word_right W.dual
    (fun a ↦ mixedEndpointBondGauge (W.dualGauge a).G₀ (W.dualGauge a).G₁ (W.dualGauge a).c)
    (fun a ↦ mixedEndpointBondGauge (W.dualGauge a).H₀ (W.dualGauge a).H₁ (W.dualGauge a).c⁻¹)
    (fun a ↦ by
      simpa using mixedEndpointBondGauge_mul (W.dualGauge a).H₀ (W.dualGauge a).H₁
        (W.dualGauge a).G₀ (W.dualGauge a).G₁ (inv_ne_zero (W.dualGauge a).hc)
        (W.dualGauge a).hHG₀ (W.dualGauge a).hHG₁)
    (fun a ↦ physicalAdjointTensor_weightedJointMixedMPO_of_gauge W.toJointMixedFusionBase
      W.hw a (W.dualGauge a))

/-- Action of `σ_w` on unweighted letters: `(w(p) / w(q)) • T_unw^{(q,p)}`. -/
theorem boundaryStar_unweightedLetter (p q : Fin (jDim d₀ d₁ D₀ D₁)) :
    let eB := toBoundarySpaceAlgEquiv (Fus := W.blockedFusionFamily)
      (ε := W.blockedFusionFamily.tracePairing W.counitWitness)
      (hε_l := W.counitWitness_word_left) (hε_r := W.counitWitness_word_right)
    W.boundaryStar.equiv (eB.symm fun c ↦ W.unweightedMPO c (p, q)) =
      (((jointPhysWeight W.w ((Fintype.equivFin _).symm p) /
        jointPhysWeight W.w ((Fintype.equivFin _).symm q) : ℝ) : ℂ)) •
        eB.symm fun c ↦ W.unweightedMPO c (q, p) := by
  intro eB
  have h1 : W.boundaryStar.equiv (eB.symm fun c ↦ W.weightedMPO c (p, q)) =
      eB.symm fun c ↦ W.weightedMPO c (q, p) :=
    boundaryStarOfWordGauge_singleLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q
  have hEq (u v) : (eB.symm fun c ↦ W.weightedMPO c (u, v)) =
      jointWeightScale W.w u v • (eB.symm fun c ↦ W.unweightedMPO c (u, v)) :=
    eB.injective <| funext fun _ ↦ rfl
  rw [hEq p q, hEq q p, map_smulₛₗ, Complex.conj_ofReal] at h1
  have h2 := congrArg (jointWeightScale W.w q p • ·) h1
  rwa [smul_smul, smul_smul, jointWeightScale_mul W.hw q p q, jointWeightScale,
    div_self (jointPhysWeight_pos W.hw _).ne', Real.sqrt_one, Complex.ofReal_one, one_smul,
    sqrt_div_mul_self (jointPhysWeight_pos W.hw _) (jointPhysWeight_pos W.hw _)] at h2

/-- Action of the weighted antipode on unweighted letters: `(w(p) / w(q)) • (T_unw^{(q,p)})ᴴ`. -/
theorem boundaryAntipode_unweightedLetter (p q : Fin (jDim d₀ d₁ D₀ D₁)) :
    let eB := toBoundarySpaceAlgEquiv (Fus := W.blockedFusionFamily)
      (ε := W.blockedFusionFamily.tracePairing W.counitWitness)
      (hε_l := W.counitWitness_word_left) (hε_r := W.counitWitness_word_right)
    W.blockedFusionFamily.wordBoundaryAntipodeLike W.boundaryStar
        (eB.symm fun c ↦ W.unweightedMPO c (p, q)) =
      (((jointPhysWeight W.w ((Fintype.equivFin _).symm p) /
        jointPhysWeight W.w ((Fintype.equivFin _).symm q) : ℝ) : ℂ)) •
        eB.symm fun c ↦ (W.unweightedMPO c (q, p))ᴴ := by
  intro eB; refine eB.injective <| funext fun c ↦ ?_
  rw [wordBoundaryAntipodeLike_apply, W.boundaryStar_unweightedLetter p q, map_smul, Pi.smul_apply,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, map_smul, Pi.smul_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- Unblocked unital weighted `WeakHopfRepresentation` on `JointMixedPhysical`. Source: GLM23. -/
def weakHopfRepresentation : WeakHopfRepresentation (PreBialgebraDual W.boundaryStar)
    (jDim d₀ d₁ D₀ D₁) ((∑ a, W.χ₀ a) + (∑ a, W.χ₁ a)) :=
  W.blockedFusionFamily.toWeakHopfRepresentationOfWordUnitBlock W.boundaryStar W.weightedMPO
    (CompleteZipperFusionFamily.ofWordSpan_comul_singleLetter W.spanLength_pos
      (fun a ↦ Nat.add_pos_left (W.hDim₀ a) _) W.fusV W.fusW W.weightedMPO_fusion
      W.wordTupleSpanTop) W.counitWitness_singleLetter (mixedBlockSumEquiv W.χ₀ W.χ₁)
    (boundaryStarOfWordGauge_singleLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    W.unit W.unitBlock_wordRowOrthonormal

end WeightedJointMixedFusionData

end MPSTensor.MPOSymmetry
