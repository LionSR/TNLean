/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Zipper.CompleteZipperFusionBlocked
import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualWordSpan
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointBlockSliceAdjoint
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointBlockSum

/-!
# Unital weak-Hopf realization for weighted and unweighted `jointMixedMPO`

Constructs an unblocked, unital `WeakHopfRepresentation` on `JointMixedPhysical d₀ d₁ D₀ D₁` for
`weightedJointMixedMPO B w` (`s ≥ 1`, positive block weights `w : Fin s → ℝ`, reducing to
`jointMixedMPO` at `w ≡ 1`) on the unified structure `JointMixedFusionData`. Completed parent
recovery, periodic commutation, exact ground space, and uniform `[0, 1]` gap are established in
`JointWeightedWeakHopfParent`. **Scope restriction (dual-block slice-adjoint data and unit-block
trace integral):** `boundaryStar` uses `DualBlockEndpointGaugeData w` (or `ofBlockActionLMatrix`
/ `ofBlockActionLMatrixGram` at `w ≡ 1`) and averaging uses the unit-block trace functional
(`docs/paper-gaps/glm23_block_injective_mixed_path.tex`). Source: GLM23, arXiv:2203.12563v3,
§5 (`REsubmission.tex`, ll. 1584--1777) & App. B (ll. 2463--2466); CPSV16, ll. 317--345;
Böhm--Nill--Szlachányi, J. Algebra 221 (1999), Defs. 2.1, 3.1; Molnár et al., arXiv:2204.05940v1.
-/

open scoped Matrix BigOperators ComplexOrder
open MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (PreBialgebraBoundaryStar PreBialgebraDual CompleteZipperFusionFamily
  physicalAdjointTensor WeakHopfRepresentation mpoWithBoundary mulTensor actTensor actionLMatrix)
open MPOTensor.CompleteZipperFusionFamily (wordBoundaryAntipodeLike wordBoundaryAntipodeLike_apply
  boundaryStarOfWordGauge_singleLetter boundaryStarOfWordGauge_wordLetter)
open MPOTensor.CompleteZipperFusionFamily.WordBoundaryPreBialgebra (toBoundarySpaceAlgEquiv)
noncomputable section
namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero
section JointBlockSum
variable {d d₀ d₁ r s : ℕ} {χ χ₀ χ₁ : Fin r → ℕ} {D D₀ D₁ : Fin s → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ}
  (V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
  (W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
/-- Embed per-label multi-block analysis maps into `MPOTensor.blockSum O`. -/
def jointBlockSumAnalysis (x y : Fin s) :
    Fin (∑ a, M a x y) → Matrix (Fin (D y)) (Fin ((∑ a, χ a) * D x)) ℂ := fun q s' z ↦
  let aμ := finSigmaFinEquiv.symm q; let p := finProdFinEquiv.symm z
  let bβ := finSigmaFinEquiv.symm p.1
  if h : bβ.1 = aμ.1 then V aμ.1 x y aμ.2 s' (finProdFinEquiv (h ▸ bβ.2, p.2)) else 0
/-- Embed per-label multi-block synthesis maps into `MPOTensor.blockSum O`. -/
def jointBlockSumSynthesis (x y : Fin s) :
    Fin (∑ a, M a x y) → Matrix (Fin ((∑ a, χ a) * D x)) (Fin (D y)) ℂ := fun q z r' ↦
  let aμ := finSigmaFinEquiv.symm q; let p := finProdFinEquiv.symm z
  let bα := finSigmaFinEquiv.symm p.1
  if h : bα.1 = aμ.1 then W aμ.1 x y aμ.2 (finProdFinEquiv (h ▸ bα.2, p.2)) r' else 0
@[simp] theorem jointBlockSumAnalysis_apply (x y a b μ s' β l) : jointBlockSumAnalysis V x y
    (finSigmaFinEquiv ⟨a, μ⟩) s' (finProdFinEquiv (finSigmaFinEquiv ⟨b, β⟩, l)) =
    if h : b = a then V a x y μ s' (finProdFinEquiv (h ▸ β, l)) else 0 := by
  dsimp only [jointBlockSumAnalysis]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
@[simp] theorem jointBlockSumSynthesis_apply (x y a b μ α k r') : jointBlockSumSynthesis W x y
    (finSigmaFinEquiv ⟨a, μ⟩) (finProdFinEquiv (finSigmaFinEquiv ⟨b, α⟩, k)) r' =
    if h : b = a then W a x y μ (finProdFinEquiv (h ▸ α, k)) r' else 0 := by
  dsimp only [jointBlockSumSynthesis]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
private theorem jointBlockSum_mul (x y₁ y₂ a₁ a₂ μ₁ μ₂) : jointBlockSumAnalysis V x y₁
    (finSigmaFinEquiv ⟨a₁, μ₁⟩) * jointBlockSumSynthesis W x y₂ (finSigmaFinEquiv ⟨a₂, μ₂⟩) =
    if h : a₁ = a₂ then V a₁ x y₁ μ₁ * (h ▸ W a₂ x y₂ μ₂) else 0 := by
  ext r' s'; rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]; split_ifs with ha
  · subst ha; rw [Fintype.sum_eq_single a₁ fun _ hb ↦ by simp [hb]]
    simp [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  · exact Fintype.sum_eq_zero _ fun c ↦ if h : c = a₁ then by subst h; simp [ha] else by simp [h]
/-- Per-label multi-block action decompositions assemble on `MPOTensor.blockSum O`. -/
theorem isBiorthogonalDecomposition_actTensor_blockSum_joint (O : ∀ a : Fin r, MPOTensor d (χ a))
    (A : ∀ x : Fin s, MPSTensor d (D x)) (h : ∀ a x, IsBiorthogonalDecomposition
      (actTensor (O a) (A x)) (fun q : Σ y, Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2)) (x) :
    IsBiorthogonalDecomposition (actTensor (MPOTensor.blockSum O) (A x))
      (fun q : Σ y, Fin (∑ a, M a x y) ↦ A q.1)
      (fun q ↦ jointBlockSumAnalysis V x q.1 q.2) (fun q ↦ jointBlockSumSynthesis W x q.1 q.2) where
  retract := fun ⟨y, q⟩ ↦ by
    obtain ⟨⟨a, μ⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    simpa [jointBlockSum_mul] using (h a x).retract ⟨y, μ⟩
  orthogonal := fun ⟨y₁, q₁⟩ ⟨y₂, q₂⟩ hq ↦ by
    obtain ⟨⟨a₁, μ₁⟩, rfl⟩ := finSigmaFinEquiv.surjective q₁
    obtain ⟨⟨a₂, μ₂⟩, rfl⟩ := finSigmaFinEquiv.surjective q₂; rw [jointBlockSum_mul]
    split_ifs with ha
    · subst ha; exact (h a₁ x).orthogonal ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ fun he ↦ hq (by cases he; rfl)
    · rfl
  letter i := by
    ext u v; obtain ⟨⟨p, k⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨q, l⟩, rfl⟩ := finProdFinEquiv.surjective v
    obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    rw [Matrix.sum_apply, Fintype.sum_sigma]; simp_rw [← finSigmaFinEquiv.sum_comp,
      Fintype.sum_sigma]; rw [Finset.sum_comm]
    simp only [actTensor, MPOTensor.blockSum, Matrix.sum_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
    by_cases hab : a = b
    · subst hab; simp only [Matrix.blockDiagonal'_apply_eq]
      rw [Fintype.sum_eq_single a fun _ hc ↦ by simp [Matrix.mul_apply, Ne.symm hc]]
      simpa only [actTensor, Matrix.sum_apply, Fintype.sum_sigma, Matrix.mul_apply, Finset.sum_mul,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        jointBlockSumAnalysis_apply, jointBlockSumSynthesis_apply, ↓reduceDIte] using
        congrFun (congrFun ((h a x).letter i) (finProdFinEquiv (α, k))) (finProdFinEquiv (β, l))
    · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hab, zero_mul, Finset.sum_const_zero]
      exact (Fintype.sum_eq_zero _ fun c ↦ if h : a = c then by
        subst h; simp [Matrix.mul_apply, Ne.symm hab] else by simp [Matrix.mul_apply, h]).symm
private theorem jointBlockSum_cross_sum
    (W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (x y a b α k r' s' β l) :
    (∑ q, jointBlockSumSynthesis W x y q (finProdFinEquiv (finSigmaFinEquiv ⟨a, α⟩, k)) r' *
      jointBlockSumAnalysis V x y q s' (finProdFinEquiv (finSigmaFinEquiv ⟨b, β⟩, l))) =
      if h : a = b then ∑ μ, W a x y μ (finProdFinEquiv (α, k)) r' *
        V a x y μ s' (finProdFinEquiv (h ▸ β, l)) else 0 := by
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]; split_ifs with hab
  · subst hab; rw [Fintype.sum_eq_single a fun _ hc ↦ by simp [Ne.symm hc]]; simp
  · exact Fintype.sum_eq_zero _ fun c ↦
      if h : a = c then by subst h; simp [Ne.symm hab] else by simp [h]
end JointBlockSum
section JointMixedNormalityAndSpan
private def blockLeftLM (n m : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ where
  toFun M := Matrix.fromBlocks M 0 0 0
  map_add' _ _ := by ext u v; cases u <;> cases v <;> simp [Matrix.fromBlocks]
  map_smul' _ _ := by ext u v; cases u <;> cases v <;> simp [Matrix.fromBlocks]
private theorem cast_mpTensor_apply' {α : Type*} {n m : ℕ} (h : n = m) (A : MPTensor α (Fin n))
    (i : α) : cast (congr_arg (fun k ↦ MPTensor α (Fin k)) h) A i =
      (A i).submatrix (finCongr h).symm (finCongr h).symm := by subst h; rfl
private theorem blockLeft_single_mem_wordSpan {α β : Type} {n k m N : ℕ}
    {S : MPTensor α (Fin n)} {T : MPTensor β (Fin m)} (e : Fin n ⊕ Fin k ≃ Fin m)
    (h1 : ∀ p, ∃ q, (blockLeftLM n k (S p)).submatrix e.symm e.symm = T q)
    (hN : 0 < N) (hIN : Kraus.IsNBlkInjective S N) (a b : Fin n) :
    Matrix.single (e (.inl a)) (e (.inl b)) 1 ∈ Kraus.wordSpan T N := by
  let φ := (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap.comp (blockLeftLM n k)
  choose q hq using h1; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hmul (A B) : φ (A * B) = φ A * φ B := by simp [φ, blockLeftLM, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  have hw (l : ℕ) : ∀ w : Fin (l + 1) → α,
      φ (Kraus.evalWord S (List.ofFn w)) = Kraus.evalWord T (List.ofFn (q ∘ w)) := by
    induction l with
    | zero => intro w; simpa [φ, Matrix.reindex_apply] using hq (w 0)
    | succ l ih =>
      intro w; rw [show Kraus.evalWord T (List.ofFn (q ∘ w)) = T (q (w 0)) * Kraus.evalWord T
        (List.ofFn (q ∘ fun i ↦ w i.succ)) by rw [List.ofFn_succ, Kraus.evalWord_cons]; rfl,
        List.ofFn_succ, Kraus.evalWord_cons, hmul, ih (fun i ↦ w i.succ)]
      congr 1; simpa [φ, Matrix.reindex_apply] using hq (w 0)
  have hle : Kraus.wordSpan S (j + 1) ≤ (Kraus.wordSpan T (j + 1)).comap φ := Submodule.span_le.mpr
    <| by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨q ∘ w, (hw j w).symm⟩
  rw [show Matrix.single (e (.inl a)) (e (.inl b)) (1 : ℂ) = φ (Matrix.single a b 1) by
    ext u v; obtain ⟨u, rfl⟩ := e.surjective u; obtain ⟨v, rfl⟩ := e.surjective v
    cases u <;> cases v <;> simp [φ, blockLeftLM, Matrix.single_apply, Matrix.fromBlocks]]
  exact hle (hIN.symm ▸ Submodule.mem_top)
private theorem exists_jointCross_entry_ne_zero {D₀x D₀y D₁x D₁y χ₀ χ₁ m : ℕ}
    {V₀ : Fin m → Matrix (Fin D₀y) (Fin (χ₀ * D₀x)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁y) (Fin (χ₁ * D₁x)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀x)) (Fin D₀y) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁x)) (Fin D₁y) ℂ} (hD₀y : 0 < D₀y) (hD₁y : 0 < D₁y)
    (hm : 0 < m) (hret₀ : ∀ μ, V₀ μ * W₀ μ = 1) (hret₁ : ∀ μ, V₁ μ * W₁ μ = 1)
    (horth₀ : ∀ μ ν, μ ≠ ν → V₀ μ * W₀ ν = 0) : ∃ r s' α k β l,
      (∑ μ, W₀ μ (finProdFinEquiv (α, k)) r * V₁ μ s' (finProdFinEquiv (β, l))) ≠ 0 := by
  let E0 : Matrix (Fin D₀y) (Fin D₁y) ℂ := Matrix.single ⟨0, hD₀y⟩ ⟨0, hD₁y⟩ 1
  let B := ∑ μ, W₀ μ * E0 * V₁ μ
  have ⟨a, b, hab⟩ : ∃ a b, B a b ≠ 0 := by
    by_contra h; push Not at h
    have hr : V₀ ⟨0, hm⟩ * B * W₁ ⟨0, hm⟩ = E0 := by
      rw [Matrix.mul_sum, Matrix.sum_mul]; simp_rw [Matrix.mul_assoc]
      rw [Fintype.sum_eq_single ⟨0, hm⟩ fun μ hμ ↦ by simp [← Matrix.mul_assoc, horth₀ _ μ hμ.symm]]
      simp [← Matrix.mul_assoc, hret₀, hret₁]
    rw [show B = 0 from Matrix.ext h, Matrix.mul_zero, Matrix.zero_mul] at hr
    simpa [E0] using congrArg (fun X ↦ X ⟨0, hD₀y⟩ ⟨0, hD₁y⟩) hr
  obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨β, l⟩, rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨⟨0, hD₀y⟩, ⟨0, hD₁y⟩, α, k, β, l, by simpa [B, E0, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.single_apply, Finset.sum_mul, ite_and] using hab⟩
/-- **Normality of `jointMixedMPO` from endpoint normality.** Source: GLM23, Section 5. -/
theorem isNormal_jointMixedMPO_of_isNormal {d₀ d₁ s χ₀ χ₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (hM : ∃ x y, 0 < M x y)
    (hT₀ : Kraus.IsNormal T₀) (hT₁ : Kraus.IsNormal T₁) (hret₀ : ∀ x y μ, V₀ x y μ * W₀ x y μ = 1)
    (hret₁ : ∀ x y μ, V₁ x y μ * W₁ x y μ = 1)
    (horth₀ : ∀ x y μ ν, μ ≠ ν → V₀ x y μ * W₀ x y ν = 0)
    (horth₁ : ∀ x y μ ν, μ ≠ ν → V₁ x y μ * W₁ x y ν = 0) :
    Kraus.IsNormal (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁) := by
  classical
  obtain ⟨L₀, hL₀, hI₀⟩ := hT₀; obtain ⟨L₁, hL₁, hI₁⟩ := hT₁; obtain ⟨x, y, hMxy⟩ := hM
  let L := max L₀ L₁; have hL : 0 < L := lt_of_lt_of_le hL₀ (le_max_left L₀ L₁)
  have hL₀' := Kraus.isNBlkInjective_of_le hL₀ hI₀ (le_max_left L₀ L₁)
  have hL₁' := Kraus.isNBlkInjective_of_le hL₁ hI₁ (le_max_right L₀ L₁)
  let T := jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁
  let E := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)
  have h00 (N : ℕ) (hN : 0 < N) (hIN : Kraus.IsNBlkInjective T₀ N) (a b) :=
    blockLeft_single_mem_wordSpan (T := T) finSumFinEquiv (fun p ↦ ⟨(E (.inl p.1), E (.inl p.2)), by
      ext i j; obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      cases i <;> cases j <;> simp [T, E, blockLeftLM, jointMixedMPOLetter]⟩) hN hIN a b
  have h11 (N : ℕ) (hN : 0 < N) (hIN : Kraus.IsNBlkInjective T₁ N) (a b) :
      Matrix.single (finSumFinEquiv (.inr a)) (finSumFinEquiv (.inr b)) 1 ∈ Kraus.wordSpan T N :=
    blockLeft_single_mem_wordSpan (T := T) ((Equiv.sumComm _ _).trans finSumFinEquiv) (fun p ↦
      ⟨(E (.inr (.inr (.inr p.1))), E (.inr (.inr (.inr p.2)))), by
        ext i j; obtain ⟨i, rfl⟩ := ((Equiv.sumComm _ _).trans finSumFinEquiv).surjective i
        obtain ⟨j, rfl⟩ := ((Equiv.sumComm _ _).trans finSumFinEquiv).surjective j
        cases i <;> cases j <;> simp [T, E, blockLeftLM, jointMixedMPOLetter]⟩) hN hIN a b
  have hsand (p) {a u v b} (hne : T p u v ≠ 0) (ha : Matrix.single a u 1 ∈ Kraus.wordSpan T L)
      (hb : Matrix.single v b 1 ∈ Kraus.wordSpan T L) :
      Matrix.single a b 1 ∈ Kraus.wordSpan T (L + 1 + L) := by
    have hm : Matrix.single a u 1 * T p * Matrix.single v b 1 ∈ Kraus.wordSpan T (L + 1 + L) := by
      rw [Kraus.wordSpan_add, Kraus.wordSpan_add]; exact Submodule.mul_mem_mul
        (Submodule.mul_mem_mul ha (Kraus.wordSpan_one T ▸ Submodule.subset_span ⟨p, rfl⟩)) hb
    simpa [Matrix.single_mul_mul_single, Matrix.smul_single, hne] using
      (Kraus.wordSpan T (L + 1 + L)).smul_mem (T p u v)⁻¹ hm
  obtain ⟨r₀, s₁, α₀, k₀, β₁, l₁, h₀₁⟩ := exists_jointCross_entry_ne_zero
    (hD₀ y) (hD₁ y) hMxy (hret₀ x y) (hret₁ x y) (horth₀ x y)
  obtain ⟨r₁, s₀, α₁, k₁, β₀, l₀, h₁₀⟩ := exists_jointCross_entry_ne_zero
    (hD₁ y) (hD₀ y) hMxy (hret₁ x y) (hret₀ x y) (horth₁ x y)
  refine ⟨L + 1 + L, by omega, Submodule.eq_top_of_forall_single_mem _ fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a; obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  rcases a with a | a <;> rcases b with b | b
  · exact h00 _ (by omega) (Kraus.isNBlkInjective_of_le hL hL₀' (by omega)) a b
  · exact hsand (E (.inr (.inl ⟨y, r₀, s₁⟩)), E (.inr (.inl ⟨x, k₀, l₁⟩)))
      (by simpa [T, E, jointMixedMPOLetter] using h₀₁) (h00 L hL hL₀' a α₀) (h11 L hL hL₁' β₁ b)
  · exact hsand (E (.inr (.inr (.inl ⟨y, r₁, s₀⟩))), E (.inr (.inr (.inl ⟨x, k₁, l₀⟩))))
      (by simpa [T, E, jointMixedMPOLetter] using h₁₀) (h11 L hL hL₁' a α₁) (h00 L hL hL₀' β₀ b)
  · exact h11 _ (by omega) (Kraus.isNBlkInjective_of_le hL hL₁' (by omega)) a b
private theorem blockLeft_offDiag_zero_of_isNormal {α : Type} {n₁ m₁ n₂ m₂ : ℕ}
    {P : Matrix (Fin n₂ ⊕ Fin m₂) (Fin n₁ ⊕ Fin m₁) ℂ}
    {Q : Matrix (Fin n₁ ⊕ Fin m₁) (Fin n₂ ⊕ Fin m₂) ℂ} {c : ℂ} (hc : c ≠ 0) (hQP : Q * P = 1)
    {A : MPTensor α (Fin n₁)} {B : MPTensor α (Fin n₂)} (hA : Kraus.IsNormal A)
    (hstep : ∀ i, blockLeftLM n₂ m₂ (B i) = c • (P * blockLeftLM n₁ m₁ (A i) * Q)) (β α') :
    P (.inr β) (.inl α') = 0 := by
  obtain ⟨L, hLpos, hInjL⟩ := hA; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLpos.ne'
  have hzero : ∀ {X}, X ∈ Kraus.wordSpan A (n + 1) →
      ∀ u, (P * blockLeftLM n₁ m₁ X * Q) (.inr β) u = 0 := fun hX ↦ by
    induction hX using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨w, rfl⟩ := hm; intro u
      rw [show P * blockLeftLM n₁ m₁ (Kraus.evalWord A (List.ofFn w)) * Q =
        (c⁻¹ • blockLeftLM n₂ m₂ (B (w 0))) *
          (P * blockLeftLM n₁ m₁ (Kraus.evalWord A (List.ofFn fun i ↦ w i.succ)) * Q) by
        rw [hstep (w 0), Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
          List.ofFn_succ, Kraus.evalWord_cons]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul, ← Matrix.mul_assoc (blockLeftLM n₁ m₁ _)]
        simp [blockLeftLM, Matrix.fromBlocks_multiply], Matrix.mul_apply, Fintype.sum_sum_type]
      simp [blockLeftLM]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => intro u; simp [Matrix.mul_add, Matrix.add_mul, h₁ u, h₂ u]
    | smul _ _ _ h₁ => intro u; simp [Matrix.mul_smul, Matrix.smul_mul, h₁ u]
  have hP : (P * blockLeftLM n₁ m₁ 1 * Q * P) (.inr β) (.inl α') = 0 := by
    rw [Matrix.mul_apply]
    exact Fintype.sum_eq_zero _ fun u ↦ by rw [hzero (hInjL.symm ▸ Submodule.mem_top) u, zero_mul]
  rw [Matrix.mul_assoc _ Q P, hQP, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_sum_type] at hP
  simpa [blockLeftLM, Matrix.one_apply] using hP
variable {r d₀ d₁ s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
  (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
/-- Reindexing the block diagonal of `jointMixedMPO`s equals `jointMixedMPO` of the block sums. -/
theorem reindex_blockDiagonal_jointMixedMPO :
    (fun ik ↦ Matrix.reindex (mixedBlockSumEquiv χ₀ χ₁) (mixedBlockSumEquiv χ₀ χ₁)
      (Matrix.blockDiagonal' fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
        ik)) = jointMixedMPO (MPOTensor.blockSum O₀) (MPOTensor.blockSum O₁)
        (jointBlockSumAnalysis VA₀) (jointBlockSumAnalysis VA₁)
        (jointBlockSumSynthesis WA₀) (jointBlockSumSynthesis WA₁) := by
  funext ⟨i, j⟩; obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
  obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j; ext x y
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x; obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective y
  rcases u with u | u <;> rcases v with v | v <;>
    obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective u <;>
    obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective v <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, mixedBlockSumEquiv_symm_inl,
      mixedBlockSumEquiv_symm_inr, jointMixedMPO_equivFin, Equiv.symm_apply_apply] <;>
    (by_cases hab : a = b
     · subst hab; rw [Matrix.blockDiagonal'_apply_eq]
       rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _
         <;> first | rfl | simp [jointMixedMPOLetter, MPOTensor.blockSum, jointBlockSum_cross_sum]
     · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
       rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _
         <;> first
           | rfl
           | simp [jointMixedMPOLetter, MPOTensor.blockSum, jointBlockSum_cross_sum, hab,
              Matrix.blockDiagonal'_apply_ne _ _ _ hab])
/-- **Left-endpoint separation criterion for `jointMixedMPO`.** -/
theorem blocksNotGaugePhaseEquiv_jointMixedMPO_of_left (hO₀ : ∀ a, Kraus.IsNormal (O₀ a))
    (hDistinct₀ : BlocksNotGaugePhaseEquiv O₀) : BlocksNotGaugePhaseEquiv
      (fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) := by
  classical
  intro a b hab hdim ⟨X, ζ, hζ, hX⟩
  let J c := jointMixedMPO (O₀ c) (O₁ c) (VA₀ c) (VA₁ c) (WA₀ c) (WA₁ c)
  let emb (i : Fin d₀) := Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁) (.inl i)
  let eB : Fin (χ₀ b) ⊕ Fin (χ₁ b) ≃ Fin (χ₀ b + χ₁ b) := finSumFinEquiv
  let eAB : Fin (χ₀ a) ⊕ Fin (χ₁ a) ≃ Fin (χ₀ b + χ₁ b) := finSumFinEquiv.trans (finCongr hdim)
  let Y := (X : Matrix _ _ ℂ).submatrix eB eAB
  let Z := ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ).submatrix eAB eB
  have hYZ : Y * Z = 1 := by rw [Matrix.submatrix_mul_equiv _ _ eB eAB eB, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.submatrix_one_equiv]
  have hZY : Z * Y = 1 := by rw [Matrix.submatrix_mul_equiv _ _ eAB eB eAB, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.submatrix_one_equiv]
  have hJ (c) (ij : Fin d₀ × Fin d₀) : (J c (emb ij.1, emb ij.2)).submatrix finSumFinEquiv
      finSumFinEquiv = blockLeftLM (χ₀ c) (χ₁ c) (O₀ c ij) := by
    ext u v; cases u <;> cases v <;> simp [J, emb, blockLeftLM, jointMixedMPOLetter]
  have h0_step (ij : Fin d₀ × Fin d₀) :
      blockLeftLM (χ₀ b) (χ₁ b) (O₀ b ij) = ζ • (Y * blockLeftLM (χ₀ a) (χ₁ a) (O₀ a ij) * Z) := by
    have h := congrArg (fun M ↦ M.submatrix eB eB) (hX (emb ij.1, emb ij.2))
    rw [cast_mpTensor_apply' hdim, hJ b ij] at h
    rw [h, ← show ((J a (emb ij.1, emb ij.2)).submatrix (finCongr hdim).symm
      (finCongr hdim).symm).submatrix eAB eAB = blockLeftLM (χ₀ a) (χ₁ a) (O₀ a ij) by
        rw [Matrix.submatrix_submatrix]; exact hJ a ij]
    dsimp only [Y, Z]; rw [Matrix.submatrix_mul_equiv _ _ eB eAB eAB,
      Matrix.submatrix_mul_equiv _ _ eB eAB eB]; rfl
  have hY10 := blockLeft_offDiag_zero_of_isNormal hζ hZY (hO₀ a) h0_step
  have hZ10 := blockLeft_offDiag_zero_of_isNormal (inv_ne_zero hζ) hYZ (hO₀ b) fun ij ↦ by
    rw [h0_step ij]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hζ,
      one_smul, Matrix.mul_assoc, hZY, Matrix.mul_one]
    rw [← Matrix.mul_assoc Z Y, hZY, Matrix.one_mul]
  let Y₀ : Matrix (Fin (χ₀ b)) (Fin (χ₀ a)) ℂ := fun i j ↦ Y (.inl i) (.inl j)
  let Z₀ : Matrix (Fin (χ₀ a)) (Fin (χ₀ b)) ℂ := fun i j ↦ Z (.inl i) (.inl j)
  have hYZ₀ : Y₀ * Z₀ = 1 := by ext i j; rw [Matrix.mul_apply]; simpa [Y₀, Z₀, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.one_apply, hZ10] using congrArg (fun M ↦ M (.inl i) (.inl j)) hYZ
  have hZY₀ : Z₀ * Y₀ = 1 := by ext i j; rw [Matrix.mul_apply]; simpa [Y₀, Z₀, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.one_apply, hY10] using congrArg (fun M ↦ M (.inl i) (.inl j)) hZY
  have hχ₀ : χ₀ a = χ₀ b := Nat.cast_injective (R := ℂ) <| by
    have ht := Matrix.trace_mul_comm Z₀ Y₀; rw [hZY₀, hYZ₀] at ht; simpa [Matrix.trace] using ht
  let e0 := (finCongr hχ₀).symm
  refine hDistinct₀ a b hab hχ₀ ⟨⟨Y₀.submatrix (Equiv.refl _) e0, Z₀.submatrix e0 (Equiv.refl _),
    by rw [Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) e0 (Equiv.refl _), hYZ₀]; rfl,
    by rw [Matrix.submatrix_mul_equiv _ _ e0 (Equiv.refl _) e0, hZY₀, Matrix.submatrix_one_equiv]⟩,
    ζ, hζ, fun ij ↦ ?_⟩
  rw [cast_mpTensor_apply' hχ₀]
  change O₀ b ij = ζ • (Y₀.submatrix (Equiv.refl _) e0 * (O₀ a ij).submatrix e0 e0 *
    Z₀.submatrix e0 (Equiv.refl _))
  rw [Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) e0 e0,
    Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) e0 (Equiv.refl _)]
  ext i j; simp only [Matrix.smul_apply, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.mul_apply]
  simpa [blockLeftLM, Y₀, Z₀, Matrix.mul_apply, Fintype.sum_sum_type] using
    congrArg (fun M ↦ M (.inl i) (.inl j)) (h0_step ij)
/-- **Automatic finite-length simultaneous spanning for multi-block `jointMixedMPO`.** -/
theorem exists_positive_wordTupleSpanTop_jointMixedMPO (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hM : ∀ a, ∃ x y, 0 < M a x y) (hDim₀ : ∀ a, 0 < χ₀ a) (hO₀ : ∀ a, Kraus.IsNormal (O₀ a))
    (hO₁ : ∀ a, Kraus.IsNormal (O₁ a)) (hret₀ : ∀ a x y μ, VA₀ a x y μ * WA₀ a x y μ = 1)
    (hret₁ : ∀ a x y μ, VA₁ a x y μ * WA₁ a x y μ = 1)
    (horth₀ : ∀ a x y μ ν, μ ≠ ν → VA₀ a x y μ * WA₀ a x y ν = 0)
    (horth₁ : ∀ a x y μ ν, μ ≠ ν → VA₁ a x y μ * WA₁ a x y ν = 0)
    (hDistinct : BlocksNotGaugePhaseEquiv
      (fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))) : ∃ L : ℕ, 0 < L ∧
      WordTupleSpanTop (fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) L := by
  have hDim (a) : 0 < χ₀ a + χ₁ a := Nat.add_pos_left (hDim₀ a) _
  choose scale hscale hNormal using fun a ↦ show ∃ ζ : ℂ, ζ ≠ 0 ∧ IsNormalTensor
      (ζ • jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) from by
    have : NeZero (χ₀ a + χ₁ a) := ⟨(hDim a).ne'⟩
    obtain ⟨B, ζ, hζ, hG, -, -, hB⟩ := MPSTensor.exists_leftCanonical_normalTensor_scale_of_isNormal
      (isNormal_jointMixedMPO_of_isNormal (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
        hD₀ hD₁ (hM a) (hO₀ a) (hO₁ a) (hret₀ a) (hret₁ a) (horth₀ a) (horth₁ a))
    exact ⟨ζ, hζ, IsNormalTensor.of_gaugeEquiv hB hG⟩
  obtain ⟨L, hL, hSpan⟩ := MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal hNormal hDim
    (fun j k hjk hdim hGPE ↦ hDistinct j k hjk hdim
      (MPSTensor.gaugePhaseEquiv_of_smul_smul_cast hdim (hscale j) (hscale k) hGPE))
  exact ⟨L, hL, MPSTensor.wordTupleSpanTop_of_smul hscale hSpan⟩
end JointMixedNormalityAndSpan
section JointChainCompatibility
variable {d₀ d₁ s χ₀ χ₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {M : Fin s → Fin s → ℕ}
/-- Left endpoint sector (`false` = endpoint 0, `true` = endpoint 1) on `JointMixedPhysical`. -/
def jointPhysLeftSide : JointMixedPhysical d₀ d₁ D₀ D₁ → Bool
  | .inl _ | .inr (.inl _) => false | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => true
/-- Right endpoint sector (`false` = endpoint 0, `true` = endpoint 1) on `JointMixedPhysical`. -/
def jointPhysRightSide : JointMixedPhysical d₀ d₁ D₀ D₁ → Bool
  | .inl _ | .inr (.inr (.inl _)) => false | .inr (.inl _) | .inr (.inr (.inr _)) => true
/-- Adjacent-site sector matching along a configuration on `JointMixedPhysical d₀ d₁ D₀ D₁`. -/
def IsJointChainCompatible (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) {L : ℕ}
    (u : Fin L → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) : Prop :=
  ∀ t : Fin (L - 1), jointPhysRightSide ((Fintype.equivFin _).symm (u ⟨t.val, by omega⟩)) =
    jointPhysLeftSide ((Fintype.equivFin _).symm (u ⟨t.val + 1, by omega⟩))
instance instDecidableIsJointChainCompatible (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) {L : ℕ}
    (u : Fin L → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    Decidable (IsJointChainCompatible d₀ d₁ D₀ D₁ u) := Fintype.decidableForallFintype
/-- Map a Boolean sector indicator to its `Fin (χ₀ + χ₁)` coordinate on a unit block. -/
def jointUnitSideBond (hχ₀ : χ₀ = 1) (hχ₁ : χ₁ = 1) (b : Bool) : Fin (χ₀ + χ₁) :=
  finSumFinEquiv (if b then .inr ⟨0, hχ₁ ▸ Nat.zero_lt_one⟩ else .inl ⟨0, hχ₀ ▸ Nat.zero_lt_one⟩)
private theorem unitBlock_cross_sum
    {W : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ}
    {V : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ}
    (hM : ∀ x y, M x y = if x = y then 1 else 0)
    (hW : ∀ x μ α k r', W x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hV : ∀ x μ r' k α, V x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (x y r' s' k l α β) : (∑ μ : Fin (M x y), W x y μ (finProdFinEquiv (α, k)) r' *
      V x y μ s' (finProdFinEquiv (β, l))) =
      if (⟨y, r', s'⟩ : (z : Fin s) × Fin (D₀ z) × Fin (D₁ z)) = ⟨x, k, l⟩ then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy; rw [← (finCongr (show M x x = 1 by simp [hM])).symm.sum_comp, Fin.sum_univ_one,
      hW, hV]; split_ifs <;> simp_all
  · rw [← (finCongr (show M x y = 0 by simp [hM, hxy])).symm.sum_comp, Fin.sum_univ_zero]
    simp [Ne.symm hxy]
private theorem evalWord_eq_zero_of_side {α : Type*} {n₀ n₁ : ℕ}
    (K : α → Matrix (Fin (n₀ + n₁)) (Fin (n₀ + n₁)) ℂ) :
    ∀ {n} (u : Fin (n + 1) → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (w : Fin (n + 1) → α),
      (∀ t x y, K (w t) x y ≠ 0 →
        (finSumFinEquiv.symm x).isRight = jointPhysLeftSide ((Fintype.equivFin _).symm (u t)) ∧
        (finSumFinEquiv.symm y).isRight = jointPhysRightSide ((Fintype.equivFin _).symm (u t))) →
      ¬ IsJointChainCompatible d₀ d₁ D₀ D₁ u → Kraus.evalWord K (List.ofFn w) = 0
  | 0, _, _, _, hu => (hu fun t ↦ t.elim0).elim
  | _ + 1, u, w, hK, hu => by
    rw [List.ofFn_succ, Kraus.evalWord_cons]
    by_cases h1 : IsJointChainCompatible d₀ d₁ D₀ D₁ (fun i ↦ u i.succ)
    · have hne : jointPhysRightSide ((Fintype.equivFin _).symm (u 0)) ≠
          jointPhysLeftSide ((Fintype.equivFin _).symm (u (Fin.succ 0))) := fun he ↦
        hu fun ⟨t, _⟩ ↦ by cases t with | zero => exact he | succ t => exact h1 ⟨t, by omega⟩
      rw [List.ofFn_succ, Kraus.evalWord_cons, ← Matrix.mul_assoc, show K (w 0) * K (w (Fin.succ 0))
        = 0 from Matrix.ext fun x y ↦ Fintype.sum_eq_zero _ fun z ↦ by_contra fun h ↦ hne
          ((hK 0 x z (left_ne_zero_of_mul h)).2.symm.trans
            (hK (Fin.succ 0) z y (right_ne_zero_of_mul h)).1), Matrix.zero_mul]
    · rw [evalWord_eq_zero_of_side K (fun i ↦ u i.succ) (fun i ↦ w i.succ) (fun t ↦ hK t.succ) h1,
        Matrix.mul_zero]
end JointChainCompatibility
/-- Base multi-block (`s ≥ 1`) fusion, action, `actionLMatrix`, unit-block, and normality data. -/
structure JointMixedFusionBase (r s d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) where
  A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)
  A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)
  hSpan₀ : WordTupleSpanTop A₀ 1
  hSpan₁ : WordTupleSpanTop A₁ 1
  hD₀ : ∀ x, 0 < D₀ x
  hD₁ : ∀ x, 0 < D₁ x
  χ₀ : Fin r → ℕ
  χ₁ : Fin r → ℕ
  hDim₀ : ∀ a, 0 < χ₀ a
  O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)
  O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)
  hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)
  hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a)
  N : Fin r → Fin r → Fin r → ℕ
  M : Fin r → Fin s → Fin s → ℕ
  hM_pos : ∀ a, ∃ x y, 0 < M a x y
  VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ
  WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ
  VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ
  WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ
  VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ
  WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ
  VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ
  WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ
  hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
    (fun q : Σ c, Fin (N a b c) ↦ O₀ q.1) (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2)
  hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
    (fun q : Σ c, Fin (N a b c) ↦ O₁ q.1) (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2)
  hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
    (fun q : Σ y, Fin (M a x y) ↦ A₀ q.1) (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2)
  hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
    (fun q : Σ y, Fin (M a x y) ↦ A₁ q.1) (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2)
  hL : ∀ a b x y, actionLMatrix WF₀ VA₀ WA₀ a b x y = actionLMatrix WF₁ VA₁ WA₁ a b x y
  dual : Fin r → Fin r
  unit : Fin r
  hχ₀_unit : χ₀ unit = 1
  hχ₁_unit : χ₁ unit = 1
  hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0
  hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0
  hM_unit : ∀ x y : Fin s, M unit x y = if x = y then 1 else 0
  hVA₀_unit : ∀ x μ r' k α, VA₀ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₀_unit : ∀ x μ α k r', WA₀ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hVA₁_unit : ∀ x μ r' k α, VA₁ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₁_unit : ∀ x μ α k r', WA₁ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hDistinct : BlocksNotGaugePhaseEquiv
    (fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
section WeightedJointMixedMPO
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}

private abbrev jDim (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) := jointMixedPhysicalDim d₀ d₁ D₀ D₁

private abbrev unwMPO (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (a : Fin r) :=
  jointMixedMPO (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a) (B.WA₀ a) (B.WA₁ a)

/-- Diagonally rescaled multi-block common MPO on `JointMixedPhysical` with positive block weights
`w : Fin s → ℝ`. Reduces to `jointMixedMPO` when `w ≡ 1`. Source: GLM23, §5. -/
def weightedJointMixedMPO (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) (a : Fin r) :
    MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (B.χ₀ a + B.χ₁ a) :=
  fun pq ↦ jointWeightScale w pq.1 pq.2 • unwMPO B a pq

/-- For constant unit weights `w ≡ 1`, `weightedJointMixedMPO` equals `jointMixedMPO`. -/
@[simp] theorem weightedJointMixedMPO_one (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (a : Fin r) :
    weightedJointMixedMPO B (fun _ ↦ 1) a =
      jointMixedMPO (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a) (B.WA₀ a) (B.WA₁ a) := by
  funext ⟨p, q⟩; simp [weightedJointMixedMPO, unwMPO]

private theorem weightedJointMixedMPO_blockOp {L : ℕ} (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁)
    (w : Fin s → ℝ) (a : Fin r) (u v : Fin L → Fin (jDim d₀ d₁ D₀ D₁)) :
    (weightedJointMixedMPO B w a).blockOp L (u, v) =
      (∏ t : Fin L, jointWeightScale w (u t) (v t)) • (unwMPO B a).blockOp L (u, v) := by
  induction L with
  | zero => simp [blockOp_apply, Fin.prod_univ_zero]
  | succ L ih =>
    rw [blockOp_succ_apply, blockOp_succ_apply, Fin.prod_univ_succ, weightedJointMixedMPO,
      ih (u ∘ Fin.succ) (v ∘ Fin.succ), Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl

private theorem span_top_of_nonzero_rescaling {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    {f g : ι → E} {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) (hfg : ∀ i, f i = c i • g i)
    (hg : Submodule.span ℂ (Set.range g) = ⊤) : Submodule.span ℂ (Set.range f) = ⊤ :=
  top_unique fun _ _ ↦ Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    have h := (Submodule.span ℂ (Set.range f)).smul_mem (c i)⁻¹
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
  intro a b hab hdim ⟨X, ζ, hζ, hX⟩
  let P := Fin (jDim d₀ d₁ D₀ D₁) × Fin (jDim d₀ d₁ D₀ D₁)
  have gen {n m : ℕ} (h : n = m) (c : P → ℂ) (T : MPTensor P (Fin n)) (i : P) :
      cast (congr_arg (fun k ↦ MPTensor P (Fin k)) h) (fun j ↦ c j • T j) i =
        c i • cast (congr_arg (fun k ↦ MPTensor P (Fin k)) h) T i := by subst h; rfl
  refine B.hDistinct a b hab hdim ⟨X, ζ, hζ, fun ⟨p, q⟩ ↦ ?_⟩
  have h := hX (p, q)
  rw [weightedJointMixedMPO, show cast (congr_arg (fun k ↦ MPTensor P (Fin k)) hdim)
      (weightedJointMixedMPO B w a) (p, q) = _ from gen hdim (fun pq : P ↦
      jointWeightScale w pq.1 pq.2) (unwMPO B a) (p, q), Matrix.mul_smul, Matrix.smul_mul,
    smul_comm ζ] at h
  exact smul_right_injective _ (jointWeightScale_ne_zero hw p q) h

/-- Simultaneous finite-length word spanning of `weightedJointMixedMPO B w`. -/
theorem exists_positive_wordTupleSpanTop_weightedJointMixedMPO
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop (weightedJointMixedMPO B w) L := by
  obtain ⟨L, hL, hS⟩ := exists_positive_wordTupleSpanTop_jointMixedMPO B.O₀ B.O₁ B.VA₀ B.VA₁
    B.WA₀ B.WA₁ B.hD₀ B.hD₁ B.hM_pos B.hDim₀ B.hNorm₀ B.hNorm₁
    (fun a x y μ ↦ (B.hA₀ a x).retract ⟨y, μ⟩) (fun a x y μ ↦ (B.hA₁ a x).retract ⟨y, μ⟩)
    (fun a x y μ ν h ↦ (B.hA₀ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (by simpa using h))
    (fun a x y μ ν h ↦ (B.hA₁ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (by simpa using h)) B.hDistinct
  exact ⟨L, hL, span_top_of_nonzero_rescaling (fun _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      jointWeightScale_ne_zero hw _ _) (fun f ↦ funext fun a ↦
      weightedJointMixedMPO_blockOp B w a (fun t ↦ (f t).1) (fun t ↦ (f t).2)) hS⟩

/-- Weighted gauge-covariant physical-adjoint similarity for `weightedJointMixedMPO B w`. -/
theorem physicalAdjointTensor_weightedJointMixedMPO_of_gauge
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) (a : Fin r)
    (g : DualBlockEndpointGaugeData w (B.O₀ a) (B.O₀ (B.dual a)) (B.O₁ a)
      (B.O₁ (B.dual a)) (B.VA₀ a) (B.VA₀ (B.dual a)) (B.VA₁ a) (B.VA₁ (B.dual a))
      (B.WA₀ a) (B.WA₀ (B.dual a)) (B.WA₁ a) (B.WA₁ (B.dual a))) (i j) :
    physicalAdjointTensor (weightedJointMixedMPO B w a) (i, j) =
      mixedEndpointBondGauge g.G₀ g.G₁ g.c * weightedJointMixedMPO B w (B.dual a) (i, j) *
        mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ :=
  physicalAdjointTensor_weighted_jointMixedMPO_of_gauge hw g i j

/-- Boundary transport of the physical adjoint of `weightedJointMixedMPO B w a` at every chain
length `N : ℕ` under `DualBlockEndpointGaugeData w`. Source: GLM23, Section 5. -/
theorem conjTranspose_mpoWithBoundary_weightedJointMixedMPO_of_gauge
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) (a : Fin r)
    (g : DualBlockEndpointGaugeData w (B.O₀ a) (B.O₀ (B.dual a)) (B.O₁ a)
      (B.O₁ (B.dual a)) (B.VA₀ a) (B.VA₀ (B.dual a)) (B.VA₁ a) (B.VA₁ (B.dual a))
      (B.WA₀ a) (B.WA₀ (B.dual a)) (B.WA₁ a) (B.WA₁ (B.dual a)))
    (X : Matrix (Fin (B.χ₀ a + B.χ₁ a)) (Fin (B.χ₀ a + B.χ₁ a)) ℂ) (N : ℕ) :
    (mpoWithBoundary (weightedJointMixedMPO B w a) X N)ᴴ =
      mpoWithBoundary (weightedJointMixedMPO B w (B.dual a))
        (mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ * X.map (starRingEnd ℂ) *
          mixedEndpointBondGauge g.G₀ g.G₁ g.c) N :=
  conjTranspose_mpoWithBoundary_weighted_jointMixedMPO_of_gauge hw g X N

end WeightedJointMixedMPO

/-- Unified multi-block (`s ≥ 1`) fusion, unit-block, positive block-weight, and dual-gauge data
for `weightedJointMixedMPO`. Specializes to unweighted `jointMixedMPO` at `w = fun _ ↦ 1`
(see `JointMixedFusionData.ofUnweighted`). Source: GLM23, Section 5. -/
structure JointMixedFusionData (r s d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) extends
    JointMixedFusionBase r s d₀ d₁ D₀ D₁ where
  w : Fin s → ℝ
  hw : ∀ x, 0 < w x
  dualGauge : ∀ a, DualBlockEndpointGaugeData w (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
    (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a)) (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))
namespace JointMixedFusionData
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
/-- Construct unit-weight `JointMixedFusionData` (`w = fun _ ↦ 1`) from unweighted dual gauge. -/
def ofUnweighted (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁)
    (dualGauge : ∀ a, DualBlockEndpointGaugeData (fun _ ↦ 1) (B.O₀ a) (B.O₀ (B.dual a))
      (B.O₁ a) (B.O₁ (B.dual a)) (B.VA₀ a) (B.VA₀ (B.dual a)) (B.VA₁ a) (B.VA₁ (B.dual a))
      (B.WA₀ a) (B.WA₀ (B.dual a)) (B.WA₁ a) (B.WA₁ (B.dual a))) :
    JointMixedFusionData r s d₀ d₁ D₀ D₁ where
  toJointMixedFusionBase := B
  w := fun _ ↦ 1
  hw := fun _ ↦ zero_lt_one
  dualGauge := dualGauge
/-- Construct `JointMixedFusionData` from `JointMixedFusionBase` and shared left-invertible
multiplicity Gram matrices `R a y x`, weakening `JointMixedFusionData.ofBlockActionLMatrix`
beyond scalar proportional-to-adjoint action maps. Source: GLM23, Section 5. -/
def ofBlockActionLMatrixGram (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {lam₀ lam₁ : ℂ}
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
  ofUnweighted B fun a ↦ dualBlockEndpointGaugeData_of_blockActionLMatrix_gram B.hD₀ B.hD₁ hlam₀
    hlam₁ hGram₀ hGram₁ B.WF₀ B.WF₁ B.VA₀ B.WA₀ B.VA₁ B.WA₁ a (B.dual a) B.unit B.hχ₀_unit
    B.hχ₁_unit m_e (k_e a) (B.hA₀ a) (B.hA₀ (B.dual a)) (B.hA₁ a) (B.hA₁ (B.dual a))
    (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a) (hDimEq₀ (B.dual a))
    (hDimEq₁ (B.dual a)) (hρ₀ a) (hκ₀ a) (hρ₁ a) (hκ₁ a) one_ne_zero (R a) (RL a) (hRL a)
    (hGramRel₀ a) (hGramRel₁ a) (fun x ↦ B.hWA₀_unit x (m_e x)) (fun x ↦ B.hWA₁_unit x (m_e x))
    (hCap₀ a) (hCap₁ a) (fun y x μ ν ↦ by simpa only [one_mul]
      using (congrFun (congrFun (B.hL a (B.dual a) x x) ⟨y, μ, ν⟩) ⟨B.unit, m_e x, k_e a⟩).symm)

/-- Construct `JointMixedFusionData` from unit-channel `actionLMatrix` alignment. Source: GLM23. -/
def ofBlockActionLMatrix (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {lam₀ lam₁ : ℂ}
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
    (hIso₀ : ∀ a y x μ r' β l, B.VA₀ a y x μ r' (finProdFinEquiv (β, l)) =
      ρ₀ a * star (B.WA₀ a y x μ (finProdFinEquiv (β, l)) r'))
    (hIso₁ : ∀ a y x μ r' β l, B.VA₁ a y x μ r' (finProdFinEquiv (β, l)) =
      ρ₁ a * star (B.WA₁ a y x μ (finProdFinEquiv (β, l)) r'))
    (hCap₀ : ∀ a β β' w,
      B.WF₀ a (B.dual a) B.unit (k_e a) (finProdFinEquiv (β, β')) w = κ₀ a * H₀ a β' β)
    (hCap₁ : ∀ a β β' w,
      B.WF₁ a (B.dual a) B.unit (k_e a) (finProdFinEquiv (β, β')) w = κ₁ a * H₁ a β' β) :
    JointMixedFusionData r s d₀ d₁ D₀ D₁ :=
  ofBlockActionLMatrixGram B hlam₀ hlam₁ hGram₀ hGram₁ k_e hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hDimEq₀
    hDimEq₁ hρ₀ hκ₀ hρ₁ hκ₁ (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ Matrix.one_mul 1)
    (fun a y x μ r' β l ↦ by simp [Matrix.smul_apply, Matrix.one_apply, hIso₀ a y x μ r' β l])
    (fun a y x μ r' β l ↦ by simp [Matrix.smul_apply, Matrix.one_apply, hIso₁ a y x μ r' β l])
    hCap₀ hCap₁
variable (D : JointMixedFusionData r s d₀ d₁ D₀ D₁)
/-- Common operator tensor for label `a : Fin r` on `JointMixedPhysical d₀ d₁ D₀ D₁`. -/
def jointMPO (a : Fin r) : MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D.χ₀ a + D.χ₁ a) :=
  weightedJointMixedMPO D.toJointMixedFusionBase D.w a
/-- Underlying unweighted common operator tensor for label `a : Fin r`. -/
def unweightedMPO (a : Fin r) : MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D.χ₀ a + D.χ₁ a) :=
  jointMixedMPO (D.O₀ a) (D.O₁ a) (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)
/-- For constant unit weights `D.w = fun _ ↦ 1`, `D.jointMPO a` equals `D.unweightedMPO a`. -/
@[simp] theorem jointMPO_eq_unweightedMPO_of_one (hw1 : D.w = fun _ ↦ 1) (a : Fin r) :
    D.jointMPO a = D.unweightedMPO a := by
  simp [jointMPO, unweightedMPO, hw1]
private abbrev fusV (a b c) (μ) := mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ)
private abbrev fusW (a b c) (μ) := mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ)
/-- Exact fusion decomposition of `D.jointMPO`. -/
theorem jointMPO_fusion (a b : Fin r) :
    IsBiorthogonalDecomposition (mulTensor (D.jointMPO a) (D.jointMPO b))
      (fun q : Σ c, Fin (D.N a b c) ↦ D.jointMPO q.1)
      (fun q ↦ D.fusV a b q.1 q.2) (fun q ↦ D.fusW a b q.1 q.2) :=
  isBiorthogonalDecomposition_weightedJointMixedMPO_fusion D.toJointMixedFusionBase D.hw a b
/-- Existence of a positive common simultaneous word-spanning length for `D.jointMPO`. -/
theorem exists_positive_wordTupleSpanTop : ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop D.jointMPO L :=
  exists_positive_wordTupleSpanTop_weightedJointMixedMPO D.toJointMixedFusionBase D.hw
/-- Chosen positive simultaneous word-spanning length of `D.jointMPO`. -/
def spanLength : ℕ := D.exists_positive_wordTupleSpanTop.choose
theorem spanLength_pos : 0 < D.spanLength := D.exists_positive_wordTupleSpanTop.choose_spec.1
theorem wordTupleSpanTop : WordTupleSpanTop D.jointMPO D.spanLength :=
  D.exists_positive_wordTupleSpanTop.choose_spec.2
/-- Length-`D.spanLength` blocked complete zipper fusion family of `D.jointMPO`. -/
@[reducible] def blockedFusionFamily : CompleteZipperFusionFamily (Fin r)
    (Fin D.spanLength → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :=
  CompleteZipperFusionFamily.ofWordSpan D.spanLength_pos (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _)
    D.fusV D.fusW D.jointMPO_fusion D.wordTupleSpanTop
/-- Boundary counit witness supported on `D.unit` as the `2 × 2` all-ones matrix. -/
def counitWitness : D.blockedFusionFamily.BoundarySpace :=
  fun c ↦ if c = D.unit then Matrix.of (fun _ _ ↦ (1 : ℂ)) else 0
/-- Any positive-length `blockOp` word of `D.jointMPO a` vanishes if ket or bra is incompatible. -/
theorem jointMPO_blockOp_eq_zero_of_not_compatible (a : Fin r) {L : ℕ} (hL : 0 < L)
    {u v : Fin L → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)}
    (huv : ¬ IsJointChainCompatible d₀ d₁ D₀ D₁ u ∨ ¬ IsJointChainCompatible d₀ d₁ D₀ D₁ v) :
    (D.jointMPO a).blockOp L (u, v) = 0 := by
  let S := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm
  have h1 {i j x y} (h : D.jointMPO a (i, j) x y ≠ 0) : ((finSumFinEquiv.symm x).isRight =
      jointPhysLeftSide (S i) ∧ (finSumFinEquiv.symm y).isRight = jointPhysRightSide (S i)) ∧
      ((finSumFinEquiv.symm x).isRight = jointPhysLeftSide (S j) ∧
       (finSumFinEquiv.symm y).isRight = jointPhysRightSide (S j)) := by
    obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
    obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
    simp only [S, jointMPO, weightedJointMixedMPO, unwMPO, jointMixedMPO_equivFin,
      Matrix.smul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, smul_eq_mul] at h ⊢
    have h0 := right_ne_zero_of_mul h
    rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
      rcases x with _ | _ <;> rcases y with _ | _ <;>
      first | exact (h0 rfl).elim | exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'; rw [blockOp_apply]
  exact huv.elim (evalWord_eq_zero_of_side (D.jointMPO a) u _ fun _ _ _ h ↦ (h1 h).1)
    (evalWord_eq_zero_of_side (D.jointMPO a) v _ fun _ _ _ h ↦ (h1 h).2)
/-- On `D.unit`, every single-site letter equals `δ_{i,j} E_{left(i), right(i)}`. -/
theorem jointMPO_unit_apply (i j : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    D.jointMPO D.unit (i, j) = if i = j then Matrix.single
      (jointUnitSideBond D.hχ₀_unit D.hχ₁_unit (jointPhysLeftSide ((Fintype.equivFin _).symm i)))
      (jointUnitSideBond D.hχ₀_unit D.hχ₁_unit (jointPhysRightSide ((Fintype.equivFin _).symm i))) 1
      else 0 := by
  have hunw : D.unweightedMPO D.unit (i, j) = if i = j then Matrix.single
      (jointUnitSideBond D.hχ₀_unit D.hχ₁_unit (jointPhysLeftSide ((Fintype.equivFin _).symm i)))
      (jointUnitSideBond D.hχ₀_unit D.hχ₁_unit (jointPhysRightSide ((Fintype.equivFin _).symm i))) 1
      else 0 := by
    obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
    obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j; ext a b
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a; obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    have h0 (x : Fin (D.χ₀ D.unit)) : x = ⟨0, D.hχ₀_unit ▸ Nat.zero_lt_one⟩ :=
      Fin.ext (by have := D.hχ₀_unit; omega)
    have h1 (x : Fin (D.χ₁ D.unit)) : x = ⟨0, D.hχ₁_unit ▸ Nat.zero_lt_one⟩ :=
      Fin.ext (by have := D.hχ₁_unit; omega)
    simp only [unweightedMPO, jointMixedMPO_equivFin, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    by_cases hpq : jointSector p ≠ jointSector q
    · rw [jointMixedMPOLetter_eq_zero_of_sector_ne _ _ _ _ _ _ hpq,
        ite_eq_right fun h ↦ hpq (congrArg _ h)]; rfl
    rcases p with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
      rcases q with _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;>
      first
      | exact (hpq fun h ↦ JointSector.noConfusion h).elim
      | rcases a with a | a <;> rcases b with b | b <;>
      simp only [jointMixedMPOLetter, jointPhysLeftSide, jointPhysRightSide, jointUnitSideBond,
        unitBlock_cross_sum D.hM_unit D.hWA₀_unit D.hVA₁_unit,
        unitBlock_cross_sum D.hM_unit D.hWA₁_unit D.hVA₀_unit, D.hO₀_unit, D.hO₁_unit, h0, h1,
        Matrix.ite_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.single_apply,
        Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Bool.false_eq_true,
        ↓reduceIte, and_false, false_and, and_self]
    all_goals split_ifs <;> simp_all
  change jointWeightScale D.w i j • D.unweightedMPO D.unit (i, j) = _
  rw [hunw]; by_cases hij : i = j
  · subst hij
    simp [jointWeightScale, div_self (jointPhysWeight_pos D.hw _).ne']
  · simp [hij]
/-- On `D.unit`, length-`(k + 1)` `blockOp` is `E_{left, right}` on compatible `u = v`, else `0`. -/
theorem jointMPO_unit_blockOp_succ (k : ℕ)
    (u v : Fin (k + 1) → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    (D.jointMPO D.unit).blockOp (k + 1) (u, v) =
      if u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u then Matrix.single
        (jointUnitSideBond D.hχ₀_unit D.hχ₁_unit
          (jointPhysLeftSide ((Fintype.equivFin _).symm (u 0))))
        (jointUnitSideBond D.hχ₀_unit D.hχ₁_unit
          (jointPhysRightSide ((Fintype.equivFin _).symm (u (Fin.last k))))) 1 else 0 := by
  induction k with
  | zero =>
    rw [blockOp_one, D.jointMPO_unit_apply]
    simp only [show IsJointChainCompatible d₀ d₁ D₀ D₁ u from fun t ↦ t.elim0, and_true,
      show u 0 = v 0 ↔ u = v from ⟨fun h ↦ funext fun i ↦ Fin.eq_zero i ▸ h, (congrFun · 0)⟩]; rfl
  | succ k ih =>
    rw [blockOp_succ_apply, D.jointMPO_unit_apply, ih (u ∘ Fin.succ) (v ∘ Fin.succ)]
    let S := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm
    have hc : IsJointChainCompatible d₀ d₁ D₀ D₁ u ↔
        (jointPhysRightSide (S (u 0)) = jointPhysLeftSide (S (u (Fin.succ 0))) ∧
          IsJointChainCompatible d₀ d₁ D₀ D₁ (u ∘ Fin.succ)) :=
      ⟨fun h ↦ ⟨h ⟨0, by omega⟩, fun ⟨t, _⟩ ↦ h ⟨t + 1, by omega⟩⟩,
       fun ⟨h0, ht⟩ ⟨t, _⟩ ↦ by cases t with | zero => exact h0 | succ t => exact ht ⟨t, by omega⟩⟩
    have h0 : u = v ↔ u 0 = v 0 ∧ u ∘ Fin.succ = v ∘ Fin.succ :=
      ⟨(· ▸ ⟨rfl, rfl⟩), fun ⟨a, b⟩ ↦ funext (Fin.cases a (congrFun b))⟩
    by_cases h3 : u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u
    · obtain ⟨rfl, hu⟩ := h3; dsimp only [S] at hc
      simp only [hu, (hc.1 hu).2, ↓reduceIte, and_self, Function.comp_apply, Fin.succ_last,
        (hc.1 hu).1, Matrix.single_mul_single_same, one_mul]
    · simp only [h3, ↓reduceIte]; split_ifs with h1 h2
      · exact Matrix.single_mul_single_of_ne _ _ _ _ (fun e ↦ h3 ⟨h0.2 ⟨h1, h2.1⟩, hc.2 ⟨by
          have e' := finSumFinEquiv.injective e
          simp only [Function.comp_apply, Fin.succ_zero_eq_one] at e'
          cases hR : jointPhysRightSide (S (u 0)) <;>
            cases hL : jointPhysLeftSide (S (u (Fin.succ 0))) <;>
            simp [S, hR, Fin.succ_zero_eq_one] at hL e' ⊢ <;> simp [hL] at e', h2.2⟩⟩) _
      all_goals simp
/-- Unit-block word evaluation on `D.jointMPO`: diagonal matrix unit on compatible words. -/
theorem jointMPO_unit_blockOp {L : ℕ} (hL : 0 < L)
    (u v : Fin L → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    (D.jointMPO D.unit).blockOp L (u, v) =
      if u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u then Matrix.single
        (jointUnitSideBond D.hχ₀_unit D.hχ₁_unit
          (jointPhysLeftSide ((Fintype.equivFin _).symm (u ⟨0, hL⟩))))
        (jointUnitSideBond D.hχ₀_unit D.hχ₁_unit (jointPhysRightSide
          ((Fintype.equivFin _).symm (u ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)))) 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  exact D.jointMPO_unit_blockOp_succ k u v
/-- Trace pairing with `D.counitWitness` on any positive-length `blockOp` word. -/
theorem counitWitness_blockOp {n : ℕ} (hn : 0 < n)
    (u v : Fin n → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    D.blockedFusionFamily.tracePairing D.counitWitness (fun c ↦ (D.jointMPO c).blockOp n (u, v)) =
      if u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [CompleteZipperFusionFamily.tracePairing_apply,
    Fintype.sum_eq_single D.unit fun _ h ↦ by simp [counitWitness, h]]
  simp only [counitWitness, ↓reduceIte, D.jointMPO_unit_blockOp_succ k u v]
  split_ifs <;> simp [Matrix.trace_mul_single]
private theorem tracePairing_letter {u v} :
    D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u v) =
      if u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u then 1 else 0 :=
  D.counitWitness_blockOp D.spanLength_pos u v
/-- Generalized left word-counit contraction on `D.blockedFusionFamily`. -/
theorem counitWitness_word_left (u v : Fin D.spanLength → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    (∑ w, D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u w) •
        D.blockedFusionFamily.letter w v) = D.blockedFusionFamily.letter u v := by
  simp_rw [D.tracePairing_letter]; rw [Fintype.sum_eq_single u fun _ h ↦ by simp [Ne.symm h]]
  by_cases hu : IsJointChainCompatible d₀ d₁ D₀ D₁ u; · simp [hu]
  simp only [hu, and_false, ↓reduceIte, zero_smul]; exact funext fun a ↦
    (D.jointMPO_blockOp_eq_zero_of_not_compatible a D.spanLength_pos (.inl hu)).symm
/-- Generalized right word-counit contraction on `D.blockedFusionFamily`. -/
theorem counitWitness_word_right
    (u v : Fin D.spanLength → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    (∑ w, D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter w v) •
        D.blockedFusionFamily.letter u w) = D.blockedFusionFamily.letter u v := by
  simp_rw [D.tracePairing_letter]; rw [Fintype.sum_eq_single v fun _ h ↦ by simp [h]]
  by_cases hv : IsJointChainCompatible d₀ d₁ D₀ D₁ v; · simp [hv]
  simp only [hv, and_false, ↓reduceIte, zero_smul]; exact funext fun a ↦
    (D.jointMPO_blockOp_eq_zero_of_not_compatible a D.spanLength_pos (.inr hv)).symm
/-- On unblocked single-site letters across all of `JointMixedPhysical`, the counit is `δ_{i,k}`. -/
theorem counitWitness_singleLetter (i k : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    D.blockedFusionFamily.tracePairing D.counitWitness (fun c ↦ D.jointMPO c (i, k)) =
      if i = k then 1 else 0 := by
  simpa only [blockOp_one, show IsJointChainCompatible d₀ d₁ D₀ D₁ (fun _ : Fin 1 ↦ i) from
    fun t ↦ t.elim0, and_true, funext_iff, Fin.forall_fin_one] using
    D.counitWitness_blockOp (by decide : 0 < 1) (fun _ ↦ i) (fun _ ↦ k)
/-- Word-level row orthonormality of the unit block relative to `D.counitWitness`. -/
theorem unitBlock_wordRowOrthonormal
    (u v : Fin D.spanLength → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    (∑ w, D.blockedFusionFamily.tensor D.unit (u, w) *
        (D.blockedFusionFamily.tensor D.unit (v, w))ᴴ).trace =
      D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u v) := by
  rw [D.tracePairing_letter]; have hpos := D.spanLength_pos
  change (∑ w, (D.jointMPO D.unit).blockOp D.spanLength (u, w) *
    ((D.jointMPO D.unit).blockOp D.spanLength (v, w))ᴴ).trace = _
  generalize D.spanLength = L at u v hpos ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simp_rw [D.jointMPO_unit_blockOp_succ k]; split_ifs with huv
  · obtain ⟨rfl, hu⟩ := huv; rw [Fintype.sum_eq_single u fun _ h ↦ by simp [Ne.symm h]]
    simp [hu, Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.trace]
  · rw [Fintype.sum_eq_zero _ fun w ↦ by
      split_ifs with h1 h2; · exact (huv ⟨h1.1.trans h2.1.symm, h1.2⟩).elim
      all_goals simp, Matrix.trace_zero]
/-- Boundary star involution from `D.dualGauge` via `boundaryStarOfWordGauge`. -/
def boundaryStar : PreBialgebraBoundaryStar (D.blockedFusionFamily.WordBoundaryPreBialgebra
    (D.blockedFusionFamily.tracePairing D.counitWitness)
    D.counitWitness_word_left D.counitWitness_word_right) :=
  CompleteZipperFusionFamily.boundaryStarOfWordGauge D.spanLength_pos
    (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _) D.fusV D.fusW D.jointMPO_fusion D.wordTupleSpanTop
    (D.blockedFusionFamily.tracePairing D.counitWitness) D.counitWitness_word_left
    D.counitWitness_word_right D.dual
    (fun a ↦ mixedEndpointBondGauge (D.dualGauge a).G₀ (D.dualGauge a).G₁ (D.dualGauge a).c)
    (fun a ↦ mixedEndpointBondGauge (D.dualGauge a).H₀ (D.dualGauge a).H₁ (D.dualGauge a).c⁻¹)
    (fun a ↦ by simpa using mixedEndpointBondGauge_mul (D.dualGauge a).H₀ (D.dualGauge a).H₁
                  (D.dualGauge a).G₀ (D.dualGauge a).G₁ (inv_ne_zero (D.dualGauge a).hc)
                  (D.dualGauge a).hHG₀ (D.dualGauge a).hHG₁)
    (fun a ↦ physicalAdjointTensor_weightedJointMixedMPO_of_gauge D.toJointMixedFusionBase
      D.hw a (D.dualGauge a))
/-- Action of `σ_w` on unweighted letters: `(w(p) / w(q)) • T_unw^{(q,p)}`. -/
theorem boundaryStar_unweightedLetter (p q : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    let eB := toBoundarySpaceAlgEquiv (Fus := D.blockedFusionFamily)
      (ε := D.blockedFusionFamily.tracePairing D.counitWitness)
      (hε_l := D.counitWitness_word_left) (hε_r := D.counitWitness_word_right)
    D.boundaryStar.equiv (eB.symm fun c ↦ D.unweightedMPO c (p, q)) =
      (((jointPhysWeight D.w ((Fintype.equivFin _).symm p) /
        jointPhysWeight D.w ((Fintype.equivFin _).symm q) : ℝ) : ℂ)) •
        eB.symm fun c ↦ D.unweightedMPO c (q, p) := by
  intro eB
  have h1 : D.boundaryStar.equiv (eB.symm fun c ↦ D.jointMPO c (p, q)) =
      eB.symm fun c ↦ D.jointMPO c (q, p) :=
    boundaryStarOfWordGauge_singleLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q
  have hEq (u v) : (eB.symm fun c ↦ D.jointMPO c (u, v)) =
      jointWeightScale D.w u v • (eB.symm fun c ↦ D.unweightedMPO c (u, v)) :=
    eB.injective <| funext fun _ ↦ rfl
  rw [hEq p q, hEq q p, map_smulₛₗ, Complex.conj_ofReal] at h1
  have h2 := congrArg (jointWeightScale D.w q p • ·) h1
  have hp := jointPhysWeight_pos D.hw ((Fintype.equivFin _).symm p)
  have hq := jointPhysWeight_pos D.hw ((Fintype.equivFin _).symm q)
  rwa [smul_smul, smul_smul, jointWeightScale_mul D.hw q p q, jointWeightScale,
    div_self hq.ne', Real.sqrt_one, Complex.ofReal_one, one_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hp.le hq.le)] at h2
/-- Action of the weighted antipode on unweighted letters: `(w(p) / w(q)) • (T_unw^{(q,p)})ᴴ`. -/
theorem boundaryAntipode_unweightedLetter (p q : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    let eB := toBoundarySpaceAlgEquiv (Fus := D.blockedFusionFamily)
      (ε := D.blockedFusionFamily.tracePairing D.counitWitness)
      (hε_l := D.counitWitness_word_left) (hε_r := D.counitWitness_word_right)
    D.blockedFusionFamily.wordBoundaryAntipodeLike D.boundaryStar
        (eB.symm fun c ↦ D.unweightedMPO c (p, q)) =
      (((jointPhysWeight D.w ((Fintype.equivFin _).symm p) /
        jointPhysWeight D.w ((Fintype.equivFin _).symm q) : ℝ) : ℂ)) •
        eB.symm fun c ↦ (D.unweightedMPO c (q, p))ᴴ := by
  intro eB; refine eB.injective <| funext fun c ↦ ?_
  rw [wordBoundaryAntipodeLike_apply, D.boundaryStar_unweightedLetter p q, map_smul, Pi.smul_apply,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, map_smul, Pi.smul_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
/-- **Unblocked unital `WeakHopfRepresentation` on `JointMixedPhysical`.** Source: GLM23, §5. -/
def weakHopfRepresentation : WeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
    (jointMixedPhysicalDim d₀ d₁ D₀ D₁) ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  D.blockedFusionFamily.toWeakHopfRepresentationOfWordUnitBlock D.boundaryStar D.jointMPO
    (CompleteZipperFusionFamily.ofWordSpan_comul_singleLetter D.spanLength_pos
      (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _) D.fusV D.fusW D.jointMPO_fusion D.wordTupleSpanTop)
    D.counitWitness_singleLetter (mixedBlockSumEquiv D.χ₀ D.χ₁)
    (boundaryStarOfWordGauge_singleLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    D.unit D.unitBlock_wordRowOrthonormal
end JointMixedFusionData
end MPSTensor.MPOSymmetry
