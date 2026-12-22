/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSpectralReduction

/-!
# Sequence stability of relative MPO L-symbols across varying bond dimensions

Along a convergent sequence `B n → b` of unital normal `F`-invariant tensors with faithful
stationary densities `σ n → τ`, if the limiting transfer operator has simple fixed eigenvalue
one and non-unit spectrum strictly inside the open unit disk, and the stationary-support
compression `C` of `b` is gauge-phase equivalent to a normal reference tensor `A`, then the
relative `L`-symbols of `B n` and `A` are eventually two-coboundaries.

The proof combines spectral action reductions (`exists_spectral_actionData`), continuous
convergence of simple right and left fixed points
(`tendsto_normalized_fixedPoint_of_simpleEigenvalue_one`), and right-dressed `L`-symbol
extraction (`evalWord_mul_actW_eq_inv_lSymbol_smul`).

Source context: arXiv:2203.12563, Section 4, lines 1361--1390; arXiv:2502.20257, line 3970.
-/

noncomputable section

open Filter Topology MPTensor MPOTensor MPOTensor.GroupFamily TNLean.Algebra ScalarCohomology
open TNLean.MPS.MixedTransferSpectrum TNLean.MPS.LSymbolSpectralReduction
open scoped Matrix BigOperators Kronecker ComplexOrder ScalarCohomology

namespace TNLean.MPS.LSymbolSequenceStability

section MatrixLimits

/-- Entries of a convergent sequence of matrices converge. -/
theorem tendsto_matrix_entry {l m : Type*}
    {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ} (hA : Tendsto A atTop (𝓝 A₀)) (i : l) (j : m) :
    Tendsto (fun k ↦ A k i j) atTop (𝓝 (A₀ i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j

private theorem tendsto_matrix_mul {l m n : Type*} [Fintype m]
    {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ}
    {B : ℕ → Matrix m n ℂ} {B₀ : Matrix m n ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun k ↦ A k * B k) atTop (𝓝 (A₀ * B₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun r _ ↦
    (tendsto_matrix_entry hA i r).mul (tendsto_matrix_entry hB r j)

private theorem tendsto_matrix_conjTranspose {l m : Type*}
    {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ (A k)ᴴ) atTop (𝓝 A₀ᴴ) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  exact (continuous_star.tendsto (A₀ j i)).comp (tendsto_matrix_entry hA j i)

private theorem tendsto_matrix_trace {m : Type*} [Fintype m]
    {A : ℕ → Matrix m m ℂ} {A₀ : Matrix m m ℂ} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ Matrix.trace (A k)) atTop (𝓝 (Matrix.trace A₀)) := by
  simp only [Matrix.trace, Matrix.diag]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_matrix_entry hA i i

private theorem tendsto_evalWord {α : Type*} {D : ℕ}
    {A : ℕ → MPTensor α (Fin D)} {A₀ : MPTensor α (Fin D)}
    (hA : Tendsto A atTop (𝓝 A₀)) (w : List α) :
    Tendsto (fun k ↦ Kraus.evalWord (A k) w) atTop (𝓝 (Kraus.evalWord A₀ w)) := by
  induction w with
  | nil => simpa only [Kraus.evalWord_nil] using tendsto_const_nhds
  | cons a w ih =>
    simpa only [Kraus.evalWord_cons] using tendsto_matrix_mul (tendsto_pi_nhds.mp hA a) ih

private theorem tendsto_actTensor {α : Type*} [Fintype α] {D₁ D : ℕ}
    (T : MPTensor (α × α) (Fin D₁))
    {A : ℕ → MPTensor α (Fin D)} {A₀ : MPTensor α (Fin D)}
    (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ actTensor T (A k)) atTop (𝓝 (actTensor T A₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
  simp only [actTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  refine tendsto_finsetSum _ fun x _ ↦ tendsto_const_nhds.mul ?_
  exact tendsto_matrix_entry (tendsto_pi_nhds.mp hA x) _ _

private theorem tendsto_idKron {D₁ m n : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin n) ℂ} {A₀ : Matrix (Fin m) (Fin n) ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ idKron D₁ (A k)) atTop (𝓝 (idKron D₁ A₀)) := by
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
  simp only [idKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  exact tendsto_const_nhds.mul (tendsto_matrix_entry hA _ _)

private theorem tendsto_mixedMapLM_entry {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    {P : ℕ → MPTensor α (Fin D₁)} {P₀ : MPTensor α (Fin D₁)} (hP : Tendsto P atTop (𝓝 P₀))
    {Q : ℕ → MPTensor α (Fin D₂)} {Q₀ : MPTensor α (Fin D₂)} (hQ : Tendsto Q atTop (𝓝 Q₀))
    (X : Matrix (Fin D₁) (Fin D₂) ℂ) (i : Fin D₁) (j : Fin D₂) :
    Tendsto (fun n ↦ Kraus.mixedMapLM (P n) (Q n) X i j)
      atTop (𝓝 (Kraus.mixedMapLM P₀ Q₀ X i j)) := by
  simp only [Kraus.mixedMapLM_apply, Matrix.sum_apply]
  refine tendsto_finsetSum _ fun a _ ↦ ?_
  have h1 : Tendsto (fun n ↦ P n a * X * (Q n a)ᴴ) atTop (𝓝 (P₀ a * X * (Q₀ a)ᴴ)) :=
    tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_pi_nhds.mp hP a) (tendsto_const_nhds (x := X)))
      (tendsto_matrix_conjTranspose (tendsto_pi_nhds.mp hQ a))
  exact tendsto_matrix_entry h1 i j

private theorem tendsto_mixedAdjMapLM_entry {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    {P : ℕ → MPTensor α (Fin D₁)} {P₀ : MPTensor α (Fin D₁)} (hP : Tendsto P atTop (𝓝 P₀))
    {Q : ℕ → MPTensor α (Fin D₂)} {Q₀ : MPTensor α (Fin D₂)} (hQ : Tendsto Q atTop (𝓝 Q₀))
    (Y : Matrix (Fin D₂) (Fin D₁) ℂ) (i : Fin D₂) (j : Fin D₁) :
    Tendsto (fun n ↦ mixedAdjMapLM (P n) (Q n) Y i j)
      atTop (𝓝 (mixedAdjMapLM P₀ Q₀ Y i j)) := by
  simp only [mixedAdjMapLM_apply, Matrix.sum_apply]
  refine tendsto_finsetSum _ fun a _ ↦ ?_
  have h1 : Tendsto (fun n ↦ (Q n a)ᴴ * Y * P n a) atTop (𝓝 ((Q₀ a)ᴴ * Y * P₀ a)) :=
    tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_matrix_conjTranspose (tendsto_pi_nhds.mp hQ a))
        (tendsto_const_nhds (x := Y)))
      (tendsto_pi_nhds.mp hP a)
  exact tendsto_matrix_entry h1 i j

open scoped Matrix.Norms.Frobenius in
private theorem entrywise_tendsto_of_frobenius {m n : Type*} [Finite m] [Finite n]
    {X : ℕ → Matrix m n ℂ} {X₀ : Matrix m n ℂ}
    (h : Tendsto X atTop (𝓝 X₀)) (i : m) (j : n) :
    Tendsto (fun k ↦ X k i j) atTop (𝓝 (X₀ i j)) := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  let ev : Matrix m n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (ev.continuous_of_finiteDimensional.tendsto X₀).comp h

open scoped Matrix.Norms.Frobenius in
/-- Entrywise convergence of normalized simple fixed points of a converging sequence of linear
maps on finite-dimensional matrices. -/
theorem tendsto_normalized_fixedPoint_matrix_entrywise
    {m n : Type*} [Finite m] [Finite n]
    (M : ℕ → Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (M₀ : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ)
    (hM : ∀ (X : Matrix m n ℂ) (i : m) (j : n),
      Tendsto (fun k ↦ M k X i j) atTop (𝓝 (M₀ X i j)))
    (hSimple : M₀.charpoly.rootMultiplicity 1 = 1)
    {w₀ : Matrix m n ℂ} (hM₀w₀ : M₀ w₀ = w₀)
    {φ₀ : Matrix m n ℂ →ₗ[ℂ] ℂ} (hφ₀M₀ : φ₀.comp M₀ = φ₀) (hpair : φ₀ w₀ = 1)
    (w : ℕ → Matrix m n ℂ) (hw_ne : ∀ k, w k ≠ 0) (hw_fix : ∀ k, M k (w k) = w k) :
    (∀ᶠ k in atTop, φ₀ (w k) ≠ 0) ∧
      ∀ i j, Tendsto (fun k ↦ ((φ₀ (w k))⁻¹ • w k) i j) atTop (𝓝 (w₀ i j)) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  let Mc : ℕ → Matrix m n ℂ →L[ℂ] Matrix m n ℂ := fun k ↦ (M k).toContinuousLinearMap
  let M₀c : Matrix m n ℂ →L[ℂ] Matrix m n ℂ := M₀.toContinuousLinearMap
  let φ₀c : Matrix m n ℂ →L[ℂ] ℂ := φ₀.toContinuousLinearMap
  let E : m → n → m → n → (Matrix m n ℂ →L[ℂ] Matrix m n ℂ) := fun p q i j ↦
    ({ toFun := fun X ↦ X p q • Matrix.single i j (1 : ℂ)
       map_add' := fun X Y ↦ by simp [add_smul]
       map_smul' := fun c X ↦ by simp } :
      Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ).toContinuousLinearMap
  have hclm_eq : ∀ T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ,
      T.toContinuousLinearMap =
        ∑ p : m, ∑ q : n, ∑ i : m, ∑ j : n,
          T (Matrix.single p q (1 : ℂ)) i j • E p q i j := by
    intro T
    ext X i₀ j₀
    have hX : X = ∑ p : m, ∑ q : n, X p q • Matrix.single p q (1 : ℂ) := by
      ext r s
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hX]
    simp only [LinearMap.coe_toContinuousLinearMap', map_sum, map_smul,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Matrix.single_apply, ite_and, mul_comm]
  have hMc : Tendsto Mc atTop (𝓝 M₀c) := by
    have ht : Tendsto (fun k ↦ ∑ p : m, ∑ q : n, ∑ i : m, ∑ j : n,
        M k (Matrix.single p q (1 : ℂ)) i j • E p q i j)
        atTop (𝓝 (∑ p : m, ∑ q : n, ∑ i : m, ∑ j : n,
          M₀ (Matrix.single p q (1 : ℂ)) i j • E p q i j)) :=
      tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦
        tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
          (hM (Matrix.single p q (1 : ℂ)) i j).smul_const _
    simpa only [← hclm_eq] using ht
  have hres := tendsto_normalized_fixedPoint_of_simpleEigenvalue_one
    Mc M₀c hMc hSimple hM₀w₀ (φ₀ := φ₀c) hφ₀M₀ hpair w hw_ne hw_fix
  exact ⟨hres.1, fun i j ↦ entrywise_tendsto_of_frobenius hres.2 i j⟩

private theorem idKron_mul_evalWord_actTensor_of_intertwine
    {α : Type*} [Fintype α] {D₁ k E : ℕ}
    (T : MPTensor (α × α) (Fin D₁)) (b : MPTensor α (Fin k)) (C : MPTensor α (Fin E))
    (K : Matrix (Fin k) (Fin E) ℂ) (hinter : ∀ i, Kᴴ * b i = C i * Kᴴ) :
    ∀ w : List α,
      idKron D₁ Kᴴ * Kraus.evalWord (actTensor T b) w =
        Kraus.evalWord (actTensor T C) w * idKron D₁ Kᴴ := by
  have h1 : ∀ i, idKron D₁ Kᴴ * actTensor T b i = actTensor T C i * idKron D₁ Kᴴ := fun i ↦ by
    rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
    simp only [hinter]
  intro w
  induction w with
  | nil => simp only [Kraus.evalWord_nil, Matrix.mul_one, Matrix.one_mul]
  | cons i w ih =>
    simp only [Kraus.evalWord_cons, ← Matrix.mul_assoc, h1 i]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private theorem assocInvMatrix_mul_evalWord_actTensor_mulTensor
    {α : Type*} [Fintype α] {D₁ D₂ D₃ : ℕ}
    (M : MPTensor (α × α) (Fin D₁)) (N : MPTensor (α × α) (Fin D₂))
    (A : MPTensor α (Fin D₃)) :
    ∀ w : List α,
      mulTensorAssocInvMatrix D₁ D₂ D₃ * Kraus.evalWord (actTensor (mulTensor M N) A) w =
        Kraus.evalWord (actTensor M (actTensor N A)) w * mulTensorAssocInvMatrix D₁ D₂ D₃ := by
  intro w
  induction w with
  | nil => simp only [Kraus.evalWord_nil, Matrix.mul_one, Matrix.one_mul]
  | cons i w ih =>
    simp only [Kraus.evalWord_cons, ← Matrix.mul_assoc,
      assocInvMatrix_mul_actTensor_mulTensor M N A i]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private theorem evalWord_intertwine_of_letter {α : Type*} {k E : ℕ}
    (b : MPTensor α (Fin k)) (C : MPTensor α (Fin E)) (K : Matrix (Fin k) (Fin E) ℂ)
    (hinter : ∀ i, Kᴴ * b i = C i * Kᴴ) :
    ∀ w : List α, Kᴴ * Kraus.evalWord b w = Kraus.evalWord C w * Kᴴ := by
  intro w
  induction w with
  | nil => simp only [Kraus.evalWord_nil, Matrix.mul_one, Matrix.one_mul]
  | cons i w ih =>
    simp only [Kraus.evalWord_cons, ← Matrix.mul_assoc, hinter i]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private theorem isNormal_of_gaugePhaseEquiv {α : Type*} {D : ℕ}
    {A C : MPTensor α (Fin D)} (hA : Kraus.IsNormal A) (hG : MPTensor.GaugePhaseEquiv A C) :
    Kraus.IsNormal C := by
  obtain ⟨X, c, hc, hAC⟩ := hG
  obtain ⟨L, hL, hInj⟩ := hA
  refine ⟨L, hL, ?_⟩
  rw [Kraus.IsNBlkInjective, eq_top_iff]
  let Xm : Matrix (Fin D) (Fin D) ℂ := (X : Matrix (Fin D) (Fin D) ℂ)
  let Xim : Matrix (Fin D) (Fin D) ℂ := ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hXXi : Xm * Xim = 1 := Units.mul_inv X
  have hXiX : Xim * Xm = 1 := Units.inv_mul X
  have hword : ∀ w : List α,
      Kraus.evalWord C w = c ^ w.length • (Xm * Kraus.evalWord A w * Xim) := by
    intro w
    induction w with
    | nil => simp [hXXi]
    | cons i w ih =>
      simp only [Kraus.evalWord_cons, List.length_cons, pow_succ, hAC i, ih,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc Xim Xm, hXiX, Matrix.one_mul]
  have hmap : ∀ Y ∈ Kraus.wordSpan A L, Xm * Y * Xim ∈ Kraus.wordSpan C L := by
    intro Y hY
    rw [Kraus.wordSpan] at hY ⊢
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      have hcw := hword (List.ofFn s)
      rw [List.length_ofFn] at hcw
      have heq : Xm * Kraus.evalWord A (List.ofFn s) * Xim =
          (c ^ L)⁻¹ • Kraus.evalWord C (List.ofFn s) := by
        rw [hcw, smul_smul, inv_mul_cancel₀ (pow_ne_zero L hc), one_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    | zero => simp only [Matrix.mul_zero, Matrix.zero_mul, Submodule.zero_mem]
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul a y _ ih =>
      rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ a ih
  intro Z _
  have hmem : Xim * Z * Xm ∈ Kraus.wordSpan A L := by rw [hInj]; exact Submodule.mem_top
  have hZ : Xm * (Xim * Z * Xm) * Xim = Z := by
    simp only [Matrix.mul_assoc, hXXi, Matrix.mul_one]
    rw [← Matrix.mul_assoc Xm Xim Z, hXXi, Matrix.one_mul]
  rw [← hZ]
  exact hmap _ hmem

/-- Compressing a unital tensor `b` with simple peripheral fixed point `τ` to the support of `τ`
via an isometry `K` yields a unital tensor `C` with strictly positive fixed point `Kᴴ * τ * K`,
intertwining `Kᴴ * b i = C i * Kᴴ`, and the same simple eigenvalue `1` with spectral gap. -/
theorem support_compression_properties {d k D : ℕ} [NeZero D]
    (b : MPSTensor d k) (hbU : Kraus.IsUnital b)
    (hbDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM b) 1) = 1)
    (hbSpec : ∀ z ∈ spectrum ℂ (Kraus.mapLM b), z ≠ 1 → ‖z‖ < 1)
    (τ : Matrix (Fin k) (Fin k) ℂ) (hτ : τ.PosSemidef) (hτTr : τ.trace = 1)
    (hτFix : Kraus.adjointMap b τ = τ)
    (K : Matrix (Fin k) (Fin D) ℂ) (hK : K.IsIsometry) (hSupport : K * Kᴴ = hτ.supportProj)
    (C : MPSTensor d D) (hC : ∀ i, C i = Kᴴ * b i * K) :
    (∀ i, Kᴴ * b i = C i * Kᴴ) ∧
    (∀ i, (b i)ᴴ * K = K * (C i)ᴴ) ∧
    Kraus.IsUnital C ∧
    (Kᴴ * τ * K).PosDef ∧
    (Kᴴ * τ * K).trace = 1 ∧
    Kraus.adjointMap C (Kᴴ * τ * K) = Kᴴ * τ * K ∧
    Kᴴ * τ = (Kᴴ * τ * K) * Kᴴ ∧
    (Kraus.mapLM C).charpoly.rootMultiplicity 1 = 1 ∧
    (∀ z ∈ spectrum ℂ (Kraus.mapLM C), z ≠ 1 → ‖z‖ < 1) := by
  have hτFix' : Kraus.map (fun i ↦ (b i)ᴴ) τ = τ := by
    simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose, Kraus.adjointMap_apply]
      using hτFix
  have hInv := Kraus.lowerZero_of_posSemidef_fixedPoint (fun i ↦ (b i)ᴴ) τ hτ hτFix'
  have hUpper : ∀ i, (K * Kᴴ) * b i * (1 - K * Kᴴ) = 0 := fun i ↦ by
    simpa only [← hSupport, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, Matrix.mul_assoc]
      using congrArg Matrix.conjTranspose (hInv.2 i)
  have hKK : Kᴴ * K = 1 := hK
  have hinter : ∀ i, Kᴴ * b i = C i * Kᴴ := fun i ↦ by
    have h1 := congrArg (fun M ↦ Kᴴ * M) (hUpper i)
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, sub_eq_zero] at h1
    calc Kᴴ * b i = (Kᴴ * K) * Kᴴ * b i := by rw [hKK, Matrix.one_mul]
      _ = Kᴴ * (K * Kᴴ * b i) := by simp only [Matrix.mul_assoc]
      _ = Kᴴ * (K * Kᴴ * b i * (K * Kᴴ)) := h1
      _ = (Kᴴ * K) * (Kᴴ * b i * K) * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = C i * Kᴴ := by rw [hKK, Matrix.one_mul, ← hC i]
  have hinterAdj : ∀ i, (b i)ᴴ * K = K * (C i)ᴴ := fun i ↦ by
    have h1 := congrArg Matrix.conjTranspose (hinter i)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h1
  have hCU : Kraus.IsUnital C := by
    change ∑ i, C i * (C i)ᴴ = 1
    calc ∑ i, C i * (C i)ᴴ
        = ∑ i, (Kᴴ * b i * K) * (Kᴴ * (b i)ᴴ * K) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hC i, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = ∑ i, Kᴴ * (b i * (b i)ᴴ) * K := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc (Kᴴ * b i * K) * (Kᴴ * (b i)ᴴ * K)
              = (C i * Kᴴ) * (b i)ᴴ * K := by rw [hC i]; simp only [Matrix.mul_assoc]
            _ = Kᴴ * (b i * (b i)ᴴ) * K := by rw [← hinter i]; simp only [Matrix.mul_assoc]
      _ = Kᴴ * (∑ i, b i * (b i)ᴴ) * K := by simp only [Matrix.mul_sum, Matrix.sum_mul]
      _ = Kᴴ * (1 : Matrix (Fin k) (Fin k) ℂ) * K := by rw [show ∑ i, b i * (b i)ᴴ = 1 from hbU]
      _ = 1 := by rw [Matrix.mul_one, hKK]
  let τC : Matrix (Fin D) (Fin D) ℂ := Kᴴ * τ * K
  have hτ_supp_left : K * Kᴴ * τ = τ := by rw [hSupport]; exact hτ.supportProj_mul_self
  have hτ_supp_right : τ * (K * Kᴴ) = τ := by rw [hSupport]; exact hτ.mul_supportProj_self
  have hτ_eq : K * τC * Kᴴ = τ := by
    calc K * (Kᴴ * τ * K) * Kᴴ = (K * Kᴴ * τ) * (K * Kᴴ) := by simp only [Matrix.mul_assoc]
      _ = τ := by rw [hτ_supp_left, hτ_supp_right]
  have hτC_pd : τC.PosDef := by
    simpa only [τC, Matrix.conjTranspose_conjTranspose] using
      hτ.compression_on_support_posDef (V := Kᴴ)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hKK)
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hSupport)
  have hτC_tr : τC.trace = 1 := by
    calc (Kᴴ * τ * K).trace = (K * Kᴴ * τ).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = τ.trace := by rw [hτ_supp_left]
      _ = 1 := hτTr
  have hτC_fix : Kraus.adjointMap C τC = τC := by
    simp only [Kraus.adjointMap_apply]
    calc ∑ i, (C i)ᴴ * τC * C i
        = ∑ i, (Kᴴ * (b i)ᴴ * K) * τC * (Kᴴ * b i * K) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hC i, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = ∑ i, Kᴴ * ((b i)ᴴ * (K * τC * Kᴴ) * b i) * K := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Matrix.mul_assoc]
      _ = Kᴴ * (∑ i, (b i)ᴴ * τ * b i) * K := by
          simp only [hτ_eq, Matrix.mul_sum, Matrix.sum_mul]
      _ = τC := by rw [show ∑ i, (b i)ᴴ * τ * b i = τ from hτFix]
  have hKτ : Kᴴ * τ = τC * Kᴴ := by
    rw [← hτ_eq]; simp only [← Matrix.mul_assoc, hKK, Matrix.one_mul]
  have hspecC_sub : ∀ z ∈ spectrum ℂ (Kraus.mapLM C),
      z ∈ spectrum ℂ (Kraus.mapLM b) := by
    intro z hz
    have hevC : Module.End.HasEigenvalue (mixedAdjMapLM C C) z := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, mixedAdjMapLM_charpoly_eq,
        Kraus.mixedMapLM_self, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      exact Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz
    obtain ⟨Y, hY_mem, hY_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hevC
    have hY_eq : mixedAdjMapLM C C Y = z • Y := Module.End.mem_eigenspace_iff.mp hY_mem
    have hKYK_ne : K * Y * Kᴴ ≠ 0 := by
      intro h0; apply hY_ne
      calc Y = (Kᴴ * K) * Y * (Kᴴ * K) := by rw [hKK, Matrix.one_mul, Matrix.mul_one]
        _ = Kᴴ * (K * Y * Kᴴ) * K := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have hKYK_eq : mixedAdjMapLM b b (K * Y * Kᴴ) = z • (K * Y * Kᴴ) := by
      simp only [mixedAdjMapLM_apply]
      calc ∑ i, (b i)ᴴ * (K * Y * Kᴴ) * b i
          = ∑ i, K * ((C i)ᴴ * Y * C i) * Kᴴ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc (b i)ᴴ * (K * Y * Kᴴ) * b i
                = ((b i)ᴴ * K) * Y * (Kᴴ * b i) := by simp only [Matrix.mul_assoc]
              _ = (K * (C i)ᴴ) * Y * (C i * Kᴴ) := by rw [hinterAdj i, hinter i]
              _ = K * ((C i)ᴴ * Y * C i) * Kᴴ := by simp only [Matrix.mul_assoc]
        _ = K * (∑ i, (C i)ᴴ * Y * C i) * Kᴴ := by simp only [Matrix.mul_sum, Matrix.sum_mul]
        _ = K * (z • Y) * Kᴴ := by rw [← mixedAdjMapLM_apply, hY_eq]
        _ = z • (K * Y * Kᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hevb : Module.End.HasEigenvalue (mixedAdjMapLM b b) z :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hKYK_eq, hKYK_ne⟩
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, mixedAdjMapLM_charpoly_eq,
      Kraus.mixedMapLM_self, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hevb
    exact Module.End.hasEigenvalue_iff_mem_spectrum.mp hevb
  have hCdim : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM C) 1) = 1 := by
    have hker_eq : ∀ {m : ℕ} (X : MPSTensor d m),
        LinearMap.ker (LinearMap.id - Kraus.adjointMapLM X) =
          Module.End.eigenspace (mixedAdjMapLM X X) 1 := fun X ↦ by
      ext Z
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        Kraus.adjointMapLM_apply, Kraus.adjointMap_apply, Module.End.mem_eigenspace_iff,
        one_smul, mixedAdjMapLM_apply, sub_eq_zero]
      exact eq_comm
    have hdim_adj_b : Module.finrank ℂ (Module.End.eigenspace (mixedAdjMapLM b b) 1) = 1 := by
      rw [← hker_eq b, MPSTensor.finrank_adjointFixedSpace_eq_transferFixedSpace b, hbDim]
    have hdim_adj_C : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM C) 1) =
        Module.finrank ℂ (Module.End.eigenspace (mixedAdjMapLM C C) 1) := by
      rw [← hker_eq C, MPSTensor.finrank_adjointFixedSpace_eq_transferFixedSpace C]
    rw [hdim_adj_C]
    let emb : Module.End.eigenspace (mixedAdjMapLM C C) 1 →ₗ[ℂ]
        Module.End.eigenspace (mixedAdjMapLM b b) 1 :=
      { toFun := fun Y ↦ ⟨K * Y.val * Kᴴ, by
          rw [Module.End.mem_eigenspace_iff, one_smul]
          have hY : mixedAdjMapLM C C Y.val = Y.val := by
            simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp Y.property
          simp only [mixedAdjMapLM_apply]
          calc ∑ i, (b i)ᴴ * (K * Y.val * Kᴴ) * b i
              = ∑ i, K * ((C i)ᴴ * Y.val * C i) * Kᴴ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                calc (b i)ᴴ * (K * Y.val * Kᴴ) * b i
                    = ((b i)ᴴ * K) * Y.val * (Kᴴ * b i) := by simp only [Matrix.mul_assoc]
                  _ = (K * (C i)ᴴ) * Y.val * (C i * Kᴴ) := by rw [hinterAdj i, hinter i]
                  _ = K * ((C i)ᴴ * Y.val * C i) * Kᴴ := by simp only [Matrix.mul_assoc]
            _ = K * (∑ i, (C i)ᴴ * Y.val * C i) * Kᴴ := by
                  simp only [Matrix.mul_sum, Matrix.sum_mul]
            _ = K * Y.val * Kᴴ := by rw [← mixedAdjMapLM_apply, hY]⟩
        map_add' := fun X Y ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
        map_smul' := fun c X ↦ Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul]) }
    have hemb_inj : Function.Injective emb := by
      intro X Y hXY
      apply Subtype.ext
      have h1 : K * X.val * Kᴴ = K * Y.val * Kᴴ := congrArg Subtype.val hXY
      calc X.val = (Kᴴ * K) * X.val * (Kᴴ * K) := by rw [hKK, Matrix.one_mul, Matrix.mul_one]
        _ = Kᴴ * (K * X.val * Kᴴ) * K := by simp only [Matrix.mul_assoc]
        _ = Kᴴ * (K * Y.val * Kᴴ) * K := by rw [h1]
        _ = (Kᴴ * K) * Y.val * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = Y.val := by rw [hKK, Matrix.one_mul, Matrix.mul_one]
    have hle : Module.finrank ℂ (Module.End.eigenspace (mixedAdjMapLM C C) 1) ≤ 1 := by
      rw [← hdim_adj_b]; exact LinearMap.finrank_le_finrank_of_injective hemb_inj
    have hge : 1 ≤ Module.finrank ℂ (Module.End.eigenspace (mixedAdjMapLM C C) 1) := by
      have hτC_mem : τC ∈ Module.End.eigenspace (mixedAdjMapLM C C) 1 := by
        rw [Module.End.mem_eigenspace_iff, one_smul]
        simpa only [mixedAdjMapLM_apply, Kraus.adjointMap_apply] using hτC_fix
      have hspan : Submodule.span ℂ {τC} ≤ Module.End.eigenspace (mixedAdjMapLM C C) 1 := by
        rwa [Submodule.span_singleton_le_iff_mem]
      simpa only [finrank_span_singleton hτC_pd.isUnit.ne_zero] using
        Submodule.finrank_mono hspan
    omega
  have hCsimple : (Kraus.mapLM C).charpoly.rootMultiplicity 1 = 1 :=
    simple_fixedEigenvalue_of_unital_positive (Kraus.mapLM C)
      (Kraus.isPositiveMap_mapLM C) (Kraus.map_one_of_isUnital C hCU) hCdim
  exact ⟨hinter, hinterAdj, hCU, hτC_pd, hτC_tr, hτC_fix, hKτ, hCsimple,
    fun z hz h1 ↦ hbSpec z (hspecC_sub z hz) h1⟩

end MatrixLimits

section SequenceStability

private theorem exists_limit_fixed_and_conv
    {G : Type} [Group G] {d D k : ℕ} [NeZero k]
    {F : GroupFamily G (Fin d)} (B : ℕ → MPSTensor d k) (b : MPSTensor d k)
    (hB : Tendsto B atTop (𝓝 b)) (hinvb : ∀ g, FixesMPV (F.tensor g) b)
    (hbsimple : (Kraus.mapLM b).charpoly.rootMultiplicity 1 = 1)
    (C : MPSTensor d D) (K : Matrix (Fin k) (Fin D) ℂ) (hKK : Kᴴ * K = 1)
    (hinter : ∀ i, Kᴴ * b i = C i * Kᴴ) (hinterAdj : ∀ i, (b i)ᴴ * K = K * (C i)ᴴ)
    (τC : Matrix (Fin D) (Fin D) ℂ) (cdTilde : ActionData F C)
    (hcdTilde : ∀ g, Kraus.mixedMapLM (actTensor (F.tensor g) C) C (cdTilde.W g) = cdTilde.W g ∧
      mixedAdjMapLM (actTensor (F.tensor g) C) C (τC * cdTilde.V g) = τC * cdTilde.V g ∧
      Matrix.trace ((τC * cdTilde.V g) * cdTilde.W g) = 1)
    (σ : ℕ → Matrix (Fin k) (Fin k) ℂ) (adTilde : ∀ n, ActionData F (B n))
    (hadTilde : ∀ n g,
      Kraus.mixedMapLM (actTensor (F.tensor g) (B n)) (B n) ((adTilde n).W g) = (adTilde n).W g ∧
      mixedAdjMapLM (actTensor (F.tensor g) (B n)) (B n) (σ n * (adTilde n).V g) =
        σ n * (adTilde n).V g ∧
      Matrix.trace ((σ n * (adTilde n).V g) * (adTilde n).W g) = 1) :
    let Lsupp : ∀ g : G, Matrix (Fin k) (Fin (F.bondDim g * k)) ℂ := fun g ↦
      K * (τC * cdTilde.V g) * idKron (F.bondDim g) Kᴴ
    ∃ w₀ : ∀ g : G, Matrix (Fin (F.bondDim g * k)) (Fin k) ℂ,
      ∀ g : G,
        let cg : ℕ → ℂ := fun n ↦ Matrix.trace (Lsupp g * (adTilde n).W g)
        Kraus.mixedMapLM (actTensor (F.tensor g) b) b (w₀ g) = w₀ g ∧
        Matrix.trace (Lsupp g * w₀ g) = 1 ∧
        (∀ᶠ n in atTop, cg n ≠ 0) ∧
        Tendsto (fun n ↦ (cg n)⁻¹ • (adTilde n).W g) atTop (𝓝 (w₀ g)) ∧
        Tendsto (fun n ↦ cg n • (σ n * (adTilde n).V g)) atTop (𝓝 (Lsupp g)) := by
  intro Lsupp
  have hLsupp_fix : ∀ g : G, mixedAdjMapLM (actTensor (F.tensor g) b) b (Lsupp g) = Lsupp g := by
    intro g
    simp only [mixedAdjMapLM_apply, Lsupp]
    have hidK : ∀ i, idKron (F.bondDim g) Kᴴ * actTensor (F.tensor g) b i =
        actTensor (F.tensor g) C i * idKron (F.bondDim g) Kᴴ := fun i ↦ by
      rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
      simp only [hinter]
    calc ∑ i, (b i)ᴴ * (K * (τC * cdTilde.V g) * idKron (F.bondDim g) Kᴴ) *
            actTensor (F.tensor g) b i
        = ∑ i, K * ((C i)ᴴ * (τC * cdTilde.V g) * actTensor (F.tensor g) C i) *
            idKron (F.bondDim g) Kᴴ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc (b i)ᴴ * (K * (τC * cdTilde.V g) * idKron (F.bondDim g) Kᴴ) *
                actTensor (F.tensor g) b i
              = ((b i)ᴴ * K) * (τC * cdTilde.V g) *
                (idKron (F.bondDim g) Kᴴ * actTensor (F.tensor g) b i) := by
                  simp only [Matrix.mul_assoc]
            _ = (K * (C i)ᴴ) * (τC * cdTilde.V g) *
                (actTensor (F.tensor g) C i * idKron (F.bondDim g) Kᴴ) := by
                  rw [hinterAdj i, hidK i]
            _ = K * ((C i)ᴴ * (τC * cdTilde.V g) * actTensor (F.tensor g) C i) *
                idKron (F.bondDim g) Kᴴ := by simp only [Matrix.mul_assoc]
      _ = K * (∑ i, (C i)ᴴ * (τC * cdTilde.V g) * actTensor (F.tensor g) C i) *
            idKron (F.bondDim g) Kᴴ := by simp only [Matrix.mul_sum, Matrix.sum_mul]
      _ = K * (τC * cdTilde.V g) * idKron (F.bondDim g) Kᴴ := by
          rw [← mixedAdjMapLM_apply, (hcdTilde g).2.1]
  have hLsupp_ne : ∀ g : G, Lsupp g ≠ 0 := fun g h0 ↦ by
    have htr : Matrix.trace ((τC * cdTilde.V g) * cdTilde.W g) = 1 := (hcdTilde g).2.2
    have hLV0 : τC * cdTilde.V g = 0 := by
      calc τC * cdTilde.V g
          = (Kᴴ * K) * (τC * cdTilde.V g) * idKron (F.bondDim g) (Kᴴ * K) := by
            rw [hKK, idKron_one, Matrix.one_mul, Matrix.mul_one]
        _ = Kᴴ * (Lsupp g) * idKron (F.bondDim g) K := by
            simp only [Lsupp, ← idKron_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hLV0, Matrix.zero_mul, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hex : ∀ g : G, ∃ w₀ : Matrix (Fin (F.bondDim g * k)) (Fin k) ℂ,
      let cg : ℕ → ℂ := fun n ↦ Matrix.trace (Lsupp g * (adTilde n).W g)
      Kraus.mixedMapLM (actTensor (F.tensor g) b) b w₀ = w₀ ∧
      Matrix.trace (Lsupp g * w₀) = 1 ∧
      (∀ᶠ n in atTop, cg n ≠ 0) ∧
      Tendsto (fun n ↦ (cg n)⁻¹ • (adTilde n).W g) atTop (𝓝 w₀) ∧
      Tendsto (fun n ↦ cg n • (σ n * (adTilde n).V g)) atTop (𝓝 (Lsupp g)) := by
    intro g
    let _ : NeZero (F.bondDim g) := ⟨(F.bondDim_pos g).ne'⟩
    let Mg := Kraus.mixedMapLM (actTensor (F.tensor g) b) b
    have hMg_simple : Mg.charpoly.rootMultiplicity 1 = 1 := by
      rw [mixedMapLM_actTensor_charpoly_rootMultiplicity_eq (F.tensor g) b (hinvb g) one_ne_zero,
        hbsimple]
    have hMg_ev1 : Module.End.HasEigenvalue Mg 1 := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
        ← Polynomial.rootMultiplicity_pos Mg.charpoly_monic.ne_zero, hMg_simple]
      exact Nat.zero_lt_one
    obtain ⟨R0, hR0_mem, hR0_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hMg_ev1
    have hMgR0 : Mg R0 = R0 := by
      simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hR0_mem
    let φg : Matrix (Fin (F.bondDim g * k)) (Fin k) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X ↦ Matrix.trace (Lsupp g * X)
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
    have hφg_ne : φg ≠ 0 := fun h0 ↦ by
      have htr : Matrix.trace (Lsupp g * (Lsupp g)ᴴ) = 0 := by
        simpa only [φg, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] using
          DFunLike.congr_fun h0 (Lsupp g)ᴴ
      have hsq : ∑ i, ∑ j, ‖Lsupp g i j‖ ^ 2 = 0 := by
        simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply, Complex.norm_mul_self_eq_normSq, pow_two, mul_neg,
          sub_neg_eq_add, Complex.zero_re] using congrArg Complex.re htr
      apply hLsupp_ne g; ext i j
      have hi : ∑ j', ‖Lsupp g i j'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
          hsq i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)))
    have hφgM : φg.comp Mg = φg := by
      ext X; change Matrix.trace (Lsupp g * Mg X) = Matrix.trace (Lsupp g * X)
      rw [trace_mul_mixedMapLM, hLsupp_fix g]
    have hpair0 : Matrix.trace (Lsupp g * R0) ≠ 0 :=
      simpleEigenvalue_one_pairing_ne_zero Mg hMg_simple hR0_ne hMgR0 hφg_ne hφgM
    let w₀ := (Matrix.trace (Lsupp g * R0))⁻¹ • R0
    have hw₀_fix : Mg w₀ = w₀ := by change Mg (_ • R0) = _; rw [map_smul, hMgR0]
    have hw₀_pair : Matrix.trace (Lsupp g * w₀) = 1 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hpair0]
    have hMadj_simple : (mixedAdjMapLM (actTensor (F.tensor g) b) b).charpoly.rootMultiplicity 1 =
        1 := by rw [mixedAdjMapLM_charpoly_eq, hMg_simple]
    have hBact_tend := tendsto_actTensor (F.tensor g) hB
    let ψg : Matrix (Fin k) (Fin (F.bondDim g * k)) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun Y ↦ Matrix.trace (Y * w₀)
        map_add' := fun X Y ↦ by rw [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }
    have hψgM : ψg.comp (mixedAdjMapLM (actTensor (F.tensor g) b) b) = ψg := by
      ext Y; change Matrix.trace (mixedAdjMapLM (actTensor (F.tensor g) b) b Y * w₀) =
        Matrix.trace (Y * w₀)
      rw [← trace_mul_mixedMapLM, hw₀_fix]
    have hWne : ∀ n, (adTilde n).W g ≠ 0 := fun n h0 ↦ by
      have htr := (hadTilde n g).2.2; rw [h0, Matrix.mul_zero, Matrix.trace_zero] at htr
      exact zero_ne_one htr
    have hLne : ∀ n, σ n * (adTilde n).V g ≠ 0 := fun n h0 ↦ by
      have htr := (hadTilde n g).2.2; rw [h0, Matrix.zero_mul, Matrix.trace_zero] at htr
      exact zero_ne_one htr
    have hWconv := tendsto_normalized_fixedPoint_matrix_entrywise
      (fun n ↦ Kraus.mixedMapLM (actTensor (F.tensor g) (B n)) (B n)) Mg
      (fun X i j ↦ tendsto_mixedMapLM_entry hBact_tend hB X i j)
      hMg_simple hw₀_fix hφgM hw₀_pair (fun n ↦ (adTilde n).W g) hWne (fun n ↦ (hadTilde n g).1)
    have hLconv := tendsto_normalized_fixedPoint_matrix_entrywise
      (fun n ↦ mixedAdjMapLM (actTensor (F.tensor g) (B n)) (B n))
      (mixedAdjMapLM (actTensor (F.tensor g) b) b)
      (fun Y i j ↦ tendsto_mixedAdjMapLM_entry hBact_tend hB Y i j)
      hMadj_simple (hLsupp_fix g) hψgM hw₀_pair
      (fun n ↦ σ n * (adTilde n).V g) hLne (fun n ↦ (hadTilde n g).2.1)
    let cg : ℕ → ℂ := fun n ↦ Matrix.trace (Lsupp g * (adTilde n).W g)
    have hWpi : Tendsto (fun n ↦ (cg n)⁻¹ • (adTilde n).W g) atTop (𝓝 w₀) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hWconv.2 i j
    have hLpi : Tendsto (fun n ↦ (ψg (σ n * (adTilde n).V g))⁻¹ • (σ n * (adTilde n).V g))
        atTop (𝓝 (Lsupp g)) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hLconv.2 i j
    have hprod_tr : Tendsto (fun n ↦ Matrix.trace
        (((ψg (σ n * (adTilde n).V g))⁻¹ • (σ n * (adTilde n).V g)) *
          ((cg n)⁻¹ • (adTilde n).W g))) atTop (𝓝 1) := by
      rw [← hw₀_pair]; exact tendsto_matrix_trace (tendsto_matrix_mul hLpi hWpi)
    have hinv_tend : Tendsto (fun n ↦ (ψg (σ n * (adTilde n).V g))⁻¹ * (cg n)⁻¹)
        atTop (𝓝 (1 : ℂ)) := hprod_tr.congr fun n ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, (hadTilde n g).2.2, mul_one, mul_comm]
    have hcd_tend : Tendsto (fun n ↦ cg n * ψg (σ n * (adTilde n).V g)) atTop (𝓝 (1 : ℂ)) := by
      have hinv2 := hinv_tend.inv₀ one_ne_zero; rw [inv_one] at hinv2
      exact hinv2.congr fun n ↦ by rw [mul_inv, inv_inv, inv_inv, mul_comm]
    have hLscaled : Tendsto (fun n ↦ cg n • (σ n * (adTilde n).V g)) atTop (𝓝 (Lsupp g)) := by
      have h1 := hcd_tend.smul hLpi; rw [one_smul] at h1
      refine h1.congr' ?_
      filter_upwards [hLconv.1] with n hdn
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hdn, mul_one]
    exact ⟨w₀, hw₀_fix, hw₀_pair, hWconv.1, hWpi, hLscaled⟩
  choose w₀ hw₀ using hex
  exact ⟨w₀, hw₀⟩

private theorem tendsto_relative_lSymbol_one_of_limit_reduction
    {G : Type} [Group G] {d D k : ℕ} (hDpos : 0 < D) (hkpos : 0 < k)
    {F : GroupFamily G (Fin d)} (fd : FusionData F)
    (B : ℕ → MPSTensor d k) (b : MPSTensor d k) (hB : Tendsto B atTop (𝓝 b))
    (hBnorm : ∀ n, Kraus.IsNormal (B n)) (hinvB : ∀ n g, FixesMPV (F.tensor g) (B n))
    (C : MPSTensor d D) (hCnorm : Kraus.IsNormal C) (hinvC : ∀ g, FixesMPV (F.tensor g) C)
    (K : Matrix (Fin k) (Fin D) ℂ) (hKK : Kᴴ * K = 1) (hinter : ∀ i, Kᴴ * b i = C i * Kᴴ)
    (cdTilde : ActionData F C) (adHat : ∀ n, ActionData F (B n))
    (w₀ : ∀ g : G, Matrix (Fin (F.bondDim g * k)) (Fin k) ℂ)
    (hadHat_W : ∀ g : G, Tendsto (fun n ↦ (adHat n).W g) atTop (𝓝 (w₀ g)))
    (hlim_red : ∀ (g : G) (u : List (Fin d)),
      cdTilde.V g * Kraus.evalWord (actTensor (F.tensor g) C) u *
        (idKron (F.bondDim g) Kᴴ * w₀ g) = Kraus.evalWord C u * Kᴴ)
    (g h : G) :
    Tendsto (fun n ↦
      (PermutationCochains.twoCochainEquiv.symm ((adHat n).lSymbol fd) () g h /
        PermutationCochains.twoCochainEquiv.symm (cdTilde.lSymbol fd) () g h : ℂˣ).val)
      atTop (𝓝 (1 : ℂ)) := by
  classical
  let lCd : ℂˣ := PermutationCochains.twoCochainEquiv.symm (cdTilde.lSymbol fd) () g h
  let χg := F.bondDim g
  let χh := F.bondDim h
  obtain ⟨L₀, hL₀pos, hL₀inj⟩ := id hCnorm
  let m : ℕ := 2 * (χg * χh * k) + 2 * (χg * χh * D) + 1
  have hm_pos : 0 < m := by omega
  have htotal := isNBlkInjective_mul_of_isNBlkInjective C hm_pos hL₀inj
  obtain ⟨s, hs_ne⟩ := exists_evalWord_ne_zero_of_isNBlkInjective hDpos.ne' htotal
  let w : List (Fin d) := List.ofFn s
  have hw_len : w.length = m * L₀ := List.length_ofFn
  have hm_le : m ≤ w.length := hw_len ▸ Nat.le_mul_of_pos_right m hL₀pos
  have hw_gt_k : 2 * (χg * χh * k) < w.length := by dsimp only [m] at hm_le; omega
  have hw_gt_D : 2 * (χg * χh * D) < w.length := by dsimp only [m] at hm_le; omega
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, Kraus.evalWord C w i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hs_ne (Matrix.ext fun i j ↦ hall i j)
  let Lproj : Matrix (Fin D) (Fin (χg * χh * k)) ℂ := cdTilde.actV g h * idKron (χg * χh) Kᴴ
  let actW₀ : Matrix (Fin (χg * χh * k)) (Fin k) ℂ :=
    mulTensorAssocMatrix χg χh k * (idKron χg (w₀ h) * w₀ g)
  let fuseW₀ : Matrix (Fin (χg * χh * k)) (Fin k) ℂ := kronId (fd.W g h) k * w₀ (g * h)
  have hactW_tend : Tendsto (fun n ↦ actW (adHat n) g h) atTop (𝓝 actW₀) :=
    tendsto_matrix_mul tendsto_const_nhds
      (tendsto_matrix_mul (tendsto_idKron (hadHat_W h)) (hadHat_W g))
  have hfuseW_tend : Tendsto (fun n ↦ fuseW fd (adHat n) g h) atTop (𝓝 fuseW₀) :=
    tendsto_matrix_mul tendsto_const_nhds (hadHat_W (g * h))
  have hLHS_lim : Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) b) w *
      actW₀ * K = Kraus.evalWord C w := by
    have hinner : idKron χg (cdTilde.V h) *
        Kraus.evalWord (actTensor (F.tensor g) (actTensor (F.tensor h) C)) w *
        idKron χg (idKron χh Kᴴ * w₀ h) =
        Kraus.evalWord (actTensor (F.tensor g) C) w * idKron χg Kᴴ := by
      rw [show w = List.ofFn s from rfl, evalWord_actTensor, evalWord_actTensor,
        idKron_mul_submatrix_sum, submatrix_sum_mul_idKron, submatrix_sum_mul_idKron]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 1; exact hlim_red h (List.ofFn t)
    have hassoc : mulTensorAssocInvMatrix χg χh D * idKron (χg * χh) Kᴴ *
        mulTensorAssocMatrix χg χh k = idKron χg (idKron χh Kᴴ) := by
      rw [assocInv_mul_idKron, Matrix.mul_assoc, mulTensorAssocInvMatrix_mul_matrix, Matrix.mul_one]
    calc Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) b) w * actW₀ * K
        = cdTilde.actV g h *
            (idKron (χg * χh) Kᴴ *
              Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) b) w) *
            actW₀ * K := by simp only [Lproj, Matrix.mul_assoc]
      _ = cdTilde.V g * idKron χg (cdTilde.V h) *
            (mulTensorAssocInvMatrix χg χh D *
              Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) C) w) *
            idKron (χg * χh) Kᴴ *
            mulTensorAssocMatrix χg χh k * idKron χg (w₀ h) * w₀ g * K := by
          rw [idKron_mul_evalWord_actTensor_of_intertwine
            (mulTensor (F.tensor g) (F.tensor h)) b C K hinter w]
          simp only [ActionData.actV, actW₀, χg, χh, Matrix.mul_assoc]
      _ = cdTilde.V g * idKron χg (cdTilde.V h) *
            Kraus.evalWord (actTensor (F.tensor g) (actTensor (F.tensor h) C)) w *
            (mulTensorAssocInvMatrix χg χh D * idKron (χg * χh) Kᴴ *
              mulTensorAssocMatrix χg χh k) *
            idKron χg (w₀ h) * w₀ g * K := by
          rw [assocInvMatrix_mul_evalWord_actTensor_mulTensor (F.tensor g) (F.tensor h) C w]
          simp only [χg, χh, Matrix.mul_assoc]
      _ = cdTilde.V g * (idKron χg (cdTilde.V h) *
            Kraus.evalWord (actTensor (F.tensor g) (actTensor (F.tensor h) C)) w *
            idKron χg (idKron χh Kᴴ * w₀ h)) * w₀ g * K := by
          rw [hassoc, Matrix.mul_assoc, Matrix.mul_assoc, ← idKron_mul]
          simp only [Matrix.mul_assoc]
      _ = (cdTilde.V g * Kraus.evalWord (actTensor (F.tensor g) C) w *
            (idKron χg Kᴴ * w₀ g)) * K := by rw [hinner]; simp only [Matrix.mul_assoc]
      _ = Kraus.evalWord C w * (Kᴴ * K) := by rw [hlim_red g w, Matrix.mul_assoc]
      _ = Kraus.evalWord C w := by rw [hKK, Matrix.mul_one]
  have hRHS_lim : Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) b) w *
      fuseW₀ * K = (lCd : ℂ) • Kraus.evalWord C w := by
    have hdress : cdTilde.actV g h *
        Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) C) w =
        (lCd : ℂ) • (cdTilde.fuseV fd g h *
          Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) C) w) := by
      have hSameC : MPTensor.SameMPV₂Pos (actTensor (mulTensor (F.tensor g) (F.tensor h)) C) C :=
        ((hinvC g).mulTensor (hinvC h)).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl C)
      simpa only [lCd, ActionData.twoCochainEquiv_symm_lSymbol] using
        (isReduction_actV_actW cdTilde g h).mul_evalWord_eq_dressedScalar_smul
          (isReduction_fuseV_fuseW fd cdTilde g h) hCnorm hDpos hSameC w hw_gt_D
    calc Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) b) w * fuseW₀ * K
        = (cdTilde.actV g h *
            Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) C) w) *
            (idKron (χg * χh) Kᴴ * kronId (fd.W g h) k) * w₀ (g * h) * K := by
          simp only [Lproj, fuseW₀, χg, χh, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (idKron (F.bondDim g * F.bondDim h) Kᴴ)
              (Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) b) w),
            idKron_mul_evalWord_actTensor_of_intertwine
              (mulTensor (F.tensor g) (F.tensor h)) b C K hinter w]
          simp only [Matrix.mul_assoc]
      _ = (lCd : ℂ) • (cdTilde.V (g * h) *
            (kronId (fd.V g h) D *
              Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) C) w *
              kronId (fd.W g h) D) *
            (idKron (F.bondDim (g * h)) Kᴴ * w₀ (g * h)) * K) := by
          rw [hdress, ← kronId_mul_idKron (fd.W g h) Kᴴ]
          simp only [ActionData.fuseV, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (lCd : ℂ) • (cdTilde.V (g * h) *
            Kraus.evalWord (actTensor (F.tensor (g * h)) C) w *
            (idKron (F.bondDim (g * h)) Kᴴ * w₀ (g * h)) * K) := by
          rw [((fd.isReduction g h).actTensor_kronId C).evalWord w]
      _ = (lCd : ℂ) • (Kraus.evalWord C w * (Kᴴ * K)) := by
            rw [hlim_red (g * h) w, Matrix.mul_assoc]
      _ = (lCd : ℂ) • Kraus.evalWord C w := by rw [hKK, Matrix.mul_one]
  have hEvalW := tendsto_evalWord (tendsto_actTensor (mulTensor (F.tensor g) (F.tensor h)) hB) w
  have hLHS_tend : Tendsto (fun n ↦
      (Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (B n)) w *
        actW (adHat n) g h * K) i₀ j₀) atTop (𝓝 (Kraus.evalWord C w i₀ j₀)) := by
    have hm := tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_matrix_mul (tendsto_const_nhds (x := Lproj)) hEvalW) hactW_tend)
      (tendsto_const_nhds (x := K))
    simpa only [hLHS_lim] using tendsto_matrix_entry hm i₀ j₀
  have hRHS_tend : Tendsto (fun n ↦
      (Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (B n)) w *
        fuseW fd (adHat n) g h * K) i₀ j₀) atTop (𝓝 ((lCd : ℂ) * Kraus.evalWord C w i₀ j₀)) := by
    have hm := tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_matrix_mul (tendsto_const_nhds (x := Lproj)) hEvalW) hfuseW_tend)
      (tendsto_const_nhds (x := K))
    simpa only [hRHS_lim, Matrix.smul_apply, smul_eq_mul] using tendsto_matrix_entry hm i₀ j₀
  have hdiv_tend : Tendsto (fun n ↦
      (Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (B n)) w *
        fuseW fd (adHat n) g h * K) i₀ j₀ /
      ((Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (B n)) w *
        actW (adHat n) g h * K) i₀ j₀ * (lCd : ℂ))) atTop (𝓝 (1 : ℂ)) := by
    have hden_ne : Kraus.evalWord C w i₀ j₀ * (lCd : ℂ) ≠ 0 := mul_ne_zero hij₀ lCd.ne_zero
    have h1 := hRHS_tend.div (hLHS_tend.mul tendsto_const_nhds) hden_ne
    have hval : (lCd : ℂ) * Kraus.evalWord C w i₀ j₀ /
        (Kraus.evalWord C w i₀ j₀ * (lCd : ℂ)) = 1 := by rw [mul_comm, div_self hden_ne]
    rwa [hval] at h1
  refine hdiv_tend.congr' ?_
  filter_upwards [hLHS_tend.eventually_ne hij₀] with n hLn
  have hrel := evalWord_mul_actW_eq_inv_lSymbol_smul fd (adHat n) (hBnorm n) hkpos (hinvB n)
    g h w hw_gt_k
  let lAd : ℂˣ := PermutationCochains.twoCochainEquiv.symm ((adHat n).lSymbol fd) () g h
  have hrel_ij : (Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (B n)) w *
      actW (adHat n) g h * K) i₀ j₀ =
      (lAd : ℂ)⁻¹ *
        (Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (B n)) w *
          fuseW fd (adHat n) g h * K) i₀ j₀ := by
    simpa only [lAd, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc] using congrArg (fun M ↦ (Lproj * M * K) i₀ j₀) hrel
  have hLn_ne : (lAd : ℂ) ≠ 0 := lAd.ne_zero
  have hCd_ne : (lCd : ℂ) ≠ 0 := lCd.ne_zero
  rw [hrel_ij] at hLn ⊢
  change _ = (lAd / lCd : ℂˣ).val
  rw [Units.val_div_eq_div_val]
  have hRne : (Lproj * Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (B n)) w *
      fuseW fd (adHat n) g h * K) i₀ j₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hLn; exact hLn rfl
  field_simp

/-- Sequence stability of relative `L`-symbols across changing minimal bond dimensions:
if `B n → b` is a convergent sequence of unital normal `F`-invariant tensors with faithful
stationary densities `σ n → τ`, the limiting transfer operator has simple fixed eigenvalue one
and non-unit spectrum strictly inside the unit disk, and the stationary-support compression `C`
of `b` is gauge-phase equivalent to a normal reference tensor `A`, then the relative `L`-symbols
of `B n` and `A` are eventually two-coboundaries.

Source context: arXiv:2203.12563, Section 4, lines 1361--1390; arXiv:2502.20257, line 3970. -/
theorem eventually_relative_lSymbol_isMulCoboundary₂_of_tendsto_unital
    {G : Type} [Group G] [Finite G] {d D k E : ℕ} [NeZero D] [NeZero k]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    (A : MPSTensor d D) (hA : Kraus.IsNormal A)
    (hinvA : ∀ g, FixesMPV (F.tensor g) A) (ad₀ : ActionData F A)
    (B : ℕ → MPSTensor d k) (b : MPSTensor d k)
    (hB : Tendsto B atTop (𝓝 b))
    (hBnorm : ∀ n, Kraus.IsNormal (B n)) (hBU : ∀ n, Kraus.IsUnital (B n))
    (hBsimple : ∀ n, (Kraus.mapLM (B n)).charpoly.rootMultiplicity 1 = 1)
    (hBspec : ∀ n, ∀ z ∈ spectrum ℂ (Kraus.mapLM (B n)), z ≠ 1 → ‖z‖ < 1)
    (hinvB : ∀ n g, FixesMPV (F.tensor g) (B n)) (ad : ∀ n, ActionData F (B n))
    (hbU : Kraus.IsUnital b)
    (hbDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM b) 1) = 1)
    (hbSpec : ∀ z ∈ spectrum ℂ (Kraus.mapLM b), z ≠ 1 → ‖z‖ < 1)
    (σ : ℕ → Matrix (Fin k) (Fin k) ℂ) (hσ : ∀ n, (σ n).PosDef)
    (hσTr : ∀ n, (σ n).trace = 1) (hσFix : ∀ n, Kraus.adjointMap (B n) (σ n) = σ n)
    (τ : Matrix (Fin k) (Fin k) ℂ) (hτ : τ.PosSemidef) (hτTr : τ.trace = 1)
    (hτFix : Kraus.adjointMap b τ = τ) (hστ : Tendsto σ atTop (𝓝 τ))
    (K : Matrix (Fin k) (Fin E) ℂ) (hK : K.IsIsometry) (hSupport : K * Kᴴ = hτ.supportProj)
    (C : MPSTensor d E) (hC : ∀ i, C i = Kᴴ * b i * K)
    (hDE : D = E) (hGauge : MPTensor.GaugePhaseEquiv A (hDE ▸ C)) :
    ∀ᶠ n in atTop, groupCohomology.IsMulCoboundary₂
      (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm ((ad n).lSymbol fd) () p.1 p.2 /
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) := by
  classical
  subst hDE
  have hGauge' : MPTensor.GaugePhaseEquiv A C := hGauge
  have hDpos : 0 < D := NeZero.pos D
  have hkpos : 0 < k := NeZero.pos k
  have hKK : Kᴴ * K = 1 := hK
  obtain ⟨hinter, hinterAdj, hCU, hτC_pd, hτC_tr, hτC_fix, hKτ, hCsimple, hCspec⟩ :=
    support_compression_properties b hbU hbDim hbSpec τ hτ hτTr hτFix K hK hSupport C hC
  let τC : Matrix (Fin D) (Fin D) ℂ := Kᴴ * τ * K
  obtain ⟨cd₀, hcd₀_eq⟩ :=
    exists_actionData_lSymbol_eq_of_gaugePhaseEquiv hA hDpos hinvA hGauge' fd ad₀
  have hCnorm : Kraus.IsNormal C := isNormal_of_gaugePhaseEquiv hA hGauge'
  have hinvC : ∀ g, FixesMPV (F.tensor g) C := fun g ↦
    fixesMPV_of_gaugePhaseEquiv (F.tensor g) hGauge' (hinvA g)
  obtain ⟨cdTilde, hcdTilde⟩ :=
    exists_spectral_actionData hCnorm hCU hCsimple hCspec τC hτC_pd hτC_tr hτC_fix hinvC
  choose adTilde hadTilde using fun n ↦
    exists_spectral_actionData (hBnorm n) (hBU n) (hBsimple n) (hBspec n)
      (σ n) (hσ n) (hσTr n) (hσFix n) (hinvB n)
  have hinvb : ∀ g, FixesMPV (F.tensor g) b := by
    intro g N hN
    have hmpv : Tendsto (fun n ↦ (fun s : Fin N → Fin d ↦ MPTensor.mpv (B n) s))
        atTop (𝓝 (fun s : Fin N → Fin d ↦ MPTensor.mpv b s)) :=
      tendsto_pi_nhds.mpr fun s ↦ tendsto_matrix_trace (tendsto_evalWord hB (List.ofFn s))
    have hmul : Tendsto (fun n ↦
          mpo (F.tensor g) N *ᵥ (fun s : Fin N → Fin d ↦ MPTensor.mpv (B n) s))
        atTop (𝓝 (mpo (F.tensor g) N *ᵥ (fun s : Fin N → Fin d ↦ MPTensor.mpv b s))) :=
      tendsto_pi_nhds.mpr fun s ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact tendsto_finsetSum _ fun t _ ↦ tendsto_const_nhds.mul (tendsto_pi_nhds.mp hmpv t)
    exact tendsto_nhds_unique hmul (hmpv.congr fun n ↦ (hinvB n g N hN).symm)
  have hbsimple : (Kraus.mapLM b).charpoly.rootMultiplicity 1 = 1 :=
    simple_fixedEigenvalue_of_unital_positive (Kraus.mapLM b)
      (Kraus.isPositiveMap_mapLM b) (Kraus.map_one_of_isUnital b hbU) hbDim
  let Lsupp : ∀ g : G, Matrix (Fin k) (Fin (F.bondDim g * k)) ℂ := fun g ↦
    K * (τC * cdTilde.V g) * idKron (F.bondDim g) Kᴴ
  obtain ⟨w₀, hw₀_all⟩ := exists_limit_fixed_and_conv B b hB hinvb hbsimple C K hKK hinter
    hinterAdj τC cdTilde hcdTilde σ adTilde hadTilde
  let cg : G → ℕ → ℂ := fun g n ↦ Matrix.trace (Lsupp g * (adTilde n).W g)
  have hconv_g : ∀ g : G,
      (∀ᶠ n in atTop, cg g n ≠ 0) ∧
      Tendsto (fun n ↦ (cg g n)⁻¹ • (adTilde n).W g) atTop (𝓝 (w₀ g)) ∧
      Tendsto (fun n ↦ cg g n • (σ n * (adTilde n).V g)) atTop (𝓝 (Lsupp g)) := fun g ↦
    ⟨(hw₀_all g).2.2.1, (hw₀_all g).2.2.2.1, (hw₀_all g).2.2.2.2⟩
  have hlim_red : ∀ (g : G) (u : List (Fin d)),
      cdTilde.V g * Kraus.evalWord (actTensor (F.tensor g) C) u *
        (idKron (F.bondDim g) Kᴴ * w₀ g) = Kraus.evalWord C u * Kᴴ := by
    intro g u
    have h1 : Lsupp g * Kraus.evalWord (actTensor (F.tensor g) b) u * w₀ g =
        τ * Kraus.evalWord b u := by
      have htl := tendsto_matrix_mul
        (tendsto_matrix_mul (hconv_g g).2.2
          (tendsto_evalWord (tendsto_actTensor (F.tensor g) hB) u))
        (hconv_g g).2.1
      have htr := tendsto_matrix_mul hστ (tendsto_evalWord hB u)
      refine tendsto_nhds_unique (htl.congr' ?_) htr
      filter_upwards [(hconv_g g).1] with n hcn
      calc (cg g n • (σ n * (adTilde n).V g)) *
            Kraus.evalWord (actTensor (F.tensor g) (B n)) u *
            ((cg g n)⁻¹ • (adTilde n).W g)
          = ((cg g n)⁻¹ * cg g n) • (σ n *
              ((adTilde n).V g * Kraus.evalWord (actTensor (F.tensor g) (B n)) u *
                (adTilde n).W g)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = σ n * Kraus.evalWord (B n) u := by
            rw [inv_mul_cancel₀ hcn, one_smul, ((adTilde n).isReduction g).evalWord u]
    have hτC_inv : τC⁻¹ * τC = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hτC_pd.isUnit)
    have h2 := congrArg (fun M ↦ τC⁻¹ * Kᴴ * M) h1
    have hLHS : τC⁻¹ * Kᴴ * (Lsupp g * Kraus.evalWord (actTensor (F.tensor g) b) u * w₀ g) =
        cdTilde.V g * Kraus.evalWord (actTensor (F.tensor g) C) u *
          (idKron (F.bondDim g) Kᴴ * w₀ g) := by
      calc τC⁻¹ * Kᴴ * (K * (τC * cdTilde.V g) * idKron (F.bondDim g) Kᴴ *
              Kraus.evalWord (actTensor (F.tensor g) b) u * w₀ g)
          = (τC⁻¹ * ((Kᴴ * K) * τC)) * cdTilde.V g *
              (idKron (F.bondDim g) Kᴴ * Kraus.evalWord (actTensor (F.tensor g) b) u) * w₀ g := by
            simp only [Matrix.mul_assoc]
        _ = cdTilde.V g * Kraus.evalWord (actTensor (F.tensor g) C) u *
              (idKron (F.bondDim g) Kᴴ * w₀ g) := by
            rw [hKK, Matrix.one_mul, hτC_inv, Matrix.one_mul,
              idKron_mul_evalWord_actTensor_of_intertwine (F.tensor g) b C K hinter u]
            simp only [Matrix.mul_assoc]
    have hRHS : τC⁻¹ * Kᴴ * (τ * Kraus.evalWord b u) = Kraus.evalWord C u * Kᴴ := by
      calc τC⁻¹ * Kᴴ * (τ * Kraus.evalWord b u)
          = τC⁻¹ * ((Kᴴ * τ) * Kraus.evalWord b u) := by simp only [Matrix.mul_assoc]
        _ = (τC⁻¹ * τC) * (Kᴴ * Kraus.evalWord b u) := by
            rw [hKτ]; simp only [τC, Matrix.mul_assoc]
        _ = Kraus.evalWord C u * Kᴴ := by
            rw [hτC_inv, Matrix.one_mul, evalWord_intertwine_of_letter b C K hinter u]
    rw [← hLHS, ← hRHS]
    exact h2
  let _ : Fintype G := Fintype.ofFinite G
  have hev_all : ∀ᶠ n in atTop, ∀ g : G, cg g n ≠ 0 :=
    Filter.eventually_all.mpr (fun g : G ↦ (hconv_g g).1)
  let adHat : ∀ n, ActionData F (B n) := fun n ↦
    if h : ∀ g : G, cg g n ≠ 0 then
      { V := fun g ↦ cg g n • (adTilde n).V g
        W := fun g ↦ (cg g n)⁻¹ • (adTilde n).W g
        isReduction := fun g ↦ by
          rw [MPTensor.IsReduction.iff_forall_evalWord]
          intro u
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            inv_mul_cancel₀ (h g), one_smul, ((adTilde n).isReduction g).evalWord u] }
    else adTilde n
  have hadHat_W : ∀ g : G, Tendsto (fun n ↦ (adHat n).W g) atTop (𝓝 (w₀ g)) := by
    intro g
    refine (hconv_g g).2.1.congr' ?_
    filter_upwards [hev_all] with n hn
    simp only [adHat, dite_eq_left hn]
  have hlSym_tend : ∀ g h : G,
      Tendsto (fun n ↦
        (PermutationCochains.twoCochainEquiv.symm ((adHat n).lSymbol fd) () g h /
          PermutationCochains.twoCochainEquiv.symm (cdTilde.lSymbol fd) () g h : ℂˣ).val)
        atTop (𝓝 (1 : ℂ)) :=
    tendsto_relative_lSymbol_one_of_limit_reduction hDpos hkpos fd B b hB hBnorm hinvB C hCnorm
      hinvC K hKK hinter cdTilde adHat w₀ hadHat_W hlim_red
  have hcoc_hat : ∀ n, groupCohomology.IsMulCocycle₂
      (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm ((adHat n).lSymbol fd) () p.1 p.2 /
          PermutationCochains.twoCochainEquiv.symm (cdTilde.lSymbol fd) () p.1 p.2) :=
    fun n ↦ ActionData.relative_lSymbol_isMulCocycle₂ hF (hBnorm n) hCnorm hkpos hDpos
      (hinvB n) hinvC fd (adHat n) cdTilde
  have hev_cob := eventually_isMulCoboundary₂_of_tendsto_one
    (fun n p ↦
      PermutationCochains.twoCochainEquiv.symm ((adHat n).lSymbol fd) () p.1 p.2 /
        PermutationCochains.twoCochainEquiv.symm (cdTilde.lSymbol fd) () p.1 p.2)
    hcoc_hat hlSym_tend
  have h1coc : groupCohomology.IsMulCocycle₂ (1 : ScalarCocycle G) :=
    (isMulCocycle₂_iff (1 : ScalarCocycle G)).2 fun _ _ _ ↦ by simp
  filter_upwards [hev_cob] with n hcob
  have hgauge := ActionData.relative_lSymbol_isMulCoboundary₂_div hF (hBnorm n) hCnorm hkpos hDpos
    (hinvB n) hinvC fd fd (adHat n) (ad n) cdTilde cd₀
  have hcoc_ad : groupCohomology.IsMulCocycle₂
      (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm ((ad n).lSymbol fd) () p.1 p.2 /
          PermutationCochains.twoCochainEquiv.symm (cd₀.lSymbol fd) () p.1 p.2) :=
    ActionData.relative_lSymbol_isMulCocycle₂ hF (hBnorm n) hCnorm hkpos hDpos
      (hinvB n) hinvC fd (ad n) cd₀
  have hEq : (fun p : G × G ↦
      PermutationCochains.twoCochainEquiv.symm ((ad n).lSymbol fd) () p.1 p.2 /
        PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) =
      (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm ((ad n).lSymbol fd) () p.1 p.2 /
          PermutationCochains.twoCochainEquiv.symm (cd₀.lSymbol fd) () p.1 p.2) := by
    funext p; rw [hcd₀_eq p.1 p.2]
  rw [hEq]
  have hH2_eq := (H2π_eq_iff_isMulCoboundary₂_div hcoc_ad (hcoc_hat n)).2 hgauge
  have hH2_zero : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ (hcoc_hat n)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ h1coc) := by
    apply (H2π_eq_iff_isMulCoboundary₂_div (hcoc_hat n) h1coc).2
    simpa only [div_one] using hcob
  have hfinal := (H2π_eq_iff_isMulCoboundary₂_div hcoc_ad h1coc).1 (hH2_eq.trans hH2_zero)
  simpa only [div_one] using hfinal

end SequenceStability

end TNLean.MPS.LSymbolSequenceStability
