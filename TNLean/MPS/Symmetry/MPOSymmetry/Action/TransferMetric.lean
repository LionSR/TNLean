/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.CollatzWielandt
public import TNLean.MPS.Operator.Boundary.NormalAdjointBoundary
public import TNLean.MPS.Operator.BoundaryDecompositionOperations
public import TNLean.MPS.Symmetry.MPOSymmetry.Action.PhysicalSimilarity
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.SymmetricBoundary
public import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Irreducible.AdjointFamily

/-!
# The transfer metric of a family of blocks

Every block `A_x` of a block-injective tensor has a transfer map `Y ↦ ∑ i, A_x^i Y A_x^i†` with a
positive eigenvector `ρ_x` on the right and `Λ_x` on the left, for one positive eigenvalue `r_x`.
The pair is the metric in which the physical adjoint of a matrix product operator acts on the
blocks (`MPSTensor.MPOSymmetry.SliceAction.metricAdjoint`). This requires that an operator taking
the block `x` to the block `y` satisfies `r_x = r_y`.

For the operators `O_a` of a fusion ring whose unit fixes every block this holds for every label
(`MPSTensor.MPOSymmetry.TransferMetric.radius_eq_of_isFusionRing`). A single label need not have
reciprocal transitions; the direct sum of all labels has, because "some label takes `x` to `y`" is
an equivalence relation, and the direct sum of the physical adjoints is again a sum of all labels.

Source context: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, line 1236 (unit and
duality of the symmetry) and lines 1690–1777.
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker BigOperators ComplexOrder MatrixOrder

namespace MPSTensor.MPOSymmetry

variable {d s : ℕ} {D : Fin s → ℕ}

/-- Positive transfer eigenvectors of a family of blocks, normalized by `tr(Λ_x ρ_x) = 1`. -/
structure TransferMetric (A : ∀ x : Fin s, MPSTensor d (D x)) (r : Fin s → ℝ)
    (ρ Λ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ) : Prop where
  /-- The transfer eigenvalues are positive. -/
  radius_pos : ∀ x, 0 < r x
  /-- `ρ x` is an eigenvector of the transfer map. -/
  right : ∀ x, blockTransfer A x x (ρ x) = (r x : ℂ) • ρ x
  /-- `Λ x` is an eigenvector of the adjoint transfer map. -/
  left : ∀ x, ∑ i, (A x i)ᴴ * Λ x * A x i = (r x : ℂ) • Λ x
  /-- `ρ x` is positive definite. -/
  right_posDef : ∀ x, (ρ x).PosDef
  /-- `Λ x` is positive definite. -/
  left_posDef : ∀ x, (Λ x).PosDef
  /-- The normalization. -/
  trace : ∀ x, (Λ x * ρ x).trace = 1

/-- A family of jointly spanning blocks has a transfer metric.
Source context: arXiv:2203.12563, Section 2 (block-injective tensors). -/
theorem exists_transferMetric {A : ∀ x : Fin s, MPSTensor d (D x)}
    (hspan : WordTupleSpanTop A 1) (hD : ∀ x, 0 < D x) :
    ∃ r ρ Λ, TransferMetric A r ρ Λ := by
  have key (x : Fin s) : ∃ (r : ℝ) (ρ Λ : Matrix (Fin (D x)) (Fin (D x)) ℂ), 0 < r ∧
      ∑ i, A x i * ρ * (A x i)ᴴ = (r : ℂ) • ρ ∧ ∑ i, (A x i)ᴴ * Λ * A x i = (r : ℂ) • Λ ∧
      ρ.PosDef ∧ Λ.PosDef ∧ (Λ * ρ).trace = 1 := by
    have : NeZero (D x) := ⟨(hD x).ne'⟩
    have hinj : Kraus.IsInjective (A x) := hspan.isInjective_one x
    have hpos : IsPositiveMap (Kraus.mapLM (A x)) := Kraus.isPositiveMap_mapLM _
    have hirr := isIrreducibleMap_transferMap_of_isNormal (A x) hinj.isNormal
    have hne : Kraus.mapLM (A x) ≠ 0 := fun h0 ↦ by
      have hA : ∀ i, A x i = 0 := by
        have h1 : (∑ i, A x i * (A x i)ᴴ).trace = 0 := by
          have := congrArg Matrix.trace (LinearMap.congr_fun h0 1)
          simpa [Kraus.mapLM_apply, Kraus.map] using this
        rw [Matrix.trace_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          (Matrix.posSemidef_self_mul_conjTranspose (A x i)).trace_nonneg] at h1
        exact fun i ↦ Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (h1 i (Finset.mem_univ i))
      have htop : (1 : Matrix (Fin (D x)) (Fin (D x)) ℂ) ∈ Submodule.span ℂ (Set.range (A x)) :=
        hinj ▸ Submodule.mem_top
      have hr : Set.range (A x) ⊆ {0} := by rintro _ ⟨i, rfl⟩; exact hA i
      have := Submodule.span_mono (R := ℂ) hr htop
      rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
      exact one_ne_zero this
    obtain ⟨ρ, r, -, hr, hρ, hρe, -⟩ :=
      exists_posDef_eigenvector_of_irreducible_positive_of_ne_zero _ hpos hirr hne
    obtain ⟨Λ, hΛ, hΛe⟩ :=
      exists_posDef_traceAdjointMap_eigenvector_at_perron _ hpos hirr hr hρ hρe
    rw [Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose] at hΛe
    have htr : 0 < (Λ * ρ).trace := hΛ.trace_mul_pos_of_posSemidef_of_ne_zero
      hρ.posSemidef fun h0 ↦ by simpa [h0] using hρ.trace_pos
    refine ⟨r, ρ, ((Λ * ρ).trace)⁻¹ • Λ, hr, by simpa [Kraus.mapLM_apply, Kraus.map] using hρe, ?_,
      hρ, hΛ.smul (inv_pos.mpr htr), ?_⟩
    · have hΛe' : ∑ i, (A x i)ᴴ * Λ * A x i = (r : ℂ) • Λ := by
        simpa [Kraus.mapLM_apply, Kraus.map] using hΛe
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, hΛe', smul_comm (r : ℂ)]
    · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']
  choose r ρ Λ h₁ h₂ h₃ h₄ h₅ h₆ using key
  exact ⟨r, ρ, Λ, h₁, h₂, h₃, h₄, h₅, h₆⟩

namespace TransferMetric

variable {A : ∀ x : Fin s, MPSTensor d (D x)} {r : Fin s → ℝ}
  {ρ Λ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ}

theorem fixedPoints_right (h : TransferMetric A r ρ Λ) (hspan : WordTupleSpanTop A 1) :
    FixedPoints A (fun x ↦ (r x : ℂ)) ρ :=
  .of_span ((wordTupleSpanTop_one_iff A).mp hspan) h.radius_pos h.right h.left h.right_posDef
    h.left_posDef

theorem fixedPoints_left (h : TransferMetric A r ρ Λ) (hspan : WordTupleSpanTop A 1) :
    FixedPoints (fun x i ↦ (A x i)ᵀ) (fun x ↦ (r x : ℂ)) (fun x ↦ (Λ x)ᵀ) := by
  have hct {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) : Mᵀᴴ = Mᴴᵀ := rfl
  refine .of_span (Λ := fun x ↦ (ρ x)ᵀ) ?_ h.radius_pos (fun x ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ (h.left_posDef x).transpose) (fun x ↦ (h.right_posDef x).transpose)
  · let f : (∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ) →ₗ[ℂ] ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ :=
      { toFun := fun M x ↦ (M x)ᵀ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hr : (Set.range fun i x ↦ (A x i)ᵀ) = f '' Set.range fun i x ↦ A x i := by
      rw [← Set.range_comp]; rfl
    rw [hr, Submodule.span_image, (wordTupleSpanTop_one_iff A).mp hspan, Submodule.map_top,
      LinearMap.range_eq_top]
    exact fun M ↦ ⟨fun x ↦ (M x)ᵀ, rfl⟩
  · have := congrArg Matrix.transpose (h.left x)
    simpa [blockTransfer, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.mul_assoc, hct]
      using this
  · have := congrArg Matrix.transpose (h.right x)
    simpa [blockTransfer, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.mul_assoc, hct]
      using this

section Family

variable {ι : Type*} {χ : ι → ℕ} {M M' : ι → Fin s → Fin s → ℕ} {T : ∀ a, MPOTensor d (χ a)}
  {V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
  {W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
  {V' : ∀ a x y, Fin (M' a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
  {W' : ∀ a x y, Fin (M' a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}

/-- A family of operators and their physical adjoints with reciprocal transitions takes a block
only to blocks of the same transfer eigenvalue. -/
theorem radius_eq (h : TransferMetric A r ρ Λ) (hD : ∀ x, 0 < D x)
    (hA : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2))
    (hA' : ∀ a x, IsBiorthogonalDecomposition
      (MPOTensor.actTensor (MPOTensor.physicalAdjointTensor (T a)) (A x))
      (fun q : (y : Fin s) × Fin (M' a x y) ↦ A q.1)
      (fun q ↦ V' a x q.1 q.2) (fun q ↦ W' a x q.1 q.2))
    (hrec : ∀ x y, (∃ a, 0 < M a x y) ↔ ∃ a, 0 < M' a y x)
    {a : ι} {x y : Fin s} (hxy : 0 < M a x y) : r x = r y := by
  have : ∀ x, Nonempty (Fin (D x)) := fun x ↦ ⟨⟨0, hD x⟩⟩
  refine SliceAction.perron_eq
    (fun a ↦ (forall_isBiorthogonalDecomposition_actTensor_iff _ _ _ _).mp (hA a))
    (fun a ↦ (forall_isBiorthogonalDecomposition_actTensor_iff _ _ _ _).mp (hA' a))
    h.radius_pos h.right h.left h.right_posDef h.left_posDef (fun x y ↦ ?_) a x y ⟨0, hxy⟩
  simpa only [← Fin.pos_iff_nonempty] using hrec x y

/-- The metric adjoints of the action maps are action maps of the physical adjoint.
Source context: arXiv:2203.12563, Section 5, lines 1690–1777. -/
theorem isBiorthogonalDecomposition_physicalAdjoint (h : TransferMetric A r ρ Λ)
    (hspan : WordTupleSpanTop A 1) (a : ι)
    (hA : ∀ x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2))
    (hA' : ∀ x, IsBiorthogonalDecomposition
      (MPOTensor.actTensor (MPOTensor.physicalAdjointTensor (T a)) (A x))
      (fun q : (y : Fin s) × Fin (M' a x y) ↦ A q.1)
      (fun q ↦ V' a x q.1 q.2) (fun q ↦ W' a x q.1 q.2))
    (hr : ∀ x y, 0 < M a x y → r x = r y) (hr' : ∀ x y, 0 < M' a x y → r x = r y) (x : Fin s) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (MPOTensor.physicalAdjointTensor (T a)) (A x))
      (fun q : (y : Fin s) × Fin (M a y x) ↦ A q.1)
      (fun q ↦ ofAnalysisSlice (M := fun y x ↦ M a x y)
        (fun y x μ β ↦ (Λ x)⁻¹ * (analysisSlice (V a) x y μ β)ᴴ * Λ y) x q.1 q.2)
      (fun q ↦ ofSynthesisSlice (M := fun y x ↦ M a x y)
        (fun y x μ β ↦ ρ y * (synthesisSlice (W a) x y μ β)ᴴ * (ρ x)⁻¹) x q.1 q.2) := by
  refine (forall_isBiorthogonalDecomposition_actTensor_iff (M := fun y x ↦ M a x y)
    _ _ _ _).mpr ?_ x
  rw [synthesisSlice_ofSynthesisSlice, analysisSlice_ofAnalysisSlice]
  exact SliceAction.metricAdjoint
    ((forall_isBiorthogonalDecomposition_actTensor_iff _ _ _ _).mp hA)
    ((forall_isBiorthogonalDecomposition_actTensor_iff _ _ _ _).mp hA')
    (h.fixedPoints_right hspan) (h.fixedPoints_left hspan) h.right_posDef h.left_posDef h.trace
    (fun x y μ ↦ by exact_mod_cast hr x y μ.pos) (fun x y μ ↦ by exact_mod_cast hr' x y μ.pos)

end Family

end TransferMetric

/-- **Dual labels act through the physical adjoint.** For a periodic adjoint family of normal
operator tensors, the physical adjoint of `T_a` acts on the blocks with the transitions of the dual
label. Source: arXiv:2203.12563, line 1236 (the dual of a block) and `fusiontensors2`. -/
theorem exists_isBiorthogonalDecomposition_physicalAdjoint {ι : Type*} {χ : ι → ℕ}
    {M : ι → Fin s → Fin s → ℕ} {T : ∀ a, MPOTensor d (χ a)} {dual : ι → ι}
    (hdual : Function.Involutive dual) (hper : MPOTensor.IsPeriodicAdjointFamily T dual)
    (hnormal : ∀ a, Kraus.IsNormal (T a)) (hχ : ∀ a, 0 < χ a)
    {A : ∀ x : Fin s, MPSTensor d (D x)}
    {V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2)) (a : ι) :
    ∃ (V' : ∀ x y, Fin (M (dual a) x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
      (W' : ∀ x y, Fin (M (dual a) x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
      ∀ x, IsBiorthogonalDecomposition
        (MPOTensor.actTensor (MPOTensor.physicalAdjointTensor (T a)) (A x))
        (fun q : (y : Fin s) × Fin (M (dual a) x y) ↦ A q.1)
        (fun q ↦ V' x q.1 q.2) (fun q ↦ W' x q.1 q.2) := by
  obtain ⟨P, Q, hPQ, -, hT, -⟩ := hper.exists_boundaryGauge hdual hnormal hχ a
  have hdec : IsBiorthogonalDecomposition (MPOTensor.physicalAdjointTensor (T a))
      (fun _ : Unit ↦ T (dual a)) (fun _ ↦ P) (fun _ ↦ Q) :=
    ⟨fun _ ↦ hPQ, fun c b hcb ↦ (hcb rfl).elim, fun ⟨i, j⟩ ↦ by simpa using hT i j⟩
  refine ⟨fun x y μ ↦ V (dual a) x y μ * MPOTensor.kronId P (D x),
    fun x y μ ↦ MPOTensor.kronId Q (D x) * W (dual a) x y μ, fun x ↦ ?_⟩
  have h₁ := hdec.actTensor_kronId (A x)
  have h₂ := hA (dual a) x
  have hmid (q q' : (y : Fin s) × Fin (M (dual a) x y)) :
      V (dual a) x q.1 q.2 * MPOTensor.kronId P (D x) *
        (MPOTensor.kronId Q (D x) * W (dual a) x q'.1 q'.2) =
      V (dual a) x q.1 q.2 * W (dual a) x q'.1 q'.2 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (MPOTensor.kronId P (D x)), h₁.retract (),
      Matrix.one_mul]
  refine ⟨fun q ↦ (hmid q q).trans (h₂.retract q),
    fun q q' hq ↦ (hmid q q').trans (h₂.orthogonal q q' hq), fun i ↦ ?_⟩
  rw [h₁.letter i]
  simp only [Finset.univ_unique, Finset.sum_singleton, h₂.letter i, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

/-- **Labels of a fusion ring preserve the transfer eigenvalue.** The operators form a periodic
adjoint family with a fusion ring, and the unit fixes every block.
Source context: arXiv:2203.12563, line 1236 and lines 1801–1803. -/
theorem TransferMetric.radius_eq_of_isFusionRing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {χ : ι → ℕ} {M : ι → Fin s → Fin s → ℕ} {T : ∀ a, MPOTensor d (χ a)} {dual : ι → ι}
    {N : ι → ι → ι → ℕ} {e : ι} (hN : MPOTensor.IsFusionRing N e dual)
    (hM : MPOTensor.IsNIMRep N M) (hunit : ∀ x y, M e x y = if x = y then 1 else 0)
    (hper : MPOTensor.IsPeriodicAdjointFamily T dual)
    (hnormal : ∀ a, Kraus.IsNormal (T a)) (hχ : ∀ a, 0 < χ a)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {r : Fin s → ℝ}
    {ρ Λ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ} (h : TransferMetric A r ρ Λ)
    (hD : ∀ x, 0 < D x)
    {V : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {W : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (T a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ V a x q.1 q.2) (fun q ↦ W a x q.1 q.2))
    {a : ι} {x y : Fin s} (hxy : 0 < M a x y) : r x = r y := by
  choose V' W' hA' using
    exists_isBiorthogonalDecomposition_physicalAdjoint hN.dual_dual hper hnormal hχ hA
  refine h.radius_eq (M' := fun a ↦ M (dual a)) hD hA hA' (fun x y ↦ ?_) hxy
  refine ⟨fun hxy ↦ ?_, fun ⟨a, ha⟩ ↦ hM.exists_pos_symm hN hunit ⟨dual a, ha⟩⟩
  obtain ⟨b, hb⟩ := hM.exists_pos_symm hN hunit hxy
  exact ⟨dual b, by rwa [hN.dual_dual]⟩

end MPSTensor.MPOSymmetry
