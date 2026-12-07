/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointNonisometricWeakHopfRealization

/-!
# Virtual-bond gauge transport to unitary endpoint canonical form

Shows that the column-unitarity requirement on endpoint MPOs `O₀, O₁` is invariant under
arbitrary invertible virtual-bond gauge transformations `O a (i, j) ↦ (X a)⁻¹ * O a (i, j) * X a`:

* `virtualBondGaugeMPO`: virtual-bond similarity conjugation of an MPO tensor.
* `mpo_virtualBondGaugeMPO`, `isNormal_virtualBondGaugeMPO`,
  `blocksNotGaugePhaseEquiv_virtualBondGaugeMPO`, `isPeriodicAdjointFamily_virtualBondGaugeMPO`:
  virtual-bond conjugation preserves periodic physical operators `mpo`, normality, pairwise
  gauge-phase distinctness, and periodic physical adjoint duality.
* `virtualBondGaugeFusionAnalysis`, `virtualBondGaugeFusionSynthesis`,
  `isBiorthogonalDecomposition_virtualBondGaugeFusion`, `virtualBondGaugeActionAnalysis`,
  `virtualBondGaugeActionSynthesis`, `isBiorthogonalDecomposition_virtualBondGaugeAction`:
  explicit transport of raw exact biorthogonal fusion and action decompositions.
* `actionLMatrix_virtualBondGauge`: `actionLMatrix` is verbatim invariant under virtual-bond
  gauge transport.
* `exists_isPeriodicAdjointFamily_of_virtualGauge_unitary`: any normal MPO family with a fusion
  unit channel that is virtually gauge-equivalent to a column-unitary family automatically obeys
  `MPOTensor.IsPeriodicAdjointFamily O dual`.
* `exists_weightedBNSWeakHopf_of_virtualGauge_unitary`: rescues raw non-unitary endpoint MPOs
  that are virtually gauge-equivalent to column-unitary MPOs, constructing gauge-equivalent
  unitary endpoint MPOs with identical periodic operators `mpo`, isometric fusion and action
  intertwiners, `WeightedFrobeniusReciprocity`, and all 15 Böhm--Nill--Szlachányi
  `C*`-weak-Hopf axioms without assuming `hO_col`, `hO_row`, `hIsoF`, `hIsoA`, or
  `IsPeriodicAdjointFamily` on the raw endpoint tensors.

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
open MPSTensor (BlocksNotGaugePhaseEquiv)
open MPOTensor (actTensor mulTensor actionLMatrix kronId idKron
  mulTensorAssocInvMatrix fusionThenActionSynthesis sequentialActionAnalysis
  ActionLMatrixGaugeEquiv)

noncomputable section

namespace MPSTensor.MPOSymmetry

section VirtualBondGaugeTransport

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private def kronMat {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

private theorem kronMat_mul {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    kronMat A₁ B₁ * kronMat A₂ B₂ = kronMat (A₁ * A₂) (B₁ * B₂) := by
  ext p q
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [kronMat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem kronMat_one {m n : ℕ} :
    kronMat (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext p q
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [kronMat, Matrix.one_apply, h1, h2]

private theorem kronId_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) (l : ℕ) :
    kronId A l * kronId B l = kronId (A * B) l := by
  ext p q
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [kronId, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.mul_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single u₂ (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
  by_cases h : u₂ = v₂ <;> simp [h]

private theorem kronId_one (m l : ℕ) :
    kronId (1 : Matrix (Fin m) (Fin m) ℂ) l = 1 := by
  ext p q
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [kronId, Matrix.one_apply, h1, h2]

private theorem idKron_mul {m n k : ℕ} (l : ℕ) (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    idKron l A * idKron l B = idKron l (A * B) := by
  ext p q
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [idKron, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single u₁ (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
  by_cases h : u₁ = v₁ <;> simp [h]

private theorem kronId_idKron_comm {m n k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    kronId A n * idKron m B = idKron m B * kronId A k := by
  ext p q
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.mul_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kronId, idKron, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single u₂ (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp),
    Finset.sum_eq_single v₁ (fun _ _ hne ↦ by simp [hne]) (by simp),
    Finset.sum_eq_single u₁ (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp),
    Finset.sum_eq_single v₂ (fun _ _ hne ↦ by simp [hne]) (by simp)]
  simp [mul_comm]

private theorem kronId_idKron_assocInv {m n l : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    kronId A (n * l) * idKron m (kronId B l) * mulTensorAssocInvMatrix m n l =
      mulTensorAssocInvMatrix m n l * kronId (kronMat A B) l := by
  ext p q
  obtain ⟨⟨u₁, u₂₃⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨u₂, u₃⟩, rfl⟩ := finProdFinEquiv.surjective u₂₃
  obtain ⟨⟨v₁₂, v₃⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective v₁₂
  let p₀ : Fin (m * (n * l)) := finProdFinEquiv (u₁, finProdFinEquiv (u₂, u₃))
  let q₀ : Fin (m * n * l) := finProdFinEquiv (finProdFinEquiv (v₁, v₂), v₃)
  let r₀ : Fin (m * (n * l)) := finProdFinEquiv (v₁, finProdFinEquiv (v₂, v₃))
  let s₀ : Fin (m * n * l) := finProdFinEquiv (finProdFinEquiv (u₁, u₂), u₃)
  have hassoc_eq (x : Fin (m * (n * l))) (y : Fin (m * n * l)) :
      mulTensorAssocInvMatrix m n l x y =
        if x = MPOTensor.mulTensorAssocEquiv m n l y then 1 else 0 := by
    simp only [mulTensorAssocInvMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq]
  have hLHS : (kronId A (n * l) * idKron m (kronId B l) * mulTensorAssocInvMatrix m n l) p₀ q₀ =
      (kronId A (n * l) * idKron m (kronId B l)) p₀ r₀ := by
    rw [Matrix.mul_apply]
    simp_rw [hassoc_eq]
    have hme : MPOTensor.mulTensorAssocEquiv m n l q₀ = r₀ := by
      simp [MPOTensor.mulTensorAssocEquiv, q₀, r₀]
    rw [hme, Finset.sum_eq_single r₀ (fun _ _ hne ↦ by simp [hne]) (by simp)]; simp
  have hLHS' : (kronId A (n * l) * idKron m (kronId B l)) p₀ r₀ =
      if u₃ = v₃ then A u₁ v₁ * B u₂ v₂ else 0 := by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [p₀, r₀, kronId, idKron, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single v₁ (fun _ _ hne ↦ by simp [hne]) (by simp),
      Finset.sum_eq_single (finProdFinEquiv (u₂, u₃)) (fun _ _ hne ↦ by simp [Ne.symm hne])
        (by simp)]
    simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one, one_mul]
    by_cases h3 : u₃ = v₃ <;> simp [h3]
  have hRHS : (mulTensorAssocInvMatrix m n l * kronId (kronMat A B) l) p₀ q₀ =
      kronId (kronMat A B) l s₀ q₀ := by
    rw [Matrix.mul_apply]
    simp_rw [hassoc_eq]
    have hme : MPOTensor.mulTensorAssocEquiv m n l s₀ = p₀ := by
      simp [MPOTensor.mulTensorAssocEquiv, s₀, p₀]
    rw [Finset.sum_eq_single s₀ (fun y _ hne ↦ by
      have : p₀ ≠ MPOTensor.mulTensorAssocEquiv m n l y := fun h ↦
        hne ((MPOTensor.mulTensorAssocEquiv m n l).injective (h.symm.trans hme.symm))
      simp [this]) (by simp), hme]; simp
  have hRHS' : kronId (kronMat A B) l s₀ q₀ = if u₃ = v₃ then A u₁ v₁ * B u₂ v₂ else 0 := by
    simp only [s₀, q₀, kronId, kronMat, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h3 : u₃ = v₃ <;> simp [h3]
  change (kronId A (n * l) * idKron m (kronId B l) * mulTensorAssocInvMatrix m n l) p₀ q₀ =
    (mulTensorAssocInvMatrix m n l * kronId (kronMat A B) l) p₀ q₀
  rw [hLHS, hLHS', hRHS, hRHS']

/-- Virtual-bond similarity conjugation `O (i, j) ↦ X⁻¹ * O (i, j) * X` of an MPO tensor.
Source: GLM23, Section 3. -/
def virtualBondGaugeMPO {χ : ℕ} (X : GL (Fin χ) ℂ) (O : MPOTensor d χ) : MPOTensor d χ :=
  fun ij ↦ X⁻¹.val * O ij * X.val

/-- Virtual-bond conjugation leaves every periodic physical operator `mpo O L` invariant. -/
theorem mpo_virtualBondGaugeMPO {χ : ℕ} (X : GL (Fin χ) ℂ) (O : MPOTensor d χ) (L : ℕ) :
    MPOTensor.mpo (virtualBondGaugeMPO X O) L = MPOTensor.mpo O L :=
  (MPOTensor.mpo_eq_of_conj X.inv_mul X.mul_inv (fun _ _ ↦ rfl) L).symm

/-- Virtual-bond conjugation preserves `Kraus.IsNormal`. -/
theorem isNormal_virtualBondGaugeMPO {χ : ℕ} (X : GL (Fin χ) ℂ) {O : MPOTensor d χ}
    (hO : Kraus.IsNormal O) : Kraus.IsNormal (virtualBondGaugeMPO X O) :=
  MPTensor.isNormal_of_gaugeEquiv hO ⟨X⁻¹, fun _ ↦ by simp [virtualBondGaugeMPO]⟩

private theorem gaugeEquiv_cast {α : Type*} {m n : ℕ} (h : m = n) {A B : MPTensor α (Fin m)}
    (hG : GaugeEquiv A B) :
    GaugeEquiv (cast (congr_arg (fun k ↦ MPTensor α (Fin k)) h) A)
      (cast (congr_arg (fun k ↦ MPTensor α (Fin k)) h) B) := by
  subst h; exact hG

/-- Virtual-bond conjugation preserves `BlocksNotGaugePhaseEquiv`. -/
theorem blocksNotGaugePhaseEquiv_virtualBondGaugeMPO {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hDistinct : BlocksNotGaugePhaseEquiv O) (X : ∀ a, GL (Fin (χ a)) ℂ) :
    BlocksNotGaugePhaseEquiv (fun a ↦ virtualBondGaugeMPO (X a) (O a)) := fun a b hab hdim hGP ↦
  hDistinct a b hab hdim (MPTensor.gaugePhaseEquiv_of_gaugeEquiv_left_right
    (gaugeEquiv_cast hdim ⟨(X a)⁻¹, fun _ ↦ by simp [virtualBondGaugeMPO]⟩) hGP
    ⟨(X b)⁻¹, fun _ ↦ by simp [virtualBondGaugeMPO]⟩)

/-- Virtual-bond conjugation preserves `MPOTensor.IsPeriodicAdjointFamily` in both directions. -/
theorem isPeriodicAdjointFamily_virtualBondGaugeMPO {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {dual : Fin r → Fin r} (X : ∀ a, GL (Fin (χ a)) ℂ) :
    MPOTensor.IsPeriodicAdjointFamily (fun a ↦ virtualBondGaugeMPO (X a) (O a)) dual ↔
      MPOTensor.IsPeriodicAdjointFamily O dual := by
  constructor <;> intro h a L hL
  · simpa only [mpo_virtualBondGaugeMPO] using h a L hL
  · simpa only [mpo_virtualBondGaugeMPO] using h a L hL

/-- Virtual-bond gauge transport of fusion analysis intertwiners
`VF' a b c μ = (X c)⁻¹ * VF a b c μ * (X a ⊗ X b)`. -/
def virtualBondGaugeFusionAnalysis (X : ∀ a, GL (Fin (χ a)) ℂ)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (a b c : Fin r) (μ : Fin (N a b c)) : Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ :=
  (X c)⁻¹.val * VF a b c μ * kronMat (X a).val (X b).val

/-- Virtual-bond gauge transport of fusion synthesis intertwiners
`WF' a b c μ = (X a⁻¹ ⊗ X b⁻¹) * WF a b c μ * X c`. -/
def virtualBondGaugeFusionSynthesis (X : ∀ a, GL (Fin (χ a)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (a b c : Fin r) (μ : Fin (N a b c)) : Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ :=
  kronMat (X a)⁻¹.val (X b)⁻¹.val * WF a b c μ * (X c).val

/-- Virtual-bond gauge transport preserves exact biorthogonal fusion decompositions. -/
theorem isBiorthogonalDecomposition_virtualBondGaugeFusion
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (X : ∀ a, GL (Fin (χ a)) ℂ) (a b : Fin r) :
    IsBiorthogonalDecomposition
      (mulTensor (virtualBondGaugeMPO (X a) (O a)) (virtualBondGaugeMPO (X b) (O b)))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ virtualBondGaugeMPO (X q.1) (O q.1))
      (fun q ↦ virtualBondGaugeFusionAnalysis X VF a b q.1 q.2)
      (fun q ↦ virtualBondGaugeFusionSynthesis X WF a b q.1 q.2) where
  retract q := by
    simp only [virtualBondGaugeFusionAnalysis, virtualBondGaugeFusionSynthesis, Matrix.mul_assoc,
      ← Matrix.mul_assoc (kronMat (X a).val (X b).val), kronMat_mul, Units.mul_inv, kronMat_one,
      Matrix.one_mul, ← Matrix.mul_assoc (VF a b q.1 q.2), (hF a b).retract q, Matrix.one_mul]
    exact (X q.1).inv_mul
  orthogonal q₁ q₂ hq := by
    simp only [virtualBondGaugeFusionAnalysis, virtualBondGaugeFusionSynthesis, Matrix.mul_assoc,
      ← Matrix.mul_assoc (kronMat (X a).val (X b).val), kronMat_mul, Units.mul_inv, kronMat_one,
      Matrix.one_mul, ← Matrix.mul_assoc (VF a b q₁.1 q₁.2), (hF a b).orthogonal q₁ q₂ hq,
      Matrix.zero_mul, Matrix.mul_zero]
  letter p := by
    rcases p with ⟨i, j⟩
    have hmul : mulTensor (virtualBondGaugeMPO (X a) (O a)) (virtualBondGaugeMPO (X b) (O b))
          (i, j) =
        kronMat (X a)⁻¹.val (X b)⁻¹.val * mulTensor (O a) (O b) (i, j) *
          kronMat (X a).val (X b).val := by
      rw [MPOTensor.mulTensor_apply, MPOTensor.mulTensor_apply]
      have hsub (f : Fin d → Matrix (Fin (χ a) × Fin (χ b)) (Fin (χ a) × Fin (χ b)) ℂ) :
          (∑ k, f k).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
            ∑ k, (f k).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
        ext u v; simp [Matrix.sum_apply]
      rw [hsub, hsub, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change kronMat ((X a)⁻¹.val * O a (i, k) * (X a).val)
          ((X b)⁻¹.val * O b (k, j) * (X b).val) =
        kronMat (X a)⁻¹.val (X b)⁻¹.val * kronMat (O a (i, k)) (O b (k, j)) *
          kronMat (X a).val (X b).val
      rw [kronMat_mul, kronMat_mul]
    rw [hmul, (hF a b).letter (i, j), Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [virtualBondGaugeFusionAnalysis, virtualBondGaugeFusionSynthesis,
      virtualBondGaugeMPO, Matrix.mul_assoc, ← Matrix.mul_assoc (X q.1).val (X q.1)⁻¹.val,
      Units.mul_inv, Matrix.one_mul]

/-- Virtual-bond gauge transport of action analysis intertwiners
`VA' a x y μ = VA a x y μ * (X a ⊗ I_{D x})`. -/
def virtualBondGaugeActionAnalysis (X : ∀ a, GL (Fin (χ a)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (a : Fin r) (x y : Fin s) (μ : Fin (M a x y)) : Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ :=
  VA a x y μ * kronId (X a).val (D x)

/-- Virtual-bond gauge transport of action synthesis intertwiners
`WA' a x y μ = (X a⁻¹ ⊗ I_{D x}) * WA a x y μ`. -/
def virtualBondGaugeActionSynthesis (X : ∀ a, GL (Fin (χ a)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a : Fin r) (x y : Fin s) (μ : Fin (M a x y)) : Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ :=
  kronId (X a)⁻¹.val (D x) * WA a x y μ

/-- Virtual-bond gauge transport preserves exact biorthogonal action decompositions. -/
theorem isBiorthogonalDecomposition_virtualBondGaugeAction
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {A : ∀ x : Fin s, MPSTensor d (D x)}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (X : ∀ a, GL (Fin (χ a)) ℂ) (a : Fin r) (x : Fin s) :
    IsBiorthogonalDecomposition (actTensor (virtualBondGaugeMPO (X a) (O a)) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ virtualBondGaugeActionAnalysis X VA a x q.1 q.2)
      (fun q ↦ virtualBondGaugeActionSynthesis X WA a x q.1 q.2) where
  retract q := by
    simp only [virtualBondGaugeActionAnalysis, virtualBondGaugeActionSynthesis, Matrix.mul_assoc,
      ← Matrix.mul_assoc (kronId (X a).val (D x)), kronId_mul, Units.mul_inv, kronId_one,
      Matrix.one_mul]
    exact (hA a x).retract q
  orthogonal q₁ q₂ hq := by
    simp only [virtualBondGaugeActionAnalysis, virtualBondGaugeActionSynthesis, Matrix.mul_assoc,
      ← Matrix.mul_assoc (kronId (X a).val (D x)), kronId_mul, Units.mul_inv, kronId_one,
      Matrix.one_mul]
    exact (hA a x).orthogonal q₁ q₂ hq
  letter i := by
    have hact : actTensor (virtualBondGaugeMPO (X a) (O a)) (A x) i =
        kronId (X a)⁻¹.val (D x) * actTensor (O a) (A x) i * kronId (X a).val (D x) := by
      rw [MPOTensor.actTensor_apply, MPOTensor.actTensor_apply]
      have hsub (f : Fin d → Matrix (Fin (χ a) × Fin (D x)) (Fin (χ a) × Fin (D x)) ℂ) :
          (∑ k, f k).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
            ∑ k, (f k).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
        ext u v; simp [Matrix.sum_apply]
      rw [hsub, hsub, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change kronMat ((X a)⁻¹.val * O a (i, k) * (X a).val) (A x k) =
        kronMat (X a)⁻¹.val (1 : Matrix (Fin (D x)) (Fin (D x)) ℂ) * kronMat (O a (i, k)) (A x k) *
          kronMat (X a).val (1 : Matrix (Fin (D x)) (Fin (D x)) ℂ)
      rw [kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hact, (hA a x).letter i, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [virtualBondGaugeActionAnalysis, virtualBondGaugeActionSynthesis, Matrix.mul_assoc]

/-- **Exact `actionLMatrix` invariance under virtual-bond gauge transport.**
Source: GLM23, Section 3. -/
theorem actionLMatrix_virtualBondGauge
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (X : ∀ a, GL (Fin (χ a)) ℂ) (a b : Fin r) (x y : Fin s) :
    actionLMatrix (virtualBondGaugeFusionSynthesis X WF)
      (virtualBondGaugeActionAnalysis X VA) (virtualBondGaugeActionSynthesis X WA) a b x y =
    actionLMatrix WF VA WA a b x y := by
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  have hSeq : sequentialActionAnalysis (virtualBondGaugeActionAnalysis X VA) a b x
        ⟨⟨z, j⟩, ⟨y, i⟩⟩ =
      sequentialActionAnalysis VA a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
        kronId (kronMat (X a).val (X b).val) (D x) := by
    simp only [sequentialActionAnalysis, virtualBondGaugeActionAnalysis]
    have hid : idKron (χ a) (VA b x z j * kronId (X b).val (D x)) =
        idKron (χ a) (VA b x z j) * idKron (χ a) (kronId (X b).val (D x)) :=
      (idKron_mul (χ a) (VA b x z j) (kronId (X b).val (D x))).symm
    rw [hid]
    calc VA a z y i * kronId (X a).val (D z) *
          (idKron (χ a) (VA b x z j) * idKron (χ a) (kronId (X b).val (D x))) *
          mulTensorAssocInvMatrix (χ a) (χ b) (D x)
        = VA a z y i * (kronId (X a).val (D z) * idKron (χ a) (VA b x z j)) *
            idKron (χ a) (kronId (X b).val (D x)) *
            mulTensorAssocInvMatrix (χ a) (χ b) (D x) := by simp only [Matrix.mul_assoc]
      _ = VA a z y i * (idKron (χ a) (VA b x z j) * kronId (X a).val (χ b * D x)) *
            idKron (χ a) (kronId (X b).val (D x)) *
            mulTensorAssocInvMatrix (χ a) (χ b) (D x) := by rw [kronId_idKron_comm]
      _ = VA a z y i * idKron (χ a) (VA b x z j) *
            (kronId (X a).val (χ b * D x) * idKron (χ a) (kronId (X b).val (D x)) *
              mulTensorAssocInvMatrix (χ a) (χ b) (D x)) := by simp only [Matrix.mul_assoc]
      _ = VA a z y i * idKron (χ a) (VA b x z j) *
            (mulTensorAssocInvMatrix (χ a) (χ b) (D x) *
              kronId (kronMat (X a).val (X b).val) (D x)) := by rw [kronId_idKron_assocInv]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hFus : fusionThenActionSynthesis (virtualBondGaugeFusionSynthesis X WF)
        (virtualBondGaugeActionSynthesis X WA) a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩ =
      kronId (kronMat (X a)⁻¹.val (X b)⁻¹.val) (D x) *
        fusionThenActionSynthesis WF WA a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩ := by
    simp only [fusionThenActionSynthesis, virtualBondGaugeFusionSynthesis,
      virtualBondGaugeActionSynthesis, ← kronId_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronId (X c).val (D x)) (kronId (X c)⁻¹.val (D x)),
      kronId_mul, Units.mul_inv, kronId_one, Matrix.one_mul]
  change (D y : ℂ)⁻¹ * Matrix.trace
      (sequentialActionAnalysis (virtualBondGaugeActionAnalysis X VA) a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
        fusionThenActionSynthesis (virtualBondGaugeFusionSynthesis X WF)
          (virtualBondGaugeActionSynthesis X WA) a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩) =
    (D y : ℂ)⁻¹ * Matrix.trace
      (sequentialActionAnalysis VA a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
        fusionThenActionSynthesis WF WA a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩)
  rw [hSeq, hFus, Matrix.mul_assoc, ← Matrix.mul_assoc (kronId (kronMat (X a).val (X b).val) (D x)),
    kronId_mul, kronMat_mul, Units.mul_inv, Units.mul_inv, kronMat_one, kronId_one, Matrix.one_mul]

/-- **Automatic periodic physical adjoint closure for non-unitary MPOs virtually gauge-equivalent
to column-unitary MPOs.** Source: GLM23, Section 5 and Appendix A. -/
theorem exists_isPeriodicAdjointFamily_of_virtualGauge_unitary
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {unit : Fin r} {dual : Fin r → Fin r}
    (hDual : Function.Involutive dual) (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hχ_unit : χ unit = 1)
    (hO_unit : ∀ i j : Fin d, O unit (i, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (k_e : ∀ a : Fin r, Fin (N a (dual a) unit))
    (X : ∀ a, GL (Fin (χ a)) ℂ)
    (hO_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X a) (O a) (k, i))ᴴ * virtualBondGaugeMPO (X a) (O a) (k, j) =
        if i = j then 1 else 0) :
    MPOTensor.IsPeriodicAdjointFamily O dual := by
  have hO_unit' : ∀ i j : Fin d, virtualBondGaugeMPO (X unit) (O unit) (i, j) =
      if i = j then 1 else 0 := fun i j ↦ by
    simp only [virtualBondGaugeMPO, hO_unit i j]
    split_ifs <;> simp
  have hPer' := (exists_unitaryBondGauge_of_fusionRing_unitary hDual
    (fun a ↦ isNormal_virtualBondGaugeMPO (X a) (hNorm a)) hO_col hχ_unit hO_unit'
    (isBiorthogonalDecomposition_virtualBondGaugeFusion hF X) k_e).2
  exact (isPeriodicAdjointFamily_virtualBondGaugeMPO X).mp hPer'

end VirtualBondGaugeTransport

section VirtualGaugeWeakHopfRescue

variable {d₀ d₁ r s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- **Virtual-bond non-unitarity rescue for weighted `C*`-weak-Hopf realizations.**
Given raw non-unitary endpoint MPOs `O₀, O₁` that are virtually gauge-equivalent (`X₀, X₁`) to
column-unitary MPOs, raw non-isometric fusion and action maps, `IsBlockScalarPhysicalGram` on
`A₀, A₁`, and `IsFusionRing N unit dual`, transports to gauge-equivalent column-unitary MPOs
`O₀', O₁'` with identical periodic operators (`mpo (O₀' a) L = mpo (O₀ a) L`,
`mpo (O₁' a) L = mpo (O₁ a) L`), derives `IsPeriodicAdjointFamily O₀ dual` and
`IsPeriodicAdjointFamily O₁ dual`, and whenever the Gram-whitened transported fusion maps satisfy
`ActionLMatrixGaugeEquiv` and agree on the unit channel, constructs isometric fusion and action
intertwiners, literal `L₀' = L₁'`, `WeightedFrobeniusReciprocity B (multiBlockNimVec N M)`, and
all 15 Böhm--Nill--Szlachányi `C*`-weak-Hopf axioms.
Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Sections 3 and 5. -/
theorem exists_weightedBNSWeakHopf_of_virtualGauge_unitary
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    {γ₀ γ₁ : Fin s → ℝ} {unit : Fin r} {dual : Fin r → Fin r}
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDistinct₀ : BlocksNotGaugePhaseEquiv O₀) (hDistinct₁ : BlocksNotGaugePhaseEquiv O₁)
    (hM_pos : ∀ a, ∃ x y, 0 < M a x y)
    (hN : MPOTensor.IsFusionRing N unit dual)
    (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1)
    (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
    (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)
    (hM_unit : ∀ x y : Fin s, M unit x y = if x = y then 1 else 0)
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hVA₀_unit : ∀ x μ r' k α,
      VA₀ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ x μ α k r',
      WA₀ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ x μ r' k α,
      VA₁ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ x μ α k r',
      WA₁ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hGram₀ : IsBlockScalarPhysicalGram A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram A₁ γ₁)
    (X₀ : ∀ a, GL (Fin (χ₀ a)) ℂ) (X₁ : ∀ a, GL (Fin (χ₁ a)) ℂ)
    (hO₀_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X₀ a) (O₀ a) (k, i))ᴴ * virtualBondGaugeMPO (X₀ a) (O₀ a) (k, j) =
        if i = j then 1 else 0)
    (hO₁_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X₁ a) (O₁ a) (k, i))ᴴ * virtualBondGaugeMPO (X₁ a) (O₁ a) (k, j) =
        if i = j then 1 else 0)
    (hWF'_unit_eq : ∀ (μ : Fin (N unit unit unit)) (p₀ : Fin (χ₀ unit * χ₀ unit))
      (q₀ : Fin (χ₀ unit)) (p₁ : Fin (χ₁ unit * χ₁ unit)) (q₁ : Fin (χ₁ unit)),
      orthonormalizeFusionWF hd₀ hDim₀
        (fun a ↦ isNormal_virtualBondGaugeMPO (X₀ a) (hNorm₀ a))
        (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₀ X₀) hO₀_col
        (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₀ X₀) unit unit unit μ p₀ q₀ =
      orthonormalizeFusionWF hd₁ hDim₁
        (fun a ↦ isNormal_virtualBondGaugeMPO (X₁ a) (hNorm₁ a))
        (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₁ X₁) hO₁_col
        (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₁ X₁) unit unit unit μ p₁ q₁)
    (hEq' : ActionLMatrixGaugeEquiv
      (orthonormalizeFusionWF hd₀ hDim₀
        (fun a ↦ isNormal_virtualBondGaugeMPO (X₀ a) (hNorm₀ a))
        (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₀ X₀) hO₀_col
        (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₀ X₀))
      (virtualBondGaugeActionAnalysis X₀ VA₀) (virtualBondGaugeActionSynthesis X₀ WA₀)
      (orthonormalizeFusionWF hd₁ hDim₁
        (fun a ↦ isNormal_virtualBondGaugeMPO (X₁ a) (hNorm₁ a))
        (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₁ X₁) hO₁_col
        (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₁ X₁))
      (virtualBondGaugeActionAnalysis X₁ VA₁) (virtualBondGaugeActionSynthesis X₁ WA₁)) :
    let O₀' := fun a ↦ virtualBondGaugeMPO (X₀ a) (O₀ a)
    let O₁' := fun a ↦ virtualBondGaugeMPO (X₁ a) (O₁ a)
    (∀ a L, MPOTensor.mpo (O₀' a) L = MPOTensor.mpo (O₀ a) L) ∧
    (∀ a L, MPOTensor.mpo (O₁' a) L = MPOTensor.mpo (O₁ a) L) ∧
    MPOTensor.IsPeriodicAdjointFamily O₀ dual ∧
    MPOTensor.IsPeriodicAdjointFamily O₁ dual ∧
    ∃ (VF₀' : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
      (WF₀' : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
      (VF₁' : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
      (WF₁' : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
      (VA₀' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
      (WA₀' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
      (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
      (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
      (hF₀' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀' a) (O₀' b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀' q.1)
        (fun q ↦ VF₀' a b q.1 q.2) (fun q ↦ WF₀' a b q.1 q.2))
      (hF₁' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁' a) (O₁' b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁' q.1)
        (fun q ↦ VF₁' a b q.1 q.2) (fun q ↦ WF₁' a b q.1 q.2))
      (hA₀' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀' a) (A₀ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
        (fun q ↦ VA₀' a x q.1 q.2) (fun q ↦ WA₀' a x q.1 q.2))
      (hA₁' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁' a) (A₁ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
        (fun q ↦ VA₁' a x q.1 q.2) (fun q ↦ WA₁' a x q.1 q.2))
      (hL' : ∀ a b x y,
        actionLMatrix WF₀' VA₀' WA₀' a b x y = actionLMatrix WF₁' VA₁' WA₁' a b x y)
      (hVA₀'_unit : ∀ x μ r' k α,
        VA₀' unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
      (hWA₀'_unit : ∀ x μ α k r',
        WA₀' unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
      (hVA₁'_unit : ∀ x μ r' k α,
        VA₁' unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
      (hWA₁'_unit : ∀ x μ α k r',
        WA₁' unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0),
      let B : JointMixedFusionBase r s d₀ d₁ D₀ D₁ :=
        { A₀, A₁, hSpan₀ := hGram₀.wordTupleSpanTop_one, hSpan₁ := hGram₁.wordTupleSpanTop_one,
          hD₀, hD₁, χ₀, χ₁, hDim₀, O₀ := O₀', O₁ := O₁',
          hNorm₀ := fun a ↦ isNormal_virtualBondGaugeMPO (X₀ a) (hNorm₀ a),
          hNorm₁ := fun a ↦ isNormal_virtualBondGaugeMPO (X₁ a) (hNorm₁ a),
          N, M, hM_pos, VF₀ := VF₀', WF₀ := WF₀', VF₁ := VF₁', WF₁ := WF₁',
          VA₀ := VA₀', WA₀ := WA₀', VA₁ := VA₁', WA₁ := WA₁',
          hF₀ := hF₀', hF₁ := hF₁', hA₀ := hA₀', hA₁ := hA₁', hL := hL', dual, unit,
          hχ₀_unit, hχ₁_unit,
          hO₀_unit := fun i j ↦ by
            simp only [O₀', virtualBondGaugeMPO, hO₀_unit i j]
            split_ifs <;> simp,
          hO₁_unit := fun i j ↦ by
            simp only [O₁', virtualBondGaugeMPO, hO₁_unit i j]
            split_ifs <;> simp,
          hM_unit, hVA₀_unit := hVA₀'_unit, hWA₀_unit := hWA₀'_unit,
          hVA₁_unit := hVA₁'_unit, hWA₁_unit := hWA₁'_unit,
          hDistinct₀ := blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₀ X₀ }
      (∀ a b c μ, VF₀' a b c μ = (WF₀' a b c μ)ᴴ) ∧
      (∀ a b c μ, VF₁' a b c μ = (WF₁' a b c μ)ᴴ) ∧
      (∀ a x y μ, VA₀' a x y μ = (WA₀' a x y μ)ᴴ) ∧
      (∀ a x y μ, VA₁' a x y μ = (WA₁' a x y μ)ᴴ) ∧
      ∃ F : WeightedFrobeniusReciprocity B (multiBlockNimVec N M),
        let W := WeightedJointMixedFusionData.ofWeightedFrobeniusReciprocity F
        IsBNSWeakHopfData W.boundaryStar W.weakHopfRepresentation.pullThrough
          W.weakHopfRepresentation.integral := by
  have hk_e : ∀ a : Fin r, Fin (N a (dual a) unit) :=
    fun a ↦ ⟨0, by rw [hN.apply_unit]; simp⟩
  have hPer₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual :=
    exists_isPeriodicAdjointFamily_of_virtualGauge_unitary hN.dual_dual hNorm₀ hχ₀_unit hO₀_unit
      hF₀ hk_e X₀ hO₀_col
  have hPer₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual :=
    exists_isPeriodicAdjointFamily_of_virtualGauge_unitary hN.dual_dual hNorm₁ hχ₁_unit hO₁_unit
      hF₁ hk_e X₁ hO₁_col
  -- Normalize `VA` and `WA` on the unit channel via a scalar action-multiplicity gauge on `unit`,
  -- keeping `O₀'`, `O₁'`, and whitened fusion maps unchanged while restoring `hVA_unit/hWA_unit`.
  have hX_scalar {χu : ℕ} (hχu : χu = 1) (X : GL (Fin χu) ℂ) :
      ∃ z : ℂ, z ≠ 0 ∧ X.val = z • 1 ∧ X⁻¹.val = z⁻¹ • 1 := by
    let u₀ : Fin χu := ⟨0, by omega⟩
    have hu : ∀ u : Fin χu, u = u₀ := fun u ↦ Fin.ext (by omega)
    have hmul : X.val u₀ u₀ * X⁻¹.val u₀ u₀ = 1 := by
      have h1 := congrFun (congrFun X.mul_inv u₀) u₀
      rw [Matrix.mul_apply, Matrix.one_apply_eq,
        Finset.sum_eq_single u₀ (fun u _ hne ↦ absurd (hu u) hne) (by simp)] at h1
      exact h1
    have hz : X.val u₀ u₀ ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    have hinv : X⁻¹.val u₀ u₀ = (X.val u₀ u₀)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
    refine ⟨X.val u₀ u₀, hz, Matrix.ext fun u v ↦ ?_, Matrix.ext fun u v ↦ ?_⟩
    · rw [hu u, hu v]; simp
    · rw [hu u, hu v]; simp [hinv]
  obtain ⟨z₀, hz₀, hX₀_u, hX₀i_u⟩ := hX_scalar hχ₀_unit (X₀ unit)
  obtain ⟨z₁, hz₁, hX₁_u, hX₁i_u⟩ := hX_scalar hχ₁_unit (X₁ unit)
  let G₀u : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y ↦
    if a = unit then Units.mk (z₀⁻¹ • 1) (z₀ • 1)
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz₀, one_smul,
        Matrix.one_mul])
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz₀, one_smul,
        Matrix.one_mul])
    else 1
  let G₁u : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y ↦
    if a = unit then Units.mk (z₁⁻¹ • 1) (z₁ • 1)
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz₁, one_smul,
        Matrix.one_mul])
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz₁, one_smul,
        Matrix.one_mul])
    else 1
  let VA₀u := blockMultGaugeAnalysis G₀u (virtualBondGaugeActionAnalysis X₀ VA₀)
  let WA₀u := blockMultGaugeSynthesis G₀u (virtualBondGaugeActionSynthesis X₀ WA₀)
  let VA₁u := blockMultGaugeAnalysis G₁u (virtualBondGaugeActionAnalysis X₁ VA₁)
  let WA₁u := blockMultGaugeSynthesis G₁u (virtualBondGaugeActionSynthesis X₁ WA₁)
  have hVA₀u_unit : ∀ x μ r' k α,
      VA₀u unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0 := by
    intro x μ r' k α
    have h1 : VA₀u unit x x μ = z₀⁻¹ • (VA₀ unit x x μ * kronId (X₀ unit).val (D₀ x)) := by
      simp [VA₀u, blockMultGaugeAnalysis, G₀u, Matrix.one_apply, virtualBondGaugeActionAnalysis]
    have hkron : kronId (X₀ unit).val (D₀ x) = z₀ • 1 := by
      rw [hX₀_u]; ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [kronId, h1, h2]
    rw [h1, hkron, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hz₀, one_smul]
    exact hVA₀_unit x μ r' k α
  have hWA₀u_unit : ∀ x μ α k r',
      WA₀u unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0 := by
    intro x μ α k r'
    have h1 : WA₀u unit x x μ = z₀ • (kronId (X₀ unit)⁻¹.val (D₀ x) * WA₀ unit x x μ) := by
      simp [WA₀u, blockMultGaugeSynthesis, G₀u, Matrix.one_apply, virtualBondGaugeActionSynthesis]
    have hkron : kronId (X₀ unit)⁻¹.val (D₀ x) = z₀⁻¹ • 1 := by
      rw [hX₀i_u]; ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [kronId, h1, h2]
    rw [h1, hkron, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hz₀, one_smul]
    exact hWA₀_unit x μ α k r'
  have hVA₁u_unit : ∀ x μ r' k α,
      VA₁u unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0 := by
    intro x μ r' k α
    have h1 : VA₁u unit x x μ = z₁⁻¹ • (VA₁ unit x x μ * kronId (X₁ unit).val (D₁ x)) := by
      simp [VA₁u, blockMultGaugeAnalysis, G₁u, Matrix.one_apply, virtualBondGaugeActionAnalysis]
    have hkron : kronId (X₁ unit).val (D₁ x) = z₁ • 1 := by
      rw [hX₁_u]; ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [kronId, h1, h2]
    rw [h1, hkron, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hz₁, one_smul]
    exact hVA₁_unit x μ r' k α
  have hWA₁u_unit : ∀ x μ α k r',
      WA₁u unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0 := by
    intro x μ α k r'
    have h1 : WA₁u unit x x μ = z₁ • (kronId (X₁ unit)⁻¹.val (D₁ x) * WA₁ unit x x μ) := by
      simp [WA₁u, blockMultGaugeSynthesis, G₁u, Matrix.one_apply, virtualBondGaugeActionSynthesis]
    have hkron : kronId (X₁ unit)⁻¹.val (D₁ x) = z₁⁻¹ • 1 := by
      rw [hX₁i_u]; ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
      by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;> simp [kronId, h1, h2]
    rw [h1, hkron, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hz₁, one_smul]
    exact hWA₁_unit x μ α k r'
  have hEq'' : ActionLMatrixGaugeEquiv
      (orthonormalizeFusionWF hd₀ hDim₀
        (fun a ↦ isNormal_virtualBondGaugeMPO (X₀ a) (hNorm₀ a))
        (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₀ X₀) hO₀_col
        (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₀ X₀)) VA₀u WA₀u
      (orthonormalizeFusionWF hd₁ hDim₁
        (fun a ↦ isNormal_virtualBondGaugeMPO (X₁ a) (hNorm₁ a))
        (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₁ X₁) hO₁_col
        (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₁ X₁)) VA₁u WA₁u :=
    ActionLMatrixGaugeEquiv.trans
      ⟨G₀u, fun a b c x y z i j k μ ↦ MPOTensor.actionLMatrix_actionRegauge _ _ _ G₀u
        a b c x y z i j k μ⟩
      (hEq'.trans (ActionLMatrixGaugeEquiv.symm
        ⟨G₁u, fun a b c x y z i j k μ ↦ MPOTensor.actionLMatrix_actionRegauge _ _ _ G₁u
          a b c x y z i j k μ⟩))
  obtain ⟨VA₀', WA₀', VA₁', WA₁', hA₀', hA₁', hL', hVA₀'_unit, hWA₀'_unit, hVA₁'_unit, hWA₁'_unit,
      hIsoF₀', hIsoF₁', hIsoA₀', hIsoA₁', F, hBNS⟩ :=
    exists_weightedBNSWeakHopf_of_whitened_actionLMatrixGaugeEquiv hd₀ hd₁ hD₀ hD₁ hDim₀ hDim₁
      (fun a ↦ isNormal_virtualBondGaugeMPO (X₀ a) (hNorm₀ a))
      (fun a ↦ isNormal_virtualBondGaugeMPO (X₁ a) (hNorm₁ a))
      (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₀ X₀)
      (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₁ X₁)
      hM_pos hN hχ₀_unit hχ₁_unit
      (fun i j ↦ by simp only [virtualBondGaugeMPO, hO₀_unit i j]; split_ifs <;> simp)
      (fun i j ↦ by simp only [virtualBondGaugeMPO, hO₁_unit i j]; split_ifs <;> simp)
      hM_unit
      (virtualBondGaugeFusionAnalysis X₀ VF₀) (virtualBondGaugeFusionSynthesis X₀ WF₀)
      (virtualBondGaugeFusionAnalysis X₁ VF₁) (virtualBondGaugeFusionSynthesis X₁ WF₁)
      VA₀u WA₀u VA₁u WA₁u hVA₀u_unit hWA₀u_unit hVA₁u_unit hWA₁u_unit
      (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₀ X₀)
      (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₁ X₁)
      (fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge
        (isBiorthogonalDecomposition_virtualBondGaugeAction hA₀ X₀) G₀u a x)
      (fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge
        (isBiorthogonalDecomposition_virtualBondGaugeAction hA₁ X₁) G₁u a x)
      hO₀_col hO₁_col hGram₀ hGram₁ hWF'_unit_eq hEq''
  exact ⟨fun a L ↦ mpo_virtualBondGaugeMPO (X₀ a) (O₀ a) L,
    fun a L ↦ mpo_virtualBondGaugeMPO (X₁ a) (O₁ a) L, hPer₀, hPer₁,
    _, _, _, _, VA₀', WA₀', VA₁', WA₁',
    (orthonormalizeFusion hd₀ hDim₀
      (fun a ↦ isNormal_virtualBondGaugeMPO (X₀ a) (hNorm₀ a))
      (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₀ X₀) hO₀_col
      (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₀ X₀)).1,
    (orthonormalizeFusion hd₁ hDim₁
      (fun a ↦ isNormal_virtualBondGaugeMPO (X₁ a) (hNorm₁ a))
      (blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₁ X₁) hO₁_col
      (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₁ X₁)).1,
    hA₀', hA₁', hL', hVA₀'_unit, hWA₀'_unit, hVA₁'_unit, hWA₁'_unit,
    hIsoF₀', hIsoF₁', hIsoA₀', hIsoA₁', F, hBNS⟩

end VirtualGaugeWeakHopfRescue

end MPSTensor.MPOSymmetry
