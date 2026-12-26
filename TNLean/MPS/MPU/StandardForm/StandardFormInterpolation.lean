/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
public import TNLean.MPS.MPU.Index.Index
public import TNLean.MPS.MPU.CanonicalForm.BondPadding
public import TNLean.MPS.MPU.CanonicalForm.VirtualSandwich
import TNLean.MPS.MPU.StandardForm.VirtualGaugePath
import QICLean.Analysis.Topology.MatrixGroupJoined
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.Simple.VirtualSandwichBlocking

/-!
# Interpolating two standard-form presentations with the same gates

Let \(W_1\) and \(W_2\) be two-site tensors of bond dimensions \(D_1\) and
\(D_2\), both presented in standard form with the same unitary gates \(u\) and
\(v\), through half factors \((X_1,X_2)\) and \((X_1',X_2')\). Stacking the
half factors as \((\cos\theta\,X,\ \sin\theta\,X')\) in the bond space of
dimension \(D_1+D_2\) keeps the contraction
\(\cos^2\theta\,v+\sin^2\theta\,v=v\), so every interpolating tensor is again a
standard form with gates \(u,v\) and generates an MPU. At \(\theta=0\) the
stacked tensor is \(W_1\) with unused bond directions adjoined; at
\(\theta=\pi/2\) it is \(W_2\) placed in the last \(D_2\) coordinates, which a
permutation of the bond coordinates moves to the first ones.

This supplies the step from a simple tensor to the tensor constructed from its
own gates in the proof of arXiv:1703.09188, Theorem `IndexTh` (iv),
lines 857--865, which passes from the gates to the tensors without comment.

## Main statements

* `MPOTensor.IsMPU.joinedIn_bondReindex`: a permutation of the bond coordinates
  is joined to the identity through MPU tensors.
* `MPOTensor.TwoSiteStandardFormData.joinedIn_sameMPOSet_padBond`: two standard-form
  presentations with the same gates are joined through tensors with the same
  periodic operators.
* `MPOTensor.TwoSiteStandardFormData.joinedIn_padBond`: two standard-form
  presentations with the same gates are joined through MPU tensors after
  adjoining unused bond directions.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D D₁ D₂ ℓ r : ℕ}

/-- Relabel the bond coordinates of every letter along a permutation. -/
def bondReindex (σ : Fin D ≃ Fin D) (W : MPTensor (α × α) (Fin D)) :
    MPTensor (α × α) (Fin D) :=
  fun ij ↦ (W ij).submatrix σ σ

/-- **A bond relabelling is joined to the tensor through MPU tensors.** It is
the virtual gauge by the permutation matrix.

Source: the gauge freedom of arXiv:1703.09188, lines 294 and 356. -/
theorem IsMPU.joinedIn_bondReindex {W : MPTensor (α × α) (Fin D)} (hW : IsMPU W)
    (σ : Fin D ≃ Fin D) :
    JoinedIn {V : MPTensor (α × α) (Fin D) | IsMPU V} W (bondReindex σ W) := by
  set P : Matrix (Fin D) (Fin D) ℂ := σ.toPEquiv.toMatrix
  set Q : Matrix (Fin D) (Fin D) ℂ := σ.symm.toPEquiv.toMatrix
  have hQP : Q * P = 1 := by
    ext a b
    simp [Q, P, PEquiv.mul_toMatrix_toPEquiv, Matrix.one_apply, PEquiv.toMatrix_apply]
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have hdet : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hEq : bondReindex σ W = MPOTensor.virtualSandwich P W P⁻¹ := by
    funext i j
    rw [hinv, virtualSandwich_apply, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    simp [bondReindex]
  rw [hEq]
  exact hW.joinedIn_virtualSandwich hdet

omit [Fintype α] [DecidableEq α] in
/-- The entries of a tensor with unused bond directions adjoined: the original
entries in the first coordinates, zero elsewhere. -/
theorem padBond_apply {D' : ℕ} (W : MPTensor (α × α) (Fin D)) (h : D ≤ D') (i j : α)
    (a c : Fin D') :
    padBond W D' h (i, j) a c =
      if ha : (a : ℕ) < D then if hc : (c : ℕ) < D then W (i, j) ⟨a, ha⟩ ⟨c, hc⟩ else 0
      else 0 := by
  have hB : ∀ (a₀ : Fin D') (b : Fin D), bondInclusion D D' h a₀ b =
      if (a₀ : ℕ) = b then 1 else 0 := bondInclusion_apply h
  have hin : ∀ (ha : (a : ℕ) < D) (b₀ : Fin D),
      ∑ b : Fin D, bondInclusion D D' h a b * W (i, j) b b₀ = W (i, j) ⟨a, ha⟩ b₀ := by
    intro ha b₀
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp [hB]
    · intro b _ hb
      have : (a : ℕ) ≠ b := fun e ↦ hb (Fin.ext e.symm)
      simp [hB, this]
    · simp
  have hzero : ∀ a₀ : Fin D', ¬ (a₀ : ℕ) < D → ∀ b : Fin D, bondInclusion D D' h a₀ b = 0 := by
    intro a₀ ha b
    have : (a₀ : ℕ) ≠ b := by omega
    simp [hB, this]
  simp only [padBond, Matrix.mul_apply, Matrix.conjTranspose_apply]
  by_cases ha : (a : ℕ) < D
  · simp only [hin ha, ha, ↓reduceDIte]
    by_cases hc : (c : ℕ) < D
    · rw [Finset.sum_eq_single ⟨c, hc⟩]
      · simp [hB, hc]
      · intro b₀ _ hb₀
        have : (c : ℕ) ≠ b₀ := fun e ↦ hb₀ (Fin.ext e.symm)
        simp [hB, this]
      · simp
    · simp only [hc, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b₀ _ ↦ ?_
      simp [hzero c hc b₀]
  · simp only [ha, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b₀ _ ↦ ?_
    simp [hzero a ha]

/-- The two-site tensor built from half factors and an unshifted gate, by the
contraction of equation `StandardForm`.

Source: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
def tensorOfHalves (X₁ : Matrix (α × Fin D) (Fin r) ℂ)
    (X₂ : Matrix (Fin D × α) (Fin ℓ) ℂ)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) :
    MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D) :=
  fun (i, j) a c ↦ ∑ t : Fin ℓ, ∑ s : Fin r,
    X₂ (a, i 0) t * u (t, s) (j 0, j 1) * X₁ (i 1, c) s

/-- A standard-form presentation is the tensor of its half factors. -/
theorem TwoSiteStandardFormData.eq_tensorOfHalves
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) : W = tensorOfHalves S.X₁ S.X₂ u := by
  funext ⟨i, j⟩
  ext a c
  exact S.W_apply i j a c

/-- Stack two right half factors with coefficients `c` and `s` in the bond space
of dimension \(D_1+D_2\). -/
def stackRight (c s : ℂ) (Y : Matrix (α × Fin D₁) (Fin r) ℂ)
    (Y' : Matrix (α × Fin D₂) (Fin r) ℂ) :
    Matrix (α × Fin (D₁ + D₂)) (Fin r) ℂ :=
  fun p t ↦ Fin.addCases (fun b ↦ c * Y (p.1, b) t) (fun b ↦ s * Y' (p.1, b) t) p.2

/-- Stack two left half factors with coefficients `c` and `s` in the bond space
of dimension \(D_1+D_2\). -/
def stackLeft (c s : ℂ) (Y : Matrix (Fin D₁ × α) (Fin ℓ) ℂ)
    (Y' : Matrix (Fin D₂ × α) (Fin ℓ) ℂ) :
    Matrix (Fin (D₁ + D₂) × α) (Fin ℓ) ℂ :=
  fun p t ↦ Fin.addCases (fun b ↦ c * Y (b, p.2) t) (fun b ↦ s * Y' (b, p.2) t) p.1

/-- The stacked half factors again contract to the shifted gate when
\(c^2+s^2=1\).

Source: arXiv:1703.09188, equation `StandardForm`, lines 603--617. -/
noncomputable def TwoSiteStandardFormData.stack
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S₁ : TwoSiteStandardFormData W₁ u v) (S₂ : TwoSiteStandardFormData W₂ u v)
    (c s : ℂ) (hcs : c ^ 2 + s ^ 2 = 1) :
    TwoSiteStandardFormData
      (tensorOfHalves (stackRight c s S₁.X₁ S₂.X₁) (stackLeft c s S₁.X₂ S₂.X₂) u) u v where
  phys_nonempty := S₁.phys_nonempty
  bond_pos := Nat.add_pos_left S₁.bond_pos _
  left_pos := S₁.left_pos
  right_pos := S₁.right_pos
  X₁ := stackRight c s S₁.X₁ S₂.X₁
  X₂ := stackLeft c s S₁.X₂ S₂.X₂
  u_unitary := S₁.u_unitary
  v_unitary := S₁.v_unitary
  v_apply i₁ i₂ s' t := by
    rw [Fin.sum_univ_add]
    simp only [stackRight, stackLeft, Fin.addCases_left, Fin.addCases_right]
    have h₁ := S₁.v_apply i₁ i₂ s' t
    have h₂ := S₂.v_apply i₁ i₂ s' t
    calc v (i₁, i₂) (s', t) = (c ^ 2 + s ^ 2) * v (i₁, i₂) (s', t) := by rw [hcs, one_mul]
      _ = _ := by
        rw [add_mul]
        nth_rewrite 1 [h₁]
        rw [h₂, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun β _ ↦ ?_ <;> ring
  W_apply _ _ _ _ := rfl

section Endpoints

variable {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
  {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
  {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
  {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}

/-- At \(\theta=0\) the stacked tensor is the first tensor with unused bond
directions adjoined. -/
theorem TwoSiteStandardFormData.tensorOfHalves_stack_one_zero
    (S₁ : TwoSiteStandardFormData W₁ u v) (S₂ : TwoSiteStandardFormData W₂ u v) :
    tensorOfHalves (stackRight 1 0 S₁.X₁ S₂.X₁) (stackLeft 1 0 S₁.X₂ S₂.X₂) u =
      padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _) := by
  funext ⟨i, j⟩
  ext a c
  rw [padBond_apply]
  induction a using Fin.addCases with
  | left a =>
    induction c using Fin.addCases with
    | left g => simp [tensorOfHalves, stackRight, stackLeft, S₁.W_apply]
    | right g => simp [tensorOfHalves, stackRight, stackLeft]
  | right a => simp [tensorOfHalves, stackRight, stackLeft]

/-- The relabelling of \(\{1,\ldots,D_1+D_2\}\) exchanging the first \(D_1\) and
the last \(D_2\) coordinates. -/
def stackFlip (D₁ D₂ : ℕ) : Fin (D₁ + D₂) ≃ Fin (D₁ + D₂) :=
  finAddFlip.trans (finCongr (Nat.add_comm D₂ D₁))

/-- At \(\theta=\pi/2\) the stacked tensor is the second tensor with unused bond
directions adjoined, after exchanging the two groups of bond coordinates. -/
theorem TwoSiteStandardFormData.tensorOfHalves_stack_zero_one
    (S₁ : TwoSiteStandardFormData W₁ u v) (S₂ : TwoSiteStandardFormData W₂ u v) :
    tensorOfHalves (stackRight 0 1 S₁.X₁ S₂.X₁) (stackLeft 0 1 S₁.X₂ S₂.X₂) u =
      bondReindex (stackFlip D₁ D₂) (padBond W₂ (D₁ + D₂) (Nat.le_add_left _ _)) := by
  funext ⟨i, j⟩
  ext a c
  simp only [bondReindex, Matrix.submatrix_apply]
  rw [padBond_apply]
  induction a using Fin.addCases with
  | left a => simp [tensorOfHalves, stackRight, stackLeft, stackFlip]
  | right a =>
    induction c using Fin.addCases with
    | left g => simp [tensorOfHalves, stackRight, stackLeft, stackFlip]
    | right g => simp [tensorOfHalves, stackRight, stackLeft, stackFlip, S₂.W_apply]

end Endpoints

section Path

variable {T : Type*} [TopologicalSpace T]

omit [Fintype α] [DecidableEq α] in
/-- Stacking right half factors is continuous in the coefficients. -/
theorem continuous_stackRight {c s : T → ℂ} (hc : Continuous c) (hs : Continuous s)
    (Y : Matrix (α × Fin D₁) (Fin r) ℂ) (Y' : Matrix (α × Fin D₂) (Fin r) ℂ) :
    Continuous fun t ↦ stackRight (c t) (s t) Y Y' := by
  refine continuous_pi fun p ↦ continuous_pi fun t' ↦ ?_
  obtain ⟨i, β⟩ := p
  induction β using Fin.addCases with
  | left b =>
    simp only [stackRight, Fin.addCases_left]
    exact hc.mul continuous_const
  | right b =>
    simp only [stackRight, Fin.addCases_right]
    exact hs.mul continuous_const

omit [Fintype α] [DecidableEq α] in
/-- Stacking left half factors is continuous in the coefficients. -/
theorem continuous_stackLeft {c s : T → ℂ} (hc : Continuous c) (hs : Continuous s)
    (Y : Matrix (Fin D₁ × α) (Fin ℓ) ℂ) (Y' : Matrix (Fin D₂ × α) (Fin ℓ) ℂ) :
    Continuous fun t ↦ stackLeft (c t) (s t) Y Y' := by
  refine continuous_pi fun p ↦ continuous_pi fun t' ↦ ?_
  obtain ⟨β, i⟩ := p
  induction β using Fin.addCases with
  | left b =>
    simp only [stackLeft, Fin.addCases_left]
    exact hc.mul continuous_const
  | right b =>
    simp only [stackLeft, Fin.addCases_right]
    exact hs.mul continuous_const

omit [Fintype α] [DecidableEq α] in
/-- The tensor of half factors is continuous in the half factors. -/
theorem continuous_tensorOfHalves {X₁ : T → Matrix (α × Fin D) (Fin r) ℂ}
    {X₂ : T → Matrix (Fin D × α) (Fin ℓ) ℂ} (h₁ : Continuous X₁) (h₂ : Continuous X₂)
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) :
    Continuous fun t ↦ tensorOfHalves (X₁ t) (X₂ t) u := by
  unfold tensorOfHalves
  fun_prop

end Path

/-- The tensors of bond dimension `D` with the periodic operators of `W` at
every positive length. -/
def SameMPOSet (W : MPTensor (α × α) (Fin D)) : Set (MPTensor (α × α) (Fin D)) :=
  {X | ∀ N : ℕ, 0 < N → mpo X N = mpo W N}

omit [Fintype α] [DecidableEq α] in
/-- A virtual gauge is joined to the tensor through tensors with the same
periodic operators. Source: the gauge freedom of arXiv:1703.09188, lines 294
and 356. -/
theorem joinedIn_sameMPOSet_virtualSandwich (W : MPTensor (α × α) (Fin D))
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : IsUnit X.det) :
    JoinedIn (SameMPOSet W) W (MPOTensor.virtualSandwich X W X⁻¹) := by
  obtain ⟨γ, hγ⟩ := Matrix.joinedIn_isUnit_det_one hX
  have hdet : ∀ t, (γ t).det ≠ 0 := fun t ↦ (hγ t).ne_zero
  have hinv : Continuous fun t ↦ (γ t)⁻¹ := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((γ.continuous.matrix_det).inv₀ hdet).smul γ.continuous.matrix_adjugate
  have hcont : Continuous fun t ↦ MPOTensor.virtualSandwich (γ t) W (γ t)⁻¹ := by
    refine continuous_pi fun ⟨i, j⟩ ↦ ?_
    simp only [virtualSandwich_apply]
    exact (γ.continuous.matrix_mul continuous_const).matrix_mul hinv
  refine ⟨⟨⟨fun t ↦ MPOTensor.virtualSandwich (γ t) W (γ t)⁻¹, hcont⟩, ?_, ?_⟩, fun t ↦ ?_⟩
  · funext ⟨i, j⟩
    simp
  · simp
  · intro N _
    exact mpo_virtualSandwich _ W _ (Matrix.nonsing_inv_mul _ (hγ t)) N

omit [Fintype α] [DecidableEq α] in
/-- A bond relabelling is joined to the tensor through tensors with the same
periodic operators. -/
theorem joinedIn_sameMPOSet_bondReindex (W : MPTensor (α × α) (Fin D)) (σ : Fin D ≃ Fin D) :
    JoinedIn (SameMPOSet W) W (bondReindex σ W) := by
  set P : Matrix (Fin D) (Fin D) ℂ := σ.toPEquiv.toMatrix
  set Q : Matrix (Fin D) (Fin D) ℂ := σ.symm.toPEquiv.toMatrix
  have hQP : Q * P = 1 := by
    ext a b
    simp [Q, P, PEquiv.mul_toMatrix_toPEquiv, Matrix.one_apply, PEquiv.toMatrix_apply]
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have hdet : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hEq : bondReindex σ W = MPOTensor.virtualSandwich P W P⁻¹ := by
    funext i j
    rw [hinv, virtualSandwich_apply, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    simp [bondReindex]
  rw [hEq]
  exact joinedIn_sameMPOSet_virtualSandwich W hdet

/-- Two standard forms with the same gates have the same periodic operators at
every positive length. Source: arXiv:1703.09188, equation `StandardForm`,
lines 603--617. -/
theorem TwoSiteStandardFormData.mpo_eq_of_same_gates
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S₁ : TwoSiteStandardFormData W₁ u v) (S₂ : TwoSiteStandardFormData W₂ u v)
    (N : ℕ) (hN : 0 < N) : mpo W₁ N = mpo W₂ N := by
  have : NeZero N := ⟨hN.ne'⟩
  have h₁ := TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted (N := N) W₁ u v S₁
  have h₂ := TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted (N := N) W₂ u v S₂
  exact (Matrix.reindex _ _).injective (h₁.trans h₂.symm)

/-- **Two standard forms with the same gates are joined through tensors with
the same periodic operators**, after adjoining unused bond directions: the
path interpolates the half factors of the two presentations. Source:
arXiv:1703.09188, equation `StandardForm`, lines 603--617, and the proof of
Theorem `IndexTh` (iv), lines 857--865. -/
theorem TwoSiteStandardFormData.joinedIn_sameMPOSet_padBond
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S₁ : TwoSiteStandardFormData W₁ u v) (S₂ : TwoSiteStandardFormData W₂ u v) :
    JoinedIn (SameMPOSet (padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _)))
      (padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _))
      (padBond W₂ (D₁ + D₂) (Nat.le_add_left _ _)) := by
  let c : unitInterval → ℂ := fun t ↦ Complex.cos ((Real.pi / 2 * t : ℝ) : ℂ)
  let s : unitInterval → ℂ := fun t ↦ Complex.sin ((Real.pi / 2 * t : ℝ) : ℂ)
  have hc : Continuous c := by fun_prop
  have hs : Continuous s := by fun_prop
  let F : unitInterval → MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin (D₁ + D₂)) := fun t ↦
    tensorOfHalves (stackRight (c t) (s t) S₁.X₁ S₂.X₁) (stackLeft (c t) (s t) S₁.X₂ S₂.X₂) u
  have hF : Continuous F :=
    continuous_tensorOfHalves (continuous_stackRight hc hs _ _)
      (continuous_stackLeft hc hs _ _) u
  have h0 : F 0 = padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _) := by
    rw [← S₁.tensorOfHalves_stack_one_zero S₂]
    simp [F, c, s]
  have h1 : F 1 = bondReindex (stackFlip D₁ D₂) (padBond W₂ (D₁ + D₂) (Nat.le_add_left _ _)) := by
    rw [← S₁.tensorOfHalves_stack_zero_one S₂]
    simp [F, c, s]
  have hSt : ∀ t, TwoSiteStandardFormData (F t) u v := fun t ↦
    S₁.stack S₂ (c t) (s t) (Complex.cos_sq_add_sin_sq _)
  have hpath : JoinedIn (SameMPOSet (padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _)))
      (padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _))
      (bondReindex (stackFlip D₁ D₂) (padBond W₂ (D₁ + D₂) (Nat.le_add_left _ _))) := by
    refine ⟨⟨⟨F, hF⟩, h0, h1⟩, fun t N hN ↦ ?_⟩
    change mpo (F t) N = _
    have h := (hSt t).mpo_eq_of_same_gates (hSt 0) N hN
    rwa [h0] at h
  have hW₂ : padBond W₂ (D₁ + D₂) (Nat.le_add_left _ _) ∈
      SameMPOSet (padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _)) := by
    intro N hN
    have : NeZero N := ⟨hN.ne'⟩
    rw [mpo_padBond, mpo_padBond]
    exact S₂.mpo_eq_of_same_gates S₁ N hN
  have hflip := (joinedIn_sameMPOSet_bondReindex
    (padBond W₂ (D₁ + D₂) (Nat.le_add_left _ _)) (stackFlip D₁ D₂)).symm
  refine hpath.trans (hflip.mono fun X hX N hN ↦ ?_)
  rw [hX N hN]
  exact hW₂ N hN

/-- **Two standard-form presentations with the same gates are joined through
MPU tensors.** If \(W_1\) and \(W_2\), of bond dimensions \(D_1\) and \(D_2\),
are presented in standard form with the same unitary gates, then after
adjoining unused bond directions up to \(D_1+D_2\) they are joined by a path of
tensors each generating an MPU.

Source: arXiv:1703.09188, equation `StandardForm`, lines 603--617; this is the
step from the gates to the tensors in the proof of Theorem `IndexTh` (iv),
lines 857--865. -/
theorem TwoSiteStandardFormData.joinedIn_padBond
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S₁ : TwoSiteStandardFormData W₁ u v) (S₂ : TwoSiteStandardFormData W₂ u v) :
    JoinedIn {X : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin (D₁ + D₂)) | IsMPU X}
      (padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _))
      (padBond W₂ (D₁ + D₂) (Nat.le_add_left _ _)) := by
  have hW₁ : IsMPU (padBond W₁ (D₁ + D₂) (Nat.le_add_right _ _)) :=
    (TwoSiteStandardFormData.isMPU W₁ u v S₁).padBond _ _
  refine (S₁.joinedIn_sameMPOSet_padBond S₂).mono fun X hX N hN ↦ ?_
  rw [hX N (by omega)]
  exact hW₁ N hN

/-- **A canonical-form-II tensor's `2m`-site block is joined to its standard-form gate tensor.**
For `Y` in canonical form II of bond dimension `D` and `m ≥ D²`, `Y.blockOp (2 * m)` and the
relabelled tensor built from the standard-form gates `u, v` of `Y.blockOp m` are joined by a path
of MPU tensors after adjoining unused bond directions up to `D + |α|^m * r`.

Source: arXiv:1703.09188, proof of Theorem `IndexTh` (iv), "if", lines 857--865. -/
theorem IsMPUCanonicalFormII.exists_joinedIn_standardFormTensorOfGates_blockOp
    [Nonempty α] [NeZero D] {Y : MPTensor (α × α) (Fin D)} (hY : IsMPUCanonicalFormII Y)
    {m : ℕ} (hm : D * D ≤ m) :
    ∃ (ℓ r : ℕ) (_ : NeZero ℓ) (_ : NeZero r)
      (u : Matrix (Fin ℓ × Fin r) ((Fin m → α) × (Fin m → α)) ℂ)
      (v : Matrix ((Fin m → α) × (Fin m → α)) (Fin r × Fin ℓ) ℂ),
      u.IsUnitaryBetween ∧ v.IsUnitaryBetween ∧ r * ℓ = Fintype.card α ^ (2 * m) ∧
        hY.index = (1 / 2 : ℝ) * (Real.logb 2 r - Real.logb 2 ℓ) ∧
        JoinedIn {X | IsMPU X}
          (MPOTensor.padBond (Y.blockOp (2 * m))
            (D + Fintype.card (Fin m → α) * r) (Nat.le_add_right _ _))
          (MPOTensor.reindexPhysical (twoSiteDirectBlockEquiv α m)
            (MPOTensor.padBond (standardFormTensorOfGates u v)
              (D + Fintype.card (Fin m → α) * r) (Nat.le_add_left _ _))) := by
  have hm0 : 0 < m := lt_of_lt_of_le (Nat.mul_pos (NeZero.pos D) (NeZero.pos D)) hm
  have hZ : IsMPUCanonicalFormII (Y.blockOp m) := hY.blockOp m hm0
  have hsimple : IsMPUSimple (Y.blockOp m) := hY.isMPU.blockOp_isMPUSimple_of_sq_le hm
  let S := hZ.twoSiteStandardFormData hsimple
  have : NeZero ℓ[Y.blockOp m] := ⟨S.left_pos.ne'⟩
  have : NeZero r[Y.blockOp m] := ⟨S.right_pos.ne'⟩
  let S' := standardFormTensorOfGatesData _ _ S.u_unitary S.v_unitary
  refine ⟨ℓ[Y.blockOp m], r[Y.blockOp m], inferInstance, inferInstance, _, _,
    S.u_unitary, S.v_unitary, ?_, ?_, ?_⟩
  · exact hY.rightRank_mul_leftRank_blockOp hm0 hsimple
  · exact hY.index_eq_logb_of_isMPUSimple_blockOp hm0 hsimple
  · have hC := JoinedIn.reindexPhysical (twoSiteDirectBlockEquiv α m) (S.joinedIn_padBond S')
    have hleft : MPOTensor.reindexPhysical (twoSiteDirectBlockEquiv α m)
        (MPOTensor.padBond ((Y.blockOp m).blockOp 2)
          (D + Fintype.card (Fin m → α) * r[Y.blockOp m]) (Nat.le_add_right _ _)) =
        MPOTensor.padBond (Y.blockOp (2 * m))
          (D + Fintype.card (Fin m → α) * r[Y.blockOp m]) (Nat.le_add_right _ _) := by
      rw [← reindexPhysical_blockOp_two_blockOp_two_mul Y m]
      funext ⟨I, J⟩
      rfl
    rwa [hleft] at hC

end MPOTensor
