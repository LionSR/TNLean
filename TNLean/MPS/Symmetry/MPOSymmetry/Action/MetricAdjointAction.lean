/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QICLean.Algebra.Matrix.MatrixAux

/-!
# The action maps of the adjoint operator are the metric adjoints

Let a matrix product operator `O` act exactly on the blocks `A_x` of a matrix product state,
`O A_x = ∑ y μ, W_{xyμ} A_y V_{xyμ}` with `V W = 1`, and suppose that the physical adjoint `O†`
acts exactly on the same blocks. Nothing is said about how the two sets of action maps are
related, and in the standard inner product of the bond space they are not adjoint to each other.

They are adjoint for the inner products given by the fixed points of the transfer maps. If
`ρ_x` and `Λ_x` are the right and left fixed points of the transfer map of `A_x`, then

`Ŵ_{yxμ} = ρ_y W_{xyμ}† ρ_x⁻¹`,  `V̂_{yxμ} = Λ_x⁻¹ V_{xyμ}† Λ_y`

(slice by slice in the operator bond) are again exact biorthogonal action maps of `O†` on the
blocks, with the transposed multiplicities (`SliceAction.metricAdjoint`).

The reason is short. Evaluating `∑ i, (O A_x)^i Y (A_y^i)†` through `O` or through `O†` shows
that `Y ↦ ∑ α, W_{xyμα} Y Ṽ_{yzνα}†` intertwines the transfer map of `A_y` with the mixed
transfer map of `A_x` and `A_z`. It therefore sends `ρ_y` to a multiple of `ρ_x` when `z = x`
and to zero when `z ≠ x`, and the same evaluation expresses `W ρ_y` through `ρ_x W̃†`. No
spectral limit is taken, and neither the one-site Gram matrix of the tensor, nor the
multiplicities, nor a unit channel enter.

Source context: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, equations `fusiontensors2`
and `eq:orthoV` (exact action maps), and Section 5, lines 1580–1777, where the action maps of
two endpoints are contracted with each other.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor.MPOSymmetry

variable {κ I X : Type*} [Fintype κ] [Fintype I] [Fintype X]
  {n : X → Type*} [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]

/-- Exact biorthogonal action of an operator tensor on a family of blocks, written slice by
slice in the operator bond. Source: arXiv:2203.12563, `fusiontensors2` and `eq:orthoV`. -/
structure SliceAction (O : κ → κ → Matrix I I ℂ) (A : ∀ x, I → Matrix (n x) (n x) ℂ)
    {m : X → X → Type*} [∀ x y, Fintype (m x y)] [∀ x y, DecidableEq (m x y)]
    (W : ∀ x y, m x y → κ → Matrix (n x) (n y) ℂ)
    (V : ∀ x y, m x y → κ → Matrix (n y) (n x) ℂ) : Prop where
  /-- The operator maps every block into copies of the blocks. -/
  act : ∀ x β α i, ∑ j, O β α i j • A x j = ∑ y, ∑ μ, W x y μ β * A y i * V x y μ α
  /-- Two copies of one block are biorthogonal. -/
  same : ∀ x y (μ ν : m x y), ∑ β, V x y μ β * W x y ν β = if μ = ν then 1 else 0
  /-- Copies of different blocks are orthogonal. -/
  ne : ∀ x y z, y ≠ z → ∀ (μ : m x y) (ν : m x z), ∑ β, V x y μ β * W x z ν β = 0

/-- The mixed transfer map of two blocks. -/
def blockTransfer (A : ∀ x, I → Matrix (n x) (n x) ℂ) (x z : X) (Y : Matrix (n x) (n z) ℂ) :
    Matrix (n x) (n z) ℂ :=
  ∑ i, A x i * Y * (A z i)ᴴ

omit [Fintype X] [∀ x, DecidableEq (n x)] in
theorem blockTransfer_sum {A : ∀ x, I → Matrix (n x) (n x) ℂ} {x z : X} {ι : Type*}
    (s : Finset ι) (Y : ι → Matrix (n x) (n z) ℂ) :
    blockTransfer A x z (∑ k ∈ s, Y k) = ∑ k ∈ s, blockTransfer A x z (Y k) := by
  simp only [blockTransfer, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

omit [Fintype X] [∀ x, DecidableEq (n x)] in
theorem blockTransfer_smul {A : ∀ x, I → Matrix (n x) (n x) ℂ} {x z : X} (c : ℂ)
    (Y : Matrix (n x) (n z) ℂ) :
    blockTransfer A x z (c • Y) = c • blockTransfer A x z Y := by
  simp only [blockTransfer, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Fixed-point data of a family of blocks for one side of the transfer maps: `ρ x` spans the
eigenspace of eigenvalue `r x`, and two different blocks with the same `r` share no eigenvector
of that eigenvalue. -/
structure FixedPoints (A : ∀ x, I → Matrix (n x) (n x) ℂ) (r : X → ℂ)
    (ρ : ∀ x, Matrix (n x) (n x) ℂ) : Prop where
  /-- The eigenvalue is nonzero. -/
  ne_zero : ∀ x, r x ≠ 0
  /-- `ρ x` is an eigenvector. -/
  fixed : ∀ x, blockTransfer A x x (ρ x) = r x • ρ x
  /-- The eigenvector is unique up to a scalar. -/
  unique : ∀ x Y, blockTransfer A x x Y = r x • Y → ∃ c : ℂ, Y = c • ρ x
  /-- Different blocks have no common eigenvector. -/
  cross : ∀ x z, x ≠ z → r x = r z → ∀ Y, blockTransfer A x z Y = r x • Y → Y = 0

section Existence

variable {A : ∀ x, I → Matrix (n x) (n x) ℂ} {r : X → ℝ} {ρ Λ : ∀ x, Matrix (n x) (n x) ℂ}

omit [Fintype X] in
/-- An eigenvector of a mixed transfer map at the common Perron value intertwines the two blocks.

With `D_i = A_x^i Y - Y ρ_z⁻¹ A_z^i ρ_z` one has
`∑ i, D_i ρ_z⁻¹ D_i† = E_x(Y ρ_z⁻¹ Y†) - r Y ρ_z⁻¹ Y†`, whose trace against the left fixed point
of `E_x` vanishes. -/
theorem mul_eq_mul_of_blockTransfer_eq
    (hρ : ∀ x, blockTransfer A x x (ρ x) = (r x : ℂ) • ρ x)
    (hΛ : ∀ x, ∑ i, (A x i)ᴴ * Λ x * A x i = (r x : ℂ) • Λ x)
    (hρpos : ∀ x, (ρ x).PosDef) (hΛpos : ∀ x, (Λ x).PosDef) {x z : X} (hr : r x = r z)
    {Y : Matrix (n x) (n z) ℂ} (hY : blockTransfer A x z Y = (r x : ℂ) • Y) (i : I) :
    A x i * Y = Y * (ρ z)⁻¹ * A z i * ρ z := by
  have hu : IsUnit (ρ z).det := (Matrix.isUnit_iff_isUnit_det _).mp (hρpos z).isUnit
  have hinv : ((ρ z)⁻¹)ᴴ = (ρ z)⁻¹ := (hρpos z).inv.isHermitian.eq
  set D : I → Matrix (n x) (n z) ℂ := fun i ↦ A x i * Y - Y * (ρ z)⁻¹ * A z i * ρ z with hD
  set Z := Y * (ρ z)⁻¹ * Yᴴ with hZ
  have hYstar : ∑ i, A z i * Yᴴ * (A x i)ᴴ = (r x : ℂ) • Yᴴ := by
    have := congrArg Matrix.conjTranspose hY
    simpa [blockTransfer, Matrix.conjTranspose_sum, Matrix.mul_assoc] using this
  have hsum : ∑ i, D i * (ρ z)⁻¹ * (D i)ᴴ = ∑ i, A x i * Z * (A x i)ᴴ - (r x : ℂ) • Z := by
    have hterm (i : I) : D i * (ρ z)⁻¹ * (D i)ᴴ = A x i * Z * (A x i)ᴴ -
        (A x i * Y * (A z i)ᴴ) * ((ρ z)⁻¹ * Yᴴ) - Y * (ρ z)⁻¹ * (A z i * Yᴴ * (A x i)ᴴ) +
        Y * (ρ z)⁻¹ * (A z i * ρ z * (A z i)ᴴ) * ((ρ z)⁻¹ * Yᴴ) := by
      have h₁ (M : Matrix (n z) (n x) ℂ) : ρ z * ((ρ z)⁻¹ * M) = M :=
        Matrix.mul_nonsing_inv_cancel_left _ _ hu
      have h₂ (M : Matrix (n z) (n x) ℂ) : (ρ z)⁻¹ * (ρ z * M) = M :=
        Matrix.nonsing_inv_mul_cancel_left _ _ hu
      simp only [hD, hZ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hinv,
        (hρpos z).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, h₁, h₂]
      abel
    have hYY : ∑ i, A x i * Y * (A z i)ᴴ = (r x : ℂ) • Y := hY
    have hzz : ∑ i, A z i * ρ z * (A z i)ᴴ = (r z : ℂ) • ρ z := hρ z
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.sum_mul,
      ← Matrix.mul_sum, hYY, hYstar, hzz, ← hr, Matrix.smul_mul, Matrix.mul_smul]
    have : Y * (ρ z)⁻¹ * ρ z * ((ρ z)⁻¹ * Yᴴ) = Z := by
      rw [Matrix.nonsing_inv_mul_cancel_right _ _ hu, hZ, Matrix.mul_assoc]
    rw [this, ← Matrix.mul_assoc]
    abel
  have htr : ∑ i, (Λ x * (D i * (ρ z)⁻¹ * (D i)ᴴ)).trace = 0 := by
    have hcyc (i : I) : (Λ x * (A x i * Z * (A x i)ᴴ)).trace =
        ((A x i)ᴴ * Λ x * A x i * Z).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_sum, Matrix.trace_sum]
    simp only [hcyc]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, hΛ x]
    simp
  have hpsd (i : I) : (D i * (ρ z)⁻¹ * (D i)ᴴ).PosSemidef :=
    (hρpos z).inv.posSemidef.mul_mul_conjTranspose_same _
  have hzero : (Λ x * (D i * (ρ z)⁻¹ * (D i)ᴴ)).trace = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Matrix.PosSemidef.trace_mul_nonneg (hΛpos x).posSemidef (hpsd i)).mp htr i (Finset.mem_univ i)
  have hDi : D i * (ρ z)⁻¹ * (D i)ᴴ = 0 :=
    Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero (hpsd i) (hΛpos x) hzero
  have hDz : D i = 0 := by
    refine Matrix.conjTranspose_mul_self_eq_zero.mp <|
      Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero
        (Matrix.posSemidef_conjTranspose_mul_self (D i)) (hρpos z).inv ?_
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, hDi, Matrix.trace_zero]
  exact sub_eq_zero.mp hDz

omit [Fintype X] in
/-- Blocks whose letters span all tuples of matrices have the fixed-point data required above.
Source: arXiv:2203.12563, lines 302--320 (block-injective tensors). -/
theorem FixedPoints.of_span
    (hspan : Submodule.span ℂ (Set.range fun i x ↦ A x i) = ⊤)
    (hpos : ∀ x, 0 < r x)
    (hρ : ∀ x, blockTransfer A x x (ρ x) = (r x : ℂ) • ρ x)
    (hΛ : ∀ x, ∑ i, (A x i)ᴴ * Λ x * A x i = (r x : ℂ) • Λ x)
    (hρpos : ∀ x, (ρ x).PosDef) (hΛpos : ∀ x, (Λ x).PosDef) :
    FixedPoints A (fun x ↦ (r x : ℂ)) ρ := by
  classical
  have key {x z : X} (hr : r x = r z) {Y : Matrix (n x) (n z) ℂ}
      (hY : blockTransfer A x z Y = (r x : ℂ) • Y) (M : ∀ x, Matrix (n x) (n x) ℂ) :
      M x * Y = Y * (ρ z)⁻¹ * M z * ρ z := by
    have hM : M ∈ Submodule.span ℂ (Set.range fun i x ↦ A x i) := hspan ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨i, rfl⟩ := hM
      exact mul_eq_mul_of_blockTransfer_eq hρ hΛ hρpos hΛpos hr hY i
    | zero => simp
    | add M N _ _ hM hN => simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, hM, hN]
    | smul c M _ hM => simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, hM]
  refine ⟨fun x ↦ by exact_mod_cast (hpos x).ne', hρ, fun x Y hY ↦ ?_, fun x z hxz hr Y hY ↦ ?_⟩
  · have hu : IsUnit (ρ x).det := (Matrix.isUnit_iff_isUnit_det _).mp (hρpos x).isUnit
    have hcomm (M : Matrix (n x) (n x) ℂ) : Commute M (Y * (ρ x)⁻¹) := by
      have := congrArg (· * (ρ x)⁻¹) (key rfl hY (Pi.single x M))
      simpa only [Commute, SemiconjBy, Pi.single_eq_same, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] using this
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
      (M := Y * (ρ x)⁻¹) fun i j _ ↦ hcomm _
    refine ⟨c, ?_⟩
    rw [← Matrix.nonsing_inv_mul_cancel_right _ Y hu, ← hc]
    simp [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  · have := key (by exact_mod_cast hr) hY (Pi.single x 1)
    simpa [Pi.single_eq_of_ne (Ne.symm hxz)] using this

end Existence

/-- A right-invertible matrix over `ℂ` has at most as many rows as columns. -/
private theorem card_le_of_mul_eq_one {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    {M : Matrix p q ℂ} {N : Matrix q p ℂ} (h : M * N = 1) : Fintype.card p ≤ Fintype.card q := by
  rw [← Matrix.rank_one (R := ℂ) (n := p), ← h]
  exact (Matrix.rank_mul_le_left M N).trans M.rank_le_card_width

namespace SliceAction

variable {O : κ → κ → Matrix I I ℂ} {A : ∀ x, I → Matrix (n x) (n x) ℂ}
  {m m' : X → X → Type*} [∀ x y, Fintype (m x y)] [∀ x y, DecidableEq (m x y)]
  [∀ x y, Fintype (m' x y)] [∀ x y, DecidableEq (m' x y)]
  {W : ∀ x y, m x y → κ → Matrix (n x) (n y) ℂ} {V : ∀ x y, m x y → κ → Matrix (n y) (n x) ℂ}
  {W' : ∀ x y, m' x y → κ → Matrix (n x) (n y) ℂ}
  {V' : ∀ x y, m' x y → κ → Matrix (n y) (n x) ℂ}

/-- Transposing the bond spaces exchanges analysis and synthesis. -/
theorem transpose (h : SliceAction O A W V) :
    SliceAction (fun β α ↦ O α β) (fun x i ↦ (A x i)ᵀ) (fun x y μ β ↦ (V x y μ β)ᵀ)
      (fun x y μ β ↦ (W x y μ β)ᵀ) where
  act x β α i := by
    have := congrArg Matrix.transpose (h.act x α β i)
    simpa only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.mul_assoc] using this
  same x y μ ν := by
    have := congrArg Matrix.transpose (h.same x y ν μ)
    simp only [Matrix.transpose_sum, Matrix.transpose_mul] at this
    rw [this]
    by_cases hμ : μ = ν
    · simp [hμ]
    · simp [hμ, Ne.symm hμ]
  ne x y z hyz μ ν := by
    have := congrArg Matrix.transpose (h.ne x z y hyz.symm ν μ)
    simpa only [Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_zero] using this

/-- Products of linear combinations of copies of the same block. -/
private theorem sum_smul_mul_sum_smul (h : SliceAction O A W V) (x y : X) (a b : m x y → ℂ) :
    ∑ β, (∑ ν, b ν • V x y ν β) * (∑ ν, a ν • W x y ν β) = (∑ ν, b ν * a ν) • 1 := by
  calc _ = ∑ ν' : m x y, ∑ ν : m x y, (b ν * a ν') • ∑ β, V x y ν β * W x y ν' β := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [mul_comm]
    _ = _ := by simp [h.same, Finset.sum_smul]

/-- Products of linear combinations of copies of different blocks. -/
private theorem sum_smul_mul_sum_smul_of_ne (h : SliceAction O A W V) (x : X) {y z : X}
    (hyz : y ≠ z) (b : m x y → ℂ) (a : m x z → ℂ) :
    ∑ β, (∑ ν, b ν • V x y ν β) * (∑ ν, a ν • W x z ν β) = 0 := by
  calc _ = ∑ ν' : m x z, ∑ ν : m x y, (b ν * a ν') • ∑ β, V x y ν β * W x z ν' β := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [mul_comm]
    _ = 0 := by simp [h.ne x y z hyz]

/-- The overlap of `O A_x` with `A_y`, evaluated through `O` and through its adjoint. -/
private theorem overlap (h : SliceAction O A W V) (h' : SliceAction (fun β α ↦ (O β α)ᴴ) A W' V')
    (x y : X) (Y : Matrix (n x) (n y) ℂ) (β α : κ) :
    ∑ z, ∑ μ, W x z μ β * blockTransfer A z y (V x z μ α * Y) =
      ∑ z, ∑ ν, blockTransfer A x z (Y * (V' y z ν α)ᴴ) * (W' y z ν β)ᴴ := by
  have hl : ∑ i, (∑ j, O β α i j • A x j) * Y * (A y i)ᴴ =
      ∑ z, ∑ μ, W x z μ β * blockTransfer A z y (V x z μ α * Y) := by
    simp only [h.act, Matrix.sum_mul, blockTransfer, Matrix.mul_sum, Matrix.mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
  have hr : ∑ j, A x j * Y * (∑ i, (O β α)ᴴ j i • A y i)ᴴ =
      ∑ z, ∑ ν, blockTransfer A x z (Y * (V' y z ν α)ᴴ) * (W' y z ν β)ᴴ := by
    simp only [h'.act, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.mul_sum,
      blockTransfer, Matrix.sum_mul, Matrix.mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
  rw [← hl, ← hr]
  simp only [Matrix.sum_mul, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_apply, star_star, Matrix.smul_mul, Matrix.mul_smul]
  exact Finset.sum_comm

/-- The map carried by a copy of `A_y` in `O A_x` and a copy of `A_z` in `O† A_y`. -/
private def carry (W : ∀ x y, m x y → κ → Matrix (n x) (n y) ℂ)
    (V' : ∀ x y, m' x y → κ → Matrix (n y) (n x) ℂ) (x y z : X) (μ : m x y) (ν : m' y z)
    (Y : Matrix (n y) (n y) ℂ) : Matrix (n x) (n z) ℂ :=
  ∑ α, W x y μ α * Y * (V' y z ν α)ᴴ

private theorem mul_blockTransfer (h : SliceAction O A W V)
    (h' : SliceAction (fun β α ↦ (O β α)ᴴ) A W' V') (x y : X) (μ : m x y)
    (Y : Matrix (n y) (n y) ℂ) (β : κ) :
    W x y μ β * blockTransfer A y y Y =
      ∑ z, ∑ ν, blockTransfer A x z (carry W V' x y z μ ν Y) * (W' y z ν β)ᴴ := by
  classical
  have hsum : ∑ α, ∑ z, ∑ ρ, W x z ρ β * blockTransfer A z y (V x z ρ α * (W x y μ α * Y)) =
      W x y μ β * blockTransfer A y y Y := by
    rw [Finset.sum_comm, Finset.sum_eq_single y]
    · rw [Finset.sum_comm, Finset.sum_eq_single μ]
      · rw [← Matrix.mul_sum, ← blockTransfer_sum]
        simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, h.same, ite_true, Matrix.one_mul]
      · intro ρ _ hρ
        rw [← Matrix.mul_sum, ← blockTransfer_sum]
        simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, h.same, ite_eq_right hρ, Matrix.zero_mul]
        simp [blockTransfer]
      · simp
    · intro z _ hz
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      rw [← Matrix.mul_sum, ← blockTransfer_sum]
      simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, h.ne x z y hz, Matrix.zero_mul]
      simp [blockTransfer]
    · simp
  rw [← hsum]
  simp only [overlap h h' x y _ β]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Matrix.sum_mul, ← blockTransfer_sum]
  rfl

private theorem carry_blockTransfer (h : SliceAction O A W V)
    (h' : SliceAction (fun β α ↦ (O β α)ᴴ) A W' V') (x y z : X) (μ : m x y) (ν : m' y z)
    (Y : Matrix (n y) (n y) ℂ) :
    carry W V' x y z μ ν (blockTransfer A y y Y) =
      blockTransfer A x z (carry W V' x y z μ ν Y) := by
  classical
  have key (t : X) (τ : m' y t) : ∑ β, (W' y t τ β)ᴴ * (V' y z ν β)ᴴ =
      (∑ β, V' y z ν β * W' y t τ β)ᴴ := by
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  rw [carry]
  simp only [mul_blockTransfer h h' x y μ Y, Matrix.sum_mul, Matrix.mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single z]
  · rw [Finset.sum_comm, Finset.sum_eq_single ν]
    · rw [← Matrix.mul_sum, key, h'.same]; simp
    · intro τ _ hτ
      rw [← Matrix.mul_sum, key, h'.same, ite_eq_right (Ne.symm hτ)]; simp
    · simp
  · intro t _ ht
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [← Matrix.mul_sum, key, h'.ne y z t (Ne.symm ht)]; simp
  · simp

private theorem exists_coupling (h : SliceAction O A W V)
    (h' : SliceAction (fun β α ↦ (O β α)ᴴ) A W' V') {r : X → ℂ}
    {ρ : ∀ x, Matrix (n x) (n x) ℂ} (hρ : FixedPoints A r ρ)
    (hr : ∀ x y, m x y → r x = r y) (hr' : ∀ x y, m' x y → r x = r y) (x y : X) :
    ∃ c : m x y → m' y x → ℂ, ∀ μ β,
      W x y μ β * ρ y = ∑ ν, c μ ν • (ρ x * (W' y x ν β)ᴴ) := by
  classical
  have hfix (μ : m x y) (z : X) (ν : m' y z) :
      blockTransfer A x z (carry W V' x y z μ ν (ρ y)) =
        r x • carry W V' x y z μ ν (ρ y) := by
    rw [← carry_blockTransfer h h', hρ.fixed, hr x y μ]
    simp only [carry, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  choose c hc using fun (μ : m x y) (ν : m' y x) ↦ hρ.unique x _ (hfix μ x ν)
  refine ⟨c, fun μ β ↦ ?_⟩
  have hmain := mul_blockTransfer h h' x y μ (ρ y) β
  rw [hρ.fixed, Finset.sum_eq_single x] at hmain
  · simp only [hfix μ x, ← hr x y μ, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
      at hmain
    have := smul_right_injective _ (hρ.ne_zero x) hmain
    simpa only [hc, Matrix.smul_mul] using this
  · intro z _ hz
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [hρ.cross x z (Ne.symm hz) ((hr x y μ).trans (hr' y z ν)) _ (hfix μ z ν)]
    simp [blockTransfer]
  · simp

variable {r : X → ℂ} {ρ Λ : ∀ x, Matrix (n x) (n x) ℂ}

/-- The coupling matrices between the metric adjoints of the action maps and the given action
maps of the adjoint operator. -/
private theorem exists_couplings (h : SliceAction O A W V)
    (h' : SliceAction (fun β α ↦ (O β α)ᴴ) A W' V')
    (hρ : FixedPoints A r ρ) (hΛ : FixedPoints (fun x i ↦ (A x i)ᵀ) r (fun x ↦ (Λ x)ᵀ))
    (hρpos : ∀ x, (ρ x).PosDef) (hΛpos : ∀ x, (Λ x).PosDef)
    (htr : ∀ x, (Λ x * ρ x).trace = 1)
    (hr : ∀ x y, m x y → r x = r y) (hr' : ∀ x y, m' x y → r x = r y) (x y : X) :
    ∃ a b : Matrix (m x y) (m' y x) ℂ,
      (∀ μ β, ρ y * (W x y μ β)ᴴ * (ρ x)⁻¹ = ∑ ν, a μ ν • W' y x ν β) ∧
      (∀ μ β, (Λ x)⁻¹ * (V x y μ β)ᴴ * Λ y = ∑ ν, b μ ν • V' y x ν β) ∧ b * aᵀ = 1 := by
  classical
  have hρu (x) : IsUnit (ρ x).det := (Matrix.isUnit_iff_isUnit_det _).mp (hρpos x).isUnit
  have hΛu (x) : IsUnit (Λ x).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΛpos x).isUnit
  obtain ⟨c, hc⟩ := exists_coupling h h' hρ hr hr' x y
  obtain ⟨e, he⟩ := exists_coupling h.transpose h'.transpose hΛ hr hr' x y
  have ha (μ β) : ρ y * (W x y μ β)ᴴ * (ρ x)⁻¹ = ∑ ν, star (c μ ν) • W' y x ν β := by
    have := congrArg Matrix.conjTranspose (hc μ β)
    simp only [Matrix.conjTranspose_mul, (hρpos _).isHermitian.eq, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose] at this
    rw [this, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hρu x), Matrix.mul_one]
  have hb (μ β) : (Λ x)⁻¹ * (V x y μ β)ᴴ * Λ y = ∑ ν, star (e μ ν) • V' y x ν β := by
    have := congrArg (fun M ↦ Mᵀᴴ) (he μ β)
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.conjTranspose_mul,
      (hΛpos _).isHermitian.eq, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul] at this
    rw [Matrix.mul_assoc, this, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hV : (((V' y x ν β)ᵀᴴ)ᵀ)ᴴ = V' y x ν β := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [Matrix.mul_smul, hV, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hΛu x), Matrix.one_mul]
  refine ⟨.of fun μ ν ↦ star (c μ ν), .of fun μ ν ↦ star (e μ ν), ha, hb, ?_⟩
  ext μ μ'
  have hk : ∑ β, ((Λ x)⁻¹ * (V x y μ β)ᴴ * Λ y) * (ρ y * (W x y μ' β)ᴴ * (ρ x)⁻¹) =
      (∑ ν, star (e μ ν) * star (c μ' ν)) • 1 := by
    simp only [ha, hb]
    exact h'.sum_smul_mul_sum_smul y x _ _
  have htrace := congrArg (fun M ↦ (Λ x * M * ρ x).trace) hk
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.trace_smul, htr, smul_eq_mul] at htrace
  have hterm (β) : (Λ x * ((Λ x)⁻¹ * (V x y μ β)ᴴ * Λ y * (ρ y * (W x y μ' β)ᴴ * (ρ x)⁻¹)) *
      ρ x).trace = (Λ y * ρ y * (V x y μ β * W x y μ' β)ᴴ).trace := by
    have : Λ x * ((Λ x)⁻¹ * (V x y μ β)ᴴ * Λ y * (ρ y * (W x y μ' β)ᴴ * (ρ x)⁻¹)) * ρ x =
        (V x y μ β)ᴴ * (Λ y * ρ y * (W x y μ' β)ᴴ) := by
      calc _ = (Λ x * (Λ x)⁻¹) * (V x y μ β)ᴴ * (Λ y * ρ y * (W x y μ' β)ᴴ) *
            ((ρ x)⁻¹ * ρ x) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [Matrix.mul_nonsing_inv _ (hΛu x), Matrix.nonsing_inv_mul _ (hρu x),
            Matrix.one_mul, Matrix.mul_one]
    rw [this, Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [hterm, ← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.conjTranspose_sum, h.same]
    at htrace
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [← mul_one (∑ ν, star (e μ ν) * star (c μ' ν)), ← htrace]
  split_ifs <;> simp [htr]

/-- **The metric adjoints of the action maps are exact action maps of the adjoint operator.**

If `O` and its physical adjoint both act exactly on the blocks `A_x`, and `ρ_x`, `Λ_x` are the
positive right and left fixed points of the transfer maps, then the slices
`ρ_y W_{xyμ}† ρ_x⁻¹` and `Λ_x⁻¹ V_{xyμ}† Λ_y` are exact biorthogonal action maps of the adjoint.
The multiplicities of the adjoint action are the transposed ones. -/
theorem metricAdjoint (h : SliceAction O A W V)
    (h' : SliceAction (fun β α ↦ (O β α)ᴴ) A W' V')
    (hρ : FixedPoints A r ρ) (hΛ : FixedPoints (fun x i ↦ (A x i)ᵀ) r (fun x ↦ (Λ x)ᵀ))
    (hρpos : ∀ x, (ρ x).PosDef) (hΛpos : ∀ x, (Λ x).PosDef)
    (htr : ∀ x, (Λ x * ρ x).trace = 1)
    (hr : ∀ x y, m x y → r x = r y) (hr' : ∀ x y, m' x y → r x = r y) :
    SliceAction (m := fun y x ↦ m x y) (fun β α ↦ (O β α)ᴴ) A
      (fun y x μ β ↦ ρ y * (W x y μ β)ᴴ * (ρ x)⁻¹)
      (fun y x μ β ↦ (Λ x)⁻¹ * (V x y μ β)ᴴ * Λ y) := by
  classical
  choose a b ha hb hab using exists_couplings h h' hρ hΛ hρpos hΛpos htr hr hr'
  have h'' : SliceAction (fun β α ↦ ((fun β α ↦ (O β α)ᴴ) β α)ᴴ) A W V := by
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  choose a' b' _ _ hab' using exists_couplings h' h'' hρ hΛ hρpos hΛpos htr hr' hr
  have hcard (x y) : Fintype.card (m x y) = Fintype.card (m' y x) :=
    le_antisymm (card_le_of_mul_eq_one (hab x y))
      (card_le_of_mul_eq_one (hab' y x))
  have hba (x y) : (a x y)ᵀ * b x y = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (hcard x y)).mp (hab x y)
  refine ⟨fun y β α i ↦ ?_, fun y x μ ν ↦ ?_, fun y x z hxz μ ν ↦ ?_⟩
  · rw [h'.act y β α i]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hba' (ν' ν) : ∑ μ, a x y μ ν * b x y μ ν' = if ν = ν' then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun (hba x y) ν) ν'
    calc _ = ∑ ν', ∑ ν, (∑ μ, a x y μ ν * b x y μ ν') •
          (W' y x ν β * A x i * V' y x ν' α) := by simp [hba']
      _ = _ := by
        simp only [ha, hb, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
          Finset.sum_smul]
        simp only [Finset.smul_sum, smul_smul]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν' _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [mul_comm]
  · have hk := congrFun (congrFun (hab x y) μ) ν
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hk
    simp only [ha, hb, h'.sum_smul_mul_sum_smul, hk]
    split_ifs <;> simp
  · simp only [ha, hb]
    exact h'.sum_smul_mul_sum_smul_of_ne y hxz _ _

end SliceAction

end MPSTensor.MPOSymmetry
