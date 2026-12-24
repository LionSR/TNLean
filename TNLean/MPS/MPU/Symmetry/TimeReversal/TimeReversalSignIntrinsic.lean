/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormCircuit
public import QICLean.Algebra.Matrix.MatrixAux
public import Mathlib.Topology.Algebra.Field
public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm
public import QICLean.Algebra.Matrix.MatrixReindex
public import QICLean.Algebra.Kronecker.MaximallyEntangled
public import TNLean.MPS.Operator.Unitary.StaircaseGates
public import QICLean.Algebra.Hermitian.MatrixSandwichIntertwine

/-!
# The time-reversal sign as an intrinsic periodic trace

The four-spin trace of the supplied gates equals the trace of the two-block
periodic operator against exchange of the two physical blocks.
Thus its normalized value depends only on that finite-chain operator and
is continuous in the tensor, without continuous choices of source factors.

Pointwise supplied standard forms and their local time-reversal certificates
still determine that the intrinsic value lies in `{1,-1}`. Those witnesses
need not vary continuously. Constructing the pointwise certificates from
global symmetry is the separate local-characterization theorem.

**Scope restriction (pointwise square standard forms):** The path theorem
requires these standard forms and their local certificates at each
point. It does not derive their availability from global symmetry. See
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.

Source: arXiv:1703.09188, `eq:sigma-from-trace` and
`prop:sigma-well-defined`, lines 1595–1631. The intrinsic-trace reformulation
is derived here from the finite-ring circuit.

It also contains the following results.

* `MPOTensor.timeReversalSign`,
  `MPOTensor.TwoSiteStandardFormData.timeReversalSign_eq_of_local_relation`: extracting the
  time-reversal trace sign.
-/

@[expose] public section

section

/-!
## Gauge invariance of the time-reversal trace

The four-site expression `tr[S₁₂,₃₄ v₂₃ (u₁₂ ⊗ u₃₄) v₂₃]` is unchanged by
`u' = (x ⊗ y) u` and `v' = v (y† ⊗ x†)` for unitary `x` and `y`.
The middle placement is the existing `staircaseMiddle`, with the four legs in
spatial order. The pair exchange swaps the two factors of a product index.

## Main results

* `MPOTensor.pairSwapMatrix`: the pair exchange matrix on arbitrary product types.
* `MPOTensor.timeReversalTrace`: the four-site trace in the source formula.
* `MPOTensor.timeReversalTrace_gauge`: invariance under the standard-form gauge.

## References

* [J. I. Cirac, D. Pérez-García, N. Schuch, F. Verstraete, *Matrix product
  unitaries: structure, symmetries, and topological invariants*,
  arXiv:1703.09188, equation `eq:sigma-from-trace` and Proposition
  `prop:sigma-well-defined`, lines 1595--1630][Cirac2017MPU]
-/

open scoped Matrix Kronecker

namespace MPOTensor

/-- The pair exchange matrix mapping `(x, y)` to `(y, x)`. -/
def pairSwapMatrix {X Y : Type*} [DecidableEq X] [DecidableEq Y] :
    Matrix (Y × X) (X × Y) ℂ :=
  fun yx xy ↦ if yx.1 = xy.2 ∧ yx.2 = xy.1 then 1 else 0

@[simp] theorem pairSwapMatrix_apply {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (yx : Y × X) (xy : X × Y) :
    pairSwapMatrix yx xy = if yx.1 = xy.2 ∧ yx.2 = xy.1 then 1 else 0 := rfl

theorem pairSwapMatrix_mul_apply {X Y Z : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : Matrix (X × Y) Z ℂ) (yx : Y × X) (z : Z) :
    ((pairSwapMatrix : Matrix (Y × X) (X × Y) ℂ) * M) yx z = M (yx.2, yx.1) z := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, pairSwapMatrix, ite_and, ite_mul]

theorem mul_pairSwapMatrix_apply {X Y Z : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : Matrix Z (Y × X) ℂ) (z : Z) (xy : X × Y) :
    (M * (pairSwapMatrix : Matrix (Y × X) (X × Y) ℂ)) z xy = M z (xy.2, xy.1) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, pairSwapMatrix, ite_and, mul_ite]

theorem pairSwapMatrix_mul_pairSwapMatrix {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] :
    (pairSwapMatrix : Matrix (Y × X) (X × Y) ℂ) *
      (pairSwapMatrix : Matrix (X × Y) (Y × X) ℂ) = 1 := by
  ext ⟨y, x⟩ ⟨y', x'⟩
  rw [pairSwapMatrix_mul_apply, pairSwapMatrix_apply, Matrix.one_apply]
  by_cases hy : y = y' <;> by_cases hx : x = x' <;> simp [hy, hx]

theorem pairSwapMatrix_mul_kronecker {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y₁] [DecidableEq Y₂]
    (a : Matrix X₁ X₂ ℂ) (b : Matrix Y₁ Y₂ ℂ) :
    (pairSwapMatrix : Matrix (Y₁ × X₁) (X₁ × Y₁) ℂ) * (a ⊗ₖ b) =
      (b ⊗ₖ a) * (pairSwapMatrix : Matrix (Y₂ × X₂) (X₂ × Y₂) ℂ) := by
  ext ⟨y₁, x₁⟩ ⟨x₂, y₂⟩
  rw [pairSwapMatrix_mul_apply, mul_pairSwapMatrix_apply]
  simp [Matrix.kroneckerMap_apply, mul_comm]

theorem trace_pairSwapMatrix_mul_kronecker_conjTranspose {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : Matrix X Y ℂ) :
    Matrix.trace ((pairSwapMatrix : Matrix (Y × X) (X × Y) ℂ) * (x ⊗ₖ xᴴ)) =
      Matrix.trace (xᴴ * x) := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pairSwapMatrix_mul_apply]
  simp [Matrix.kroneckerMap_apply, mul_comm]

private lemma staircaseMiddle_kronecker {A B C B' C' E : Type*}
    [DecidableEq A] [DecidableEq E]
    (a : Matrix B B' ℂ) (b : Matrix C C' ℂ) :
    staircaseMiddle (A := A) (E := E) (a ⊗ₖ b) =
      ((1 : Matrix A A ℂ) ⊗ₖ a) ⊗ₖ (b ⊗ₖ (1 : Matrix E E ℂ)) := by
  ext ⟨⟨i, j⟩, k, l⟩ ⟨⟨i', j'⟩, k', l'⟩
  simp only [staircaseMiddle, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_assoc]

private lemma staircaseMiddle_commute_outer {A B C B' C' E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype B'] [Fintype C'] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq B'] [DecidableEq C']
    [DecidableEq E]
    (v : Matrix (B × C) (B' × C') ℂ)
    (x : Matrix A A ℂ) (y : Matrix E E ℂ) :
    staircaseMiddle (A := A) (E := E) v *
        ((x ⊗ₖ (1 : Matrix B' B' ℂ)) ⊗ₖ ((1 : Matrix C' C' ℂ) ⊗ₖ y)) =
      ((x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ y)) *
        staircaseMiddle (A := A) (E := E) v := by
  ext ⟨⟨i, j⟩, k, l⟩ ⟨⟨i', j'⟩, k', l'⟩
  simp [staircaseMiddle, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul,
    Finset.sum_ite_irrel, mul_comm, mul_assoc]

private lemma staircaseMiddle_gauge_product {α L R : Type*}
    [Fintype α] [Fintype L] [Fintype R] [DecidableEq α] [DecidableEq L] [DecidableEq R]
    (u : Matrix (L × R) (α × α) ℂ) (v : Matrix (α × α) (R × L) ℂ)
    (x : Matrix L L ℂ) (y : Matrix R R ℂ)
    (hx : x ∈ Matrix.unitaryGroup L ℂ) (hy : y ∈ Matrix.unitaryGroup R ℂ) :
    staircaseMiddle (A := L) (E := R) (v * (yᴴ ⊗ₖ xᴴ)) *
        (((x ⊗ₖ y) * u) ⊗ₖ ((x ⊗ₖ y) * u)) *
        staircaseMiddle (A := α) (E := α) (v * (yᴴ ⊗ₖ xᴴ)) =
      ((x ⊗ₖ (1 : Matrix α α ℂ)) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ y)) *
        (staircaseMiddle (A := L) (E := R) v * (u ⊗ₖ u) *
          staircaseMiddle (A := α) (E := α) v) *
        staircaseMiddle (A := α) (E := α) (yᴴ ⊗ₖ xᴴ) := by
  have hxx : xᴴ * x = 1 := hx.1
  have hyy : yᴴ * y = 1 := hy.1
  have hcancel : staircaseMiddle (A := L) (E := R) (yᴴ ⊗ₖ xᴴ) *
      ((x ⊗ₖ y) ⊗ₖ (x ⊗ₖ y)) =
      ((x ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ y)) := by
    simp only [staircaseMiddle_kronecker, ← Matrix.mul_kronecker_mul,
      hxx, hyy, Matrix.one_mul]
  simp only [← staircaseMiddle_mul (A := L) (E := R) v (yᴴ ⊗ₖ xᴴ),
    ← staircaseMiddle_mul (A := α) (E := α) v (yᴴ ⊗ₖ xᴴ),
    Matrix.mul_kronecker_mul]
  calc
    _ = staircaseMiddle (A := L) (E := R) v *
        (staircaseMiddle (A := L) (E := R) (yᴴ ⊗ₖ xᴴ) * ((x ⊗ₖ y) ⊗ₖ (x ⊗ₖ y))) *
        (u ⊗ₖ u) * staircaseMiddle (A := α) (E := α) v *
        staircaseMiddle (A := α) (E := α) (yᴴ ⊗ₖ xᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hcancel, staircaseMiddle_commute_outer]
      simp only [Matrix.mul_assoc]

/-- The four-site trace used to extract the time-reversal sign of a standard
form, with middle gates on sites `23` and exchange of the pairs `12` and `34`.

Source: arXiv:1703.09188, equation `eq:sigma-from-trace`, lines 1595--1603. -/
noncomputable def timeReversalTrace {α L R : Type*}
    [Fintype α] [Fintype L] [Fintype R] [DecidableEq α] [DecidableEq L] [DecidableEq R]
    (u : Matrix (L × R) (α × α) ℂ) (v : Matrix (α × α) (R × L) ℂ) : ℂ :=
  Matrix.trace
    ((pairSwapMatrix : Matrix ((α × R) × (L × α)) ((L × α) × (α × R)) ℂ) *
      (staircaseMiddle (A := L) (E := R) v * (u ⊗ₖ u) *
        staircaseMiddle (A := α) (E := α) v))

/-- The time-reversal trace is invariant under the standard-form gauge
`u' = (x ⊗ y) u`, `v' = v (y† ⊗ x†)`. The four-site order is `12,23,34`.
Only gauge unitarity is used; the identity therefore applies to all standard
form gates without an additional time-reversal hypothesis.

Source: arXiv:1703.09188, Proposition `prop:sigma-well-defined`, lines
1624--1630. -/
lemma timeReversalTrace_gauge {α L R : Type*}
    [Fintype α] [Fintype L] [Fintype R] [DecidableEq α] [DecidableEq L] [DecidableEq R]
    (u : Matrix (L × R) (α × α) ℂ) (v : Matrix (α × α) (R × L) ℂ)
    (x : Matrix L L ℂ) (y : Matrix R R ℂ)
    (hx : x ∈ Matrix.unitaryGroup L ℂ) (hy : y ∈ Matrix.unitaryGroup R ℂ) :
    timeReversalTrace ((x ⊗ₖ y) * u) (v * (yᴴ ⊗ₖ xᴴ)) = timeReversalTrace u v := by
  unfold timeReversalTrace
  rw [staircaseMiddle_gauge_product u v x y hx hy]
  have hSL : (pairSwapMatrix : Matrix ((α × R) × (L × α)) ((L × α) × (α × R)) ℂ) *
      ((x ⊗ₖ (1 : Matrix α α ℂ)) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ y)) =
      staircaseMiddle (A := α) (E := α) (y ⊗ₖ x) *
        (pairSwapMatrix : Matrix ((α × R) × (L × α)) ((L × α) × (α × R)) ℂ) := by
    rw [staircaseMiddle_kronecker, pairSwapMatrix_mul_kronecker]
  have hKR : staircaseMiddle (A := α) (E := α) (yᴴ ⊗ₖ xᴴ) *
      staircaseMiddle (A := α) (E := α) (y ⊗ₖ x) = 1 := by
    have hxx : xᴴ * x = 1 := hx.1
    have hyy : yᴴ * y = 1 := hy.1
    rw [staircaseMiddle_mul, ← Matrix.mul_kronecker_mul, hxx, hyy,
      Matrix.one_kronecker_one, staircaseMiddle_one]
  set M := staircaseMiddle (A := L) (E := R) v * (u ⊗ₖ u) *
    staircaseMiddle (A := α) (E := α) v
  set L' := (x ⊗ₖ (1 : Matrix α α ℂ)) ⊗ₖ ((1 : Matrix α α ℂ) ⊗ₖ y)
  set K := staircaseMiddle (A := α) (E := α) (yᴴ ⊗ₖ xᴴ)
  set R' := staircaseMiddle (A := α) (E := α) (y ⊗ₖ x)
  calc
    Matrix.trace ((pairSwapMatrix : Matrix ((α × R) × (L × α)) ((L × α) × (α × R)) ℂ) *
        (L' * M * K))
      = Matrix.trace (((pairSwapMatrix : Matrix ((α × R) × (L × α)) ((L × α) × (α × R)) ℂ) *
          L') * M * K) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((R' * (pairSwapMatrix : Matrix ((α × R) × (L × α)) ((L × α) × (α × R)) ℂ)) *
          M * K) := by rw [hSL]
    _ = Matrix.trace (K * R' *
          ((pairSwapMatrix : Matrix ((α × R) × (L × α)) ((L × α) × (α × R)) ℂ) * M)) := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((pairSwapMatrix : Matrix ((α × R) × (L × α)) ((L × α) × (α × R)) ℂ) * M) := by
        rw [hKR, Matrix.one_mul]

end MPOTensor

end

section TimeReversalSign

/-!
## Extracting the time-reversal trace sign

The normalized four-spin trace extracts the sign from the local
relation of a supplied two-site standard form. The relation is an explicit
input here; its deduction from global symmetry is the separate local
characterization theorem.

Source: arXiv:1703.09188, `UUdaggertrick-2`, `eq:sigma-from-trace`,
lines 1587–1610. The intrinsic tensor expression and its path theorem are
in `TimeReversalSignIntrinsic`.
-/

open scoped Matrix Kronecker

namespace MPOTensor

/-- The normalized trace in arXiv:1703.09188, equation
`eq:sigma-from-trace`, lines 1595–1603. -/
noncomputable def timeReversalSign {α L R : Type*}
    [Fintype α] [Fintype L] [Fintype R] [DecidableEq α] [DecidableEq L] [DecidableEq R]
    (u : Matrix (L × R) (α × α) ℂ) (v : Matrix (α × α) (R × L) ℂ) : ℂ :=
  ((Fintype.card α * Fintype.card α : ℕ) : ℂ)⁻¹ * timeReversalTrace u v

private theorem staircaseMiddle_conjTranspose {A B C B' C' E : Type*}
    [DecidableEq A] [DecidableEq E]
    (v : Matrix (B × C) (B' × C') ℂ) :
    (staircaseMiddle (A := A) (E := E) v)ᴴ = staircaseMiddle vᴴ := by
  ext ⟨⟨a, b⟩, c, e⟩ ⟨⟨a', b'⟩, c', e'⟩
  by_cases haa : a = a' <;> by_cases hee : e = e' <;>
    simp [staircaseMiddle, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      haa, hee, eq_comm]

/-- The literal three-gate time-reversal equation determines the normalized
trace sign of any supplied standard form with `r = card α`. Source:
arXiv:1703.09188, `UUdaggertrick-2`, `eq:sigma-from-trace`, lines 1587–1610. -/
theorem TwoSiteStandardFormData.timeReversalSign_eq_of_local_relation_isUnitaryBetween
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hr : r = Fintype.card α) {σ : ℂ}
    (x : Matrix (Fin ℓ × α) (α × Fin r) ℂ) (hx : x.IsUnitaryBetween)
    (hlocal : staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u) =
      σ • (x ⊗ₖ xᴴ) * (staircaseMiddle (A := α) (E := α) v)ᴴ) :
    timeReversalSign u v = σ := by
  have hmid : (staircaseMiddle (A := α) (E := α) v)ᴴ *
      staircaseMiddle (A := α) (E := α) v = 1 := by
    rw [staircaseMiddle_conjTranspose, staircaseMiddle_mul, S.v_unitary.1,
      staircaseMiddle_one]
  have hfour : staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u) *
      staircaseMiddle (A := α) (E := α) v = σ • (x ⊗ₖ xᴴ) := by
    rw [hlocal, Matrix.mul_assoc, hmid, Matrix.mul_one]
  have htr : timeReversalTrace u v = σ * ((Fintype.card α * Fintype.card α : ℕ) : ℂ) := by
    rw [timeReversalTrace, hfour, Matrix.mul_smul, Matrix.trace_smul,
      trace_pairSwapMatrix_mul_kronecker_conjTranspose, hx.1, Matrix.trace_one]
    simp [Fintype.card_prod, hr]
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr S.phys_nonempty
  have hd : ((Fintype.card α * Fintype.card α : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero hcard_pos.ne' hcard_pos.ne'
  rw [timeReversalSign, htr]
  calc
    ((Fintype.card α * Fintype.card α : ℕ) : ℂ)⁻¹ *
        (σ * ((Fintype.card α * Fintype.card α : ℕ) : ℂ)) =
        σ * (((Fintype.card α * Fintype.card α : ℕ) : ℂ)⁻¹ *
          ((Fintype.card α * Fintype.card α : ℕ) : ℂ)) := by ring
    _ = σ := by rw [inv_mul_cancel₀ hd, mul_one]

/-- The literal three-gate time-reversal equation determines the normalized
trace sign of the actual supplied standard form. Source:
arXiv:1703.09188, `UUdaggertrick-2`, `eq:sigma-from-trace`, lines 1587–1610. -/
theorem TwoSiteStandardFormData.timeReversalSign_eq_of_local_relation
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) {σ : ℂ}
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
        (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v)ᴴ) :
    timeReversalSign u v = σ :=
  S.timeReversalSign_eq_of_local_relation_isUnitaryBetween (by simp)
    (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr x.property) hlocal

end MPOTensor

end TimeReversalSign

section TimeReversalSignIntrinsic

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

/-- Exchange of the two physical blocks in the length-two periodic
operator. This is the intrinsic trace behind `eq:sigma-from-trace`,
arXiv:1703.09188, lines 1595–1610. -/
noncomputable def timeReversalPeriodicTrace {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    (W : MPTensor (α × α) (Fin D)) : ℂ :=
  Matrix.trace (pairSwapMatrix *
    Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α) (mpo W 2))

/-- The normalized intrinsic trace of the two-block periodic operator,
with normalization equal to the physical block dimension. Source:
arXiv:1703.09188, `eq:sigma-from-trace`, lines 1595–1603. -/
noncomputable def intrinsicTimeReversalSign {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    (W : MPTensor (α × α) (Fin D)) : ℂ :=
  (Fintype.card α : ℂ)⁻¹ * timeReversalPeriodicTrace W

private theorem twoSiteUnshiftedLayer_two {α : Type*} {ℓ r : ℕ}
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) :
    Matrix.reindex (finTwoArrowEquiv (Fin ℓ × Fin r)) (finTwoArrowEquiv (α × α))
        (twoSiteUnshiftedLayer (N := 2) u) = u ⊗ₖ u := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.reindex_apply, finTwoArrowEquiv, twoSiteUnshiftedLayer,
    Fin.prod_univ_two, Matrix.kroneckerMap_apply]

private theorem twoSiteShiftedLayer_two {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    Matrix.reindex (finTwoArrowEquiv (α × α)) (finTwoArrowEquiv (Fin ℓ × Fin r))
        (twoSiteShiftedLayer (N := 2) v) =
      (pairSwapMatrix : Matrix ((α × α) × (α × α)) ((α × α) × (α × α)) ℂ) *
        staircaseMiddle (A := α) (E := α) v *
        (pairSwapMatrix : Matrix ((α × Fin r) × (Fin ℓ × α)) ((Fin ℓ × α) × (α × Fin r)) ℂ) *
        staircaseMiddle (A := Fin ℓ) (E := Fin r) v := by
  ext ⟨⟨a, b⟩, c, e⟩ ⟨⟨t₁, s₁⟩, t₂, s₂⟩
  calc
    _ = v (b, c) (s₁, t₂) * v (e, a) (s₂, t₁) := by
      simp [Matrix.reindex_apply, finTwoArrowEquiv, twoSiteShiftedLayer, Fin.prod_univ_two]
    _ = _ := by
      rw [Matrix.mul_apply]
      simp_rw [mul_pairSwapMatrix_apply, pairSwapMatrix_mul_apply]
      simp [Fintype.sum_prod_type, staircaseMiddle, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_ite, ite_mul, mul_comm]

/-- The gate trace is the trace of exchange against the periodic
operator on two physical blocks. No unitarity or symmetry is needed for
the coordinate/circuit identity. Source context: arXiv:1703.09188,
`eq:sigma-from-trace`, lines 1595–1610, and `StandardForm`, lines 603–617. -/
theorem TwoSiteStandardFormData.timeReversalTrace_eq_periodicTrace
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) :
    timeReversalTrace u v = timeReversalPeriodicTrace W := by
  let e : (Fin 2 → α) ≃ α × α := finTwoArrowEquiv α
  let p := Equiv.prodCongr e e
  let f := finTwoArrowEquiv (α × α)
  let q := (finTwoArrowEquiv (Fin 2 → α)).trans p
  have hq : (twoSitePairConfigEquiv α 2).symm.trans f = q := by
    apply Equiv.ext
    intro z
    rfl
  have h := congrArg (Matrix.reindex f f)
    (TwoSiteStandardFormData.mpo_eq_shifted_mul_unshifted (N := 2) W u v S)
  have hprod : Matrix.reindex f f
      (twoSiteShiftedLayer (N := 2) v * twoSiteUnshiftedLayer (N := 2) u) =
      Matrix.reindex f (finTwoArrowEquiv (Fin ℓ × Fin r)) (twoSiteShiftedLayer (N := 2) v) *
        Matrix.reindex (finTwoArrowEquiv (Fin ℓ × Fin r)) f (twoSiteUnshiftedLayer (N := 2) u) := by
    exact (Matrix.reindexLinearEquiv_mul ℂ ℂ f (finTwoArrowEquiv (Fin ℓ × Fin r)) f _ _).symm
  rw [hprod, twoSiteShiftedLayer_two, twoSiteUnshiftedLayer_two] at h
  change Matrix.reindex ((twoSitePairConfigEquiv α 2).symm.trans f)
      ((twoSitePairConfigEquiv α 2).symm.trans f) (mpo W 2) = _ at h
  rw [hq] at h
  have hswap : Matrix.reindex p p
      (pairSwapMatrix : Matrix ((Fin 2 → α) × (Fin 2 → α)) ((Fin 2 → α) × (Fin 2 → α)) ℂ) =
      pairSwapMatrix := by
    ext ⟨a, b⟩ ⟨c, e'⟩
    simp [Matrix.reindex_apply, p, pairSwapMatrix]
  have htrace : timeReversalPeriodicTrace W =
      Matrix.trace (pairSwapMatrix * Matrix.reindex q q (mpo W 2)) := by
    rw [timeReversalPeriodicTrace, ← Matrix.trace_reindex p]
    change Matrix.trace ((Matrix.reindexRingEquiv ℂ p)
      (pairSwapMatrix *
        Matrix.reindex (finTwoArrowEquiv (Fin 2 → α))
          (finTwoArrowEquiv (Fin 2 → α)) (mpo W 2))) = _
    rw [map_mul]
    simp only [Matrix.coe_reindexRingEquiv, hswap]
    rfl
  rw [htrace, h]
  unfold timeReversalTrace
  set S₁ : Matrix ((α × α) × (α × α)) ((α × α) × (α × α)) ℂ := pairSwapMatrix
  set S₂ : Matrix ((α × Fin r) × (Fin ℓ × α)) ((Fin ℓ × α) × (α × Fin r)) ℂ := pairSwapMatrix
  set A := staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u)
  set B := staircaseMiddle (A := α) (E := α) v
  calc
    Matrix.trace (S₂ * (A * B)) = Matrix.trace (S₂ * A * B) := by rw [← Matrix.mul_assoc]
    _ = Matrix.trace (B * (S₂ * A)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (S₁ * S₁ * B * S₂ * A) := by
      have hS₁ : S₁ * S₁ = 1 := pairSwapMatrix_mul_pairSwapMatrix
      rw [hS₁, Matrix.one_mul, Matrix.mul_assoc]
    _ = Matrix.trace (S₁ * (S₁ * B * S₂ * staircaseMiddle (A := Fin ℓ) (E := Fin r) v *
          (u ⊗ₖ u))) := by
      simp only [A, Matrix.mul_assoc]

/-- The normalized gate expression equals an intrinsic value of the tensor's
length-two operator. Source: arXiv:1703.09188,
`eq:sigma-from-trace` and `prop:sigma-well-defined`, lines 1595–1631. -/
theorem TwoSiteStandardFormData.timeReversalSign_eq_intrinsic
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) :
    timeReversalSign u v = intrinsicTimeReversalSign W := by
  rw [timeReversalSign, intrinsicTimeReversalSign, S.timeReversalTrace_eq_periodicTrace]
  simp [pow_two]

/-- Equality of the two-site periodic operators determines the
intrinsic trace, including between different ambient bond dimensions.
No standard-form choice or canonical presentation is required.
Source: arXiv:1703.09188, `prop:sigma-well-defined`, lines 1613--1627. -/
theorem intrinsicTimeReversalSign_eq_of_mpo_two_eq
    {α : Type*} [Fintype α] [DecidableEq α] {D D' : ℕ}
    {W : MPTensor (α × α) (Fin D)} {W' : MPTensor (α × α) (Fin D')}
    (hEq : mpo W 2 = mpo W' 2) :
    intrinsicTimeReversalSign W = intrinsicTimeReversalSign W' := by
  rw [intrinsicTimeReversalSign, intrinsicTimeReversalSign,
    timeReversalPeriodicTrace, timeReversalPeriodicTrace, hEq]

/-- Equality of the two-block periodic operators gives representative
independence of the trace sign, even at different ambient bond dimensions.
No canonical presentation, source-cut choices or comparison gauges are
needed. This is the intrinsic form of arXiv:1703.09188,
`prop:sigma-well-defined`, lines 1613–1627. -/
theorem TwoSiteStandardFormData.timeReversalSign_eq_of_mpo_two_eq
    {α : Type*} [Fintype α] [DecidableEq α] {D D' ℓ r ℓ' r' : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {W' : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D')}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    {u' : Matrix (Fin ℓ' × Fin r') (α × α) ℂ} {v' : Matrix (α × α) (Fin r' × Fin ℓ') ℂ}
    (S : TwoSiteStandardFormData W u v) (S' : TwoSiteStandardFormData W' u' v')
    (hEq : mpo W 2 = mpo W' 2) : timeReversalSign u v = timeReversalSign u' v' := by
  rw [S.timeReversalSign_eq_intrinsic, S'.timeReversalSign_eq_intrinsic]
  exact intrinsicTimeReversalSign_eq_of_mpo_two_eq hEq

/-- The intrinsic sign expression is continuous in the tensor,
independently of all source-factor choices. Source context:
arXiv:1703.09188, `prop:sigma-well-defined`, lines 1628–1630. -/
theorem continuous_intrinsicTimeReversalSign
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} :
    Continuous (intrinsicTimeReversalSign : MPTensor (α × α) (Fin D) → ℂ) := by
  have hmpo : Continuous (fun W : MPTensor (α × α) (Fin D) ↦ mpo W 2) := by
    apply continuous_matrix
    intro σ τ
    exact (continuous_evalWord (List.ofFn σ) (List.ofFn τ)).matrix_trace
  exact continuous_const.mul (continuous_const.matrix_mul
    (hmpo.matrix_reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α))).matrix_trace

/-- A continuous path of tensors has constant intrinsic sign when
each point admits a supplied standard form and the literal local
time-reversal certificate. The choices are pointwise: no continuous choice of gates,
factors or unitaries is assumed. Source: arXiv:1703.09188,
`prop:sigma-well-defined`, lines 1628–1630. -/
theorem intrinsicTimeReversalSign_eq_on_path {d D : ℕ}
    (W : ℝ → MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D))
    (hW : ContinuousOn W (Set.Icc (0 : ℝ) 1))
    (hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      ∃ _S : TwoSiteStandardFormData (W t) u v,
      ∃ σ : ℂ, ∃ x : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v)ᴴ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      intrinsicTimeReversalSign (W t) = intrinsicTimeReversalSign (W 0) := by
  have hcont := continuous_intrinsicTimeReversalSign.comp_continuousOn hW
  have hsq : Set.EqOn ((fun t ↦ intrinsicTimeReversalSign (W t)) ^ 2) 1
      (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨u, v, S, σ, x, hσ, heq⟩ := hpoint t ht
    have hvalue : intrinsicTimeReversalSign (W t) = σ :=
      S.timeReversalSign_eq_intrinsic.symm.trans (S.timeReversalSign_eq_of_local_relation x heq)
    simpa only [Pi.pow_apply, Pi.one_apply, hvalue] using sq_eq_one_iff.mpr hσ
  rcases isPreconnected_Icc.eq_one_or_eq_neg_one_of_sq_eq hcont hsq with h | h
  · intro t ht
    exact (h ht).trans (h (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).symm
  · intro t ht
    exact (h ht).trans (h (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)).symm

end MPOTensor

end TimeReversalSignIntrinsic
