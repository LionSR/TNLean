/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.FunctionalCalculus.CfcUnitaryConjugation
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import TNLean.MPS.MPU.CanonicalForm.VirtualSandwich
import TNLean.MPS.MPU.Simple.SourceFactorChoice
import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm

/-!
# Two-sided $(L, R)$-weighted source factors and gates

For a general (possibly nonminimal) matrix product unitary tensor whose stabilized
rank-one transfer map is $X \mapsto \operatorname{tr}(L X)\,R$ with $L, R \succeq 0$,
neither $L$ nor $R$ need be positive definite on the full ambient bond space, and
leaving the second source cut unweighted ($X_2 = V_2^\dagger$) fails even when $R > 0$
(see `RawBlockedUnweightedObstruction.lean`).

This module develops the symmetric two-sided $(L, R)$-weighted source-factor
construction directly on the raw ambient cuts:

* On the first cut $\mathcal M_1 = V_1^\dagger D_1 U_1$ (row order `(up, right)`), the
  metric is $I_\alpha \otimes R^{\mathsf T}$, giving the compressed Gram matrix
  $G_1 = V_1 (I_\alpha \otimes R^{\mathsf T}) V_1^\dagger$.
* On the second cut $\mathcal M_2 = V_2^\dagger D_2 U_2$ (row order `(left, up)`), the
  metric is $L \otimes I_\alpha$, giving the compressed Gram matrix
  $G_2 = V_2 (L \otimes I_\alpha) V_2^\dagger$.

Whenever $L, R \succeq 0$ and the sandwiched cuts $L U R$ retain the full raw source
ranks $r[L U R] = r[U]$ and $\ell[L U R] = \ell[U]$, both compressed Gram matrices
$G_1, G_2$ are strictly positive definite without assuming ambient invertibility of
$L$ or $R$.  The resulting two-sided factors
$X_1 = V_1^\dagger G_1^{-1/2}$, $Y_1 = G_1^{1/2} D_1 U_1$,
$X_2 = V_2^\dagger G_2^{-1/2}$, $Y_2 = G_2^{1/2} D_2 U_2$
and their contracted gates $u = Y_2 \mathbin{-} Y_1$, $v = X_1 \mathbin{-} X_2$:

1. reduce literally to the existing one-sided `sourceFactors` when $L = I$ and
   $R^{\mathsf T} = R$ (in particular for canonical form II, where $R = \rho$ is diagonal);
2. are invariant under positive rescaling $(L, R) \mapsto (c^{-1} L, c R)$ ($c > 0$);
3. transform by rank unitaries $(x_2 \otimes x_1)$ and $(x_1^\dagger \otimes x_2^\dagger)$
   under any change of compact SVDs of $\mathcal M_1$ and $\mathcal M_2$; and
4. satisfy both open-chain two-letter factorizations of $U^{[2]}$, furnishing a literal
   `TwoSiteStandardFormData` whenever both gates are unitary.

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Section III--IV
  (`eq:sf-svd`, `Y1Y1X1X1`, `Z1Z2`, `uuvv`, `StandardForm`, Proposition IV.5).
* `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

open scoped Matrix Kronecker BigOperators ComplexOrder
open Matrix

namespace MPOTensor

/-! ### Left source weight and compressed Gram positivity -/

section CompressedGrams

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The second source-cut weight $L \otimes I_\alpha$ in the `(left virtual, up physical)`
row order of `sourceCutM₂`. -/
noncomputable def leftSourceWeight (L : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D × α) (Fin D × α) ℂ :=
  L ⊗ₖ (1 : Matrix α α ℂ)

/-- The compressed first-cut Gram matrix $G_1 = V_1 (I_\alpha \otimes R^{\mathsf T}) V_1^\dagger$
for a supplied compact SVD of `sourceCutM₁ U`. -/
noncomputable def twoSidedSourceGram₁Of {U : MPTensor (α × α) (Fin D)}
    (S₁ : SourceCutSVD (sourceCutM₁ U) r[U]) (R : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin r[U]) (Fin r[U]) ℂ :=
  S₁.V * sourceWeight (α := α) Rᵀ * S₁.Vᴴ

/-- The compressed second-cut Gram matrix $G_2 = V_2 (L \otimes I_\alpha) V_2^\dagger$
for a supplied compact SVD of `sourceCutM₂ U`. -/
noncomputable def twoSidedSourceGram₂Of {U : MPTensor (α × α) (Fin D)}
    (S₂ : SourceCutSVD (sourceCutM₂ U) ℓ[U]) (L : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ :=
  S₂.V * leftSourceWeight (α := α) L * S₂.Vᴴ

private theorem mulVec_eq_zero_of_rank_eq_card
    {ι κ : Type*} [Finite ι] [Fintype κ] {M : Matrix ι κ ℂ}
    (hr : M.rank = Fintype.card κ) {x : κ → ℂ} (hx : M *ᵥ x = 0) : x = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hsurj : M.vecMul.Surjective := Matrix.vecMul_surjective_iff_rank_eq_card.mpr hr
  ext j
  obtain ⟨w, hw⟩ := hsurj (Pi.single j (1 : ℂ))
  have hdot : (Pi.single j (1 : ℂ) : κ → ℂ) ⬝ᵥ x = 0 := by
    change (w ᵥ* M) = Pi.single j (1 : ℂ) at hw
    rw [← hw, ← Matrix.dotProduct_mulVec, hx, dotProduct_zero]
  simpa [dotProduct, Pi.single_apply] using hdot

private theorem compressed_gram_posDef_of_full_col_rank
    {ι : Type*} [Fintype ι] {r : ℕ}
    {W : Matrix ι ι ℂ} (hW : W.PosSemidef)
    (V : Matrix (Fin r) ι ℂ) (hrank : (W * Vᴴ).rank = r) :
    (V * W * Vᴴ).PosDef := by
  have hpsd : (V * W * Vᴴ).PosSemidef := hW.mul_mul_conjTranspose_same V
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun x hx => ?_⟩
  have hquad : star x ⬝ᵥ (V * W * Vᴴ) *ᵥ x = star (Vᴴ *ᵥ x) ⬝ᵥ W *ᵥ (Vᴴ *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.conjTranspose_conjTranspose V,
      ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hnonneg : 0 ≤ star (Vᴴ *ᵥ x) ⬝ᵥ W *ᵥ (Vᴴ *ᵥ x) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 (Vᴴ *ᵥ x)
  rw [hquad]
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hWzero : W *ᵥ (Vᴴ *ᵥ x) = 0 := hW.dotProduct_mulVec_zero_iff.mp hzero.symm
  have hWVzero : (W * Vᴴ) *ᵥ x = 0 := by rwa [Matrix.mulVec_mulVec] at hWzero
  exact hx (mulVec_eq_zero_of_rank_eq_card (by simpa [Fintype.card_fin] using hrank) hWVzero)

/-- **Compressed first-cut Gram positivity without ambient invertibility.**
If $R \succeq 0$ and the sandwiched cut $L U R$ preserves the raw right source rank
$r[L U R] = r[U]$, then $G_1 = V_1 (I_\alpha \otimes R^{\mathsf T}) V_1^\dagger$ is
strictly positive definite for every compact SVD of `sourceCutM₁ U`. -/
theorem twoSidedSourceGram₁Of_posDef {U : MPTensor (α × α) (Fin D)}
    (S₁ : SourceCutSVD (sourceCutM₁ U) r[U]) (L R : Matrix (Fin D) (Fin D) ℂ)
    (hR : R.PosSemidef) (hr : r[virtualSandwich L U R] = r[U]) :
    (twoSidedSourceGram₁Of S₁ R).PosDef := by
  have hW : (sourceWeight (α := α) Rᵀ).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hR.transpose
  have hfac : sourceCutM₁ (virtualSandwich L U R) =
      (sourceWeight (α := α) Rᵀ * S₁.Vᴴ) *
        (S₁.diagonal * S₁.U * (Lᵀ ⊗ₖ (1 : Matrix α α ℂ))) := by
    rw [sourceCutM₁_virtualSandwich]
    conv_lhs => rw [S₁.factorization]
    simp only [sourceWeight, Matrix.mul_assoc]
  have hle₁ : r[U] ≤ (sourceWeight (α := α) Rᵀ * S₁.Vᴴ).rank := by
    calc
      r[U] = (sourceCutM₁ (virtualSandwich L U R)).rank := hr.symm
      _ = ((sourceWeight (α := α) Rᵀ * S₁.Vᴴ) *
            (S₁.diagonal * S₁.U * (Lᵀ ⊗ₖ (1 : Matrix α α ℂ)))).rank := by rw [hfac]
      _ ≤ (sourceWeight (α := α) Rᵀ * S₁.Vᴴ).rank := Matrix.rank_mul_le_left _ _
  have hle₂ : (sourceWeight (α := α) Rᵀ * S₁.Vᴴ).rank ≤ r[U] := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_width (sourceWeight (α := α) Rᵀ * S₁.Vᴴ)
  exact compressed_gram_posDef_of_full_col_rank hW S₁.V (le_antisymm hle₂ hle₁)

/-- **Compressed second-cut Gram positivity without ambient invertibility.**
If $L \succeq 0$ and the sandwiched cut $L U R$ preserves the raw left source rank
$\ell[L U R] = \ell[U]$, then $G_2 = V_2 (L \otimes I_\alpha) V_2^\dagger$ is
strictly positive definite for every compact SVD of `sourceCutM₂ U`. -/
theorem twoSidedSourceGram₂Of_posDef {U : MPTensor (α × α) (Fin D)}
    (S₂ : SourceCutSVD (sourceCutM₂ U) ℓ[U]) (L R : Matrix (Fin D) (Fin D) ℂ)
    (hL : L.PosSemidef) (hℓ : ℓ[virtualSandwich L U R] = ℓ[U]) :
    (twoSidedSourceGram₂Of S₂ L).PosDef := by
  have hW : (leftSourceWeight (α := α) L).PosSemidef :=
    hL.kronecker Matrix.PosSemidef.one
  have hfac : sourceCutM₂ (virtualSandwich L U R) =
      (leftSourceWeight (α := α) L * S₂.Vᴴ) *
        (S₂.diagonal * S₂.U * ((1 : Matrix α α ℂ) ⊗ₖ R)) := by
    rw [sourceCutM₂_virtualSandwich]
    conv_lhs => rw [S₂.factorization]
    simp only [leftSourceWeight, Matrix.mul_assoc]
  have hle₁ : ℓ[U] ≤ (leftSourceWeight (α := α) L * S₂.Vᴴ).rank := by
    calc
      ℓ[U] = (sourceCutM₂ (virtualSandwich L U R)).rank := hℓ.symm
      _ = ((leftSourceWeight (α := α) L * S₂.Vᴴ) *
            (S₂.diagonal * S₂.U * ((1 : Matrix α α ℂ) ⊗ₖ R))).rank := by rw [hfac]
      _ ≤ (leftSourceWeight (α := α) L * S₂.Vᴴ).rank := Matrix.rank_mul_le_left _ _
  have hle₂ : (leftSourceWeight (α := α) L * S₂.Vᴴ).rank ≤ ℓ[U] := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_width (leftSourceWeight (α := α) L * S₂.Vᴴ)
  exact compressed_gram_posDef_of_full_col_rank hW S₂.V (le_antisymm hle₂ hle₁)

end CompressedGrams

/-! ### Two-sided $(L, R)$-weighted source factors and gates -/

section TwoSidedStructure

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Six source factors normalized simultaneously against $I_\alpha \otimes R^{\mathsf T}$
on the first cut and $L \otimes I_\alpha$ on the second cut. -/
structure TwoSidedSourceFactors (U : MPTensor (α × α) (Fin D))
    (L R : Matrix (Fin D) (Fin D) ℂ) where
  /-- The $(I_\alpha \otimes R^{\mathsf T})$-normalized left factor of the first source cut. -/
  X₁ : Matrix (α × Fin D) (Fin r[U]) ℂ
  /-- The right factor of the first source cut. -/
  Y₁ : Matrix (Fin r[U]) (Fin D × α) ℂ
  /-- A right inverse of `Y₁`. -/
  Z₁ : Matrix (Fin D × α) (Fin r[U]) ℂ
  /-- The $(L \otimes I_\alpha)$-normalized left factor of the second source cut. -/
  X₂ : Matrix (Fin D × α) (Fin ℓ[U]) ℂ
  /-- The right factor of the second source cut. -/
  Y₂ : Matrix (Fin ℓ[U]) (α × Fin D) ℂ
  /-- A right inverse of `Y₂`. -/
  Z₂ : Matrix (α × Fin D) (Fin ℓ[U]) ℂ
  /-- Exact first source-cut factorization `M₁(U) = X₁ * Y₁`. -/
  sourceCutM₁_eq : sourceCutM₁ U = X₁ * Y₁
  /-- Exact second source-cut factorization `M₂(U) = X₂ * Y₂`. -/
  sourceCutM₂_eq : sourceCutM₂ U = X₂ * Y₂
  /-- Weighted normalization `X₁ᴴ * (I_α ⊗ Rᵀ) * X₁ = 1`. -/
  X₁_weighted_isometry : X₁ᴴ * sourceWeight (α := α) Rᵀ * X₁ = 1
  /-- Weighted normalization `X₂ᴴ * (L ⊗ I_α) * X₂ = 1`. -/
  X₂_weighted_isometry : X₂ᴴ * leftSourceWeight (α := α) L * X₂ = 1
  /-- Right-inverse identity `Y₁ * Z₁ = 1`. -/
  Y₁_mul_Z₁ : Y₁ * Z₁ = 1
  /-- Right-inverse identity `Y₂ * Z₂ = 1`. -/
  Y₂_mul_Z₂ : Y₂ * Z₂ = 1

namespace TwoSidedSourceFactors

variable {U : MPTensor (α × α) (Fin D)} {L R : Matrix (Fin D) (Fin D) ℂ}

/-- The contracted gate $u = Y_2 \mathbin{-} Y_1$ of two-sided source factors. -/
def sourceU (S : TwoSidedSourceFactors U L R) :
    Matrix (Fin ℓ[U] × Fin r[U]) (α × α) ℂ :=
  fun (l, r) (i₁, i₂) => ∑ b : Fin D, S.Y₂ l (i₁, b) * S.Y₁ r (b, i₂)

/-- The contracted gate $v = X_1 \mathbin{-} X_2$ of two-sided source factors. -/
def sourceV (S : TwoSidedSourceFactors U L R) :
    Matrix (α × α) (Fin r[U] × Fin ℓ[U]) ℂ :=
  fun (j₁, j₂) (r, l) => ∑ a : Fin D, S.X₁ (j₁, a) r * S.X₂ (a, j₂) l

@[simp] theorem sourceU_apply (S : TwoSidedSourceFactors U L R)
    (l : Fin ℓ[U]) (r : Fin r[U]) (i₁ i₂ : α) :
    S.sourceU (l, r) (i₁, i₂) = ∑ b : Fin D, S.Y₂ l (i₁, b) * S.Y₁ r (b, i₂) := rfl

@[simp] theorem sourceV_apply (S : TwoSidedSourceFactors U L R)
    (j₁ j₂ : α) (r : Fin r[U]) (l : Fin ℓ[U]) :
    S.sourceV (j₁, j₂) (r, l) = ∑ a : Fin D, S.X₁ (j₁, a) r * S.X₂ (a, j₂) l := rfl

/-- Open-chain two-letter factorization $U^{[2]} = X_2 \mathbin{-} u \mathbin{-} X_1$
for any two-sided source factors. -/
theorem blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁ (S : TwoSidedSourceFactors U L R)
    (σ τ : Fin 2 → α) (a c : Fin D) :
    U.blockOp 2 (σ, τ) a c =
      ∑ l : Fin ℓ[U], ∑ r : Fin r[U],
        S.X₂ (a, σ 0) l * S.sourceU (l, r) (τ 0, τ 1) * S.X₁ (σ 1, c) r := by
  rw [MPTensor.blockOp_two_apply]
  simpa only [sourceU_apply] using
    mul_apply_eq_sum_of_sourceCut_factorizations U S.X₁ S.Y₁ S.X₂ S.Y₂
      S.sourceCutM₁_eq S.sourceCutM₂_eq (σ 0) (τ 0) (σ 1) (τ 1) a c

/-- Open-chain two-letter factorization $U^{[2]} = v \mathbin{-} Y_1 \mathbin{-} Y_2$
for any two-sided source factors. -/
theorem blockOp_two_apply_eq_sum_sourceV_mul_Y₁_mul_Y₂ (S : TwoSidedSourceFactors U L R)
    (σ τ : Fin 2 → α) (a c : Fin D) :
    U.blockOp 2 (σ, τ) a c =
      ∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        S.sourceV (σ 0, σ 1) (r, l) * S.Y₁ r (a, τ 0) * S.Y₂ l (τ 1, c) := by
  rw [MPTensor.blockOp_two_apply]
  symm
  have h₁ : ∀ b : Fin D, ∑ r : Fin r[U], S.X₁ (σ 0, b) r * S.Y₁ r (a, τ 0) =
      U (σ 0, τ 0) a b := fun b => by
    simpa only [Matrix.mul_apply, sourceCutM₁_apply] using
      (congrArg (fun M => M (σ 0, b) (a, τ 0)) S.sourceCutM₁_eq).symm
  have h₂ : ∀ b : Fin D, ∑ l : Fin ℓ[U], S.X₂ (b, σ 1) l * S.Y₂ l (τ 1, c) =
      U (σ 1, τ 1) b c := fun b => by
    simpa only [Matrix.mul_apply, sourceCutM₂_apply] using
      (congrArg (fun M => M (b, σ 1) (τ 1, c)) S.sourceCutM₂_eq).symm
  calc
    (∑ r : Fin r[U], ∑ l : Fin ℓ[U],
        S.sourceV (σ 0, σ 1) (r, l) * S.Y₁ r (a, τ 0) * S.Y₂ l (τ 1, c))
      = ∑ l : Fin ℓ[U],
          (∑ r : Fin r[U], S.sourceV (σ 0, σ 1) (r, l) * S.Y₁ r (a, τ 0)) *
            S.Y₂ l (τ 1, c) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ l : Fin ℓ[U], (∑ b : Fin D, U (σ 0, τ 0) a b * S.X₂ (b, σ 1) l) *
          S.Y₂ l (τ 1, c) := by
          refine Finset.sum_congr rfl fun l _ => congrArg (· * S.Y₂ l (τ 1, c)) ?_
          simp only [sourceV_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← h₁ b, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ b : Fin D, U (σ 0, τ 0) a b *
          (∑ l : Fin ℓ[U], S.X₂ (b, σ 1) l * S.Y₂ l (τ 1, c)) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
    _ = (U (σ 0, τ 0) * U (σ 1, τ 1)) a c := by
          simp only [Matrix.mul_apply, h₂]

/-- Whenever both two-sided source gates are unitary (with nonempty physical alphabet
and positive bond dimension), the two-sided factors directly furnish a literal
`TwoSiteStandardFormData` for `U.blockOp 2`. -/
noncomputable def toTwoSiteStandardFormData (S : TwoSidedSourceFactors U L R)
    [hα : Nonempty α] (hD : 0 < D)
    (hu : S.sourceU.IsUnitaryBetween) (hv : S.sourceV.IsUnitaryBetween) :
    TwoSiteStandardFormData (U.blockOp 2) S.sourceU S.sourceV := by
  have hcard₁ := hu.1.card_le S.sourceU
  have hcard₂ := hu.2.card_le S.sourceU
  have hprod : ℓ[U] * r[U] = Fintype.card α * Fintype.card α := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using le_antisymm hcard₂ hcard₁
  have hpos : 0 < ℓ[U] * r[U] := by
    rw [hprod]
    exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
  exact {
    phys_nonempty := hα
    bond_pos := hD
    left_pos := Nat.pos_of_mul_pos_right hpos
    right_pos := Nat.pos_of_mul_pos_left hpos
    X₁ := S.X₁
    X₂ := S.X₂
    u_unitary := hu
    v_unitary := hv
    v_apply := fun _ _ _ _ => rfl
    W_apply := S.blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁
  }

end TwoSidedSourceFactors

/-! ### Compact-SVD construction of two-sided $(L, R)$-weighted source factors -/

section CompactSVDConstruction

variable {U : MPTensor (α × α) (Fin D)}

/-- Construct two-sided $(L, R)$-weighted source factors from arbitrary compact SVDs
of the two source cuts whenever both compressed Gram matrices are positive definite. -/
noncomputable def twoSidedSourceFactorsOf
    (S₁ : SourceCutSVD (sourceCutM₁ U) r[U]) (S₂ : SourceCutSVD (sourceCutM₂ U) ℓ[U])
    (L R : Matrix (Fin D) (Fin D) ℂ)
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef) :
    TwoSidedSourceFactors U L R := by
  let G₁invSqrt := hG₁.posSemidef.supportInvSqrt
  let G₁sqrt := hG₁.isHermitian.cfc Real.sqrt
  let G₂invSqrt := hG₂.posSemidef.supportInvSqrt
  let G₂sqrt := hG₂.isHermitian.cfc Real.sqrt
  let X₁ := S₁.Vᴴ * G₁invSqrt
  let Y₁ := G₁sqrt * S₁.diagonal * S₁.U
  let Z₁ := S₁.Uᴴ * S₁.inverseDiagonal * G₁invSqrt
  let X₂ := S₂.Vᴴ * G₂invSqrt
  let Y₂ := G₂sqrt * S₂.diagonal * S₂.U
  let Z₂ := S₂.Uᴴ * S₂.inverseDiagonal * G₂invSqrt
  have hcut₁ : sourceCutM₁ U = X₁ * Y₁ := by
    rw [S₁.factorization]
    calc
      S₁.Vᴴ * S₁.diagonal * S₁.U
        = S₁.Vᴴ * (1 : Matrix (Fin r[U]) (Fin r[U]) ℂ) * S₁.diagonal * S₁.U := by
          simp only [Matrix.mul_one]
      _ = S₁.Vᴴ * (G₁invSqrt * G₁sqrt) * S₁.diagonal * S₁.U := by
          rw [hG₁.posSemidef.supportInvSqrt_mul_cfc_sqrt, hG₁.supportProj_eq_one]
      _ = X₁ * Y₁ := by simp only [X₁, Y₁, Matrix.mul_assoc]
  have hcut₂ : sourceCutM₂ U = X₂ * Y₂ := by
    rw [S₂.factorization]
    calc
      S₂.Vᴴ * S₂.diagonal * S₂.U
        = S₂.Vᴴ * (1 : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ) * S₂.diagonal * S₂.U := by
          simp only [Matrix.mul_one]
      _ = S₂.Vᴴ * (G₂invSqrt * G₂sqrt) * S₂.diagonal * S₂.U := by
          rw [hG₂.posSemidef.supportInvSqrt_mul_cfc_sqrt, hG₂.supportProj_eq_one]
      _ = X₂ * Y₂ := by simp only [X₂, Y₂, Matrix.mul_assoc]
  have hX₁ : X₁ᴴ * sourceWeight (α := α) Rᵀ * X₁ = 1 := by
    change (S₁.Vᴴ * G₁invSqrt)ᴴ * sourceWeight (α := α) Rᵀ * (S₁.Vᴴ * G₁invSqrt) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG₁.posSemidef.supportInvSqrt_isHermitian.eq]
    calc
      G₁invSqrt * S₁.V * sourceWeight (α := α) Rᵀ * (S₁.Vᴴ * G₁invSqrt)
        = G₁invSqrt * twoSidedSourceGram₁Of S₁ R * G₁invSqrt := by
          simp only [twoSidedSourceGram₁Of, Matrix.mul_assoc]
      _ = hG₁.posSemidef.supportProj :=
          hG₁.posSemidef.supportInvSqrt_mul_self_mul_supportInvSqrt
      _ = 1 := hG₁.supportProj_eq_one
  have hX₂ : X₂ᴴ * leftSourceWeight (α := α) L * X₂ = 1 := by
    change (S₂.Vᴴ * G₂invSqrt)ᴴ * leftSourceWeight (α := α) L * (S₂.Vᴴ * G₂invSqrt) = 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG₂.posSemidef.supportInvSqrt_isHermitian.eq]
    calc
      G₂invSqrt * S₂.V * leftSourceWeight (α := α) L * (S₂.Vᴴ * G₂invSqrt)
        = G₂invSqrt * twoSidedSourceGram₂Of S₂ L * G₂invSqrt := by
          simp only [twoSidedSourceGram₂Of, Matrix.mul_assoc]
      _ = hG₂.posSemidef.supportProj :=
          hG₂.posSemidef.supportInvSqrt_mul_self_mul_supportInvSqrt
      _ = 1 := hG₂.supportProj_eq_one
  have hY₁Z₁ : Y₁ * Z₁ = 1 := by
    change (G₁sqrt * S₁.diagonal * S₁.U) * (S₁.Uᴴ * S₁.inverseDiagonal * G₁invSqrt) = 1
    calc
      (G₁sqrt * S₁.diagonal * S₁.U) * (S₁.Uᴴ * S₁.inverseDiagonal * G₁invSqrt)
        = G₁sqrt * S₁.diagonal * (S₁.U * S₁.Uᴴ) * S₁.inverseDiagonal * G₁invSqrt := by
          simp only [Matrix.mul_assoc]
      _ = G₁sqrt * (S₁.diagonal * S₁.inverseDiagonal) * G₁invSqrt := by
          rw [S₁.U_coisometry, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = G₁sqrt * G₁invSqrt := by rw [S₁.diagonal_mul_inverseDiagonal, Matrix.mul_one]
      _ = hG₁.posSemidef.supportProj := hG₁.posSemidef.cfc_sqrt_mul_supportInvSqrt
      _ = 1 := hG₁.supportProj_eq_one
  have hY₂Z₂ : Y₂ * Z₂ = 1 := by
    change (G₂sqrt * S₂.diagonal * S₂.U) * (S₂.Uᴴ * S₂.inverseDiagonal * G₂invSqrt) = 1
    calc
      (G₂sqrt * S₂.diagonal * S₂.U) * (S₂.Uᴴ * S₂.inverseDiagonal * G₂invSqrt)
        = G₂sqrt * S₂.diagonal * (S₂.U * S₂.Uᴴ) * S₂.inverseDiagonal * G₂invSqrt := by
          simp only [Matrix.mul_assoc]
      _ = G₂sqrt * (S₂.diagonal * S₂.inverseDiagonal) * G₂invSqrt := by
          rw [S₂.U_coisometry, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = G₂sqrt * G₂invSqrt := by rw [S₂.diagonal_mul_inverseDiagonal, Matrix.mul_one]
      _ = hG₂.posSemidef.supportProj := hG₂.posSemidef.cfc_sqrt_mul_supportInvSqrt
      _ = 1 := hG₂.supportProj_eq_one
  exact ⟨X₁, Y₁, Z₁, X₂, Y₂, Z₂, hcut₁, hcut₂, hX₁, hX₂, hY₁Z₁, hY₂Z₂⟩

/-- Canonical two-sided $(L, R)$-weighted source factors at the library's fixed compact
SVDs `sourceSVD₁ U` and `sourceSVD₂ U`. -/
noncomputable def twoSidedSourceFactors (U : MPTensor (α × α) (Fin D))
    (L R : Matrix (Fin D) (Fin D) ℂ)
    (hG₁ : (twoSidedSourceGram₁Of (sourceSVD₁ U) R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of (sourceSVD₂ U) L).PosDef) :
    TwoSidedSourceFactors U L R :=
  twoSidedSourceFactorsOf (sourceSVD₁ U) (sourceSVD₂ U) L R hG₁ hG₂

/-! ### Compatibility with one-sided `sourceFactors`, SVD choice, and positive rescaling -/

private theorem supportInvSqrt_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A = B) :
    hA.supportInvSqrt = hB.supportInvSqrt := by
  subst h; rfl

private theorem cfc_congr_matrix {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) (h : A = B) :
    hA.cfc f = hB.cfc f := by
  subst h; rfl

private theorem cfc_real_sqrt_one {n : ℕ} :
    (Matrix.isHermitian_one (n := Fin n) (α := ℂ)).cfc Real.sqrt = 1 := by
  rw [← (Matrix.isHermitian_one (n := Fin n) (α := ℂ)).cfc_eq]
  simp [Real.sqrt_one]

private theorem supportInvSqrt_one {n : ℕ} :
    (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)).supportInvSqrt = 1 := by
  have h := (Matrix.PosDef.one (n := Fin n) (R := ℂ)).posSemidef.supportInvSqrt_mul_cfc_sqrt
  rw [cfc_real_sqrt_one, Matrix.mul_one, Matrix.PosDef.one.supportProj_eq_one] at h
  exact h

private theorem cfc_real_sqrt_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (hA.smul hc).isHermitian.cfc Real.sqrt = Real.sqrt c • hA.isHermitian.cfc Real.sqrt := by
  rw [← (hA.smul hc).isHermitian.cfc_eq, ← hA.isHermitian.cfc_eq]
  have hcomp : cfc Real.sqrt (c • A) = cfc (fun x : ℝ => Real.sqrt (c * x)) A := by
    simpa [smul_eq_mul] using (cfc_comp_smul (p := IsSelfAdjoint) c (Real.sqrt : ℝ → ℝ) A
      (hf := (A.finite_real_spectrum.image (fun x : ℝ => c • x)).continuousOn _)
      (ha := hA.isHermitian.isSelfAdjoint)).symm
  rw [hcomp]
  have hcongr : cfc (fun x : ℝ => Real.sqrt (c * x)) A =
      cfc (fun x : ℝ => Real.sqrt c • Real.sqrt x) A := by
    apply cfc_congr
    intro x _
    simp [Real.sqrt_mul hc.le, smul_eq_mul]
  rw [hcongr, cfc_smul (p := IsSelfAdjoint) (Real.sqrt c) (Real.sqrt : ℝ → ℝ) A
    (hf := A.finite_real_spectrum.continuousOn _)]

/-- **Exact reduction to the one-sided construction.** When $L = I$ and $R^{\mathsf T} = R$
(in particular for any diagonal positive-definite canonical-form-II weight $R = \rho$),
all six two-sided compact-SVD factors and both gates coincide literally with
`sourceFactorsOf` (and `sourceFactors`). -/
theorem twoSidedSourceFactorsOf_one_eq_sourceFactorsOf
    (S₁ : SourceCutSVD (sourceCutM₁ U) r[U]) (S₂ : SourceCutSVD (sourceCutM₂ U) ℓ[U])
    (R : Matrix (Fin D) (Fin D) ℂ) (hR : R.PosDef) (hRsymm : Rᵀ = R)
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ 1).PosDef) :
    let F := twoSidedSourceFactorsOf S₁ S₂ 1 R hG₁ hG₂
    let S := sourceFactorsOf S₁ S₂ R hR
    F.X₁ = S.X₁ ∧ F.Y₁ = S.Y₁ ∧ F.Z₁ = S.Z₁ ∧
    F.X₂ = S.X₂ ∧ F.Y₂ = S.Y₂ ∧ F.Z₂ = S.Z₂ ∧
    F.sourceU = SourceFactors.sourceU U S ∧ F.sourceV = SourceFactors.sourceV U S := by
  have hG₁eq : twoSidedSourceGram₁Of S₁ R = sourceGramOf S₁ R := by
    simp [twoSidedSourceGram₁Of, sourceGramOf, hRsymm]
  have hG₂eq : twoSidedSourceGram₂Of S₂ 1 = 1 := by
    rw [twoSidedSourceGram₂Of, leftSourceWeight, Matrix.one_kronecker_one, Matrix.mul_one]
    exact S₂.V_coisometry
  have hinv₁ : hG₁.posSemidef.supportInvSqrt =
      (sourceGramOf_posDef S₁ hR).posSemidef.supportInvSqrt :=
    supportInvSqrt_congr hG₁.posSemidef (sourceGramOf_posDef S₁ hR).posSemidef hG₁eq
  have hsqrt₁ : hG₁.isHermitian.cfc Real.sqrt =
      (sourceGramOf_posDef S₁ hR).isHermitian.cfc Real.sqrt :=
    cfc_congr_matrix hG₁.isHermitian (sourceGramOf_posDef S₁ hR).isHermitian Real.sqrt hG₁eq
  have hinv₂ : hG₂.posSemidef.supportInvSqrt = 1 :=
    (supportInvSqrt_congr hG₂.posSemidef Matrix.PosSemidef.one hG₂eq).trans supportInvSqrt_one
  have hsqrt₂ : hG₂.isHermitian.cfc Real.sqrt = 1 :=
    (cfc_congr_matrix hG₂.isHermitian Matrix.isHermitian_one Real.sqrt hG₂eq).trans
      cfc_real_sqrt_one
  have hX₁ : (twoSidedSourceFactorsOf S₁ S₂ 1 R hG₁ hG₂).X₁ = (sourceFactorsOf S₁ S₂ R hR).X₁ := by
    change S₁.Vᴴ * hG₁.posSemidef.supportInvSqrt =
      S₁.Vᴴ * (sourceGramOf_posDef S₁ hR).posSemidef.supportInvSqrt
    rw [hinv₁]
  have hY₁ : (twoSidedSourceFactorsOf S₁ S₂ 1 R hG₁ hG₂).Y₁ = (sourceFactorsOf S₁ S₂ R hR).Y₁ := by
    change hG₁.isHermitian.cfc Real.sqrt * S₁.diagonal * S₁.U =
      (sourceGramOf_posDef S₁ hR).isHermitian.cfc Real.sqrt * S₁.diagonal * S₁.U
    rw [hsqrt₁]
  have hZ₁ : (twoSidedSourceFactorsOf S₁ S₂ 1 R hG₁ hG₂).Z₁ = (sourceFactorsOf S₁ S₂ R hR).Z₁ := by
    change S₁.Uᴴ * S₁.inverseDiagonal * hG₁.posSemidef.supportInvSqrt =
      S₁.Uᴴ * S₁.inverseDiagonal * (sourceGramOf_posDef S₁ hR).posSemidef.supportInvSqrt
    rw [hinv₁]
  have hX₂ : (twoSidedSourceFactorsOf S₁ S₂ 1 R hG₁ hG₂).X₂ = (sourceFactorsOf S₁ S₂ R hR).X₂ := by
    change S₂.Vᴴ * hG₂.posSemidef.supportInvSqrt = S₂.Vᴴ
    rw [hinv₂, Matrix.mul_one]
  have hY₂ : (twoSidedSourceFactorsOf S₁ S₂ 1 R hG₁ hG₂).Y₂ = (sourceFactorsOf S₁ S₂ R hR).Y₂ := by
    change hG₂.isHermitian.cfc Real.sqrt * S₂.diagonal * S₂.U = S₂.diagonal * S₂.U
    rw [hsqrt₂, Matrix.one_mul]
  have hZ₂ : (twoSidedSourceFactorsOf S₁ S₂ 1 R hG₁ hG₂).Z₂ = (sourceFactorsOf S₁ S₂ R hR).Z₂ := by
    change S₂.Uᴴ * S₂.inverseDiagonal * hG₂.posSemidef.supportInvSqrt = S₂.Uᴴ * S₂.inverseDiagonal
    rw [hinv₂, Matrix.mul_one]
  refine ⟨hX₁, hY₁, hZ₁, hX₂, hY₂, hZ₂, ?_, ?_⟩
  · ext ⟨l, r⟩ ⟨i₁, i₂⟩
    simp only [TwoSidedSourceFactors.sourceU_apply, SourceFactors.sourceU_apply, hY₁, hY₂]
  · ext ⟨j₁, j₂⟩ ⟨r, l⟩
    simp only [TwoSidedSourceFactors.sourceV_apply, SourceFactors.sourceV_apply, hX₁, hX₂]

/-- **Scaling invariance of the two-sided gates.** Rescaling the rank-one trace pair by
$(L, R) \mapsto (c^{-1} L, c R)$ for any real $c > 0$ rescales the individual factors by
$c^{\pm 1/2}$ and leaves both two-sided source gates literally unchanged. -/
theorem twoSidedSourceFactorsOf_smul_gates
    (S₁ : SourceCutSVD (sourceCutM₁ U) r[U]) (S₂ : SourceCutSVD (sourceCutM₂ U) ℓ[U])
    (L R : Matrix (Fin D) (Fin D) ℂ) {c : ℝ} (hc : 0 < c)
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef)
    (hG₁' : (twoSidedSourceGram₁Of S₁ (c • R)).PosDef)
    (hG₂' : (twoSidedSourceGram₂Of S₂ (c⁻¹ • L)).PosDef) :
    (twoSidedSourceFactorsOf S₁ S₂ (c⁻¹ • L) (c • R) hG₁' hG₂').sourceU =
        (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).sourceU ∧
      (twoSidedSourceFactorsOf S₁ S₂ (c⁻¹ • L) (c • R) hG₁' hG₂').sourceV =
        (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).sourceV := by
  have hG₁eq : twoSidedSourceGram₁Of S₁ (c • R) = c • twoSidedSourceGram₁Of S₁ R := by
    simp [twoSidedSourceGram₁Of, sourceWeight, Matrix.transpose_smul, Matrix.kronecker_smul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hG₂eq : twoSidedSourceGram₂Of S₂ (c⁻¹ • L) = c⁻¹ • twoSidedSourceGram₂Of S₂ L := by
    simp [twoSidedSourceGram₂Of, leftSourceWeight, Matrix.smul_kronecker,
      Matrix.mul_smul, Matrix.smul_mul]
  have hsqrt₁ : hG₁'.isHermitian.cfc Real.sqrt = Real.sqrt c • hG₁.isHermitian.cfc Real.sqrt :=
    (cfc_congr_matrix hG₁'.isHermitian (hG₁.smul hc).isHermitian Real.sqrt hG₁eq).trans
      (cfc_real_sqrt_smul hG₁ hc)
  have hsqrt₂ : hG₂'.isHermitian.cfc Real.sqrt =
      Real.sqrt c⁻¹ • hG₂.isHermitian.cfc Real.sqrt :=
    (cfc_congr_matrix hG₂'.isHermitian (hG₂.smul (inv_pos.mpr hc)).isHermitian
      Real.sqrt hG₂eq).trans (cfc_real_sqrt_smul hG₂ (inv_pos.mpr hc))
  have hinv₁ : hG₁'.posSemidef.supportInvSqrt =
      (Real.sqrt c)⁻¹ • hG₁.posSemidef.supportInvSqrt :=
    (supportInvSqrt_congr hG₁'.posSemidef (hG₁.posSemidef.smul hc.le) hG₁eq).trans
      (hG₁.posSemidef.supportInvSqrt_smul hc)
  have hinv₂ : hG₂'.posSemidef.supportInvSqrt =
      (Real.sqrt c⁻¹)⁻¹ • hG₂.posSemidef.supportInvSqrt :=
    (supportInvSqrt_congr hG₂'.posSemidef (hG₂.posSemidef.smul (inv_pos.mpr hc).le) hG₂eq).trans
      (hG₂.posSemidef.supportInvSqrt_smul (inv_pos.mpr hc))
  have hcancel : ((Real.sqrt c⁻¹ : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne']
    norm_num
  have hcancel' : (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (((Real.sqrt c⁻¹)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.sqrt_inv, inv_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne']
    norm_num
  have hmulCancel : ∀ a b x y : ℂ, a * b = 1 → (a * x) * (b * y) = x * y := fun a b x y h => by
    calc
      (a * x) * (b * y) = (a * b) * (x * y) := by ring
      _ = x * y := by rw [h, one_mul]
  constructor
  · ext ⟨l, r⟩ ⟨i₁, i₂⟩
    simp only [TwoSidedSourceFactors.sourceU_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ((hG₂'.isHermitian.cfc Real.sqrt * S₂.diagonal * S₂.U) l (i₁, b)) *
        ((hG₁'.isHermitian.cfc Real.sqrt * S₁.diagonal * S₁.U) r (b, i₂)) = _
    rw [hsqrt₂, hsqrt₁, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.real_smul]
    exact hmulCancel _ _ _ _ hcancel
  · ext ⟨j₁, j₂⟩ ⟨r, l⟩
    simp only [TwoSidedSourceFactors.sourceV_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ((S₁.Vᴴ * hG₁'.posSemidef.supportInvSqrt) (j₁, a) r) *
        ((S₂.Vᴴ * hG₂'.posSemidef.supportInvSqrt) (a, j₂) l) = _
    rw [hinv₁, hinv₂, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.real_smul]
    exact hmulCancel _ _ _ _ hcancel'

/-- **SVD-choice unitary covariance for two-sided gates.** Replacing compact SVDs
`(S₁, S₂)` by any other compact SVDs `(S₁', S₂')` of the two raw source cuts changes
the two-sided gates by the rank unitaries $x_1 = V_1' V_1^\dagger$ and
$x_2 = V_2' V_2^\dagger$:
$u' = (x_2 \otimes x_1) u$ and $v' = v (x_1^\dagger \otimes x_2^\dagger)$. -/
theorem twoSidedSourceFactorsOf_gates_change_svd
    (S₁ S₁' : SourceCutSVD (sourceCutM₁ U) r[U]) (S₂ S₂' : SourceCutSVD (sourceCutM₂ U) ℓ[U])
    (L R : Matrix (Fin D) (Fin D) ℂ)
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef)
    (hG₁' : (twoSidedSourceGram₁Of S₁' R).PosDef)
    (hG₂' : (twoSidedSourceGram₂Of S₂' L).PosDef) :
    let x₁ := S₁.relatingUnitary S₁'
    let x₂ := S₂.relatingUnitary S₂'
    (twoSidedSourceFactorsOf S₁' S₂' L R hG₁' hG₂').sourceU =
        ((x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ) ⊗ₖ (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ)) *
          (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).sourceU ∧
      (twoSidedSourceFactorsOf S₁' S₂' L R hG₁' hG₂').sourceV =
        (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).sourceV *
          (star (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ) ⊗ₖ
            star (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ)) := by
  let x₁ := S₁.relatingUnitary S₁'
  let x₂ := S₂.relatingUnitary S₂'
  have hx₁ : S₁'.V = (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ) * S₁.V :=
    (S₁.relatingUnitary_mul_V S₁').symm
  have hx₂ : S₂'.V = (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ) * S₂.V :=
    (S₂.relatingUnitary_mul_V S₂').symm
  have hG₁conj : twoSidedSourceGram₁Of S₁' R =
      (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ) * twoSidedSourceGram₁Of S₁ R *
        (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ)ᴴ := by
    simp only [twoSidedSourceGram₁Of, hx₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hG₂conj : twoSidedSourceGram₂Of S₂' L =
      (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ) * twoSidedSourceGram₂Of S₂ L *
        (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ)ᴴ := by
    simp only [twoSidedSourceGram₂Of, hx₂, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hX₁ : (twoSidedSourceFactorsOf S₁' S₂' L R hG₁' hG₂').X₁ =
      (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).X₁ *
        (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ)ᴴ := by
    change S₁'.Vᴴ * hG₁'.posSemidef.supportInvSqrt =
      S₁.Vᴴ * hG₁.posSemidef.supportInvSqrt * (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ)ᴴ
    rw [hG₁.posSemidef.supportInvSqrt_eq_of_eq_unitary_conj hG₁'.posSemidef x₁ hG₁conj,
      hx₁, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ),
      Matrix.conjTranspose_mul_unitary, Matrix.one_mul]
  have hX₂ : (twoSidedSourceFactorsOf S₁' S₂' L R hG₁' hG₂').X₂ =
      (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).X₂ *
        (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ)ᴴ := by
    change S₂'.Vᴴ * hG₂'.posSemidef.supportInvSqrt =
      S₂.Vᴴ * hG₂.posSemidef.supportInvSqrt * (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ)ᴴ
    rw [hG₂.posSemidef.supportInvSqrt_eq_of_eq_unitary_conj hG₂'.posSemidef x₂ hG₂conj,
      hx₂, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ),
      Matrix.conjTranspose_mul_unitary, Matrix.one_mul]
  have hY₁ : (twoSidedSourceFactorsOf S₁' S₂' L R hG₁' hG₂').Y₁ =
      (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ) *
        (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).Y₁ := by
    change hG₁'.isHermitian.cfc Real.sqrt * S₁'.diagonal * S₁'.U =
      (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ) * (hG₁.isHermitian.cfc Real.sqrt * S₁.diagonal * S₁.U)
    rw [hG₁.isHermitian.cfc_eq_of_eq_unitary_conj hG₁'.isHermitian x₁ hG₁conj,
      Matrix.mul_assoc _ S₁'.diagonal, SourceCutSVD.diagonal_mul_U_eq_of_V_eq hx₁]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (x₁ : Matrix (Fin r[U]) (Fin r[U]) ℂ),
      Matrix.conjTranspose_mul_unitary, Matrix.one_mul]
  have hY₂ : (twoSidedSourceFactorsOf S₁' S₂' L R hG₁' hG₂').Y₂ =
      (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ) *
        (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).Y₂ := by
    change hG₂'.isHermitian.cfc Real.sqrt * S₂'.diagonal * S₂'.U =
      (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ) * (hG₂.isHermitian.cfc Real.sqrt * S₂.diagonal * S₂.U)
    rw [hG₂.isHermitian.cfc_eq_of_eq_unitary_conj hG₂'.isHermitian x₂ hG₂conj,
      Matrix.mul_assoc _ S₂'.diagonal, SourceCutSVD.diagonal_mul_U_eq_of_V_eq hx₂]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (x₂ : Matrix (Fin ℓ[U]) (Fin ℓ[U]) ℂ),
      Matrix.conjTranspose_mul_unitary, Matrix.one_mul]
  constructor
  · ext ⟨l, r⟩ ⟨i₁, i₂⟩
    simp only [TwoSidedSourceFactors.sourceU_apply, hY₁, hY₂, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      rw [Finset.sum_comm]
      enter [2, q']
      rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · ext ⟨j₁, j₂⟩ ⟨r, l⟩
    simp only [TwoSidedSourceFactors.sourceV_apply, hX₁, hX₂, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum,
      Matrix.star_eq_conjTranspose]
    conv_lhs =>
      rw [Finset.sum_comm]
      enter [2, l']
      rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

end CompactSVDConstruction

end TwoSidedStructure

end MPOTensor
