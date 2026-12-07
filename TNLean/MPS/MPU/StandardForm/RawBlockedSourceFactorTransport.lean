/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked
import TNLean.MPS.MPU.StandardForm.RawBlockedReducedCFII
import TNLean.MPS.MPU.StandardForm.SelectedSourceGateVirtualGauge

/-!
# Raw blocked two-sided $(L, R)$-weighted source-factor and gate transport

Let `U` be an arbitrary, possibly nonminimal, matrix product unitary tensor of physical
dimension $d > 0$ and bond dimension $D \ge 1$, and let `k` satisfy either
$k \ge 3 D^2$ or CPSV17's blocking length $k = D^4$.  On the raw $k$-site block
$U_k = U^{[k]}$, the normalized transfer map takes the rank-one form
$X \mapsto \operatorname{tr}(L X)\,R$ with $L, R \succeq 0$, and by
`RawBlockedReducedCFII.lean` both compressed Gram matrices
$G_1 = V_1 (I \otimes R^{\mathsf T}) V_1^\dagger$ and
$G_2 = V_2 (L \otimes I) V_2^\dagger$ are strictly positive definite.

Whereas leaving the second cut unweighted ($X_2 = V_2^\dagger$) fails even when $R > 0$
(`RawBlockedUnweightedObstruction.lean`), this module establishes the unconditional
positive transport theorem for the two-sided $(L, R)$-weighted raw blocked source factors
(`TwoSidedSourceFactors.lean`): for any canonical-form-II representative `V` of `U` (of
possibly unequal bond dimension $E \le D$), `TwoSidedSourceFactorTransport` packages
rectangular maps $L_f \in M_{E \times D}(\mathbb{C})$, $R_t \in M_{D \times E}(\mathbb{C})$
recovering $V_k^{(i,j)} = L_f U_k^{(i,j)} R_t$, rank bijections $e_r, e_\ell$, and
unitaries $W_1 \in \mathrm{U}(r)$, $W_2 \in \mathrm{U}(\ell)$ transporting all four raw
two-sided factors onto the selected canonical-form-II factors of $V_k$, while exact
cancellation of $R_t L_f Q = T Q = P Q$ transports both raw two-sided gates directly:
$$
  u^{(L, R)}(U_k) = (W_2 \otimes W_1)\, u(V_k), \qquad
  v^{(L, R)}(U_k) = v(V_k)\, (W_1^\dagger \otimes W_2^\dagger).
$$

## Main definitions

* `MPOTensor.TwoSidedSourceFactorTransport`: bundled rectangular virtual-reduction and
  rank-unitary transport relating raw two-sided source factors and gates to canonical
  one-sided source factors and gates across potentially unequal bond dimensions.
* `MPOTensor.TwoSidedSourceFactorTransport.compVirtualUnitary`: composition of
  `TwoSidedSourceFactorTransport` with a virtual unitary gauge on a simple
  canonical-form-II target tensor.

## Main results

* `MPOTensor.IsMPU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_of_three_sq_le`,
  `MPOTensor.IsMPU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_pow_four`:
  unconditional raw-to-CFII transport of all four factors and both gates across unequal
  bond dimensions for every $k \ge 3 D^2$ and at $k = D^4$.

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Section III--IV
  (`eq:sf-svd`--`StandardForm`, Theorem `FundamentalMPU`, Proposition IV.5).
* `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

open scoped Matrix Kronecker BigOperators ComplexOrder
open Matrix

namespace MPOTensor

/-! ### Bundled factor-and-gate transport datum -/

/-- Exact rectangular virtual-reduction and rank-unitary transport relating two-sided
$(L, R)$-weighted source factors `F` of a bond-$D$ tensor `W` (with left support
projection `Q`) to one-sided source factors `SV` of a bond-$E$ tensor `V`. -/
structure TwoSidedSourceFactorTransport
    {β : Type*} [Fintype β] [DecidableEq β] {D E : ℕ}
    {W : MPTensor (β × β) (Fin D)} {L R : Matrix (Fin D) (Fin D) ℂ}
    (F : TwoSidedSourceFactors W L R)
    (Q : Matrix (Fin D) (Fin D) ℂ)
    {V : MPTensor (β × β) (Fin E)} {ρ : Matrix (Fin E) (Fin E) ℂ}
    (SV : SourceFactors V ρ) where
  /-- Left rectangular reduction map from bond dimension `D` to `E`. -/
  Lf : Matrix (Fin E) (Fin D) ℂ
  /-- Right rectangular reduction map from bond dimension `E` to `D`. -/
  Rt : Matrix (Fin D) (Fin E) ℂ
  /-- Bijection identifying right source ranks `r[W] ≃ r[V]`. -/
  er : Fin r[W] ≃ Fin r[V]
  /-- Bijection identifying left source ranks `ℓ[W] ≃ ℓ[V]`. -/
  el : Fin ℓ[W] ≃ Fin ℓ[V]
  /-- Right-rank unitary relating the transported first-cut factors to `SV`. -/
  W₁ : Matrix.unitaryGroup (Fin r[V]) ℂ
  /-- Left-rank unitary relating the transported second-cut factors to `SV`. -/
  W₂ : Matrix.unitaryGroup (Fin ℓ[V]) ℂ
  /-- Letterwise rectangular reduction `V (i, j) = Lf * W (i, j) * Rt`. -/
  tensor_eq : ∀ i j, V (i, j) = Lf * W (i, j) * Rt
  /-- Transport of the first left factor `X₁`. -/
  X₁_eq : Matrix.reindex (Equiv.refl _) er (((1 : Matrix β β ℂ) ⊗ₖ Rtᵀ) * F.X₁) =
    SV.X₁ * (W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ
  /-- Transport of the first right factor `Y₁`. -/
  Y₁_eq : Matrix.reindex er (Equiv.refl _) (F.Y₁ * ((Lf * Q)ᵀ ⊗ₖ (1 : Matrix β β ℂ))) =
    (W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ) * SV.Y₁
  /-- Transport of the second left factor `X₂`. -/
  X₂_eq : Matrix.reindex (Equiv.refl _) el (((Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂) =
    SV.X₂ * (W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ
  /-- Transport of the second right factor `Y₂`. -/
  Y₂_eq : Matrix.reindex el (Equiv.refl _) (F.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ Rt)) =
    (W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) * SV.Y₂
  /-- Direct unitary transport of the raw gate `u` onto `SourceFactors.sourceU V SV`. -/
  sourceU_eq : Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _) F.sourceU =
    ((W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ (W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)) *
      SourceFactors.sourceU V SV
  /-- Direct unitary transport of the raw gate `v` onto `SourceFactors.sourceV V SV`. -/
  sourceV_eq : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) F.sourceV =
    SourceFactors.sourceV V SV *
      ((W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ ⊗ₖ (W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ)

/-! ### Internal linear-algebra helpers -/

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem unitaryGroup_mul_conjTranspose {r : ℕ}
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    (U : Matrix (Fin r) (Fin r) ℂ) * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private def reindexUnitary {a b : ℕ} (e : Fin a ≃ Fin b)
    (U : Matrix.unitaryGroup (Fin a) ℂ) : Matrix.unitaryGroup (Fin b) ℂ :=
  ⟨Matrix.reindex e e (U : Matrix (Fin a) (Fin a) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
    change Matrix.reindexLinearEquiv ℂ ℂ e e (U : Matrix (Fin a) (Fin a) ℂ) *
      Matrix.reindexLinearEquiv ℂ ℂ e e (U : Matrix (Fin a) (Fin a) ℂ)ᴴ = 1
    rw [Matrix.reindexLinearEquiv_mul, unitaryGroup_mul_conjTranspose U,
      Matrix.reindexLinearEquiv_one]⟩

private theorem reindex_mul_right {ι : Type*} {a b : ℕ} (e : Fin a ≃ Fin b)
    (A : Matrix ι (Fin a) ℂ) (M : Matrix (Fin a) (Fin a) ℂ) :
    Matrix.reindex (Equiv.refl ι) e (A * M) =
      Matrix.reindex (Equiv.refl ι) e A * Matrix.reindex e e M := by
  change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl ι) e (A * M) =
    Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl ι) e A * Matrix.reindexLinearEquiv ℂ ℂ e e M
  exact (Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl ι) e e A M).symm

private theorem reindex_mul_left {κ : Type*} {a b : ℕ} (e : Fin a ≃ Fin b)
    (M : Matrix (Fin a) (Fin a) ℂ) (A : Matrix (Fin a) κ ℂ) :
    Matrix.reindex e (Equiv.refl κ) (M * A) =
      Matrix.reindex e e M * Matrix.reindex e (Equiv.refl κ) A := by
  change Matrix.reindexLinearEquiv ℂ ℂ e (Equiv.refl κ) (M * A) =
    Matrix.reindexLinearEquiv ℂ ℂ e e M * Matrix.reindexLinearEquiv ℂ ℂ e (Equiv.refl κ) A
  exact (Matrix.reindexLinearEquiv_mul ℂ ℂ e e (Equiv.refl κ) M A).symm

private theorem reindex_conjTranspose_mul_weighted {ι : Type*} [Fintype ι] {a b : ℕ}
    (e : Fin a ≃ Fin b) (X : Matrix ι (Fin a) ℂ) (W : Matrix ι ι ℂ) :
    (Matrix.reindex (Equiv.refl ι) e X)ᴴ * W * Matrix.reindex (Equiv.refl ι) e X =
      Matrix.reindex e e (Xᴴ * W * X) := by
  rw [Matrix.conjTranspose_reindex]
  change Matrix.reindexLinearEquiv ℂ ℂ e (Equiv.refl ι) Xᴴ *
      Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl ι) (Equiv.refl ι) W *
      Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl ι) e X = _
  rw [Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_mul]; rfl

private theorem reindex_kronecker_mul_left {κ : Type*} {a b c d : ℕ}
    (e₁ : Fin a ≃ Fin c) (e₂ : Fin b ≃ Fin d)
    (M₁ : Matrix (Fin a) (Fin a) ℂ) (M₂ : Matrix (Fin b) (Fin b) ℂ)
    (A : Matrix (Fin a × Fin b) κ ℂ) :
    Matrix.reindex (Equiv.prodCongr e₁ e₂) (Equiv.refl κ) ((M₁ ⊗ₖ M₂) * A) =
      (Matrix.reindex e₁ e₁ M₁ ⊗ₖ Matrix.reindex e₂ e₂ M₂) *
        Matrix.reindex (Equiv.prodCongr e₁ e₂) (Equiv.refl κ) A := by
  ext ⟨i, j⟩ k
  simp only [Matrix.reindex_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
  refine Fintype.sum_equiv e₁ _ _ fun i' => Fintype.sum_equiv e₂ _ _ fun j' => ?_
  simp

private theorem reindex_mul_kronecker_right {ι : Type*} {a b c d : ℕ}
    (e₁ : Fin a ≃ Fin c) (e₂ : Fin b ≃ Fin d)
    (A : Matrix ι (Fin a × Fin b) ℂ)
    (M₁ : Matrix (Fin a) (Fin a) ℂ) (M₂ : Matrix (Fin b) (Fin b) ℂ) :
    Matrix.reindex (Equiv.refl ι) (Equiv.prodCongr e₁ e₂) (A * (M₁ ⊗ₖ M₂)) =
      Matrix.reindex (Equiv.refl ι) (Equiv.prodCongr e₁ e₂) A *
        (Matrix.reindex e₁ e₁ M₁ ⊗ₖ Matrix.reindex e₂ e₂ M₂) := by
  ext k ⟨i, j⟩
  simp only [Matrix.reindex_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
  refine Fintype.sum_equiv e₁ _ _ fun i' => Fintype.sum_equiv e₂ _ _ fun j' => ?_
  simp

/-- **Weighted-isometry factor comparison.** If $X_1 Y_1 = X_2 Y_2$,
$X_1^\dagger W X_1 = I = X_2^\dagger W X_2$, and $Y_2 Z_2 = I$, then $U = Y_1 Z_2$ is
unitary with $X_1 = X_2 U^\dagger$ and $Y_1 = U Y_2$. -/
private theorem exists_unitary_of_weighted_factorization_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {X₁ X₂ : Matrix ι (Fin r) ℂ} {Y₁ Y₂ : Matrix (Fin r) κ ℂ} {Z₂ : Matrix κ (Fin r) ℂ}
    {W : Matrix ι ι ℂ}
    (hXY : X₁ * Y₁ = X₂ * Y₂)
    (hX₁ : X₁ᴴ * W * X₁ = 1) (hX₂ : X₂ᴴ * W * X₂ = 1) (hYZ₂ : Y₂ * Z₂ = 1) :
    ∃ U : Matrix.unitaryGroup (Fin r) ℂ,
      X₁ = X₂ * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ ∧
      Y₁ = (U : Matrix (Fin r) (Fin r) ℂ) * Y₂ := by
  set U : Matrix (Fin r) (Fin r) ℂ := Y₁ * Z₂ with hUdef
  have hXU : X₁ * U = X₂ := by
    calc
      X₁ * U = (X₁ * Y₁) * Z₂ := by rw [hUdef, Matrix.mul_assoc]
      _ = X₂ * (Y₂ * Z₂) := by rw [hXY, Matrix.mul_assoc]
      _ = X₂ := by rw [hYZ₂, Matrix.mul_one]
  have hUiso : Uᴴ * U = 1 := by
    have hconj : (X₁ * U)ᴴ = Uᴴ * X₁ᴴ := Matrix.conjTranspose_mul X₁ U
    calc
      Uᴴ * U = Uᴴ * (X₁ᴴ * W * X₁) * U := by rw [hX₁, Matrix.mul_one]
      _ = (Uᴴ * X₁ᴴ) * W * (X₁ * U) := by simp only [Matrix.mul_assoc]
      _ = (X₁ * U)ᴴ * W * (X₁ * U) := by rw [hconj]
      _ = X₂ᴴ * W * X₂ := by rw [hXU]
      _ = 1 := hX₂
  have hUmem : U ∈ Matrix.unitaryGroup (Fin r) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hUiso)
  have hUright : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUmem
  have hX : X₁ = X₂ * Uᴴ := by
    calc
      X₁ = X₁ * (U * Uᴴ) := by rw [hUright, Matrix.mul_one]
      _ = (X₁ * U) * Uᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = X₂ * Uᴴ := by rw [hXU]
  have hY : Y₁ = U * Y₂ := by
    calc
      Y₁ = (X₁ᴴ * W * X₁) * Y₁ := by rw [hX₁, Matrix.one_mul]
      _ = X₁ᴴ * W * (X₁ * Y₁) := by simp only [Matrix.mul_assoc]
      _ = X₁ᴴ * W * (X₂ * Y₂) := by rw [hXY]
      _ = (X₂ * Uᴴ)ᴴ * W * X₂ * Y₂ := by rw [hX]; simp only [Matrix.mul_assoc]
      _ = U * (X₂ᴴ * W * X₂) * Y₂ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = U * Y₂ := by rw [hX₂, Matrix.mul_one]
  exact ⟨⟨U, hUmem⟩, hX, hY⟩

private theorem twoSidedSourceFactorsOf_support_absorb {D : ℕ}
    {W : MPTensor (α × α) (Fin D)} {L R P Q : Matrix (Fin D) (Fin D) ℂ}
    (S₁ : SourceCutSVD (sourceCutM₁ W) r[W]) (S₂ : SourceCutSVD (sourceCutM₂ W) ℓ[W])
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef)
    (hWP : ∀ i j, W (i, j) * P = W (i, j))
    (hQW : ∀ i j, Q * W (i, j) = W (i, j)) :
    let F := twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂
    ((1 : Matrix α α ℂ) ⊗ₖ Pᵀ) * F.X₁ = F.X₁ ∧
    F.Y₁ * (Qᵀ ⊗ₖ (1 : Matrix α α ℂ)) = F.Y₁ ∧
    (Q ⊗ₖ (1 : Matrix α α ℂ)) * F.X₂ = F.X₂ ∧
    F.Y₂ * ((1 : Matrix α α ℂ) ⊗ₖ P) = F.Y₂ := by
  have hM₁P : ((1 : Matrix α α ℂ) ⊗ₖ Pᵀ) * sourceCutM₁ W = sourceCutM₁ W := by
    have h := sourceCutM₁_virtualSandwich (1 : Matrix (Fin D) (Fin D) ℂ) W P
    have hW : virtualSandwich (1 : Matrix (Fin D) (Fin D) ℂ) W P = W := by
      funext ⟨i, j⟩; simp [virtualSandwich_apply, hWP]
    rw [hW, Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.mul_one] at h
    exact h.symm
  have hM₁Q : sourceCutM₁ W * (Qᵀ ⊗ₖ (1 : Matrix α α ℂ)) = sourceCutM₁ W := by
    have h := sourceCutM₁_virtualSandwich Q W (1 : Matrix (Fin D) (Fin D) ℂ)
    have hW : virtualSandwich Q W (1 : Matrix (Fin D) (Fin D) ℂ) = W := by
      funext ⟨i, j⟩; simp [virtualSandwich_apply, hQW]
    rw [hW, Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.one_mul] at h
    exact h.symm
  have hM₂Q : (Q ⊗ₖ (1 : Matrix α α ℂ)) * sourceCutM₂ W = sourceCutM₂ W := by
    have h := sourceCutM₂_virtualSandwich Q W (1 : Matrix (Fin D) (Fin D) ℂ)
    have hW : virtualSandwich Q W (1 : Matrix (Fin D) (Fin D) ℂ) = W := by
      funext ⟨i, j⟩; simp [virtualSandwich_apply, hQW]
    rw [hW, Matrix.one_kronecker_one, Matrix.mul_one] at h
    exact h.symm
  have hM₂P : sourceCutM₂ W * ((1 : Matrix α α ℂ) ⊗ₖ P) = sourceCutM₂ W := by
    have h := sourceCutM₂_virtualSandwich (1 : Matrix (Fin D) (Fin D) ℂ) W P
    have hW : virtualSandwich (1 : Matrix (Fin D) (Fin D) ℂ) W P = W := by
      funext ⟨i, j⟩; simp [virtualSandwich_apply, hWP]
    rw [hW, Matrix.one_kronecker_one, Matrix.one_mul] at h
    exact h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((1 : Matrix α α ℂ) ⊗ₖ Pᵀ) * (S₁.Vᴴ * hG₁.posSemidef.supportInvSqrt) =
      S₁.Vᴴ * hG₁.posSemidef.supportInvSqrt
    rw [← Matrix.mul_assoc, S₁.conjTranspose_V_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM₁P]
  · change hG₁.isHermitian.cfc Real.sqrt * S₁.diagonal * S₁.U * (Qᵀ ⊗ₖ (1 : Matrix α α ℂ)) =
      hG₁.isHermitian.cfc Real.sqrt * S₁.diagonal * S₁.U
    rw [Matrix.mul_assoc _ S₁.diagonal, Matrix.mul_assoc _ (S₁.diagonal * S₁.U),
      ← S₁.V_mul_self, Matrix.mul_assoc S₁.V, hM₁Q]
  · change (Q ⊗ₖ (1 : Matrix α α ℂ)) * (S₂.Vᴴ * hG₂.posSemidef.supportInvSqrt) =
      S₂.Vᴴ * hG₂.posSemidef.supportInvSqrt
    rw [← Matrix.mul_assoc, S₂.conjTranspose_V_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM₂Q]
  · change hG₂.isHermitian.cfc Real.sqrt * S₂.diagonal * S₂.U * ((1 : Matrix α α ℂ) ⊗ₖ P) =
      hG₂.isHermitian.cfc Real.sqrt * S₂.diagonal * S₂.U
    rw [Matrix.mul_assoc _ S₂.diagonal, Matrix.mul_assoc _ (S₂.diagonal * S₂.U),
      ← S₂.V_mul_self, Matrix.mul_assoc S₂.V, hM₂P]

/-- Vector contraction cancellation through $R_t (L_f Q) = P Q$ when $f P = f$ and $Q g = g$. -/
private theorem sum_mul_reducedProjection_cancel {D m : ℕ}
    (P Q : Matrix (Fin D) (Fin D) ℂ)
    (Lf : Matrix (Fin m) (Fin D) ℂ) (Rt : Matrix (Fin D) (Fin m) ℂ)
    (hRtLfQ : Rt * (Lf * Q) = P * Q)
    (f g : Fin D → ℂ)
    (hf : ∀ d : Fin D, ∑ b : Fin D, f b * P b d = f d)
    (hg : ∀ d : Fin D, ∑ a : Fin D, Q d a * g a = g d) :
    (∑ c : Fin m, (∑ b : Fin D, f b * Rt b c) * (∑ a : Fin D, (Lf * Q) c a * g a)) =
      ∑ d : Fin D, f d * g d := by
  let u : Matrix (Fin 1) (Fin D) ℂ := fun _ b => f b
  let v : Matrix (Fin D) (Fin 1) ℂ := fun a _ => g a
  have huP : u * P = u := by
    ext _ d; rw [Matrix.mul_apply]; exact hf d
  have hQv : Q * v = v := by
    ext d _; rw [Matrix.mul_apply]; exact hg d
  have hmat : (u * Rt) * ((Lf * Q) * v) = u * v := by
    calc
      (u * Rt) * ((Lf * Q) * v) = u * (Rt * (Lf * Q)) * v := by simp only [Matrix.mul_assoc]
      _ = u * (P * Q) * v := by rw [hRtLfQ]
      _ = (u * P) * (Q * v) := by simp only [Matrix.mul_assoc]
      _ = u * v := by rw [huP, hQv]
  have h0 := congrArg (fun M => M 0 0) hmat
  have hlhs : ((u * Rt) * ((Lf * Q) * v)) 0 0 =
      ∑ c : Fin m, (∑ b : Fin D, f b * Rt b c) * (∑ a : Fin D, (Lf * Q) c a * g a) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
  have hrhs : (u * v) 0 0 = ∑ d : Fin D, f d * g d := by rw [Matrix.mul_apply]
  rw [hlhs, hrhs] at h0
  exact h0

private theorem contract_Y_cancel_reducedProjection {D m r ℓ : ℕ}
    (P Q : Matrix (Fin D) (Fin D) ℂ)
    (Lf : Matrix (Fin m) (Fin D) ℂ) (Rt : Matrix (Fin D) (Fin m) ℂ)
    (hRtLfQ : Rt * (Lf * Q) = P * Q)
    (Y₁ : Matrix (Fin r) (Fin D × α) ℂ) (Y₂ : Matrix (Fin ℓ) (α × Fin D) ℂ)
    (hY₁Q : Y₁ * (Qᵀ ⊗ₖ (1 : Matrix α α ℂ)) = Y₁)
    (hY₂P : Y₂ * ((1 : Matrix α α ℂ) ⊗ₖ P) = Y₂)
    (l : Fin ℓ) (q : Fin r) (i₁ i₂ : α) :
    (∑ c : Fin m,
        (Y₂ * ((1 : Matrix α α ℂ) ⊗ₖ Rt)) l (i₁, c) *
          (Y₁ * ((Lf * Q)ᵀ ⊗ₖ (1 : Matrix α α ℂ))) q (c, i₂)) =
      ∑ d : Fin D, Y₂ l (i₁, d) * Y₁ q (d, i₂) := by
  have hL : ∀ c : Fin m,
      (Y₂ * ((1 : Matrix α α ℂ) ⊗ₖ Rt)) l (i₁, c) = ∑ b : Fin D, Y₂ l (i₁, b) * Rt b c :=
    fun c => by simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hR : ∀ c : Fin m,
      (Y₁ * ((Lf * Q)ᵀ ⊗ₖ (1 : Matrix α α ℂ))) q (c, i₂) =
        ∑ a : Fin D, (Lf * Q) c a * Y₁ q (a, i₂) :=
    fun c => by simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  simp_rw [hL, hR]
  exact sum_mul_reducedProjection_cancel P Q Lf Rt hRtLfQ
    (fun b => Y₂ l (i₁, b)) (fun a => Y₁ q (a, i₂))
    (fun d => by
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using
        congrArg (fun M => M l (i₁, d)) hY₂P)
    (fun d => by
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm] using
        congrArg (fun M => M q (d, i₂)) hY₁Q)

private theorem contract_X_cancel_reducedProjection {D m r ℓ : ℕ}
    (P Q : Matrix (Fin D) (Fin D) ℂ)
    (Lf : Matrix (Fin m) (Fin D) ℂ) (Rt : Matrix (Fin D) (Fin m) ℂ)
    (hRtLfQ : Rt * (Lf * Q) = P * Q)
    (X₁ : Matrix (α × Fin D) (Fin r) ℂ) (X₂ : Matrix (Fin D × α) (Fin ℓ) ℂ)
    (hX₁P : ((1 : Matrix α α ℂ) ⊗ₖ Pᵀ) * X₁ = X₁)
    (hX₂Q : (Q ⊗ₖ (1 : Matrix α α ℂ)) * X₂ = X₂)
    (j₁ j₂ : α) (q : Fin r) (l : Fin ℓ) :
    (∑ c : Fin m,
        (((1 : Matrix α α ℂ) ⊗ₖ Rtᵀ) * X₁) (j₁, c) q *
          (((Lf * Q) ⊗ₖ (1 : Matrix α α ℂ)) * X₂) (c, j₂) l) =
      ∑ d : Fin D, X₁ (j₁, d) q * X₂ (d, j₂) l := by
  have hL : ∀ c : Fin m,
      (((1 : Matrix α α ℂ) ⊗ₖ Rtᵀ) * X₁) (j₁, c) q = ∑ b : Fin D, X₁ (j₁, b) q * Rt b c :=
    fun c => by simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  have hR : ∀ c : Fin m,
      (((Lf * Q) ⊗ₖ (1 : Matrix α α ℂ)) * X₂) (c, j₂) l =
        ∑ a : Fin D, (Lf * Q) c a * X₂ (a, j₂) l :=
    fun c => by simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp_rw [hL, hR]
  exact sum_mul_reducedProjection_cancel P Q Lf Rt hRtLfQ
    (fun b => X₁ (j₁, b) q) (fun a => X₂ (a, j₂) l)
    (fun d => by
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm] using
        congrArg (fun M => M (j₁, d) q) hX₁P)
    (fun d => by
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using
        congrArg (fun M => M (d, j₂) l) hX₂Q)

private theorem sourceV_eq_of_factor_gauges {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}
    {B V : MPTensor (β × β) (Fin m)} {ρB ρV : Matrix (Fin m) (Fin m) ℂ}
    (SB : SourceFactors B ρB) (SV : SourceFactors V ρV)
    (z : Matrix.unitaryGroup (Fin m) ℂ)
    (er : Fin r[B] ≃ Fin r[V]) (el : Fin ℓ[B] ≃ Fin ℓ[V])
    (W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ) (W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)
    (hX₁ : SV.X₁ = Matrix.reindex (Equiv.refl _) er
      (((1 : Matrix β β ℂ) ⊗ₖ (star (z : Matrix (Fin m) (Fin m) ℂ))ᵀ) * SB.X₁) * W₁)
    (hX₂ : SV.X₂ = Matrix.reindex (Equiv.refl _) el
      (((z : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) * SB.X₂) * W₂) :
    SourceFactors.sourceV V SV =
      Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) (SourceFactors.sourceV B SB) *
        (W₁ ⊗ₖ W₂) := by
  ext ⟨j₁, j₂⟩ ⟨q, l⟩
  let M₁ : Matrix (β × Fin m) (Fin r[B]) ℂ :=
    ((1 : Matrix β β ℂ) ⊗ₖ (star (z : Matrix (Fin m) (Fin m) ℂ))ᵀ) * SB.X₁
  let M₂ : Matrix (Fin m × β) (Fin ℓ[B]) ℂ :=
    ((z : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) * SB.X₂
  have hcancel : ∀ q' l',
      (∑ a : Fin m, M₁ (j₁, a) (er.symm q') * M₂ (a, j₂) (el.symm l')) =
      ∑ a : Fin m, SB.X₁ (j₁, a) (er.symm q') * SB.X₂ (a, j₂) (el.symm l') := fun q' l' => by
    let A : Matrix (Fin 1) (Fin m) ℂ := fun _ β' => SB.X₁ (j₁, β') (er.symm q')
    let C : Matrix (Fin m) (Fin 1) ℂ := fun β' _ => SB.X₂ (β', j₂) (el.symm l')
    have h1 : ∀ a : Fin m, M₁ (j₁, a) (er.symm q') =
        (A * (z : Matrix (Fin m) (Fin m) ℂ)ᴴ) 0 a := fun a => by
      dsimp only [M₁]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
      simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, A] using
        Finset.sum_congr rfl fun x _ =>
          mul_comm ((starRingEnd ℂ) ((z : Matrix (Fin m) (Fin m) ℂ) a x))
            (SB.X₁ (j₁, x) (er.symm q'))
    have h2 : ∀ a : Fin m, M₂ (a, j₂) (el.symm l') =
        ((z : Matrix (Fin m) (Fin m) ℂ) * C) a 0 := fun a => by
      dsimp only [M₂]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, C]
    simp_rw [h1, h2]
    have hAC : ((A * (z : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
        ((z : Matrix (Fin m) (Fin m) ℂ) * C)) 0 0 = (A * C) 0 0 := by
      rw [Matrix.mul_unitary_adjoint_mul_cancel]
    rw [Matrix.mul_apply, Matrix.mul_apply] at hAC
    exact hAC
  have hX₁_app : ∀ a : Fin m,
      SV.X₁ (j₁, a) q = ∑ q' : Fin r[V], M₁ (j₁, a) (er.symm q') * W₁ q' q := fun a => by
    rw [hX₁, Matrix.mul_apply]; rfl
  have hX₂_app : ∀ a : Fin m,
      SV.X₂ (a, j₂) l = ∑ l' : Fin ℓ[V], M₂ (a, j₂) (el.symm l') * W₂ l' l := fun a => by
    rw [hX₂, Matrix.mul_apply]; rfl
  rw [SourceFactors.sourceV_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hX₁_app, hX₂_app, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, q']
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun l' _ => ?_
  have hrhs :
      (Matrix.reindex (Equiv.refl (β × β)) (Equiv.prodCongr er el) (SourceFactors.sourceV B SB))
          (j₁, j₂) (q', l') * (W₁ ⊗ₖ W₂) (q', l') (q, l) =
      (∑ a : Fin m, SB.X₁ (j₁, a) (er.symm q') * SB.X₂ (a, j₂) (el.symm l')) *
        (W₁ q' q * W₂ l' l) := rfl
  rw [hrhs, ← hcancel q' l', Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

end Helpers

/-! ### Composition with virtual unitary gauges -/

/-- Compose a `TwoSidedSourceFactorTransport` into a simple canonical-form-II tensor `B`
with a virtual unitary gauge `V = z B zᴴ` to obtain direct transport into `V`. -/
noncomputable def TwoSidedSourceFactorTransport.compVirtualUnitary
    {β : Type*} [Fintype β] [DecidableEq β] {D m : ℕ}
    {W : MPTensor (β × β) (Fin D)} {L R : Matrix (Fin D) (Fin D) ℂ}
    {F : TwoSidedSourceFactors W L R} {Q : Matrix (Fin D) (Fin D) ℂ}
    {B : MPTensor (β × β) (Fin m)} (hB : IsMPUCanonicalFormII B) (hSimpleB : IsMPUSimple B)
    (tr : TwoSidedSourceFactorTransport F Q (sourceFactors B hB.ρ hB.ρ_posDef))
    (z : Matrix.unitaryGroup (Fin m) ℂ)
    (hV : IsMPUCanonicalFormII
      (virtualSandwich (z : Matrix (Fin m) (Fin m) ℂ) B
        (star (z : Matrix (Fin m) (Fin m) ℂ))))
    (hSimpleV : IsMPUSimple
      (virtualSandwich (z : Matrix (Fin m) (Fin m) ℂ) B
        (star (z : Matrix (Fin m) (Fin m) ℂ)))) :
    TwoSidedSourceFactorTransport F Q
      (sourceFactors
        (virtualSandwich (z : Matrix (Fin m) (Fin m) ℂ) B
          (star (z : Matrix (Fin m) (Fin m) ℂ)))
        hV.ρ hV.ρ_posDef) := by
  let V := virtualSandwich (z : Matrix (Fin m) (Fin m) ℂ) B
      (star (z : Matrix (Fin m) (Fin m) ℂ))
  let SB := sourceFactors B hB.ρ hB.ρ_posDef
  let SV := sourceFactors V hV.ρ hV.ρ_posDef
  let erBV : Fin r[B] ≃ Fin r[V] :=
    (finCongr (source_rank_virtual_unitary_sandwich B z).1).symm
  let elBV : Fin ℓ[B] ≃ Fin ℓ[V] :=
    (finCongr (source_rank_virtual_unitary_sandwich B z).2).symm
  have hfactors := hB.exists_selected_source_factor_unitary_gauges hSimpleB z hV hSimpleV
  let W₁V : Matrix.unitaryGroup (Fin r[V]) ℂ := Classical.choose hfactors
  have hfactors₁ := Classical.choose_spec hfactors
  let W₂V : Matrix.unitaryGroup (Fin ℓ[V]) ℂ := Classical.choose hfactors₁
  have hSpec := Classical.choose_spec hfactors₁
  have hVX₁ : SV.X₁ = Matrix.reindex (Equiv.refl _) erBV
      (((1 : Matrix β β ℂ) ⊗ₖ (star (z : Matrix (Fin m) (Fin m) ℂ))ᵀ) * SB.X₁) *
      (W₁V : Matrix (Fin r[V]) (Fin r[V]) ℂ) := hSpec.1
  have hVY₁ : SV.Y₁ = star (W₁V : Matrix (Fin r[V]) (Fin r[V]) ℂ) *
      Matrix.reindex erBV (Equiv.refl _)
        (SB.Y₁ * ((z : Matrix (Fin m) (Fin m) ℂ)ᵀ ⊗ₖ (1 : Matrix β β ℂ))) := hSpec.2.1
  have hVX₂ : SV.X₂ = Matrix.reindex (Equiv.refl _) elBV
      (((z : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) * SB.X₂) *
      (W₂V : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) := hSpec.2.2.1
  have hVY₂ : SV.Y₂ = star (W₂V : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) *
      Matrix.reindex elBV (Equiv.refl _)
        (SB.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ star (z : Matrix (Fin m) (Fin m) ℂ))) := hSpec.2.2.2
  let W₁ : Matrix.unitaryGroup (Fin r[V]) ℂ := reindexUnitary erBV tr.W₁ * W₁V
  let W₂ : Matrix.unitaryGroup (Fin ℓ[V]) ℂ := reindexUnitary elBV tr.W₂ * W₂V
  let Lf : Matrix (Fin m) (Fin D) ℂ := (z : Matrix (Fin m) (Fin m) ℂ) * tr.Lf
  let Rt : Matrix (Fin D) (Fin m) ℂ := tr.Rt * (z : Matrix (Fin m) (Fin m) ℂ)ᴴ
  let er : Fin r[W] ≃ Fin r[V] := tr.er.trans erBV
  let el : Fin ℓ[W] ≃ Fin ℓ[V] := tr.el.trans elBV
  have hX₁ : Matrix.reindex (Equiv.refl _) er (((1 : Matrix β β ℂ) ⊗ₖ Rtᵀ) * F.X₁) =
      SV.X₁ * (W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ := by
    have hRtT : ((1 : Matrix β β ℂ) ⊗ₖ Rtᵀ) * F.X₁ =
        ((1 : Matrix β β ℂ) ⊗ₖ (star (z : Matrix (Fin m) (Fin m) ℂ))ᵀ) *
          (((1 : Matrix β β ℂ) ⊗ₖ tr.Rtᵀ) * F.X₁) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.star_eq_conjTranspose, ← Matrix.transpose_mul]
    have hstep : Matrix.reindex (Equiv.refl _) er (((1 : Matrix β β ℂ) ⊗ₖ Rtᵀ) * F.X₁) =
        Matrix.reindex (Equiv.refl _) erBV
          (((1 : Matrix β β ℂ) ⊗ₖ (star (z : Matrix (Fin m) (Fin m) ℂ))ᵀ) *
            Matrix.reindex (Equiv.refl _) tr.er (((1 : Matrix β β ℂ) ⊗ₖ tr.Rtᵀ) * F.X₁)) := by
      rw [hRtT]; ext ⟨i, c⟩ q
      simp [er, Matrix.reindex_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    have hSV₁ : Matrix.reindex (Equiv.refl _) erBV
        (((1 : Matrix β β ℂ) ⊗ₖ (star (z : Matrix (Fin m) (Fin m) ℂ))ᵀ) * SB.X₁) =
        SV.X₁ * (W₁V : Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ := by
      rw [hVX₁, Matrix.mul_assoc, unitaryGroup_mul_conjTranspose, Matrix.mul_one]
    rw [hstep, tr.X₁_eq, ← Matrix.mul_assoc, reindex_mul_right, hSV₁, Matrix.mul_assoc,
      ← Matrix.conjTranspose_reindex]
    simp [W₁, reindexUnitary, Matrix.conjTranspose_mul]
  have hY₁ : Matrix.reindex er (Equiv.refl _) (F.Y₁ * ((Lf * Q)ᵀ ⊗ₖ (1 : Matrix β β ℂ))) =
      (W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ) * SV.Y₁ := by
    have hLfT : F.Y₁ * ((Lf * Q)ᵀ ⊗ₖ (1 : Matrix β β ℂ)) =
        (F.Y₁ * ((tr.Lf * Q)ᵀ ⊗ₖ (1 : Matrix β β ℂ))) *
          ((z : Matrix (Fin m) (Fin m) ℂ)ᵀ ⊗ₖ (1 : Matrix β β ℂ)) := by
      rw [show Lf * Q = (z : Matrix (Fin m) (Fin m) ℂ) * (tr.Lf * Q) by
            simp only [Lf, Matrix.mul_assoc],
        Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hstep : Matrix.reindex er (Equiv.refl _) (F.Y₁ * ((Lf * Q)ᵀ ⊗ₖ (1 : Matrix β β ℂ))) =
        Matrix.reindex erBV (Equiv.refl _)
          (Matrix.reindex tr.er (Equiv.refl _) (F.Y₁ * ((tr.Lf * Q)ᵀ ⊗ₖ (1 : Matrix β β ℂ))) *
            ((z : Matrix (Fin m) (Fin m) ℂ)ᵀ ⊗ₖ (1 : Matrix β β ℂ))) := by
      rw [hLfT]; ext q ⟨c, j⟩
      simp [er, Matrix.reindex_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    have hSY₁ : Matrix.reindex erBV (Equiv.refl _)
        (SB.Y₁ * ((z : Matrix (Fin m) (Fin m) ℂ)ᵀ ⊗ₖ (1 : Matrix β β ℂ))) =
        (W₁V : Matrix (Fin r[V]) (Fin r[V]) ℂ) * SV.Y₁ := by
      rw [hVY₁, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp W₁V.2, Matrix.one_mul]
    rw [hstep, tr.Y₁_eq, Matrix.mul_assoc, reindex_mul_left, hSY₁, ← Matrix.mul_assoc]
    rfl
  have hX₂ : Matrix.reindex (Equiv.refl _) el (((Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂) =
      SV.X₂ * (W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ := by
    have hLfQ : ((Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂ =
        ((z : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) *
          (((tr.Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        show Lf * Q = (z : Matrix (Fin m) (Fin m) ℂ) * (tr.Lf * Q) by
          simp only [Lf, Matrix.mul_assoc]]
    have hstep : Matrix.reindex (Equiv.refl _) el (((Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂) =
        Matrix.reindex (Equiv.refl _) elBV
          (((z : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) *
            Matrix.reindex (Equiv.refl _) tr.el (((tr.Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂)) := by
      rw [hLfQ]; ext ⟨c, i⟩ l
      simp [el, Matrix.reindex_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    have hSV₂ : Matrix.reindex (Equiv.refl _) elBV
        (((z : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) * SB.X₂) =
        SV.X₂ * (W₂V : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ := by
      rw [hVX₂, Matrix.mul_assoc, unitaryGroup_mul_conjTranspose, Matrix.mul_one]
    rw [hstep, tr.X₂_eq, ← Matrix.mul_assoc, reindex_mul_right, hSV₂, Matrix.mul_assoc,
      ← Matrix.conjTranspose_reindex]
    simp [W₂, reindexUnitary, Matrix.conjTranspose_mul]
  have hY₂ : Matrix.reindex el (Equiv.refl _) (F.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ Rt)) =
      (W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) * SV.Y₂ := by
    have hRt : F.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ Rt) =
        (F.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ tr.Rt)) *
          ((1 : Matrix β β ℂ) ⊗ₖ star (z : Matrix (Fin m) (Fin m) ℂ)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.star_eq_conjTranspose]
    have hstep : Matrix.reindex el (Equiv.refl _) (F.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ Rt)) =
        Matrix.reindex elBV (Equiv.refl _)
          (Matrix.reindex tr.el (Equiv.refl _) (F.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ tr.Rt)) *
            ((1 : Matrix β β ℂ) ⊗ₖ star (z : Matrix (Fin m) (Fin m) ℂ))) := by
      rw [hRt]; ext l ⟨j, c⟩
      simp [el, Matrix.reindex_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
    have hSY₂ : Matrix.reindex elBV (Equiv.refl _)
        (SB.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ star (z : Matrix (Fin m) (Fin m) ℂ))) =
        (W₂V : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) * SV.Y₂ := by
      rw [hVY₂, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp W₂V.2, Matrix.one_mul]
    rw [hstep, tr.Y₂_eq, Matrix.mul_assoc, reindex_mul_left, hSY₂, ← Matrix.mul_assoc]
    rfl
  have huBV := SourceFactors.sourceU_eq_of_factor_gauges SB SV z erBV elBV W₁V W₂V hVY₁ hVY₂
  have hvBV := sourceV_eq_of_factor_gauges SB SV z erBV elBV W₁V W₂V hVX₁ hVX₂
  have hu : Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _) F.sourceU =
      ((W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ (W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)) *
        SourceFactors.sourceU V SV := by
    have huB_re : Matrix.reindex (Equiv.prodCongr elBV erBV) (Equiv.refl _)
        (SourceFactors.sourceU B SB) =
        ((W₂V : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ (W₁V : Matrix (Fin r[V]) (Fin r[V]) ℂ)) *
          SourceFactors.sourceU V SV := by
      rw [huBV, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.star_eq_conjTranspose,
        Matrix.star_eq_conjTranspose, unitaryGroup_mul_conjTranspose,
        unitaryGroup_mul_conjTranspose, Matrix.one_kronecker_one, Matrix.one_mul]
    have hstep : Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _) F.sourceU =
        Matrix.reindex (Equiv.prodCongr elBV erBV) (Equiv.refl _)
          (Matrix.reindex (Equiv.prodCongr tr.el tr.er) (Equiv.refl _) F.sourceU) := rfl
    rw [hstep, tr.sourceU_eq, reindex_kronecker_mul_left, huB_re, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul]
    rfl
  have hv : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) F.sourceV =
      SourceFactors.sourceV V SV *
        ((W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ ⊗ₖ (W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ) := by
    have hvB_re : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr erBV elBV)
        (SourceFactors.sourceV B SB) =
        SourceFactors.sourceV V SV *
          ((W₁V : Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ ⊗ₖ (W₂V : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ) := by
      rw [hvBV, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, unitaryGroup_mul_conjTranspose,
        unitaryGroup_mul_conjTranspose, Matrix.one_kronecker_one, Matrix.mul_one]
    have hstep : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) F.sourceV =
        Matrix.reindex (Equiv.refl _) (Equiv.prodCongr erBV elBV)
          (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr tr.er tr.el) F.sourceV) := rfl
    rw [hstep, tr.sourceV_eq, reindex_mul_kronecker_right, hvB_re, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_reindex, ← Matrix.conjTranspose_reindex]
    simp [W₁, W₂, reindexUnitary, Matrix.conjTranspose_mul]
  exact {
    Lf := Lf
    Rt := Rt
    er := er
    el := el
    W₁ := W₁
    W₂ := W₂
    tensor_eq := fun i j => by
      simp [virtualSandwich_apply, Matrix.star_eq_conjTranspose, Lf, Rt, tr.tensor_eq i j,
        Matrix.mul_assoc]
    X₁_eq := hX₁
    Y₁_eq := hY₁
    X₂_eq := hX₂
    Y₂_eq := hY₂
    sourceU_eq := hu
    sourceV_eq := hv
  }

/-! ### Stage 1 (raw to reduced CFII) and Stage 2 (transport to arbitrary CFII) -/

section CoreTransport

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

private theorem transport_to_reduced_cfii
    {β : Type*} [Fintype β] [DecidableEq β]
    {W : MPTensor (β × β) (Fin D)}
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (red : ReducedCFIIReduction W hL hR)
    (S₁ : SourceCutSVD (sourceCutM₁ W) r[W])
    (S₂ : SourceCutSVD (sourceCutM₂ W) ℓ[W])
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef) :
    Nonempty (TwoSidedSourceFactorTransport
      (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂) hR.supportProj
      (sourceFactors red.B red.hB.ρ red.hB.ρ_posDef)) := by
  let F := twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂
  let P := hL.supportProj
  let Q := hR.supportProj
  have hP : IsOrthogonalProjection P := hL.isOrthogonalProjection_supportProj
  have hQ : IsOrthogonalProjection Q := hR.isOrthogonalProjection_supportProj
  obtain ⟨hX₁P, hY₁Q, hX₂Q, hY₂P⟩ :=
    twoSidedSourceFactorsOf_support_absorb S₁ S₂ hG₁ hG₂ red.absorb_right red.absorb_left
  have hRtTρ : (red.Rtᵀ)ᴴ * red.hB.ρ * red.Rtᵀ = Pᵀ * Rᵀ * Pᵀ := by
    have h1 : (red.Rtᵀ)ᴴ * red.hB.ρ * red.Rtᵀ = (red.Rt * red.hB.ρ * red.Rtᴴ)ᵀ := by
      have hRtH : (red.Rtᴴ)ᵀ = (red.Rtᵀ)ᴴ := by
        ext i j; simp [Matrix.conjTranspose_apply]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, red.hB.ρ_isDiag.isSymm.eq, hRtH,
        Matrix.mul_assoc]
    rw [h1, ← red.P_R_P_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  let erB : Fin r[W] ≃ Fin r[red.B] := finCongr red.rightRank_eq.symm
  let elB : Fin ℓ[W] ≃ Fin ℓ[red.B] := finCongr red.leftRank_eq.symm
  let Xt₁ := Matrix.reindex (Equiv.refl _) erB (((1 : Matrix β β ℂ) ⊗ₖ red.Rtᵀ) * F.X₁)
  let Yt₁ := Matrix.reindex erB (Equiv.refl _) (F.Y₁ * ((red.Lf * Q)ᵀ ⊗ₖ (1 : Matrix β β ℂ)))
  let Xt₂ := Matrix.reindex (Equiv.refl _) elB (((red.Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂)
  let Yt₂ := Matrix.reindex elB (Equiv.refl _) (F.Y₂ * ((1 : Matrix β β ℂ) ⊗ₖ red.Rt))
  have hBQ : red.B = fun ij => (red.Lf * Q) * W ij * red.Rt := by
    funext ⟨i, j⟩
    rw [red.tensor_eq i j, Matrix.mul_assoc red.Lf Q, red.absorb_left]
  have hfacB₁ : Xt₁ * Yt₁ = sourceCutM₁ red.B := by
    change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) erB _ *
        Matrix.reindexLinearEquiv ℂ ℂ erB (Equiv.refl _) _ = sourceCutM₁ red.B
    rw [Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_refl_refl,
      hBQ, sourceCutM₁_rectangularSandwich, F.sourceCutM₁_eq]
    simp only [Matrix.mul_assoc]; rfl
  have hfacB₂ : Xt₂ * Yt₂ = sourceCutM₂ red.B := by
    change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) elB _ *
        Matrix.reindexLinearEquiv ℂ ℂ elB (Equiv.refl _) _ = sourceCutM₂ red.B
    rw [Matrix.reindexLinearEquiv_mul, Matrix.reindexLinearEquiv_refl_refl,
      hBQ, sourceCutM₂_rectangularSandwich, F.sourceCutM₂_eq]
    simp only [Matrix.mul_assoc]; rfl
  have hXt₁_iso : Xt₁ᴴ * sourceWeight (α := β) red.hB.ρ * Xt₁ = 1 := by
    have hinner :
        (((1 : Matrix β β ℂ) ⊗ₖ red.Rtᵀ) * F.X₁)ᴴ * sourceWeight (α := β) red.hB.ρ *
          (((1 : Matrix β β ℂ) ⊗ₖ red.Rtᵀ) * F.X₁) = 1 := by
      have hPth : (Pᵀ)ᴴ = Pᵀ := by
        ext i j; simpa [Matrix.conjTranspose_apply] using congrArg (fun M => M j i) hP.1.eq
      rw [sourceWeight, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one]
      calc
        F.X₁ᴴ * ((1 : Matrix β β ℂ) ⊗ₖ (red.Rtᵀ)ᴴ) * ((1 : Matrix β β ℂ) ⊗ₖ red.hB.ρ) *
            (((1 : Matrix β β ℂ) ⊗ₖ red.Rtᵀ) * F.X₁)
          = F.X₁ᴴ * ((1 : Matrix β β ℂ) ⊗ₖ ((red.Rtᵀ)ᴴ * red.hB.ρ * red.Rtᵀ)) * F.X₁ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc ((1 : Matrix β β ℂ) ⊗ₖ (red.Rtᵀ)ᴴ),
                ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                ← Matrix.mul_assoc ((1 : Matrix β β ℂ) ⊗ₖ ((red.Rtᵀ)ᴴ * red.hB.ρ)),
                ← Matrix.mul_kronecker_mul, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
        _ = (((1 : Matrix β β ℂ) ⊗ₖ Pᵀ) * F.X₁)ᴴ * sourceWeight (α := β) Rᵀ *
              (((1 : Matrix β β ℂ) ⊗ₖ Pᵀ) * F.X₁) := by
              rw [hRtTρ, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
                Matrix.conjTranspose_one, hPth, sourceWeight]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc ((1 : Matrix β β ℂ) ⊗ₖ Pᵀ),
                ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                ← Matrix.mul_assoc ((1 : Matrix β β ℂ) ⊗ₖ (Pᵀ * Rᵀ)),
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = F.X₁ᴴ * sourceWeight (α := β) Rᵀ * F.X₁ := by rw [hX₁P]
        _ = 1 := F.X₁_weighted_isometry
    rw [reindex_conjTranspose_mul_weighted, hinner]
    exact Matrix.reindexLinearEquiv_one ℂ ℂ erB
  have hXt₂_iso : Xt₂ᴴ * (1 : Matrix (Fin red.m × β) (Fin red.m × β) ℂ) * Xt₂ = 1 := by
    have hinner :
        (((red.Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂)ᴴ *
          (1 : Matrix (Fin red.m × β) (Fin red.m × β) ℂ) *
          (((red.Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂) = 1 := by
      rw [Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one]
      calc
        F.X₂ᴴ * ((red.Lf * Q)ᴴ ⊗ₖ (1 : Matrix β β ℂ)) *
            (((red.Lf * Q) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂)
          = F.X₂ᴴ * (((red.Lf * Q)ᴴ * (red.Lf * Q)) ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc ((red.Lf * Q)ᴴ ⊗ₖ (1 : Matrix β β ℂ)),
                ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = ((Q ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂)ᴴ * leftSourceWeight (α := β) L *
              ((Q ⊗ₖ (1 : Matrix β β ℂ)) * F.X₂) := by
              rw [← red.Q_L_Q_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
                Matrix.conjTranspose_one, hQ.1.eq, leftSourceWeight]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (Q ⊗ₖ (1 : Matrix β β ℂ)),
                ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                ← Matrix.mul_assoc ((Q * L) ⊗ₖ (1 : Matrix β β ℂ)),
                ← Matrix.mul_kronecker_mul, Matrix.one_mul]
              simp only [Matrix.mul_assoc]; rfl
        _ = F.X₂ᴴ * leftSourceWeight (α := β) L * F.X₂ := by rw [hX₂Q]
        _ = 1 := F.X₂_weighted_isometry
    rw [reindex_conjTranspose_mul_weighted, hinner]
    exact Matrix.reindexLinearEquiv_one ℂ ℂ elB
  let SB := sourceFactors red.B red.hB.ρ red.hB.ρ_posDef
  obtain ⟨W₁B, hXt₁_eq, hYt₁_eq⟩ := exists_unitary_of_weighted_factorization_eq
    (hfacB₁.trans SB.sourceCutM₁_eq) hXt₁_iso SB.X₁_weighted_isometry SB.Y₁_mul_Z₁
  obtain ⟨W₂B, hXt₂_eq, hYt₂_eq⟩ := exists_unitary_of_weighted_factorization_eq
    (hfacB₂.trans SB.sourceCutM₂_eq) hXt₂_iso
    (by rw [Matrix.mul_one]; exact SB.X₂_isometry) SB.Y₂_mul_Z₂
  have huB : Matrix.reindex (Equiv.prodCongr elB erB) (Equiv.refl _) F.sourceU =
      ((W₂B : Matrix (Fin ℓ[red.B]) (Fin ℓ[red.B]) ℂ) ⊗ₖ
        (W₁B : Matrix (Fin r[red.B]) (Fin r[red.B]) ℂ)) * SourceFactors.sourceU red.B SB := by
    ext ⟨l, q⟩ ⟨i₁, i₂⟩
    have hcancel := contract_Y_cancel_reducedProjection P Q red.Lf red.Rt red.Rt_Lf_Q_eq
      F.Y₁ F.Y₂ hY₁Q hY₂P (elB.symm l) (erB.symm q) i₁ i₂
    calc
      Matrix.reindex (Equiv.prodCongr elB erB) (Equiv.refl _) F.sourceU (l, q) (i₁, i₂)
        = ∑ d : Fin D, F.Y₂ (elB.symm l) (i₁, d) * F.Y₁ (erB.symm q) (d, i₂) := rfl
      _ = ∑ c : Fin red.m, Yt₂ l (i₁, c) * Yt₁ q (c, i₂) := hcancel.symm
      _ = ∑ c : Fin red.m, ((W₂B : Matrix (Fin ℓ[red.B]) (Fin ℓ[red.B]) ℂ) * SB.Y₂) l (i₁, c) *
            ((W₁B : Matrix (Fin r[red.B]) (Fin r[red.B]) ℂ) * SB.Y₁) q (c, i₂) := by
            rw [hYt₂_eq, hYt₁_eq]
      _ = (((W₂B : Matrix (Fin ℓ[red.B]) (Fin ℓ[red.B]) ℂ) ⊗ₖ
            (W₁B : Matrix (Fin r[red.B]) (Fin r[red.B]) ℂ)) *
            SourceFactors.sourceU red.B SB) (l, q) (i₁, i₂) := by
            simp only [SourceFactors.sourceU_apply, Matrix.mul_apply, Fintype.sum_prod_type,
              Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
            conv_lhs =>
              rw [Finset.sum_comm]
              enter [2, q']
              rw [Finset.sum_comm]
            conv_lhs => rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
  have hvB : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr erB elB) F.sourceV =
      SourceFactors.sourceV red.B SB *
        ((W₁B : Matrix (Fin r[red.B]) (Fin r[red.B]) ℂ)ᴴ ⊗ₖ
          (W₂B : Matrix (Fin ℓ[red.B]) (Fin ℓ[red.B]) ℂ)ᴴ) := by
    ext ⟨j₁, j₂⟩ ⟨q, l⟩
    have hcancel := contract_X_cancel_reducedProjection P Q red.Lf red.Rt red.Rt_Lf_Q_eq
      F.X₁ F.X₂ hX₁P hX₂Q j₁ j₂ (erB.symm q) (elB.symm l)
    calc
      Matrix.reindex (Equiv.refl _) (Equiv.prodCongr erB elB) F.sourceV (j₁, j₂) (q, l)
        = ∑ d : Fin D, F.X₁ (j₁, d) (erB.symm q) * F.X₂ (d, j₂) (elB.symm l) := rfl
      _ = ∑ c : Fin red.m, Xt₁ (j₁, c) q * Xt₂ (c, j₂) l := hcancel.symm
      _ = ∑ c : Fin red.m, (SB.X₁ * (W₁B : Matrix (Fin r[red.B]) (Fin r[red.B]) ℂ)ᴴ) (j₁, c) q *
            (SB.X₂ * (W₂B : Matrix (Fin ℓ[red.B]) (Fin ℓ[red.B]) ℂ)ᴴ) (c, j₂) l := by
            rw [hXt₁_eq, hXt₂_eq]
      _ = (SourceFactors.sourceV red.B SB *
            ((W₁B : Matrix (Fin r[red.B]) (Fin r[red.B]) ℂ)ᴴ ⊗ₖ
              (W₂B : Matrix (Fin ℓ[red.B]) (Fin ℓ[red.B]) ℂ)ᴴ)) (j₁, j₂) (q, l) := by
            simp only [SourceFactors.sourceV_apply, Matrix.mul_apply, Fintype.sum_prod_type,
              Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
            conv_lhs =>
              rw [Finset.sum_comm]
              enter [2, l']
              rw [Finset.sum_comm]
            conv_lhs => rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
  exact ⟨⟨red.Lf, red.Rt, erB, elB, W₁B, W₂B, red.tensor_eq, hXt₁_eq, hYt₁_eq, hXt₂_eq,
    hYt₂_eq, huB, hvB⟩⟩

private theorem transport_of_eq_virtualSandwich
    {β : Type*} [Fintype β] [DecidableEq β] {D m : ℕ}
    {W : MPTensor (β × β) (Fin D)} {L R Q : Matrix (Fin D) (Fin D) ℂ}
    {F : TwoSidedSourceFactors W L R}
    {B V : MPTensor (β × β) (Fin m)} (hB : IsMPUCanonicalFormII B) (hSimpleB : IsMPUSimple B)
    (tr : TwoSidedSourceFactorTransport F Q (sourceFactors B hB.ρ hB.ρ_posDef))
    (z : Matrix.unitaryGroup (Fin m) ℂ)
    (hV : IsMPUCanonicalFormII V) (hSimpleV : IsMPUSimple V)
    {ρ : Matrix (Fin m) (Fin m) ℂ} (hρ : ρ.PosDef) (hVρ : hV.ρ = ρ)
    (hEq : V = virtualSandwich (z : Matrix (Fin m) (Fin m) ℂ) B
      (star (z : Matrix (Fin m) (Fin m) ℂ))) :
    Nonempty (TwoSidedSourceFactorTransport F Q (sourceFactors V ρ hρ)) := by
  subst hVρ
  subst hEq
  exact ⟨tr.compVirtualUnitary hB hSimpleB z hV hSimpleV⟩

private theorem core_twoSided_raw_sourceFactor_transport [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {k : ℕ} (hk : D * D ≤ k)
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.transferMap (normalizedFlattening (U.blockOp k)) X =
      Matrix.trace (L * X) • R)
    (hrStab : r[virtualSandwich L (U.blockOp k) R] = r[U.blockOp k])
    (hℓStab : ℓ[virtualSandwich L (U.blockOp k) R] = ℓ[U.blockOp k])
    (S₁ : SourceCutSVD (sourceCutM₁ (U.blockOp k)) r[U.blockOp k])
    (S₂ : SourceCutSVD (sourceCutM₂ (U.blockOp k)) ℓ[U.blockOp k])
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef)
    {E : ℕ} {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hmpo : ∀ N, 0 < N → mpo V N = mpo U N) :
    Nonempty (TwoSidedSourceFactorTransport
      (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂) hR.supportProj
      (sourceFactors (V.blockOp k) hV.ρ hV.ρ_posDef)) := by
  have : NeZero D := hU.neZero_bond
  have : NeZero E := hV.isMPU.neZero_bond
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.mul_pos (NeZero.pos D) (NeZero.pos D)) hk
  obtain ⟨red⟩ := hU.exists_reducedCFIIReduction_of_trace_pair hk hL hR hT hrStab hℓStab
  obtain ⟨trB⟩ := transport_to_reduced_cfii hL hR red S₁ S₂ hG₁ hG₂
  let hVk : IsMPUCanonicalFormII (V.blockOp k) := hV.blockOp k hk0
  have hEle : E ≤ D := hV.bondDim_le_of_mpo_eq hU hmpo
  have hSimpleVk : IsMPUSimple (V.blockOp k) :=
    hV.isMPU.blockOp_isMPUSimple_of_sq_le ((Nat.mul_le_mul hEle hEle).trans hk)
  have hmpoBV : ∀ N, 1 < N → mpo red.B N = mpo (V.blockOp k) N := fun N hN => by
    rw [red.mpo_eq N (by omega), mpo_blockOp, mpo_blockOp,
      hmpo (N * k) (Nat.mul_pos (by omega) hk0)]
  obtain ⟨hdim, z, hz⟩ := red.hB.exists_unitary_virtual_gauge_of_mpo_eq hVk hmpoBV
  rcases red with ⟨m, B, hB, Lf, Rt, isSimple, tensor_eq, absorb_right, absorb_left, mpo_eq,
    rightRank_eq, leftRank_eq, P_R_P_eq, Q_L_Q_eq, Rt_Lf_Q_eq⟩
  dsimp only at hdim z hz trB
  subst hdim
  have hVeq : V.blockOp k = virtualSandwich (z : Matrix (Fin m) (Fin m) ℂ) B
      (star (z : Matrix (Fin m) (Fin m) ℂ)) := by
    funext ⟨i, j⟩
    simpa [virtualSandwich_apply, Matrix.star_eq_conjTranspose] using hz i j
  exact transport_of_eq_virtualSandwich hB isSimple trB z hVk hSimpleVk hV.ρ_posDef rfl hVeq

/-- **Unconditional two-sided raw blocked source-factor and gate transport ($k \ge 3 D^2$).**
Let `U` be an arbitrary (possibly nonminimal) MPU of physical dimension $d > 0$ and bond
dimension $D \ge 1$, and let `V` be any canonical-form-II representative of `U` (of
possibly unequal bond dimension $E \le D$).  For every $k \ge 3 D^2$, every PSD trace
pair `(L, R)` for `normalizedFlattening (U.blockOp k)`, and every choice of compact SVDs
of the raw blocked source cuts, all four two-sided $(L, R)$-weighted raw source factors
and both raw gates transport unitarily onto the selected canonical-form-II factors and
gates of `V.blockOp k`.

Source: arXiv:1703.09188, Section III--IV; resolves the remaining open item in
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem IsMPU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_of_three_sq_le
    [Nonempty α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {k : ℕ} (hk : 3 * D * D ≤ k)
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.transferMap (normalizedFlattening (U.blockOp k)) X =
      Matrix.trace (L * X) • R)
    (S₁ : SourceCutSVD (sourceCutM₁ (U.blockOp k)) r[U.blockOp k])
    (S₂ : SourceCutSVD (sourceCutM₂ (U.blockOp k)) ℓ[U.blockOp k])
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef)
    {E : ℕ} {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hmpo : ∀ N, 0 < N → mpo V N = mpo U N) :
    Nonempty (TwoSidedSourceFactorTransport
      (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂) hR.supportProj
      (sourceFactors (V.blockOp k) hV.ρ hV.ρ_posDef)) := by
  obtain ⟨hr, hℓ⟩ := hU.sandwiched_sourceRanks_blockOp_eq_raw_of_three_sq_le hk hT
  exact core_twoSided_raw_sourceFactor_transport hU (by nlinarith) hL hR hT hr hℓ
    S₁ S₂ hG₁ hG₂ hV hmpo

/-- **Unconditional two-sided raw blocked source-factor and gate transport at $k = D^4$.**
Holds for every bond dimension $D \ge 1$ (including $D = 1$). -/
theorem IsMPU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_pow_four
    [Nonempty α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.transferMap (normalizedFlattening (U.blockOp (D ^ 4))) X =
      Matrix.trace (L * X) • R)
    (S₁ : SourceCutSVD (sourceCutM₁ (U.blockOp (D ^ 4))) r[U.blockOp (D ^ 4)])
    (S₂ : SourceCutSVD (sourceCutM₂ (U.blockOp (D ^ 4))) ℓ[U.blockOp (D ^ 4)])
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef)
    {E : ℕ} {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hmpo : ∀ N, 0 < N → mpo V N = mpo U N) :
    Nonempty (TwoSidedSourceFactorTransport
      (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂) hR.supportProj
      (sourceFactors (V.blockOp (D ^ 4)) hV.ρ hV.ρ_posDef)) := by
  have : NeZero D := hU.neZero_bond
  have hDsq : D * D ≤ D ^ 4 := by
    rw [show D ^ 4 = (D * D) * (D * D) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos D) (NeZero.pos D))
  obtain ⟨hr, hℓ⟩ := hU.sandwiched_sourceRanks_blockOp_eq_raw_pow_four hT
  exact core_twoSided_raw_sourceFactor_transport hU hDsq hL hR hT hr hℓ
    S₁ S₂ hG₁ hG₂ hV hmpo

end CoreTransport

end MPOTensor
