/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import TNLean.MPS.Operator.Product.OperatorProduct
import TNLean.MPS.MPDO.Vertical.MatchedSectors

/-!
# Renormalization channels from fusion isometries

Let `M_γ` be matrix product operator tensors with a common physical alphabet whose products
decompose exactly,

`∑_j M_α^{hj} ⊗ M_β^{jk} = ∑_γ ∑_x w_x V_x M_γ^{hk} V_x†`,

with positive weights `w_x` and isometries `V_x` of pairwise orthogonal ranges. Then

* the periodic operators obey `O_L(M_α) O_L(M_β) = ∑_γ (∑_x w_x^L) O_L(M_γ)`;
* for positive weights `μ_γ` with `∑_{α,β} ∑_x μ_α μ_β w_x = μ_γ`, the tensor whose vertical
  tensor is `⨁_γ μ_γ M_γ` is a renormalization fixed point: trace-preserving completely positive
  maps exchange its one-site and two-site physical operators.

This is the implication (iii) ⟹ (i) of arXiv:1606.00608, Theorem 4.14, lines 972--993 and
2065--2085. Neither the canonical form, nor the normality of the `M_γ`, nor the positivity of the
operators is used, so the fixed-point property may be established first and positivity deduced from
it (`MPOTensor.IsRFPViaTS.isMPDO_of_mpo_one_posSemidef`).

## Main definitions

* `MPOTensor.FusionIsometries`: the exact decomposition above.
* `MPOTensor.ofVerticalSum`: the tensor with vertical tensor `⨁_γ μ_γ M_γ`.

## Main results

* `MPOTensor.FusionIsometries.mpo_mul_mpo`: the product of the periodic operators.
* `MPOTensor.FusionIsometries.isRFPViaTS`: the renormalization fixed point.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Theorem 4.14, lines 972--993,
  and Appendix C.4, lines 2065--2085
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker

/-- **Channels between two weighted sums of the same blocks.** Let `V γ` be isometries with
pairwise orthogonal ranges, and let `W p`, for `p = (γ, r)`, be another such family with the same
blocks. If the weights `b (γ, r)` add up to `a γ > 0`, then channels exchange
`∑ γ, a γ • V γ * X γ * (V γ)ᴴ` and `∑ p, b p • W p * X p.1 * (W p)ᴴ`.

Source: arXiv:1606.00608, Appendix C.4, lines 2065--2085. -/
theorem Matrix.exists_isChannel_exchange {α β Λ : Type*} [Fintype α] [Fintype β] [Fintype Λ]
    {P : Λ → Type*} [∀ γ, Fintype (P γ)] [∀ γ, DecidableEq (P γ)]
    {R : Λ → Type*} [∀ γ, Fintype (R γ)] (hαβ : Nonempty α ↔ Nonempty β)
    (V : ∀ γ, Matrix α (P γ) ℂ) (hV : ∀ γ, (V γ)ᴴ * V γ = 1)
    (hVV : ∀ γ δ, γ ≠ δ → (V γ)ᴴ * V δ = 0)
    (W : ∀ p : Σ γ, R γ, Matrix β (P p.1) ℂ) (hW : ∀ p, (W p)ᴴ * W p = 1)
    (hWW : ∀ p q, p ≠ q → (W p)ᴴ * W q = 0)
    (a : Λ → ℝ) (ha : ∀ γ, 0 < a γ) (b : (Σ γ, R γ) → ℝ) (hb : ∀ p, 0 < b p)
    (hab : ∀ γ, ∑ r, b ⟨γ, r⟩ = a γ) :
    ∃ (S : Matrix β β ℂ →ₗ[ℂ] Matrix α α ℂ) (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ),
      IsChannel S ∧ IsChannel T ∧ ∀ X : ∀ γ, Matrix (P γ) (P γ) ℂ,
        S (∑ p, (b p : ℂ) • (W p * X p.1 * (W p)ᴴ)) = ∑ γ, (a γ : ℂ) • (V γ * X γ * (V γ)ᴴ) ∧
        T (∑ γ, (a γ : ℂ) • (V γ * X γ * (V γ)ᴴ)) = ∑ p, (b p : ℂ) • (W p * X p.1 * (W p)ᴴ) := by
  classical
  have habC : ∀ γ, ∑ r, (b ⟨γ, r⟩ : ℂ) = a γ := fun γ ↦ by rw [← hab γ]; push_cast; rfl
  obtain ⟨S, hS, hSW⟩ := Matrix.exists_isChannel_of_orthogonal_isometries hαβ.2 W hW hWW
    (fun p ↦ singleKrausMap (V p.1)) fun p ↦ ⟨singleKrausMap_isCPMap _, fun X ↦ by
      rw [singleKrausMap_apply, Matrix.trace_mul_cycle, hV, Matrix.one_mul]⟩
  let T₀ : ∀ γ, Matrix (P γ) (P γ) ℂ →ₗ[ℂ] Matrix β β ℂ := fun γ ↦
    ∑ r, ((b ⟨γ, r⟩ / a γ : ℝ) : ℂ) • singleKrausMap (W ⟨γ, r⟩)
  have hT₀ : ∀ γ X, T₀ γ X = ∑ r, ((b ⟨γ, r⟩ / a γ : ℝ) : ℂ) •
      (W ⟨γ, r⟩ * X * (W ⟨γ, r⟩)ᴴ) := fun γ X ↦ by
    let K : R γ → Matrix (P γ) (P γ) ℂ →ₗ[ℂ] Matrix β β ℂ := fun r ↦
      ((b ⟨γ, r⟩ / a γ : ℝ) : ℂ) • singleKrausMap (W ⟨γ, r⟩)
    exact LinearMap.sum_apply Finset.univ K X
  obtain ⟨T, hT, hTV⟩ := Matrix.exists_isChannel_of_orthogonal_isometries hαβ.1 V hV hVV T₀
    fun γ ↦ by
      refine ⟨Finset.sum_induction _ IsCPMap (fun _ _ ↦ IsCPMap.add) isCPMap_zero fun r _ ↦
        (singleKrausMap_isCPMap _).smul_nonneg (div_nonneg (hb _).le (ha γ).le), fun X ↦ ?_⟩
      have hγ : (a γ : ℂ) ≠ 0 := by exact_mod_cast (ha γ).ne'
      simp only [hT₀, Matrix.trace_sum, Matrix.trace_smul]
      simp only [fun r ↦ Matrix.trace_mul_cycle (W ⟨γ, r⟩) X (W ⟨γ, r⟩)ᴴ, hW, Matrix.one_mul,
        smul_eq_mul, ← Finset.sum_mul]
      push_cast
      rw [← Finset.sum_div, habC, div_self hγ, one_mul]
  refine ⟨S, T, hS, hT, fun X ↦ ⟨?_, ?_⟩⟩
  · have h := hSW fun p ↦ (b p : ℂ) • X p.1
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, singleKrausMap_apply] at h
    rw [h, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun γ _ ↦ by
      exact (Finset.sum_smul (f := fun r ↦ (b ⟨γ, r⟩ : ℂ))
        (x := V γ * X γ * (V γ)ᴴ)).symm.trans (by rw [habC])
  · have h := hTV fun γ ↦ (a γ : ℂ) • X γ
    simp only [Matrix.mul_smul, Matrix.smul_mul, hT₀] at h
    rw [h, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hγ : (a γ : ℂ) ≠ 0 := by exact_mod_cast (ha γ).ne'
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul]
    push_cast
    rw [div_mul_cancel₀ _ hγ]

namespace MPOTensor

variable {Λ H : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype H]
  {P : Λ → Type*} [∀ γ, Fintype (P γ)] [∀ γ, DecidableEq (P γ)]

/-- **An exact weighted fusion decomposition.** For the operator tensors `M γ`, each
`x : C α β γ` carries a positive weight and an isometry `P γ → P α × P β`; the isometries of a pair
`(α, β)` have pairwise orthogonal ranges, and the stacked letters of `M α` and `M β` are the
weighted sum of the conjugated letters of the `M γ`.

Source: arXiv:1606.00608, Theorem 4.14(iii), lines 986--993; the isometries are the adjoints of the
rows of the map `U_{α,β}`, and the weights are the diagonal entries of `χ_{α,β,γ}`. -/
structure FusionIsometries (M : ∀ γ, MPTensor (H × H) (P γ)) (C : Λ → Λ → Λ → Type*)
    [∀ α β γ, Fintype (C α β γ)] where
  /-- The weight of a fusion channel. -/
  weight : ∀ {α β γ}, C α β γ → ℝ
  weight_pos : ∀ {α β γ} (x : C α β γ), 0 < weight x
  /-- The isometry of a fusion channel. -/
  iso : ∀ {α β γ}, C α β γ → Matrix (P α × P β) (P γ) ℂ
  iso_conjTranspose_mul_self : ∀ {α β γ} (x : C α β γ), (iso x)ᴴ * iso x = 1
  iso_conjTranspose_mul_of_ne : ∀ {α β} (p q : Σ γ, C α β γ), p ≠ q → (iso p.2)ᴴ * iso q.2 = 0
  sum_kronecker : ∀ α β h k, ∑ j, M α (h, j) ⊗ₖ M β (j, k) =
    ∑ γ, ∑ x : C α β γ, (weight x : ℂ) • (iso x * M γ (h, k) * (iso x)ᴴ)

namespace FusionIsometries

variable {M : ∀ γ, MPTensor (H × H) (P γ)} {C : Λ → Λ → Λ → Type*}
  [∀ α β γ, Fintype (C α β γ)]

/-- Relabelling the bond spaces of the tensors relabels the fusion isometries. -/
def reindex {Q : Λ → Type*} [∀ γ, Fintype (Q γ)] [∀ γ, DecidableEq (Q γ)]
    (F : FusionIsometries M C) (e : ∀ γ, Q γ ≃ P γ) :
    FusionIsometries (fun γ v ↦ (M γ v).submatrix (e γ) (e γ)) C where
  weight := F.weight
  weight_pos := F.weight_pos
  iso {α β γ} x := (F.iso x).submatrix ((e α).prodCongr (e β)) (e γ)
  iso_conjTranspose_mul_self x := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, F.iso_conjTranspose_mul_self,
      Matrix.submatrix_one_equiv]
  iso_conjTranspose_mul_of_ne p q hpq := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      F.iso_conjTranspose_mul_of_ne p q hpq]
    rfl
  sum_kronecker α β h k := by
    have h' := congrArg (Matrix.submatrix · ((e α).prodCongr (e β)) ((e α).prodCongr (e β)))
      (F.sum_kronecker α β h k)
    refine Eq.trans ?_ (h'.trans ?_)
    · ext
      simp [Matrix.sum_apply]
    · ext i j
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

omit [DecidableEq Λ] in
/-- The weighted sum over the fusion channels of a pair, as one sum over pairs `(γ, x)`. -/
theorem sum_kronecker_sigma (F : FusionIsometries M C) (α β : Λ) (h k : H) :
    ∑ j, M α (h, j) ⊗ₖ M β (j, k) =
      ∑ p : Σ γ, C α β γ, (F.weight p.2 : ℂ) • (F.iso p.2 * M p.1 (h, k) * (F.iso p.2)ᴴ) := by
  rw [F.sum_kronecker, Fintype.sum_sigma]

omit [Fintype H] in
/-- Products of positive length of weighted sums over orthogonal isometries are computed on each
range separately. -/
private theorem listProd_sum {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (V : ∀ i, Matrix n (m i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) (hVV : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0) (w : ι → ℂ)
    {L : ℕ} (X : ∀ i, Fin (L + 1) → Matrix (m i) (m i) ℂ) :
    (List.ofFn fun l ↦ ∑ i, w i • (V i * X i l * (V i)ᴴ)).prod =
      ∑ i, w i ^ (L + 1) • (V i * (List.ofFn (X i)).prod * (V i)ᴴ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun i l ↦ X i l.succ, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_sum, Fintype.sum_eq_single i fun j hj ↦ ?_]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ', List.ofFn_succ (f := X i),
        List.prod_cons]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V i)ᴴ (V i), hV, Matrix.one_mul]
    · rw [Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (V i)ᴴ (V j), hVV i j hj.symm]
      simp

omit [DecidableEq Λ] in
/-- **The product of the periodic operators.** The operators of tensors with an exact fusion
decomposition satisfy `O_L(M_α) O_L(M_β) = ∑_γ (∑_x w_x^L) O_L(M_γ)` at every positive length.

Source: arXiv:1606.00608, Theorem 4.14, (iii) ⟹ (ii), lines 976--993 and 2020--2029. -/
theorem mpo_mul_mpo {D : Λ → ℕ} {M : ∀ γ, MPTensor (H × H) (Fin (D γ))}
    (F : FusionIsometries M C) {L : ℕ} (hL : 0 < L) (α β : Λ) :
    mpo (M α) L * mpo (M β) L = ∑ γ, (∑ x : C α β γ, (F.weight x : ℂ) ^ L) • mpo (M γ) L := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hL.ne'
  rw [← mpo_mulTensor]
  ext σ τ
  let X : ∀ p : Σ γ, C α β γ, Fin (n + 1) → Matrix (Fin (D p.1)) (Fin (D p.1)) ℂ :=
    fun p l ↦ M p.1 (σ l, τ l)
  have hprod : (List.ofFn fun l ↦ mulTensor (M α) (M β) (σ l, τ l)).prod =
      (List.ofFn fun l ↦ ∑ j, M α (σ l, j) ⊗ₖ M β (j, τ l)).prod.submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
    have h := map_list_prod (Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := D α) (n := D β)))
      (List.ofFn fun l ↦ ∑ j, M α (σ l, j) ⊗ₖ M β (j, τ l))
    rw [List.map_ofFn] at h
    exact h.symm
  rw [mpo_apply, mpoMatrixEntry, evalWord_ofFn, hprod, Matrix.trace_submatrix_equiv]
  simp only [F.sum_kronecker_sigma]
  rw [listProd_sum (fun p : Σ γ, C α β γ ↦ F.iso p.2)
    (fun p ↦ F.iso_conjTranspose_mul_self p.2) F.iso_conjTranspose_mul_of_ne
    (fun p ↦ (F.weight p.2 : ℂ)) X, Matrix.trace_sum, Fintype.sum_sigma]
  simp only [Matrix.sum_apply, Matrix.smul_apply, mpo_apply, mpoMatrixEntry, evalWord_ofFn,
    smul_eq_mul, Finset.sum_mul, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.trace_mul_cycle, F.iso_conjTranspose_mul_self, Matrix.one_mul]

end FusionIsometries

/-! ### The tensor with a given vertical tensor -/

/-- The operator tensor on the direct sum of the spaces `P γ`, enumerated by `s`, whose vertical
tensor is `⨁_γ μ_γ M_γ`; the horizontal bond space is the alphabet `H` of the `M_γ`, enumerated
by `e`.

Source: arXiv:1606.00608, Proposition 4.13, lines 941--960, with one-dimensional multiplicity
spaces. -/
noncomputable def ofVerticalSum (M : ∀ γ, MPTensor (H × H) (P γ)) (μ : Λ → ℝ) {D : ℕ}
    {α : Type*} (s : α ≃ Σ γ, P γ) (e : Fin D ≃ H) : MPTensor (α × α) (Fin D) :=
  fun p ↦ Matrix.of fun i j ↦
    Matrix.blockDiagonal' (fun γ ↦ (μ γ : ℂ) • M γ (e i, e j)) (s p.1) (s p.2)

omit [Fintype Λ] [∀ γ, Fintype (P γ)] [∀ γ, DecidableEq (P γ)] in
/-- The one-site operator of the tensor with vertical tensor `⨁_γ μ_γ M_γ`. -/
theorem mpo_ofVerticalSum_one (M : ∀ γ, MPTensor (H × H) (P γ)) (μ : Λ → ℝ) {D : ℕ} {α : Type*}
    (s : α ≃ Σ γ, P γ) (e : Fin D ≃ H) :
    mpo (ofVerticalSum M μ s e) 1 =
      (Matrix.blockDiagonal' fun γ ↦ (μ γ : ℂ) • ∑ h, M γ (h, h)).submatrix
        ((Equiv.funUnique (Fin 1) α).trans s) ((Equiv.funUnique (Fin 1) α).trans s) := by
  have hsum : (Matrix.blockDiagonal' fun γ ↦ (μ γ : ℂ) • ∑ h, M γ (h, h)) =
      ∑ i, Matrix.blockDiagonal' fun γ ↦ (μ γ : ℂ) • M γ (e i, e i) := by
    rw [e.sum_comp fun h ↦ Matrix.blockDiagonal' fun γ ↦ (μ γ : ℂ) • M γ (h, h)]
    ext ⟨γ, p⟩ ⟨δ, q⟩
    rw [Matrix.sum_apply]
    by_cases h : γ = δ
    · subst h
      simp [Matrix.blockDiagonal'_apply_eq, Matrix.sum_apply, Finset.mul_sum]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ h]
  rw [hsum]
  ext σ τ
  simp [mpoMatrixEntry, Matrix.trace, ofVerticalSum, Matrix.sum_apply]

omit [Fintype Λ] [∀ γ, Fintype (P γ)] [∀ γ, DecidableEq (P γ)] in
/-- The one-site operator is positive semidefinite if those of the summands are. -/
theorem mpo_ofVerticalSum_one_posSemidef [Finite Λ] [∀ γ, Finite (P γ)]
    {M : ∀ γ, MPTensor (H × H) (P γ)} {μ : Λ → ℝ}
    (hμ : ∀ γ, 0 ≤ μ γ) (hM : ∀ γ, (∑ h, M γ (h, h)).PosSemidef) {D : ℕ} {α : Type*}
    (s : α ≃ Σ γ, P γ) (e : Fin D ≃ H) : (mpo (ofVerticalSum M μ s e) 1).PosSemidef := by
  have := Fintype.ofFinite Λ
  have := fun γ ↦ Fintype.ofFinite (P γ)
  rw [mpo_ofVerticalSum_one]
  exact (Matrix.PosSemidef.blockDiagonal' _ fun γ ↦
    (hM γ).smul (by exact_mod_cast hμ γ)).submatrix _

omit [∀ γ, DecidableEq (P γ)] in
/-- The trace of the one-site operator. -/
theorem trace_mpo_ofVerticalSum_one (M : ∀ γ, MPTensor (H × H) (P γ)) (μ : Λ → ℝ) {D : ℕ}
    {α : Type*} [Fintype α] (s : α ≃ Σ γ, P γ) (e : Fin D ≃ H) :
    (mpo (ofVerticalSum M μ s e) 1).trace = ∑ γ, (μ γ : ℂ) * (∑ h, M γ (h, h)).trace := by
  rw [mpo_ofVerticalSum_one, Matrix.trace_submatrix_equiv, Matrix.trace_blockDiagonal']
  simp only [Matrix.trace_smul, smul_eq_mul]

namespace FusionIsometries

variable {M : ∀ γ, MPTensor (H × H) (P γ)} {C : Λ → Λ → Λ → Type*}
  [∀ α β γ, Fintype (C α β γ)]

/-- The coordinate inclusion of a summand. -/
private def incl {α : Type*} (s : α ≃ Σ γ, P γ) (γ : Λ) : Matrix α (P γ) ℂ :=
  (Matrix.of fun (t : Σ γ, P γ) p ↦ if t = ⟨γ, p⟩ then 1 else 0).submatrix s (Equiv.refl _)

omit [Fintype Λ] [∀ γ, Fintype (P γ)] in
private theorem incl_conjTranspose_mul_self [Finite Λ] [∀ γ, Finite (P γ)] {α : Type*} [Fintype α]
    (s : α ≃ Σ γ, P γ) (γ : Λ) : (incl s γ)ᴴ * incl s γ = 1 := by
  have := Fintype.ofFinite Λ
  have := fun γ ↦ Fintype.ofFinite (P γ)
  rw [incl, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  ext p q
  simp [Matrix.mul_apply, Matrix.one_apply, apply_ite, eq_comm]

omit [Fintype Λ] [∀ γ, Fintype (P γ)] in
private theorem incl_conjTranspose_mul_of_ne [Finite Λ] [∀ γ, Finite (P γ)] {α : Type*} [Fintype α]
    (s : α ≃ Σ γ, P γ) {γ δ : Λ} (h : γ ≠ δ) : (incl s γ)ᴴ * incl s δ = 0 := by
  have := Fintype.ofFinite Λ
  have := fun γ ↦ Fintype.ofFinite (P γ)
  rw [incl, incl, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  ext p q
  simp [Matrix.mul_apply, apply_ite, h.symm]

private theorem sum_incl {α : Type*} (s : α ≃ Σ γ, P γ) (X : ∀ γ, Matrix (P γ) (P γ) ℂ) :
    ∑ γ, incl s γ * X γ * (incl s γ)ᴴ = (Matrix.blockDiagonal' X).submatrix s s := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  generalize ha : s a = u
  generalize hb : s b = v
  obtain ⟨α, p⟩ := u
  obtain ⟨β, q⟩ := v
  rw [Fintype.sum_eq_single α fun γ hγ ↦ by
    simp [incl, Matrix.mul_apply, ha, hγ.symm]]
  by_cases h : α = β
  · subst h
    simp [incl, Matrix.mul_apply, apply_ite, Matrix.blockDiagonal'_apply_eq, ha, hb]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [incl, Matrix.mul_apply, hb, Ne.symm h]

/-- **Fusion isometries give a renormalization fixed point.** If the positive weights `μ` satisfy
`∑_{α,β} ∑_x μ_α μ_β w_x = μ_γ`, then trace-preserving completely positive maps exchange the
one-site and two-site physical operators of the tensor with vertical tensor `⨁_γ μ_γ M_γ`.

Source: arXiv:1606.00608, Theorem 4.14, (iii) ⟹ (i), lines 972--993 and 2065--2085. -/
theorem isRFPViaTS (F : FusionIsometries M C) {μ : Λ → ℝ} (hμ : ∀ γ, 0 < μ γ)
    (hidem : ∀ γ, ∑ α, ∑ β, ∑ x : C α β γ, μ α * μ β * F.weight x = μ γ) {D : ℕ}
    {α : Type*} [Fintype α] (s : α ≃ Σ γ, P γ) (e : Fin D ≃ H) :
    IsRFPViaTS (ofVerticalSum M μ s e) := by
  classical
  let R : Λ → Type _ := fun γ ↦ Σ q : Λ × Λ, C q.1 q.2 γ
  let W : ∀ p : Σ γ, R γ, Matrix (α × α) (P p.1) ℂ := fun p ↦
    (incl s p.2.1.1 ⊗ₖ incl s p.2.1.2) * F.iso p.2.2
  have hWmul : ∀ p q, (W p)ᴴ * W q = (F.iso p.2.2)ᴴ *
      (((incl s p.2.1.1)ᴴ * incl s q.2.1.1) ⊗ₖ ((incl s p.2.1.2)ᴴ * incl s q.2.1.2)) *
        F.iso q.2.2 := fun p q ↦ by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  have hW : ∀ p, (W p)ᴴ * W p = 1 := fun p ↦ by
    rw [hWmul]
    simp only [incl_conjTranspose_mul_self, Matrix.one_kronecker_one, Matrix.mul_one,
      F.iso_conjTranspose_mul_self]
  have hWW : ∀ p q, p ≠ q → (W p)ᴴ * W q = 0 := by
    rintro ⟨γ, ⟨α, β⟩, x⟩ ⟨δ, ⟨α', β'⟩, y⟩ hpq
    rw [hWmul]
    by_cases h₁ : α = α'
    · by_cases h₂ : β = β'
      · subst h₁ h₂
        have hne : (⟨γ, x⟩ : Σ γ, C α β γ) ≠ ⟨δ, y⟩ := by
          rintro h
          obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
          exact hpq (by rw [eq_of_heq h])
        simpa only [incl_conjTranspose_mul_self, Matrix.one_kronecker_one, Matrix.mul_one] using
          F.iso_conjTranspose_mul_of_ne ⟨γ, x⟩ ⟨δ, y⟩ hne
      · simp [incl_conjTranspose_mul_of_ne s h₂]
    · simp [incl_conjTranspose_mul_of_ne s h₁]
  let w : (Σ γ, R γ) → ℝ := fun p ↦ μ p.2.1.1 * μ p.2.1.2 * F.weight p.2.2
  have hab : ∀ γ, ∑ r, w ⟨γ, r⟩ = μ γ := fun γ ↦ by
    rw [← hidem γ, Fintype.sum_sigma, Fintype.sum_prod_type]
  obtain ⟨S, T, hS, hT, hST⟩ := Matrix.exists_isChannel_exchange
    (α := α) (β := α × α) ⟨fun ⟨a⟩ ↦ ⟨(a, a)⟩, fun ⟨a⟩ ↦ ⟨a.1⟩⟩
    (incl s) (incl_conjTranspose_mul_self s) (fun _ _ ↦ incl_conjTranspose_mul_of_ne s) W hW hWW
    μ hμ w (fun p ↦ mul_pos (mul_pos (hμ _) (hμ _)) (F.weight_pos _)) hab
  -- The letters of the vertical tensors of one and of two sites.
  let N : H → H → Matrix α α ℂ := fun h k ↦
    ∑ γ, (μ γ : ℂ) • (incl s γ * M γ (h, k) * (incl s γ)ᴴ)
  have hN : ∀ h k, N h k =
      (Matrix.blockDiagonal' fun γ ↦ (μ γ : ℂ) • M γ (h, k)).submatrix s s := fun h k ↦ by
    rw [← sum_incl]
    simp only [N, Matrix.mul_smul, Matrix.smul_mul]
  have hNN : ∀ h k, ∑ j, N h j ⊗ₖ N j k =
      ∑ p : Σ γ, R γ, (w p : ℂ) • (W p * M p.1 (h, k) * (W p)ᴴ) := fun h k ↦ by
    have hterm : ∀ α β, ∑ j, ((μ α : ℂ) • (incl s α * M α (h, j) * (incl s α)ᴴ)) ⊗ₖ
        ((μ β : ℂ) • (incl s β * M β (j, k) * (incl s β)ᴴ)) =
        ∑ γ, ∑ x : C α β γ, (w ⟨γ, ⟨(α, β), x⟩⟩ : ℂ) •
          (W ⟨γ, ⟨(α, β), x⟩⟩ * M γ (h, k) * (W ⟨γ, ⟨(α, β), x⟩⟩)ᴴ) := fun α β ↦ by
      have h₁ : ∀ j, ((μ α : ℂ) • (incl s α * M α (h, j) * (incl s α)ᴴ)) ⊗ₖ
          ((μ β : ℂ) • (incl s β * M β (j, k) * (incl s β)ᴴ)) = ((μ α : ℂ) * μ β) •
          ((incl s α ⊗ₖ incl s β) * (M α (h, j) ⊗ₖ M β (j, k)) *
            (incl s α ⊗ₖ incl s β)ᴴ) := fun j ↦ by
        rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_kronecker_mul,
          Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker]
      simp only [h₁]
      rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, F.sum_kronecker]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, W, w, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      push_cast
      rfl
    have hsum : ∑ j, N h j ⊗ₖ N j k = ∑ α, ∑ β, ∑ j,
        ((μ α : ℂ) • (incl s α * M α (h, j) * (incl s α)ᴴ)) ⊗ₖ
          ((μ β : ℂ) • (incl s β * M β (j, k) * (incl s β)ᴴ)) := by
      ext a b
      simp only [N, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
    rw [hsum]
    simp only [hterm]
    rw [Fintype.sum_sigma]
    refine ((Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun γ _ ↦ ?_)
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  have hone : ∀ X, physClose1 (ofVerticalSum M μ s e) X = ∑ i, ∑ j, X j i • N (e i) (e j) :=
    fun X ↦ by
      ext a b
      simp only [physClose1_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hN,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ofVerticalSum, Matrix.of_apply,
        Matrix.submatrix_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have htwo : ∀ X, physClose2 (ofVerticalSum M μ s e) X =
      ∑ i, ∑ j, X j i • ∑ k, N (e i) k ⊗ₖ N k (e j) := fun X ↦ by
    ext a b
    simp only [physClose2_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hN,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ofVerticalSum, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨S, T, hS, hT, fun X ↦ ?_, fun X ↦ ?_⟩
  · simp only [hone, htwo, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hNN, (hST fun γ ↦ M γ (e i, e j)).1]
  · simp only [hone, htwo, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hNN, (hST fun γ ↦ M γ (e i, e j)).2]

end FusionIsometries

end MPOTensor
