/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.Projection.TwoForms
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfWeightedDerivation

/-!
# Fusion Gram-square-root whitening for column-unitary normal MPOs

Eliminates the pre-isometric fusion hypothesis (`VF = WFᴴ`) from multi-block fusion data:

* `rowUnitary_iff_colUnitary`: row-unitarity and column-unitarity of `O : MPOTensor d χ` are
  equivalent (unitarity of the square `(d * χ) × (d * χ)` operator matrix).
* `conjTranspose_mul_commute_of_doubleSum`: general four-term commutator Frobenius-norm identity
  showing `Sᴴ * S` commutes with `B p` whenever `S * B p = M p * S` and double sums are scalar.
* `fusion_complete_of_colUnitary`: automatic fusion completeness
  `∑ c, ∑ μ, WF a b c μ * VF a b c μ = 1` from column-unitary MPOs without assuming `VF = WFᴴ`.
* `fusionGramMatrix` and `fusionGram_and_inversion_of_unitary`: derives block-scalar fusion Gram
  identities `(WF a b c μ₁)ᴴ * WF a b c μ₂ = H_{a,b,c}(μ₁, μ₂) • 1`, inter-block orthogonality
  `(WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂ = 0` (`c₁ ≠ c₂`), positive definiteness of `fusionGramMatrix`,
  and the explicit inversion `VF a b c μ = ∑ ν, H_{a,b,c}⁻¹ μ ν • (WF a b c ν)ᴴ`.
* `fusionMultGaugeAnalysis`, `fusionMultGaugeSynthesis`,
  `IsBiorthogonalDecomposition.fusionMultGauge`, and `actionLMatrix_fusionRegauge`: invertible
  fusion-multiplicity regauging preserving exact fusion and transforming `actionLMatrix`.
* `fusionWhiteningGauge`, `orthonormalizeFusionVF`, `orthonormalizeFusionWF`, and
  `orthonormalizeFusion`: Gram-square-root whitening producing isometric fusion intertwiners
  `VF' = (WF')ᴴ`.

## References
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Sections 3 and 5 (`REsubmission.tex`,
  lines 517--605 and 1580--1777).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix BigOperators Kronecker ComplexOrder
open MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (mulTensor actionLMatrix kronId fusionThenActionSynthesis sequentialActionAnalysis)

noncomputable section

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section UnitaryMPOAndFusionGram

variable {d r : ℕ} {χ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ}

/-- Row-unitarity and column-unitarity of `O : MPOTensor d χ` are equivalent: both assert
unitarity of the square `(Fin d × Fin χ)` operator matrix `(i, α), (j, β) ↦ O (i, j) α β`.
Source: GLM23, Section 5. -/
theorem rowUnitary_iff_colUnitary {χ' : ℕ} {O : MPOTensor d χ'} :
    (∀ i j, ∑ k, O (i, k) * (O (j, k))ᴴ = if i = j then 1 else 0) ↔
      (∀ i j, ∑ k, (O (k, i))ᴴ * O (k, j) = if i = j then 1 else 0) := by
  let M : Matrix (Fin d × Fin χ') (Fin d × Fin χ') ℂ := fun p q ↦ O (p.1, q.1) p.2 q.2
  have hMh (p q : Fin d × Fin χ') : Mᴴ p q = star (O (q.1, p.1) q.2 p.2) := rfl
  have hrow : M * Mᴴ = 1 ↔ ∀ i j, ∑ k, O (i, k) * (O (j, k))ᴴ = if i = j then 1 else 0 := by
    constructor
    · intro h i j; ext α β
      have h' := congrFun (congrFun h (i, α)) (j, β)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h'
      simp_rw [hMh] at h'
      simpa only [M, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Prod.mk.injEq, apply_ite (fun A : Matrix (Fin χ') (Fin χ') ℂ ↦ A α β),
        Matrix.zero_apply, ite_and] using h'
    · intro h; ext ⟨i, α⟩ ⟨j, β⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [hMh]
      simpa only [M, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Prod.mk.injEq, apply_ite (fun A : Matrix (Fin χ') (Fin χ') ℂ ↦ A α β),
        Matrix.zero_apply, ite_and] using congrFun (congrFun (h i j) α) β
  have hcol : Mᴴ * M = 1 ↔ ∀ i j, ∑ k, (O (k, i))ᴴ * O (k, j) = if i = j then 1 else 0 := by
    constructor
    · intro h i j; ext α β
      have h' := congrFun (congrFun h (i, α)) (j, β)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h'
      simp_rw [hMh] at h'
      simpa only [M, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Prod.mk.injEq, apply_ite (fun A : Matrix (Fin χ') (Fin χ') ℂ ↦ A α β),
        Matrix.zero_apply, ite_and] using h'
    · intro h; ext ⟨i, α⟩ ⟨j, β⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [hMh]
      simpa only [M, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Prod.mk.injEq, apply_ite (fun A : Matrix (Fin χ') (Fin χ') ℂ ↦ A α β),
        Matrix.zero_apply, ite_and] using congrFun (congrFun (h i j) α) β
  rw [← hrow, ← hcol, mul_eq_one_comm]

private theorem mulTensor_colUnitary {χ₁ χ₂ : ℕ} {O₁ : MPOTensor d χ₁} {O₂ : MPOTensor d χ₂}
    (h₁ : ∀ i j, ∑ k, (O₁ (k, i))ᴴ * O₁ (k, j) = if i = j then 1 else 0)
    (h₂ : ∀ i j, ∑ k, (O₂ (k, i))ᴴ * O₂ (k, j) = if i = j then 1 else 0) (i j : Fin d) :
    ∑ k, (mulTensor O₁ O₂ (k, i))ᴴ * mulTensor O₁ O₂ (k, j) = if i = j then 1 else 0 := by
  have hk (k : Fin d) : (mulTensor O₁ O₂ (k, i))ᴴ * mulTensor O₁ O₂ (k, j) =
      ∑ m₁ : Fin d, ∑ m₂ : Fin d,
        (((O₁ (k, m₁))ᴴ * O₁ (k, m₂)) ⊗ₖ ((O₂ (m₁, i))ᴴ * O₂ (m₂, j))).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
    rw [MPOTensor.mulTensor_apply, MPOTensor.mulTensor_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.conjTranspose_sum, Matrix.sum_mul]
    have hsub (f : Fin d → Matrix (Fin χ₁ × Fin χ₂) (Fin χ₁ × Fin χ₂) ℂ) :
        (∑ m, f m).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
          ∑ m, (f m).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
      ext p q; simp [Matrix.sum_apply]
    rw [hsub]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Matrix.mul_sum, hsub]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    congr 1
    have hck : (O₁ (k, m₁) ⊗ₖ O₂ (m₁, i))ᴴ = (O₁ (k, m₁))ᴴ ⊗ₖ (O₂ (m₁, i))ᴴ := by
      ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [hck, ← Matrix.mul_kronecker_mul]
  simp_rw [hk]; rw [Finset.sum_comm]
  have h1 : (∑ m₁ : Fin d, ∑ k : Fin d, ∑ m₂ : Fin d,
        (((O₁ (k, m₁))ᴴ * O₁ (k, m₂)) ⊗ₖ ((O₂ (m₁, i))ᴴ * O₂ (m₂, j))).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm) =
      ∑ m₁ : Fin d, ∑ m₂ : Fin d,
        (((∑ k : Fin d, (O₁ (k, m₁))ᴴ * O₁ (k, m₂)) ⊗ₖ
          ((O₂ (m₁, i))ᴴ * O₂ (m₂, j))).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ by
      ext p q; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [h1]; simp_rw [h₁]
  have h2 : (∑ m₁ : Fin d, ∑ m₂ : Fin d,
        (((if m₁ = m₂ then (1 : Matrix (Fin χ₁) (Fin χ₁) ℂ) else 0) ⊗ₖ
          ((O₂ (m₁, i))ᴴ * O₂ (m₂, j))).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)) =
      (((1 : Matrix (Fin χ₁) (Fin χ₁) ℂ) ⊗ₖ
        (∑ m : Fin d, (O₂ (m, i))ᴴ * O₂ (m, j))).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm) := by
    have hm (m₁ : Fin d) :
        (∑ m₂ : Fin d, (((if m₁ = m₂ then (1 : Matrix (Fin χ₁) (Fin χ₁) ℂ) else 0) ⊗ₖ
            ((O₂ (m₁, i))ᴴ * O₂ (m₂, j))).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)) =
          (((1 : Matrix (Fin χ₁) (Fin χ₁) ℂ) ⊗ₖ ((O₂ (m₁, i))ᴴ * O₂ (m₁, j))).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm) := by
      rw [Finset.sum_eq_single m₁ (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]; simp
    simp_rw [hm]; ext p q; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [h2, h₂ i j]; by_cases hij : i = j <;> simp [hij]

/-- **Four-term commutator Frobenius-norm identity:** whenever `S * B p = M p * S` for all `p` and
the transfer-channel sums of `M`, `B`, and `Bᴴ` equal the same scalar `c • 1`, the Gram matrix
`Sᴴ * S` commutes with every `B p`. Source: GLM23, Section 5 and Appendix A. -/
theorem conjTranspose_mul_commute_of_doubleSum
    {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β]
    {M : ι → Matrix α α ℂ} {B : ι → Matrix β β ℂ} {c : ℂ}
    (hM_col : ∑ p, (M p)ᴴ * M p = c • 1)
    (hB_col : ∑ p, (B p)ᴴ * B p = c • 1)
    (hB_row : ∑ p, B p * (B p)ᴴ = c • 1)
    (S : Matrix α β ℂ) (hS : ∀ p, S * B p = M p * S) (p : ι) :
    (Sᴴ * S) * B p = B p * (Sᴴ * S) := by
  let H : Matrix β β ℂ := Sᴴ * S
  have hH : Hᴴ = H := by simp [H, Matrix.conjTranspose_mul]
  have hBS (q : ι) : (B q)ᴴ * Sᴴ = Sᴴ * (M q)ᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (hS q)
  have hT1 : ∑ q, Matrix.trace (H * (B q)ᴴ * B q * H) = c * Matrix.trace (H * H) := by
    simp_rw [show ∀ q, Matrix.trace (H * (B q)ᴴ * B q * H) =
      Matrix.trace (H * H * ((B q)ᴴ * B q)) from fun q ↦ by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hB_col, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
  have hT4 : ∑ q, Matrix.trace ((B q)ᴴ * H * H * B q) = c * Matrix.trace (H * H) := by
    simp_rw [show ∀ q, Matrix.trace ((B q)ᴴ * H * H * B q) =
      Matrix.trace (H * H * (B q * (B q)ᴴ)) from fun q ↦ by
        rw [Matrix.mul_assoc (B q)ᴴ, Matrix.mul_assoc (B q)ᴴ, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, hB_row, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
  have hT2 : ∑ q, Matrix.trace (H * (B q)ᴴ * H * B q) = c * Matrix.trace (H * H) := by
    have hq (q : ι) : H * (B q)ᴴ * H * B q = Sᴴ * S * Sᴴ * ((M q)ᴴ * M q) * S := by
      dsimp only [H]
      calc Sᴴ * S * (B q)ᴴ * (Sᴴ * S) * B q
          = Sᴴ * S * ((B q)ᴴ * Sᴴ) * (S * B q) := by simp only [Matrix.mul_assoc]
        _ = Sᴴ * S * (Sᴴ * (M q)ᴴ) * (M q * S) := by rw [hBS q, hS q]
        _ = Sᴴ * S * Sᴴ * ((M q)ᴴ * M q) * S := by simp only [Matrix.mul_assoc]
    simp_rw [hq, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hM_col,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    congr 2; simp only [H, Matrix.mul_assoc]
  have hT3 : ∑ q, Matrix.trace ((B q)ᴴ * H * B q * H) = c * Matrix.trace (H * H) := by
    simp_rw [show ∀ q, Matrix.trace ((B q)ᴴ * H * B q * H) =
      Matrix.trace (H * (B q)ᴴ * H * B q) from fun q ↦ by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
    exact hT2
  have hZero : ∑ q, Matrix.trace ((B q * H - H * B q)ᴴ * (B q * H - H * B q)) = 0 := by
    have hexp (q : ι) : Matrix.trace ((B q * H - H * B q)ᴴ * (B q * H - H * B q)) =
        Matrix.trace (H * (B q)ᴴ * B q * H) - Matrix.trace (H * (B q)ᴴ * H * B q) -
          Matrix.trace ((B q)ᴴ * H * B q * H) + Matrix.trace ((B q)ᴴ * H * H * B q) := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.conjTranspose_mul (B q) H, Matrix.conjTranspose_mul H (B q), hH]
      simp only [Matrix.trace_sub, Matrix.mul_assoc]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hT1, hT2, hT3, hT4]; ring
  have hre := congrArg Complex.re hZero
  have hterm (q : ι) :
      (Matrix.trace ((B q * H - H * B q)ᴴ * (B q * H - H * B q))).re =
        ∑ u, ∑ v, ‖(B q * H - H * B q) v u‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.re_sum, hterm, Complex.zero_re] at hre
  have hp := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre p (Finset.mem_univ p)
  refine (sub_eq_zero.mp (Matrix.ext fun v u ↦ ?_)).symm
  have hu := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hp u (Finset.mem_univ u)
  have hv := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hu v (Finset.mem_univ v)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)

/-- **Automatic fusion completeness without isometric fusion:** for column-unitary MPOs and ANY
exact biorthogonal fusion decomposition `(VF, WF)` (not assumed isometric),
`∑ c, ∑ μ, WF a b c μ * VF a b c μ = 1`. Source: GLM23, Section 5. -/
theorem fusion_complete_of_colUnitary {O : ∀ a : Fin r, MPOTensor d (χ a)} (hd : 0 < d)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) (a b : Fin r) :
    ∑ c, ∑ μ, WF a b c μ * VF a b c μ = 1 := by
  let P : Matrix (Fin (χ a * χ b)) (Fin (χ a * χ b)) ℂ := ∑ c, ∑ μ, WF a b c μ * VF a b c μ
  let Q : Matrix (Fin (χ a * χ b)) (Fin (χ a * χ b)) ℂ := 1 - P
  have hP_sig : P = ∑ q' : (c : Fin r) × Fin (N a b c), WF a b q'.1 q'.2 * VF a b q'.1 q'.2 :=
    (Fintype.sum_sigma (fun q' : (c : Fin r) × Fin (N a b c) ↦
      WF a b q'.1 q'.2 * VF a b q'.1 q'.2)).symm
  have hMP (k i : Fin d) : mulTensor (O a) (O b) (k, i) * P = mulTensor (O a) (O b) (k, i) := by
    rw [(hF a b).letter (k, i), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hP_sig, Matrix.mul_sum, Finset.sum_eq_single q]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (VF a b q.1 q.2), (hF a b).retract q, Matrix.one_mul]
    · intro q' _ hq'
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (VF a b q.1 q.2), (hF a b).orthogonal q q' hq'.symm, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hMQ (k i : Fin d) : mulTensor (O a) (O b) (k, i) * Q = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hMP k i, sub_self]
  let i₀ : Fin d := ⟨0, hd⟩
  have hQ0 : Q = 0 := calc
    Q = 1 * Q := (Matrix.one_mul Q).symm
    _ = (∑ k : Fin d, (mulTensor (O a) (O b) (k, i₀))ᴴ * mulTensor (O a) (O b) (k, i₀)) * Q := by
        rw [mulTensor_colUnitary (hO_col a) (hO_col b) i₀ i₀, ite_eq_left rfl]
    _ = ∑ k : Fin d, (mulTensor (O a) (O b) (k, i₀))ᴴ * (mulTensor (O a) (O b) (k, i₀) * Q) := by
        rw [Matrix.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_assoc _ _ _
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [hMQ k i₀, Matrix.mul_zero]
  exact (sub_eq_zero.mp hQ0).symm

/-- Multiplicity Gram matrix `H_{a,b,c}(μ, ν) = (χ c)⁻¹ Tr((WF a b c μ)ᴴ * WF a b c ν)` of fusion
synthesis intertwiners. Source: GLM23, Section 5. -/
def fusionGramMatrix {r : ℕ} {χ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ}
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ) (a b c : Fin r) :
    Matrix (Fin (N a b c)) (Fin (N a b c)) ℂ :=
  fun μ ν ↦ (χ c : ℂ)⁻¹ * Matrix.trace ((WF a b c μ)ᴴ * WF a b c ν)

private theorem exists_wordTupleSpanTop_of_krausNormal {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hDim : ∀ a, 0 < χ a) (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hDistinct : BlocksNotGaugePhaseEquiv O) :
    ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop O L := by
  choose scale hscale hNormal using fun a : Fin r ↦
    show ∃ ζ : ℂ, ζ ≠ 0 ∧ IsNormalTensor (ζ • O a) from by
      have : NeZero (χ a) := ⟨(hDim a).ne'⟩
      obtain ⟨B, ζ, hζ, hG, -, -, hB⟩ :=
        MPSTensor.exists_leftCanonical_normalTensor_scale_of_isNormal (hNorm a)
      exact ⟨ζ, hζ, IsNormalTensor.of_gaugeEquiv hB hG⟩
  obtain ⟨L, hL, hSpan⟩ := MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal hNormal hDim
    (fun j k hjk hdim hGPE ↦ hDistinct j k hjk hdim
      (MPSTensor.gaugePhaseEquiv_of_smul_smul_cast hdim (hscale j) (hscale k) hGPE))
  exact ⟨L, hL, MPSTensor.wordTupleSpanTop_of_smul hscale hSpan⟩

/-- **Fusion Gram positive definiteness, scalar block orthogonality, explicit inversion, and
completeness without isometric fusion.** From column-unitary normal pairwise distinct MPOs and raw
exact biorthogonal fusion `(VF, WF)`, derives:
1. `(fusionGramMatrix WF a b c).PosDef` for all `a, b, c`;
2. `(WF a b c μ₁)ᴴ * WF a b c μ₂ = fusionGramMatrix WF a b c μ₁ μ₂ • 1`;
3. `(WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂ = 0` for `c₁ ≠ c₂`;
4. `VF a b c μ = ∑ ν, (fusionGramMatrix WF a b c)⁻¹ μ ν • (WF a b c ν)ᴴ`;
5. `∑ c, ∑ μ, WF a b c μ * VF a b c μ = 1`.
Source: GLM23, Section 5. -/
theorem fusionGram_and_inversion_of_unitary {O : ∀ a : Fin r, MPOTensor d (χ a)} (hd : 0 < d)
    (hDim : ∀ a, 0 < χ a) (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    (∀ a b c, (fusionGramMatrix WF a b c).PosDef) ∧
    (∀ a b c μ₁ μ₂, (WF a b c μ₁)ᴴ * WF a b c μ₂ = fusionGramMatrix WF a b c μ₁ μ₂ • 1) ∧
    (∀ a b c₁ c₂ μ₁ μ₂, c₁ ≠ c₂ → (WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂ = 0) ∧
    (∀ a b c μ, VF a b c μ = ∑ ν, (fusionGramMatrix WF a b c)⁻¹ μ ν • (WF a b c ν)ᴴ) ∧
    (∀ a b, ∑ c, ∑ μ, WF a b c μ * VF a b c μ = 1) := by
  have hO_row : ∀ a i j, ∑ k, O a (i, k) * (O a (j, k))ᴴ = if i = j then 1 else 0 :=
    fun a ↦ rowUnitary_iff_colUnitary.mpr (hO_col a)
  have hComp : ∀ a b, ∑ c, ∑ μ, WF a b c μ * VF a b c μ = 1 :=
    fusion_complete_of_colUnitary hd hO_col hF
  obtain ⟨L, _, hSpan⟩ := exists_wordTupleSpanTop_of_krausNormal hDim hNorm hDistinct
  have hInter (a b c₁ c₂ : Fin r) (μ₁ : Fin (N a b c₁)) (μ₂ : Fin (N a b c₂))
      (p : Fin d × Fin d) :
      ((WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂) * O c₂ p = O c₁ p * ((WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂) := by
    let Q := (c : Fin r) × Fin (N a b c)
    let β := (q : Q) × Fin (χ q.1)
    let M : Fin d × Fin d → Matrix (Fin (χ a * χ b)) (Fin (χ a * χ b)) ℂ :=
      mulTensor (O a) (O b)
    let B : Fin d × Fin d → Matrix β β ℂ := fun q ↦ Matrix.blockDiagonal' (fun s : Q ↦ O s.1 q)
    let S : Matrix (Fin (χ a * χ b)) β ℂ := fun u s ↦ WF a b s.1.1 s.1.2 u s.2
    have hM_col : ∑ q : Fin d × Fin d, (M q)ᴴ * M q = (d : ℂ) • 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [show ∀ j, ∑ i : Fin d, (M (i, j))ᴴ * M (i, j) = 1 from fun j ↦ by
        simpa [M] using mulTensor_colUnitary (hO_col a) (hO_col b) j j]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    have hB_col : ∑ q : Fin d × Fin d, (B q)ᴴ * B q = (d : ℂ) • 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner (j : Fin d) : ∑ i : Fin d, (B (i, j))ᴴ * B (i, j) = 1 := by
        ext ⟨s₁, α₁⟩ ⟨s₂, α₂⟩; rw [Matrix.sum_apply, Matrix.one_apply]
        by_cases hs : s₁ = s₂
        · subst hs
          have h1 := congrFun (congrFun (hO_col s₁.1 j j) α₁) α₂
          simp only [↓reduceIte, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply] at h1
          simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Sigma.mk.injEq, heq_eq_eq,
            true_and]; rw [← h1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_sigma, Finset.sum_eq_single s₁ (fun s _ hne ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hne])
            (by simp)]
          simp [Matrix.blockDiagonal'_apply_eq]
        · simp only [Sigma.mk.injEq, hs, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Matrix.mul_apply, Fintype.sum_sigma]
          refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
          by_cases h1 : s = s₁
          · subst h1; simp [B, Matrix.blockDiagonal'_apply_ne _ _ _ hs]
          · simp [B, Matrix.blockDiagonal'_apply_ne _ _ _ h1]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    have hB_row : ∑ q : Fin d × Fin d, B q * (B q)ᴴ = (d : ℂ) • 1 := by
      rw [Fintype.sum_prod_type]
      have hinner (i : Fin d) : ∑ j : Fin d, B (i, j) * (B (i, j))ᴴ = 1 := by
        ext ⟨s₁, α₁⟩ ⟨s₂, α₂⟩; rw [Matrix.sum_apply, Matrix.one_apply]
        by_cases hs : s₁ = s₂
        · subst hs
          have h1 := congrFun (congrFun (hO_row s₁.1 i i) α₁) α₂
          simp only [↓reduceIte, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Matrix.one_apply] at h1
          simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Sigma.mk.injEq, heq_eq_eq,
            true_and]; rw [← h1]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Fintype.sum_sigma, Finset.sum_eq_single s₁ (fun s _ hne ↦
            Finset.sum_eq_zero fun _ _ ↦ by
              simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hne)]) (by simp)]
          simp [Matrix.blockDiagonal'_apply_eq]
        · simp only [Sigma.mk.injEq, hs, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [Matrix.mul_apply, Fintype.sum_sigma]
          refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
          by_cases h1 : s = s₁
          · subst h1; simp [B, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hs)]
          · simp [B, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h1)]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    have hS (q : Fin d × Fin d) : S * B q = M q * S := by
      ext u ⟨s, α⟩
      have hW : M q * WF a b s.1 s.2 = WF a b s.1 s.2 * O s.1 q := by
        dsimp only [M]; rw [(hF a b).letter q, Matrix.sum_mul, Finset.sum_eq_single s]
        · rw [Matrix.mul_assoc, (hF a b).retract s, Matrix.mul_one]
        · intro s' _ hs'; rw [Matrix.mul_assoc, (hF a b).orthogonal s' s hs', Matrix.mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hLHS : (S * B q) u ⟨s, α⟩ = (WF a b s.1 s.2 * O s.1 q) u α := by
        rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single s]
        · simp [S, B, Matrix.blockDiagonal'_apply_eq, Matrix.mul_apply]
        · intro s' _ hs'
          exact Finset.sum_eq_zero fun _ _ ↦ by
            simp [B, Matrix.blockDiagonal'_apply_ne _ _ _ hs']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hLHS, ← hW]; rfl
    have hComm := conjTranspose_mul_commute_of_doubleSum hM_col hB_col hB_row S hS p
    have hSS_entry (s₁ s₂ : Q) (γ₁ : Fin (χ s₁.1)) (γ₂ : Fin (χ s₂.1)) :
        (Sᴴ * S) ⟨s₁, γ₁⟩ ⟨s₂, γ₂⟩ = ((WF a b s₁.1 s₁.2)ᴴ * WF a b s₂.1 s₂.2) γ₁ γ₂ := rfl
    ext α₁ α₂
    have hEntry := congrFun (congrFun hComm ⟨⟨c₁, μ₁⟩, α₁⟩) ⟨⟨c₂, μ₂⟩, α₂⟩
    have hL : ((Sᴴ * S) * B p) ⟨⟨c₁, μ₁⟩, α₁⟩ ⟨⟨c₂, μ₂⟩, α₂⟩ =
        (((WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂) * O c₂ p) α₁ α₂ := by
      rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (⟨c₂, μ₂⟩ : Q)]
      · simp_rw [B, Matrix.blockDiagonal'_apply_eq, hSS_entry]; rfl
      · intro s _ hs
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [B, Matrix.blockDiagonal'_apply_ne _ _ _ hs]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : (B p * (Sᴴ * S)) ⟨⟨c₁, μ₁⟩, α₁⟩ ⟨⟨c₂, μ₂⟩, α₂⟩ =
        (O c₁ p * ((WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂)) α₁ α₂ := by
      rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (⟨c₁, μ₁⟩ : Q)]
      · simp_rw [B, Matrix.blockDiagonal'_apply_eq, hSS_entry]; rfl
      · intro s _ hs
        exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [B, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hs)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hL, ← hR]; exact hEntry
  have hGramSame (a b c : Fin r) (μ₁ μ₂ : Fin (N a b c)) :
      (WF a b c μ₁)ᴴ * WF a b c μ₂ = fusionGramMatrix WF a b c μ₁ μ₂ • 1 := by
    obtain ⟨lam, hlam⟩ := (hNorm c).eq_smul_one_of_commute (hInter a b c c μ₁ μ₂)
    have htr := congrArg Matrix.trace hlam
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have hχc : (χ c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hDim c).ne'
    have hlam_eq : lam = fusionGramMatrix WF a b c μ₁ μ₂ := by
      rw [fusionGramMatrix, htr]; field_simp [hχc]
    rwa [hlam_eq] at hlam
  have hGramNe (a b c₁ c₂ : Fin r) (μ₁ : Fin (N a b c₁)) (μ₂ : Fin (N a b c₂)) (hc : c₁ ≠ c₂) :
      (WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂ = 0 :=
    MPSTensor.rectangularIntertwiner_eq_zero_of_wordTupleSpanTop hSpan c₁ c₂ hc
      ((WF a b c₁ μ₁)ᴴ * WF a b c₂ μ₂) fun p ↦ (hInter a b c₁ c₂ μ₁ μ₂ p).symm
  have hPosDef (a b c : Fin r) : (fusionGramMatrix WF a b c).PosDef := by
    let H := fusionGramMatrix WF a b c
    have hHerm : H.IsHermitian := by
      ext μ ν; simp only [Matrix.conjTranspose_apply, H, fusionGramMatrix]
      rw [star_mul', star_inv₀, star_natCast, ← Matrix.trace_conjTranspose,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    let S : Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ := ∑ μ, v μ • WF a b c μ
    have hSS : Sᴴ * S = (star v ⬝ᵥ (H *ᵥ v)) • 1 := by
      simp only [S, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hGramSame,
        ← Finset.sum_smul]
      refine congrArg (fun z : ℂ ↦ z • (1 : Matrix (Fin (χ c)) (Fin (χ c)) ℂ)) ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, H]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    let u₀ : Fin (χ c) := ⟨0, hDim c⟩
    have hval : star v ⬝ᵥ (H *ᵥ v) = ((∑ p : Fin (χ a * χ b), ‖S p u₀‖ ^ 2 : ℝ) : ℂ) := by
      have h0 := congrFun (congrFun hSS u₀) u₀
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h0
      exact h0.symm
    rw [hval, Complex.zero_lt_real]
    obtain ⟨ν, hν⟩ : ∃ ν, v ν ≠ 0 := Function.ne_iff.mp hv
    have hcol_ne : ∃ p : Fin (χ a * χ b), S p u₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hVS : (VF a b c ν * S) u₀ u₀ = v ν := by
        simp only [S, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single ν]
        · rw [(hF a b).retract ⟨c, ν⟩]; simp
        · intro μ _ hμ
          rw [(hF a b).orthogonal ⟨c, ν⟩ ⟨c, μ⟩ (fun hq ↦ hμ (by simpa using hq.symm))]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hVS0 : (VF a b c ν * S) u₀ u₀ = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun p _ ↦ by rw [hall p, mul_zero]
      exact hν (hVS.symm.trans hVS0)
    obtain ⟨p, hp⟩ := hcol_ne
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp))
      (Finset.single_le_sum (fun p' _ ↦ sq_nonneg ‖S p' u₀‖) (Finset.mem_univ p))
  have hW_eq (a b c : Fin r) (ν : Fin (N a b c)) :
      (WF a b c ν)ᴴ = ∑ μ₂ : Fin (N a b c), fusionGramMatrix WF a b c ν μ₂ • VF a b c μ₂ := by
    have hmul := congrArg (fun Z ↦ (WF a b c ν)ᴴ * Z) (hComp a b)
    simp only [Matrix.mul_one, Matrix.mul_sum] at hmul
    rw [← hmul, Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
      rw [← Matrix.mul_assoc, hGramSame a b c ν μ₂, Matrix.smul_mul, Matrix.one_mul]
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun μ₂ _ ↦ by
        rw [← Matrix.mul_assoc, hGramNe a b c c' ν μ₂ (Ne.symm hc'), Matrix.zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hV_inv (a b c : Fin r) (μ : Fin (N a b c)) :
      VF a b c μ = ∑ ν, (fusionGramMatrix WF a b c)⁻¹ μ ν • (WF a b c ν)ᴴ := by
    have hHinv : (fusionGramMatrix WF a b c)⁻¹ * fusionGramMatrix WF a b c = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hPosDef a b c).det_pos.ne')
    calc VF a b c μ = ∑ μ₂, (if μ = μ₂ then (1 : ℂ) else 0) • VF a b c μ₂ := by simp
      _ = ∑ μ₂, (∑ ν, (fusionGramMatrix WF a b c)⁻¹ μ ν *
            fusionGramMatrix WF a b c ν μ₂) • VF a b c μ₂ := by
          refine Finset.sum_congr rfl fun μ₂ _ ↦ congrArg (· • _) ?_
          simpa only [Matrix.mul_apply, Matrix.one_apply] using
            (congrFun (congrFun hHinv μ) μ₂).symm
      _ = ∑ ν, (fusionGramMatrix WF a b c)⁻¹ μ ν • (WF a b c ν)ᴴ := by
          simp_rw [Finset.sum_smul, ← smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ ↦ by rw [← Finset.smul_sum, hW_eq a b c ν]
  exact ⟨hPosDef, hGramSame, hGramNe, hV_inv, hComp⟩

end UnitaryMPOAndFusionGram

section FusionRegaugingAndWhitening

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Invertible multiplicity-basis regauging on fusion analysis maps `VF`. -/
def fusionMultGaugeAnalysis (F : ∀ a b c, GL (Fin (N a b c)) ℂ)
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ) :
    ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ :=
  fun a b c μ ↦ ∑ ν, (F a b c).val μ ν • VF a b c ν

/-- Dual invertible multiplicity-basis regauging on fusion synthesis maps `WF`. -/
def fusionMultGaugeSynthesis (F : ∀ a b c, GL (Fin (N a b c)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ) :
    ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ :=
  fun a b c μ ↦ ∑ ν, (F a b c)⁻¹.val ν μ • WF a b c ν

private theorem gl_inv_mul_apply' {n : ℕ} (G : GL (Fin n) ℂ) (p q : Fin n) :
    ∑ t : Fin n, G⁻¹.val p t * G.val t q = if p = q then 1 else 0 := by
  have h1 : (G⁻¹.val * G.val : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 p) q

private theorem gl_mul_inv_apply' {n : ℕ} (G : GL (Fin n) ℂ) (p q : Fin n) :
    ∑ t : Fin n, G.val p t * G⁻¹.val t q = if p = q then 1 else 0 := by
  have h1 : (G.val * G⁻¹.val : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 p) q

/-- Fusion-multiplicity regauging preserves exact biorthogonal fusion decompositions. -/
theorem IsBiorthogonalDecomposition.fusionMultGauge {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (F : ∀ a b c, GL (Fin (N a b c)) ℂ) (a b : Fin r) :
    IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ fusionMultGaugeAnalysis F VF a b q.1 q.2)
      (fun q ↦ fusionMultGaugeSynthesis F WF a b q.1 q.2) where
  retract q := by
    rcases q with ⟨c, μ⟩
    let Fv : Matrix (Fin (N a b c)) (Fin (N a b c)) ℂ := (F a b c).val
    let Fi : Matrix (Fin (N a b c)) (Fin (N a b c)) ℂ := (F a b c)⁻¹.val
    change (∑ μ', Fv μ μ' • VF a b c μ') * (∑ ν', Fi ν' μ • WF a b c ν') = 1
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    calc ∑ μ', ∑ ν', (Fi ν' μ * Fv μ μ') • (VF a b c μ' * WF a b c ν')
        = ∑ μ', (Fv μ μ' * Fi μ' μ) • (1 : Matrix (Fin (χ c)) (Fin (χ c)) ℂ) := by
          refine Finset.sum_congr rfl fun μ' _ ↦ ?_
          rw [Finset.sum_eq_single μ']
          · rw [(hF a b).retract ⟨c, μ'⟩, mul_comm]
          · intro ν' _ hν'
            rw [(hF a b).orthogonal ⟨c, μ'⟩ ⟨c, ν'⟩ (fun h ↦ hν' (by simpa using h.symm)),
              smul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = (∑ μ', Fv μ μ' * Fi μ' μ) • 1 := (Finset.sum_smul ..).symm
      _ = 1 := by rw [gl_mul_inv_apply', ite_eq_left rfl, one_smul]
  orthogonal q₁ q₂ hq := by
    rcases q₁ with ⟨c₁, μ₁⟩; rcases q₂ with ⟨c₂, μ₂⟩
    let Fv : Matrix (Fin (N a b c₁)) (Fin (N a b c₁)) ℂ := (F a b c₁).val
    let Fi : Matrix (Fin (N a b c₂)) (Fin (N a b c₂)) ℂ := (F a b c₂)⁻¹.val
    change (∑ μ', Fv μ₁ μ' • VF a b c₁ μ') * (∑ ν', Fi ν' μ₂ • WF a b c₂ ν') = 0
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
      smul_smul]
    by_cases hc : c₁ = c₂
    · subst hc
      have hμ : μ₁ ≠ μ₂ := fun h ↦ hq (by rw [h])
      rw [Finset.sum_comm]
      calc ∑ μ', ∑ ν', (Fi ν' μ₂ * Fv μ₁ μ') • (VF a b c₁ μ' * WF a b c₁ ν')
          = ∑ μ', (Fv μ₁ μ' * Fi μ' μ₂) • (1 : Matrix (Fin (χ c₁)) (Fin (χ c₁)) ℂ) := by
            refine Finset.sum_congr rfl fun μ' _ ↦ ?_
            rw [Finset.sum_eq_single μ']
            · rw [(hF a b).retract ⟨c₁, μ'⟩, mul_comm]
            · intro ν' _ hν'
              rw [(hF a b).orthogonal ⟨c₁, μ'⟩ ⟨c₁, ν'⟩ (fun h ↦ hν' (by simpa using h.symm)),
                smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = (∑ μ', Fv μ₁ μ' * Fi μ' μ₂) • 1 := (Finset.sum_smul ..).symm
        _ = 0 := by rw [gl_mul_inv_apply', ite_eq_right hμ, zero_smul]
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [(hF a b).orthogonal ⟨c₁, _⟩ ⟨c₂, _⟩ (fun h ↦ hc (congrArg Sigma.fst h)), smul_zero]
  letter p := by
    rw [(hF a b).letter p, Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let Fv : Matrix (Fin (N a b c)) (Fin (N a b c)) ℂ := (F a b c).val
    let Fi : Matrix (Fin (N a b c)) (Fin (N a b c)) ℂ := (F a b c)⁻¹.val
    let T (ν' μ' : Fin (N a b c)) := WF a b c ν' * O c p * VF a b c μ'
    have hterm (μ : Fin (N a b c)) :
        fusionMultGaugeSynthesis F WF a b c μ * O c p * fusionMultGaugeAnalysis F VF a b c μ =
          ∑ ν', ∑ μ', (Fi ν' μ * Fv μ μ') • T ν' μ' := by
      change (∑ ν', Fi ν' μ • WF a b c ν') * O c p * (∑ μ', Fv μ μ' • VF a b c μ') = _
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
        smul_smul, T]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        congr 1; exact mul_comm _ _
    simp_rw [hterm]
    calc ∑ ν', T ν' ν'
        = ∑ ν', ∑ μ', (if ν' = μ' then (1 : ℂ) else 0) • T ν' μ' := by simp
      _ = ∑ ν', ∑ μ', (∑ μ, Fi ν' μ * Fv μ μ') • T ν' μ' :=
          Finset.sum_congr rfl fun ν' _ ↦ Finset.sum_congr rfl fun μ' _ ↦ by
            rw [gl_inv_mul_apply']
      _ = ∑ μ, ∑ ν', ∑ μ', (Fi ν' μ * Fv μ μ') • T ν' μ' := by
          simp_rw [Finset.sum_smul]
          exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Exact fusion-multiplicity regauging law for `actionLMatrix`. Source: GLM23, Section 3. -/
theorem actionLMatrix_fusionRegauge
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (F : ∀ a b c, GL (Fin (N a b c)) ℂ) (a b c : Fin r) (x y z : Fin s)
    (i : Fin (M a z y)) (j : Fin (M b x z)) (k : Fin (M c x y)) (μ : Fin (N a b c)) :
    actionLMatrix (fusionMultGaugeSynthesis F WF) VA WA a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ =
      ∑ ν : Fin (N a b c), (F a b c)⁻¹.val ν μ *
        actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨c, k, ν⟩ := by
  let Fi : Matrix (Fin (N a b c)) (Fin (N a b c)) ℂ := (F a b c)⁻¹.val
  have hkron (c' : Fin (N a b c) → ℂ) (B : Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ) :
      kronId (∑ ν, c' ν • B ν) (D x) = ∑ ν, c' ν • kronId (B ν) (D x) := by
    ext p q; simp [kronId, Matrix.sum_apply, Finset.sum_mul, mul_assoc]
  have hfus : fusionThenActionSynthesis (fusionMultGaugeSynthesis F WF) WA a b x
        ⟨⟨c, μ⟩, ⟨y, k⟩⟩ =
      ∑ ν : Fin (N a b c), Fi ν μ • fusionThenActionSynthesis WF WA a b x ⟨⟨c, ν⟩, ⟨y, k⟩⟩ := by
    simp only [fusionThenActionSynthesis, fusionMultGaugeSynthesis, Fi, hkron, Matrix.sum_mul,
      Matrix.smul_mul]
  let A : Matrix (Fin (D y)) (Fin (χ a * χ b * D x)) ℂ :=
    sequentialActionAnalysis VA a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩
  let B (ν : Fin (N a b c)) : Matrix (Fin (χ a * χ b * D x)) (Fin (D y)) ℂ :=
    fusionThenActionSynthesis WF WA a b x ⟨⟨c, ν⟩, ⟨y, k⟩⟩
  change (D y : ℂ)⁻¹ * Matrix.trace
    (A * fusionThenActionSynthesis (fusionMultGaugeSynthesis F WF) WA a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩) = _
  rw [hfus, show A * ∑ ν, Fi ν μ • B ν = ∑ ν, Fi ν μ • (A * B ν) from by
    rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ Matrix.mul_smul ..,
    Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  change (D y : ℂ)⁻¹ * (Fi ν μ * Matrix.trace (A * B ν)) =
    Fi ν μ * ((D y : ℂ)⁻¹ * Matrix.trace (A * B ν))
  ring

/-- Positive-definite fusion Gram-square-root whitening gauge `F a b c = H_{a,b,c}^{1/2}` (with
inverse `H_{a,b,c}^{-1/2}`) for raw fusion maps `(VF, WF)`. Source: GLM23, Section 5. -/
def fusionWhiteningGauge {O : ∀ a : Fin r, MPOTensor d (χ a)} (hd : 0 < d)
    (hDim : ∀ a, 0 < χ a) (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (a b c : Fin r) : GL (Fin (N a b c)) ℂ :=
  let hPos := (fusionGram_and_inversion_of_unitary hd hDim hNorm hDistinct hO_col hF).1 a b c
  Units.mk hPos.posSemidef.supportWhiteningInv hPos.posSemidef.supportWhitening
    hPos.posSemidef.supportWhiteningInv_mul_supportWhitening
    hPos.posSemidef.supportWhitening_mul_supportWhiteningInv

/-- Gram-whitened fusion analysis maps `VF' = H^{1/2} · VF`. -/
def orthonormalizeFusionVF {O : ∀ a : Fin r, MPOTensor d (χ a)} (hd : 0 < d)
    (hDim : ∀ a, 0 < χ a) (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ :=
  fusionMultGaugeAnalysis (fusionWhiteningGauge hd hDim hNorm hDistinct hO_col hF) VF

/-- Gram-whitened fusion synthesis maps `WF' = H^{-1/2} · WF`. -/
def orthonormalizeFusionWF {O : ∀ a : Fin r, MPOTensor d (χ a)} (hd : 0 < d)
    (hDim : ∀ a, 0 < χ a) (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ :=
  fusionMultGaugeSynthesis (fusionWhiteningGauge hd hDim hNorm hDistinct hO_col hF) WF

/-- **Fusion Gram-square-root orthonormalization:** turns any raw exact biorthogonal fusion
decomposition `(VF, WF)` on column-unitary normal pairwise distinct MPOs into an isometric one
(`VF' = (WF')ᴴ`) while preserving `IsBiorthogonalDecomposition`. Source: GLM23, Section 5. -/
theorem orthonormalizeFusion {O : ∀ a : Fin r, MPOTensor d (χ a)} (hd : 0 < d)
    (hDim : ∀ a, 0 < χ a) (hNorm : ∀ a, Kraus.IsNormal (O a))
    (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    let VF' := orthonormalizeFusionVF hd hDim hNorm hDistinct hO_col hF
    let WF' := orthonormalizeFusionWF hd hDim hNorm hDistinct hO_col hF
    (∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF' a b q.1 q.2) (fun q ↦ WF' a b q.1 q.2)) ∧
    (∀ a b c μ, VF' a b c μ = (WF' a b c μ)ᴴ) := by
  let F := fusionWhiteningGauge hd hDim hNorm hDistinct hO_col hF
  refine ⟨fun a b ↦ IsBiorthogonalDecomposition.fusionMultGauge hF F a b, fun a b c μ ↦ ?_⟩
  have hGr := fusionGram_and_inversion_of_unitary hd hDim hNorm hDistinct hO_col hF
  let H := fusionGramMatrix WF a b c
  have hPos : H.PosDef := hGr.1 a b c
  let S := hPos.posSemidef.supportWhiteningInv
  let Si := hPos.posSemidef.supportWhitening
  have hS_Si : S * Si = 1 := hPos.posSemidef.supportWhiteningInv_mul_supportWhitening
  have hSi_H_Si : Si * H * Si = 1 :=
    hPos.posSemidef.supportWhitening_mul_self_mul_supportWhitening.trans hPos.supportProj_eq_one
  have hH_inv : H⁻¹ = Si * Si := Matrix.inv_eq_right_inv <| by
    have h1 := congrArg (S * ·) hSi_H_Si
    simp only [← Matrix.mul_assoc, hS_Si, Matrix.one_mul, Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc, h1, hS_Si]
  have hS_Hinv : S * H⁻¹ = Si := by rw [hH_inv, ← Matrix.mul_assoc, hS_Si, Matrix.one_mul]
  have hSi_herm : Siᴴ = Si := hPos.posSemidef.supportWhitening_isHermitian.eq
  calc orthonormalizeFusionVF hd hDim hNorm hDistinct hO_col hF a b c μ
      = ∑ ρ, S μ ρ • VF a b c ρ := rfl
    _ = ∑ ρ, S μ ρ • ∑ ν, H⁻¹ ρ ν • (WF a b c ν)ᴴ :=
        Finset.sum_congr rfl fun ρ _ ↦ congrArg (S μ ρ • ·) (hGr.2.2.2.1 a b c ρ)
    _ = ∑ ν, (S * H⁻¹) μ ν • (WF a b c ν)ᴴ := by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ν _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
    _ = ∑ ν, star (Si ν μ) • (WF a b c ν)ᴴ := by
        rw [hS_Hinv]
        exact Finset.sum_congr rfl fun ν _ ↦ congrArg (· • _) (by
          simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hSi_herm μ) ν).symm)
    _ = (orthonormalizeFusionWF hd hDim hNorm hDistinct hO_col hF a b c μ)ᴴ := by
        simp only [orthonormalizeFusionWF, fusionMultGaugeSynthesis, Matrix.conjTranspose_sum,
          Matrix.conjTranspose_smul]; rfl

end FusionRegaugingAndWhitening

end MPSTensor.MPOSymmetry
