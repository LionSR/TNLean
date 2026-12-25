/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Polar.MixedSequentialFactorization
public import QICLean.Analysis.Real.ComplexSqrt
import TNLean.MPS.Tensor.Physical.SupportedPolar
import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness
import QICLean.Algebra.Hermitian.OrthogonalProjection

/-!
# Mixed sequential preparation on the polar support

For a non-injective blocked tensor, the polar map is a partial isometry.
Choosing orthonormal coordinates on its actual support gives an isometry,
which can be prepared by two inward sweeps and a central isometry. This
implements the pseudoinverse and central-input variants together, without
assuming injectivity or a full-dimensional input.

**Local fix (polar support domain):** In arXiv:2307.01696, footnote 3 to
equations (13)–(15), the pseudoinverse gives `Vᴴ * V = Π`, not the full-input
isometry identity when the blocked tensor is rank deficient; this is refuted on
a dimension-compatible normal witness by `mixedPolarFullInputCounterexample` and
`mixedPolarFullInputCounterexample_spec`. The construction below uses the
isometry `V * J` on orthonormal support coordinates and reconstructs `V` by
right multiplication by `Jᴴ`. This corrects the printed full-input claim;
see `docs/paper-gaps/mswc24_mixed_polar_injectivity_scope.tex`.

## References

* Malz, Styliaris, Wei and Cirac, arXiv:2307.01696, footnotes 3 and 4 to equations (13)–(15).
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker

namespace MPSPreparation

variable {d D : ℕ}

/-- Changing the input coordinates commutes with attaching the input at the centre.

Auxiliary coordinate identity for arXiv:2307.01696, equations (13)–(15), footnotes 3–4. -/
theorem centralInputMatrix_mul {s t : ℕ} (A : MPSTensor d D)
    (G : Matrix (Fin (D * D)) (Fin s) ℂ) (J : Matrix (Fin s) (Fin t) ℂ) :
    centralInputMatrix A (G * J) = centralInputMatrix A G * J := by
  ext z x
  simp [centralInputMatrix, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- A change of input coordinates does not alter either outer sweep.

Auxiliary coordinate identity for arXiv:2307.01696, equations (13)–(15), footnotes 3–4. -/
theorem mixedProductMap_mul {l r s t : ℕ} (L : MPSChainTensor (Fin d) (Fin D) l)
    (A : MPSTensor d D) (R : MPSChainTensor (Fin d) (Fin D) r)
    (G : Matrix (Fin (D * D)) (Fin s) ℂ) (J : Matrix (Fin s) (Fin t) ℂ) :
    mixedProductMap L A R (G * J) = mixedProductMap L A R G * J := by
  simp only [mixedProductMap, centralInputMatrix_mul, Matrix.mul_assoc]

/-- The polar partial isometry admits a central input factor even without injectivity.

Source: arXiv:2307.01696, equation (13), footnotes 3–4. -/
theorem exists_mixedPolarIsoMatrix_eq_mixedProductMap {l r : ℕ}
    (L : MPSChainTensor (Fin d) (Fin D) l) (A : MPSTensor d D)
    (R : MPSChainTensor (Fin d) (Fin D) r) :
    ∃ G : Matrix (Fin (D * D)) (Fin (D * D)) ℂ,
      mixedPolarIsoMatrix L A R = mixedProductMap L A R G := by
  obtain ⟨G, hG⟩ := MPSTensor.exists_polarIsoMatrix_eq_sum
    (MPSChainTensor.eval (mixedChain L A R))
  refine ⟨G, ?_⟩
  ext σ x
  change MPSTensor.polarIsoMatrix (MPSChainTensor.eval (mixedChain L A R))
      (mixedConfigurationEquiv d l r σ) x = _
  rw [hG, mixedProductMap_apply]
  simp only [eval_mixedChain]

/-- Splitting and reversing physical coordinates preserves the polar support Gram matrix.

The support-projector identity corrects the full-input identity in
arXiv:2307.01696, equation (15), under the pseudoinverse convention of footnote 3. -/
theorem conjTranspose_mixedPolarIsoMatrix_mul {l r : ℕ}
    (L : MPSChainTensor (Fin d) (Fin D) l) (A : MPSTensor d D)
    (R : MPSChainTensor (Fin d) (Fin D) r) :
    (mixedPolarIsoMatrix L A R)ᴴ * mixedPolarIsoMatrix L A R =
      MPSTensor.polarSupportMatrix (MPSChainTensor.eval (mixedChain L A R)) := by
  simp only [mixedPolarIsoMatrix, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul_equiv,
    MPSTensor.conjTranspose_polarIsoMatrix_mul_polarIsoMatrix]
  rfl

/-- Restricting the polar input to any orthonormal support coordinates gives a genuine
central isometry and isometric inward chains, with every bond bounded by `D²`.

Source: arXiv:2307.01696, footnotes 3–4 to equations (13)–(15). -/
theorem exists_mixed_sequential_polarIsoMatrix_on_support {l r s : ℕ} (hD : 0 < D)
    (L : MPSChainTensor (Fin d) (Fin D) l) (A : MPSTensor d D)
    (R : MPSChainTensor (Fin d) (Fin D) r)
    (J : Matrix (Fin (D * D)) (Fin s) ℂ) (hJ : J.IsIsometry)
    (hPJ : MPSTensor.polarSupportMatrix (MPSChainTensor.eval (mixedChain L A R)) *
      J = J) :
    HasMixedSequentialFactorization hD (mixedPolarIsoMatrix L A R * J) := by
  have hV : (mixedPolarIsoMatrix L A R * J).IsIsometry := by
    change (mixedPolarIsoMatrix L A R * J)ᴴ * (mixedPolarIsoMatrix L A R * J) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (mixedPolarIsoMatrix L A R)ᴴ,
      conjTranspose_mixedPolarIsoMatrix_mul, hPJ]
    exact hJ
  obtain ⟨G, hG⟩ := exists_mixedPolarIsoMatrix_eq_mixedProductMap L A R
  rw [hG, ← mixedProductMap_mul] at hV ⊢
  exact exists_mixed_isometric_factorization hD L A R _ hV

/-- Every blocked tensor, including a non-injective one, has a mixed sequential
factorization on its actual polar support. The input has exactly that support,
and multiplication by its adjoint reconstructs the full polar partial isometry.

Source: arXiv:2307.01696, footnotes 3–4 to equations (13)–(15). -/
theorem exists_mixed_sequential_polar_support_of_split {l r : ℕ} (hD : 0 < D)
    (L : MPSChainTensor (Fin d) (Fin D) l) (A : MPSTensor d D)
    (R : MPSChainTensor (Fin d) (Fin D) r) :
    ∃ (s : ℕ) (J : Matrix (Fin (D * D)) (Fin s) ℂ),
      s ≤ D * D ∧ J.IsIsometry ∧
      J * Jᴴ = MPSTensor.polarSupportMatrix
        (MPSChainTensor.eval (mixedChain L A R)) ∧
      HasMixedSequentialFactorization hD (mixedPolarIsoMatrix L A R * J) ∧
      (mixedPolarIsoMatrix L A R * J) * Jᴴ = mixedPolarIsoMatrix L A R := by
  let B := MPSChainTensor.eval (mixedChain L A R)
  have hP : IsOrthogonalProjection (MPSTensor.polarSupportMatrix B) :=
    ⟨MPSTensor.isHermitian_polarSupportMatrix B, MPSTensor.polarSupportMatrix_mul_self B⟩
  obtain ⟨s, J, hJ, hRange⟩ := hP.exists_range_isometry
  have hs : s ≤ D * D := by
    calc
      s = Matrix.rank (Jᴴ * J) := by rw [hJ]; simp
      _ ≤ Matrix.rank Jᴴ := Matrix.rank_mul_le_left _ _
      _ ≤ D * D := by simpa using Matrix.rank_le_card_width Jᴴ
  have hPJ : MPSTensor.polarSupportMatrix B * J = J := by
    rw [← hRange, Matrix.mul_assoc, hJ, Matrix.mul_one]
  refine ⟨s, J, hs, hJ, hRange,
    exists_mixed_sequential_polarIsoMatrix_on_support hD L A R J hJ hPJ, ?_⟩
  rw [Matrix.mul_assoc, hRange]
  exact Matrix.mul_eq_self_of_conjTranspose_mul_self_eq
    (conjTranspose_mixedPolarIsoMatrix_mul L A R) hP.1 hP.2

/-- The polar partial isometry of any site-dependent chain can be prepared on its
actual support by inward isometric sweeps meeting at any chosen physical site.
Both endpoint choices are included; no injectivity or nonzero-rank hypothesis is needed.

Source: arXiv:2307.01696, footnotes 3–4 to equations (13)–(15). -/
theorem exists_mixed_sequential_polar_support {l r : ℕ} (hD : 0 < D)
    (A : MPSChainTensor (Fin d) (Fin D) (l + (r + 1))) :
    ∃ (s : ℕ) (J : Matrix (Fin (D * D)) (Fin s) ℂ),
      s ≤ D * D ∧ J.IsIsometry ∧
      J * Jᴴ = MPSTensor.polarSupportMatrix (MPSChainTensor.eval A) ∧
      HasMixedSequentialFactorization hD
        ((Matrix.reindex (mixedConfigurationEquiv d l r).symm (Equiv.refl _)
            (MPSTensor.polarIsoMatrix (MPSChainTensor.eval A))) * J) ∧
      (MPSTensor.polarIsoMatrix (MPSChainTensor.eval A) * J) * Jᴴ =
        MPSTensor.polarIsoMatrix (MPSChainTensor.eval A) := by
  obtain ⟨L, M, R, hA⟩ := exists_eq_mixedChain A
  obtain ⟨s, J, hs, hJ, hRange, hFac, _⟩ :=
    exists_mixed_sequential_polar_support_of_split hD L M R
  refine ⟨s, J, hs, hJ, by simpa only [hA] using hRange,
    by simpa only [mixedPolarIsoMatrix, hA] using hFac, ?_⟩
  rw [Matrix.mul_assoc, hRange, hA]
  exact Matrix.mul_eq_self_of_conjTranspose_mul_self_eq
    (MPSTensor.conjTranspose_polarIsoMatrix_mul_polarIsoMatrix _)
    (MPSTensor.isHermitian_polarSupportMatrix _)
    (MPSTensor.polarSupportMatrix_mul_self _)

/-! ### Counterexample to the full-input pseudoinverse claim -/

/-- A dimension-compatible normal witness for the failure of the full-input
pseudoinverse assertion in arXiv:2307.01696, footnote 3 to equations (13)–(15). -/
noncomputable def mixedPolarFullInputCounterexample : MPSTensor 4 2 :=
  ![Complex.invSqrtTwo • 1,
    Complex.invSqrtTwo • Matrix.single 0 1 1,
    Complex.invSqrtTwo • Matrix.single 1 0 1, 0]

private theorem counterexample_basis_product (i j : Fin 2) :
    ∃ u v : Fin 4,
      mixedPolarFullInputCounterexample u * mixedPolarFullInputCounterexample v =
        (2 : ℂ)⁻¹ • Matrix.single i j 1 := by
  fin_cases i <;> fin_cases j
  · refine ⟨1, 2, ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [mixedPolarFullInputCounterexample, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single, Complex.invSqrtTwo_mul_self]
  · refine ⟨0, 1, ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [mixedPolarFullInputCounterexample, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single, Complex.invSqrtTwo_mul_self]
  · refine ⟨0, 2, ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [mixedPolarFullInputCounterexample, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single, Complex.invSqrtTwo_mul_self]
  · refine ⟨2, 1, ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [mixedPolarFullInputCounterexample, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single, Complex.invSqrtTwo_mul_self]

/-- The witness is nonzero, unital, trace preserving and normal, yet its actual
polar partial isometry fails the full-input isometry equation. The dimensions
satisfy the source's capacity condition `4 = 2²` at one physical site.

Source: counterexample to the non-injective pseudoinverse extension in
arXiv:2307.01696, footnote 3 to equations (13)–(15). -/
theorem mixedPolarFullInputCounterexample_spec :
    let B := mixedPolarFullInputCounterexample
    B ≠ 0 ∧ (∑ i, B i * (B i)ᴴ = 1) ∧ (∑ i, (B i)ᴴ * B i = 1) ∧
      Kraus.IsNormal B ∧ ¬ (MPSTensor.polarIsoMatrix B).IsIsometry := by
  dsimp only
  let B := mixedPolarFullInputCounterexample
  have hU : ∑ i, B i * (B i)ᴴ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [B, mixedPolarFullInputCounterexample, Fin.sum_univ_succ,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.conjTranspose_apply,
        Complex.invSqrtTwo_mul_self]
  have hTP : ∑ i, (B i)ᴴ * B i = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [B, mixedPolarFullInputCounterexample, Fin.sum_univ_succ,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, Matrix.conjTranspose_apply,
        Complex.invSqrtTwo_mul_self]
  have hNormal : Kraus.IsNormal B := by
    refine ⟨2, by omega, ?_⟩
    apply (Submodule.eq_top_iff_forall_basis_mem
      (Matrix.stdBasis ℂ (Fin 2) (Fin 2))).2
    rintro ⟨i, j⟩
    rw [Matrix.stdBasis_eq_single]
    obtain ⟨u, v, huv⟩ := counterexample_basis_product i j
    have hmem : B u * B v ∈ Kraus.wordSpan B 2 := by
      simpa [Kraus.evalWord] using Kraus.evalWord_mem_wordSpan B [u, v]
    have h := Submodule.smul_mem (Kraus.wordSpan B 2) (2 : ℂ) hmem
    simpa only [B, huv, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using h
  have hNot : ¬ (MPSTensor.polarIsoMatrix B).IsIsometry := by
    obtain ⟨G, hG⟩ := MPSTensor.exists_polarIsoMatrix_eq_sum B
    have hrow : ∀ x, MPSTensor.polarIsoMatrix B 3 x = 0 := by
      intro x
      rw [hG]
      simp [B, mixedPolarFullInputCounterexample]
    intro hIso
    change (MPSTensor.polarIsoMatrix B)ᴴ * MPSTensor.polarIsoMatrix B = 1 at hIso
    have hCo := mul_eq_one_comm.mp hIso
    have hEntry := congrFun (congrFun hCo (3 : Fin 4)) (3 : Fin 4)
    simp [Matrix.mul_apply, hrow] at hEntry
  refine ⟨?_, hU, hTP, hNormal, hNot⟩
  intro hB
  have h := congrFun (congrFun (congrFun hB 0) 0) 0
  exact Complex.invSqrtTwo_ne_zero (by simpa [mixedPolarFullInputCounterexample] using h)

end MPSPreparation
