/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.FullIntervalViability
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.ManyBody.Sites.OperatorSchmidtRank
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Core spectral and trimming estimates for the 2-local affine filter

This module supplies the four core ingredients for the Step 3 affine filter-and-trim root
refinement of ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1640):

1. `isOpenMPS_affineFilterMatrix`: the exact 2-local affine filter `1 - A⁻¹ • H` of any
   nearest-neighbour bond interaction has open-boundary MPO bond dimension at most `q² + 2`.
2. `norm_hamiltonian_sub_minEigenvalue_le_length` and `bond_hamiltonian_eigenvalues_bounds`:
   spectral range `[0, L]` and norm bound `‖H - E₀ I‖ ≤ L` for `0 ≤ h_i ≤ 1`.
3. `norm_starProjection_sub_trimProj_le`: one collective trim of a full-chain subspace `V`
   maps every `v ∈ V` to `u ∈ Trim_ξ(V)` with `‖u‖ ≤ ‖v‖` and in-band leakage
   `‖P_{G₁}(v - u)‖ ≤ (ξ √((L - 1) Dref²) + √ε) ‖v‖` relative to any open-MPS reference `Uref`
   that is `ε`-close to `G₁`.
4. `affineFilter_spectral_properties`: spectral invariance, projection commutation, norm bounds,
   and normalized reverse trajectory `h_0, …, h_τ ∈ G(c₀)` for `K = 1 - A⁻¹ • H`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open scoped BigOperators ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw Matrix

section AffineFilterMPO

/-- Scale `A = 2 (L + η_LD + 1)` for the exact 2-local affine filter `K = 1 - A⁻¹ • H`, ensuring
`1 / 2 ≤ 1 - λ / A ≤ 1` for every eigenvalue `λ ∈ [0, L]` and `A - E₀ - c₀ ≥ A / 2`.
Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
def affineFilterScale (L : ℕ) (etaLD : ℝ) : ℝ :=
  2 * ((L : ℝ) + etaLD + 1)

/-- The exact 2-local affine filter matrix `1 - A⁻¹ • H` of a nearest-neighbour bond interaction.
ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
noncomputable def affineFilterMatrix {L q : ℕ} (Φ : ManyBody.BondInteraction L q) (A : ℝ) :
    Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  1 - ((A⁻¹ : ℝ) : ℂ) • Φ.hamiltonian

/-- The exact 2-local affine filter as a continuous linear map on the chain Hilbert space.
ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
noncomputable def affineFilterCLM {L q : ℕ} (Φ : ManyBody.BondInteraction L q) (A : ℝ) :
    EuclideanSpace ℂ (Fin L → Fin q) →L[ℂ] EuclideanSpace ℂ (Fin L → Fin q) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) (affineFilterMatrix Φ A)

/-- **Constant open-MPO bond of the exact 2-local affine filter `1 - A⁻¹ • H`.** Across every
internal chain cut `[0, k)`, the left-supported terms combine with `1` into one operator of rank
at most `1`, the right-supported terms combine into one operator of rank at most `1`, and the
unique crossing bond `{k - 1, k}` has operator-Schmidt rank at most `q²`, giving open-MPO bond
dimension at most `q² + 2`. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
lines 1634–1640. -/
theorem isOpenMPS_affineFilterMatrix {L q : ℕ} (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (A : ℝ) :
    IsOpenMPS L (q * q) (q ^ 2 + 2) (fun w ↦ affineFilterMatrix Φ A
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
  classical
  cases L with
  | zero =>
    rw [MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
    intro k _ hkL; omega
  | succ N =>
    rw [MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
    intro k hk0 hkL
    let X : Finset (Fin (N + 1)) := interval (N + 1) 0 k
    let c : ℂ := -((A⁻¹ : ℝ) : ℂ)
    let Ileft : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.val + 1 < k
    let Iright : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ k ≤ i.val
    let icross : Fin N := ⟨k - 1, by omega⟩
    have hdisjLR : Disjoint Ileft Iright := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hnotmem : icross ∉ Ileft ∪ Iright := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, icross, Ileft,
        Iright]
      omega
    have huniv : (Finset.univ : Finset (Fin N)) = insert icross (Ileft ∪ Iright) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff, Fin.ext_iff, icross, Ileft, Iright]
      omega
    let ML := (1 : Matrix (Fin (N + 1) → Fin q) _ ℂ) + ∑ i ∈ Ileft, c • Φ.term i
    let MR := ∑ i ∈ Iright, c • Φ.term i
    let MC := c • Φ.term icross
    have hsplit : affineFilterMatrix Φ A = ML + MR + MC := by
      have hneg : affineFilterMatrix Φ A = 1 + c • ∑ i : Fin N, Φ.term i := by
        unfold affineFilterMatrix; rw [sub_eq_add_neg, ← neg_smul]; rfl
      rw [hneg, huniv, Finset.sum_insert hnotmem, Finset.sum_union hdisjLR,
        smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
      dsimp only [ML, MR, MC]; abel
    have hMLsupp : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) ML X := by
      change ML ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) X
      refine add_mem (one_mem _) (sum_mem fun i hi ↦ ?_)
      have hilt : i.val + 1 < k := (Finset.mem_filter.mp hi).2
      refine Subalgebra.smul_mem _ ((ManyBody.supportedOperators_mono (X := fun _ ↦ Fin q) ?_)
        (Φ.term_mem_supportedOperators_chainBond i)) c
      intro v hv
      simp only [ManyBody.chainBond, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [X, mem_interval, Nat.zero_le, true_and]
      rcases hv with rfl | rfl <;> simp <;> omega
    have hMRsupp : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) MR Xᶜ := by
      change MR ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) Xᶜ
      refine sum_mem fun i hi ↦ ?_
      have hik : k ≤ i.val := (Finset.mem_filter.mp hi).2
      refine Subalgebra.smul_mem _ ((ManyBody.supportedOperators_mono (X := fun _ ↦ Fin q) ?_)
        (Φ.term_mem_supportedOperators_chainBond i)) c
      intro v hv
      simp only [ManyBody.chainBond, Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_compl, X, mem_interval, Nat.zero_le, true_and, not_lt]
      rcases hv with rfl | rfl <;> simp <;> omega
    have hMLrank := hMLsupp.operatorSchmidtRank_cutOperator_le_one (Or.inl le_rfl)
    have hMRrank := hMRsupp.operatorSchmidtRank_cutOperator_le_one (Or.inr disjoint_compl_left)
    have hMCrank : operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) X MC) ≤
        q ^ 2 := by
      have hterm := Φ.term_mem_supportedOperators_chainBond icross
      exact (operatorSchmidtRank_smul_le c _).trans
        ((hterm.operatorSchmidtRank_cutOperator_le_pow_card hq).trans
          (Nat.pow_le_pow_right hq Finset.card_le_two))
    have hadd (P Q : Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ) :
        ManyBody.cutOperator (X := fun _ ↦ Fin q) X (P + Q) =
          ManyBody.cutOperator (X := fun _ ↦ Fin q) X P +
            ManyBody.cutOperator (X := fun _ ↦ Fin q) X Q := rfl
    rw [hsplit, hadd, hadd]
    have h1 := (operatorSchmidtRank_add_le _ _).trans
      (Nat.add_le_add ((operatorSchmidtRank_add_le _ _).trans (Nat.add_le_add hMLrank hMRrank))
        hMCrank)
    omega

end AffineFilterMPO

section SpectralBounds

/-- Spectral range `[0, L]` of a nearest-neighbour Hamiltonian with `0 ≤ h_i ≤ 1`. Supporting
ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
theorem bond_hamiltonian_eigenvalues_bounds {L q : ℕ} (hq : 0 < q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    0 ≤ minEigenvalue hRaw ∧ minEigenvalue hRaw ≤ (L : ℝ) ∧
      ∀ j, 0 ≤ hRaw.eigenvalues j ∧ hRaw.eigenvalues j ≤ (L : ℝ) := by
  intro config hRaw
  let : Nonempty (Fin L → Fin q) := config
  have hpsd : Φ.hamiltonian.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ ↦ h0 i)
  have hsubPsd : ((((L - 1 : ℕ) : ℂ) • (1 : Matrix (Fin L → Fin q) _ ℂ)) -
      Φ.hamiltonian).PosSemidef := by
    have hsum : ∑ i : Fin (L - 1), ((1 : Matrix (Fin L → Fin q) _ ℂ) - Φ.term i) =
        (((L - 1 : ℕ) : ℂ) • (1 : Matrix (Fin L → Fin q) _ ℂ)) - Φ.hamiltonian := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ]; rfl
    exact Matrix.nonneg_iff_posSemidef.mp (hsum ▸ Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (h1 i))
  have heigLe (j : Fin L → Fin q) : hRaw.eigenvalues j ≤ (L : ℝ) := by
    let u := hRaw.eigenvectorBasis j
    let uf : (Fin L → Fin q) → ℂ := fun x ↦ u.ofLp x
    have hu_norm : ‖u‖ = 1 := hRaw.eigenvectorBasis.orthonormal.1 j
    have hu_inner : star uf ⬝ᵥ uf = 1 := by
      have hdot : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hdot
    have hu_eig : Φ.hamiltonian *ᵥ uf = (hRaw.eigenvalues j : ℂ) • uf := by
      have hlin := hRaw.toEuclideanCLM_eigenvectorBasis j
      ext x; exact congrArg (fun v : EuclideanSpace ℂ (Fin L → Fin q) ↦ v.ofLp x) hlin
    have hq0 := hsubPsd.dotProduct_mulVec_nonneg uf
    have hval : star uf ⬝ᵥ ((((L - 1 : ℕ) : ℂ) • (1 : Matrix (Fin L → Fin q) _ ℂ)) -
        Φ.hamiltonian) *ᵥ uf = ((L - 1 : ℕ) : ℂ) - (hRaw.eigenvalues j : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu_eig, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, hu_inner, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [hval] at hq0
    have hre : 0 ≤ (((L - 1 : ℕ) : ℂ) - (hRaw.eigenvalues j : ℂ)).re := (RCLike.nonneg_iff.mp hq0).1
    simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re] at hre
    have hLm1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
    linarith only [hre, hLm1]
  obtain ⟨j0, hj0⟩ := minEigenvalue_achieved hRaw
  refine ⟨hj0 ▸ hpsd.eigenvalues_nonneg j0, hj0 ▸ heigLe j0,
    fun j ↦ ⟨hpsd.eigenvalues_nonneg j, heigLe j⟩⟩

section DiagonalOperators

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coordinates of `K x` for an operator that is diagonal in an orthonormal basis. -/
private theorem inner_apply_of_diagonal (b : OrthonormalBasis ι ℂ E) {K : E →L[ℂ] E} {ev : ι → ℝ}
    (hK : ∀ j, K (b j) = ((ev j : ℝ) : ℂ) • b j) (j : ι) (x : E) :
    inner ℂ (b j) (K x) = ((ev j : ℝ) : ℂ) * inner ℂ (b j) x := by
  classical
  conv_lhs => rw [← b.sum_repr' x, map_sum, inner_sum]
  rw [Finset.sum_eq_single j]
  · rw [map_smul, hK, inner_smul_right, inner_smul_right, b.inner_eq_one, mul_one, mul_comm]
  · intro i _ hij
    rw [map_smul, hK, inner_smul_right, inner_smul_right, b.inner_eq_zero hij.symm, mul_zero,
      mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- An operator that is diagonal in an orthonormal basis scales `x` by at most `c` when its
entries are at most `c` in absolute value on the support of `x`. -/
private theorem norm_apply_le_of_diagonal (b : OrthonormalBasis ι ℂ E) {K : E →L[ℂ] E}
    {ev : ι → ℝ} (hK : ∀ j, K (b j) = ((ev j : ℝ) : ℂ) • b j) {c : ℝ} (hc : 0 ≤ c) (x : E)
    (h : ∀ j, inner ℂ (b j) x = 0 ∨ |ev j| ≤ c) : ‖K x‖ ≤ c * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp ?_
  rw [← b.sum_sq_norm_inner_right (K x), mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [inner_apply_of_diagonal b hK, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  rcases h j with h0 | hj
  · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hj 2) (sq_nonneg _)

/-- An operator that is diagonal in an orthonormal basis scales `x` by at least `c` when its
entries are at least `c` on the support of `x`. -/
private theorem le_norm_apply_of_diagonal (b : OrthonormalBasis ι ℂ E) {K : E →L[ℂ] E}
    {ev : ι → ℝ} (hK : ∀ j, K (b j) = ((ev j : ℝ) : ℂ) • b j) {c : ℝ} (hc : 0 ≤ c) (x : E)
    (h : ∀ j, inner ℂ (b j) x = 0 ∨ c ≤ ev j) : c * ‖x‖ ≤ ‖K x‖ := by
  refine (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _) two_ne_zero).mp ?_
  rw [← b.sum_sq_norm_inner_right (K x), mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [inner_apply_of_diagonal b hK, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  rcases h j with h0 | hj
  · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (hj.trans (le_abs_self _)) 2)
      (sq_nonneg _)

end DiagonalOperators

/-- For a nonnegative bond interaction with `0 ≤ h_i ≤ 1`, `‖H - E₀ I‖ ≤ L`. Supporting ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`), lines 1869–1878. -/
theorem norm_hamiltonian_sub_minEigenvalue_le_length {L q : ℕ} (hq : 0 < q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
      (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)‖ ≤ (L : ℝ) := by
  intro config hRaw
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨hE0, _, heig⟩ := bond_hamiltonian_eigenvalues_bounds hq Φ h0 h1
  let H0 := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
    (Φ.hamiltonian - (minEigenvalue hRaw : ℂ) • 1)
  have h1id (u : EuclideanSpace ℂ (Fin L → Fin q)) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin L → Fin q) _ ℂ) u = u := by
    ext x; simp [Matrix.toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg L)
  intro x
  refine norm_apply_le_of_diagonal (K := H0) hRaw.eigenvectorBasis
    (ev := fun j ↦ hRaw.eigenvalues j - minEigenvalue hRaw) (fun j ↦ ?_) (Nat.cast_nonneg L) x
    fun j ↦ Or.inr ?_
  · dsimp only [H0]
    rw [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, h1id,
      hRaw.toEuclideanCLM_eigenvectorBasis, Complex.ofReal_sub, sub_smul]
    rfl
  · rw [abs_of_nonneg (sub_nonneg.mpr (minEigenvalue_le hRaw j))]
    linarith only [(heig j).2, hE0]

end SpectralBounds

section TrimLeakageAndTrajectory

/-- **In-band projection bound for one collective trim.** Given a full-interval subspace `V`,
a target `G₁`, and an open-MPS reference `Uref` that is `eps`-close to `G₁` with bond at most
`Dref`, applying the collective trimming projection of `intervalTrimSubspace L q 0 L xi` maps any
`v ∈ nativeFullIntervalSpace L q V` to `u` in the trimmed subspace with `‖u‖ ≤ ‖v‖` and
`‖G₁.starProjection (v - u)‖ ≤ (xi √((L - 1) Dref²) + √eps) ‖v‖`. Supporting ALVV,
arXiv:1602.08828v2, Lemma `lem:trimming` (lines 660–697) and Figure `fig:algo1` (lines 1634–1640).
-/
theorem norm_starProjection_sub_trimProj_le {L q Dref : ℕ} (hDref : 1 ≤ Dref)
    {xi eps : ℝ} (hxi : 0 < xi)
    (V : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))
    {G₁ Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))}
    (hUG : Submodule.IsCloseTo eps Uref G₁)
    (hU : ∀ y ∈ Uref, IsOpenMPS L q Dref (fun z ↦ y z))
    {v : EuclideanSpace ℂ (Fin L → Fin q)} (hv : v ∈ nativeFullIntervalSpace L q V) :
    let b := stdOrthonormalBasis ℂ V
    ∃ u ∈ nativeFullIntervalSpace L q (intervalTrimSubspace L q 0 L xi (fun i ↦ (b i : _))),
      ‖u‖ ≤ ‖v‖ ∧
      ‖G₁.starProjection (v - u)‖ ≤
        (xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) + Real.sqrt eps) * ‖v‖ := by
  intro b
  let D := intervalTrimCut L 0 L
  let F := Entropy.regionConfigurationSplit q (interval L 0 L)
  let t : Fin (Module.finrank ℂ V) → EuclideanSpace ℂ (interval L 0 L → Fin q) :=
    fun i ↦ (b i : _)
  rcases isEmpty_or_nonempty (interval L 0 L → Fin q) with hempty | ⟨⟨σ₀⟩⟩
  · have hv0 : v = 0 := F.injective (by ext ⟨a, _⟩; exact isEmptyElim a)
    exact ⟨0, zero_mem _, by simp, by simp [hv0]⟩
  -- the trimmed vector is `u = (Q ⊗ 1) v`, and `v - u = ((1 - Q) ⊗ 1) v`
  let Q := Entropy.trimProj D xi t (L - 0 - 1)
  have hw : F v ∈ Submodule.prodExt V ({v // v ∉ interval L 0 L} → Fin q) := by
    rw [← map_nativeFullIntervalSpace_regionConfigurationSplit V]
    exact ⟨v, hv, rfl⟩
  obtain ⟨u, hu, hFu⟩ : Matrix.leftApply Q (F v) ∈
      (nativeFullIntervalSpace L q (intervalTrimSubspace L q 0 L xi t)).map
        F.toLinearEquiv.toLinearMap := by
    rw [map_nativeFullIntervalSpace_regionConfigurationSplit]
    exact Entropy.leftApply_trimProj_mem_prodExt b hw _
  replace hFu : F u = Matrix.leftApply Q (F v) := hFu
  have hFvu : F (v - u) = Matrix.leftApply (1 - Q) (F v) := by
    rw [map_sub, hFu, Matrix.leftApply_sub, Matrix.leftApply_one]
  obtain ⟨hQh, hQi, -, -⟩ := Entropy.trimProj_props (u := t) (intervalTrimCut_mono L 0 L) hxi
    σ₀ (L - 0 - 1)
  have hpy := Matrix.norm_leftApply_sq_add_norm_leftApply_one_sub_sq hQh hQi (F v)
  rw [← hFu, ← hFvu, F.norm_map, F.norm_map, F.norm_map] at hpy
  refine ⟨u, hu, le_of_sq_le_sq (by linarith only [hpy, sq_nonneg ‖v - u‖]) (norm_nonneg v), ?_⟩
  have hvu : ‖v - u‖ ≤ ‖v‖ :=
    le_of_sq_le_sq (by linarith only [hpy, sq_nonneg ‖u‖]) (norm_nonneg v)
  -- the removed part pairs weakly with every vector of the reference
  have hpair (r : EuclideanSpace ℂ (Fin L → Fin q)) (hr : r ∈ Uref) : ‖inner ℂ (v - u) r‖ ≤
      xi * √(((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) * ‖v‖ * ‖r‖ := by
    have htel : F (v - u) = ∑ j ∈ Finset.range (L - 0 - 1),
        Matrix.leftApply (Entropy.trimDiff D xi t j) (F v) := by
      simp_rw [Entropy.trimDiff, Matrix.leftApply_sub]
      rw [Finset.sum_range_sub', Entropy.trimProj_zero, hFvu, Matrix.leftApply_sub]
    have hrank (j : ℕ) (hj : j ∈ Finset.range (L - 0 - 1)) : Matrix.schmidtRank (WithLp.ofLp
        (Entropy.cutEnvVector (n := fun _ : interval L 0 L ↦ q) (D j) (F r))) ≤ Dref ^ 2 := by
      simpa only [max_eq_right hDref] using
        schmidtRank_cutEnvVector_interval_le (hU r hr) 0 L j
          (by have := Finset.mem_range.mp hj; omega)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (L - 0 - 1)) (fun _ ↦ (1 : ℝ))
      fun j ↦ ‖Matrix.leftApply (Entropy.trimDiff D xi t j) (F r)‖
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      at hcs
    have horth := Real.sqrt_le_sqrt (Entropy.sum_norm_leftApply_trimDiff_sq_le (u := t)
      (intervalTrimCut_mono L 0 L) hxi σ₀ (L - 0 - 1) (F r))
    rw [Real.sqrt_sq (norm_nonneg _)] at horth
    rw [← F.inner_map_map, htel, sum_inner]
    refine (norm_sum_le_of_le _ fun j hj ↦ Entropy.norm_inner_leftApply_trimDiff_le
      (intervalTrimCut_mono L 0 L) hxi σ₀ b hw j (hrank j hj)).trans ?_
    rw [← Finset.mul_sum, ← F.norm_map v, ← F.norm_map r, Real.sqrt_mul (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left horth
      (Real.sqrt_nonneg _))) (by positivity)).trans_eq ?_
    rw [Nat.sub_zero]; ring
  -- pair `v - u` with `z = P (v - u)`, and split `z` along the reference
  set z := G₁.starProjection (v - u) with hz
  have hself : ‖z‖ ^ 2 = ‖inner ℂ (v - u) z‖ := by
    have h := G₁.inner_starProjection_left_eq_right (v - u) z
    rw [G₁.starProjection_eq_self_iff.mpr (G₁.starProjection_apply_mem _), ← hz,
      inner_self_eq_norm_sq_to_K] at h
    rw [← h]; simp
  have hzr : ‖z - Uref.starProjection z‖ ≤ √eps * ‖z‖ := by
    have hclose := (Submodule.isCloseTo_iff.mp hUG) z (G₁.starProjection_apply_mem _)
    have hpyz := Submodule.norm_sq_eq_add_norm_sq_starProjection z Uref
    rw [Submodule.starProjection_orthogonal_val] at hpyz
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul' _ (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (by linarith only [hclose, hpyz])
  have hbound : ‖z‖ ^ 2 ≤
      (xi * √(((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) + √eps) * ‖v‖ * ‖z‖ := by
    calc ‖z‖ ^ 2 = ‖inner ℂ (v - u) (Uref.starProjection z) +
          inner ℂ (v - u) (z - Uref.starProjection z)‖ := by
          rw [← inner_add_right, add_sub_cancel, hself]
      _ ≤ xi * √(((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) * ‖v‖ * ‖z‖ + ‖v‖ * (√eps * ‖z‖) :=
          norm_add_le_of_le ((hpair _ (Uref.starProjection_apply_mem z)).trans (by
              gcongr; exact Uref.norm_starProjection_apply_le z))
            ((norm_inner_le_norm _ _).trans (by gcongr))
      _ = _ := by ring
  rcases (norm_nonneg z).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h

/-- A vector is orthogonal to the span of the basis vectors with eigenvalue at most `c` exactly
when its coordinates on these vectors vanish. -/
private theorem mem_orthogonal_spectralSpanLE_iff {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ E) (a : ι → ℝ) (c : ℝ) (x : E) :
    x ∈ (Submodule.spectralSpanLE b a c)ᗮ ↔ ∀ j, a j ≤ c → inner ℂ (b j) x = 0 := by
  constructor
  · intro hx j hj
    exact (Submodule.mem_orthogonal _ _).mp hx (b j)
      (Submodule.subset_span ⟨j, hj, rfl⟩)
  · intro hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← b.sum_repr' y, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left]
    by_cases hj : a j ≤ c
    · rw [hx j hj, mul_zero]
    · rw [← b.repr_apply_apply y j,
        (Submodule.mem_spectralSpanLE_iff b a c y).mp hy j (lt_of_not_ge hj), map_zero, zero_mul]

/-- **Spectral properties and normalized reverse trajectory of `1 - A⁻¹ • H`** for an operator
`H` with eigenvalues `a j ≥ E₀` in an orthonormal basis: the statement of
`affineFilter_spectral_properties` in a general inner product space. Supporting ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
private theorem affine_diagonal_spectral_properties {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ E) (a : ι → ℝ) {K : E →L[ℂ] E} {A E0 c₀ c₁ : ℝ}
    (hKeig : ∀ j, K (b j) = ((1 - a j / A : ℝ) : ℂ) • b j) (hApos : 0 < A)
    (hmin : ∀ j, E0 ≤ a j) (hev_nn : ∀ j, 0 ≤ 1 - a j / A)
    (hlam0_pos : 0 < 1 - (E0 + c₀) / A) (hlam1_nn : 0 ≤ 1 - (E0 + c₁) / A)
    (hlamMax_nn : 0 ≤ 1 - E0 / A) :
    let G0 := Submodule.spectralSpanLE b a (E0 + c₀)
    let G1 := Submodule.spectralSpanLE b a (E0 + c₁)
    let lam0 := 1 - (E0 + c₀) / A
    let lam1 := 1 - (E0 + c₁) / A
    let lamMax := 1 - E0 / A
    (∀ x, G1.starProjection (K x) = K (G1.starProjection x)) ∧
    (∀ x, G1ᗮ.starProjection (K x) = K (G1ᗮ.starProjection x)) ∧
    (∀ x, ‖K x‖ ≤ lamMax * ‖x‖) ∧
    (∀ x ∈ G1ᗮ, ‖K x‖ ≤ lam1 * ‖x‖) ∧
    ∀ (τ : ℕ) (g : E), g ∈ G0 → ‖g‖ = 1 →
      ∃ (htraj : ℕ → E) (ct : ℕ → ℝ),
        (∀ n ≤ τ, htraj n ∈ G0 ∧ ‖htraj n‖ = 1) ∧ htraj τ = g ∧
        ∀ n < τ, lam0 ≤ ct n ∧ ((ct n)⁻¹ : ℝ) • K (htraj n) = htraj (n + 1) := by
  intro G0 G1 lam0 lam1 lamMax
  have hKinner (j : ι) (x : E) :
      inner ℂ (b j) (K x) = ((1 - a j / A : ℝ) : ℂ) * inner ℂ (b j) x :=
    inner_apply_of_diagonal b hKeig j x
  have hmem_coord (c : ℝ) (x : E) :
      x ∈ Submodule.spectralSpanLE b a c ↔
        ∀ j, c < a j → inner ℂ (b j) x = 0 := by
    simp only [Submodule.mem_spectralSpanLE_iff, OrthonormalBasis.repr_apply_apply]
  have horth_coord (c : ℝ) (x : E) :
      x ∈ (Submodule.spectralSpanLE b a c)ᗮ ↔
        ∀ j, a j ≤ c → inner ℂ (b j) x = 0 :=
    mem_orthogonal_spectralSpanLE_iff _ _ c x
  have hKG1 : ∀ x ∈ G1, K x ∈ G1 := fun x hx ↦ (hmem_coord _ _).mpr fun j hj ↦ by
    rw [hKinner, (hmem_coord _ _).mp hx j hj, mul_zero]
  have hKG1o : ∀ x ∈ G1ᗮ, K x ∈ G1ᗮ := fun x hx ↦ (horth_coord _ _).mpr fun j hj ↦ by
    rw [hKinner, (horth_coord _ _).mp hx j hj, mul_zero]
  have hcomm1 (x : E) :
      G1.starProjection (K x) = K (G1.starProjection x) := by
    have hdecomp : x = G1.starProjection x + G1ᗮ.starProjection x :=
      (G1.starProjection_add_starProjection_orthogonal x).symm
    conv_lhs => rw [hdecomp, map_add, map_add]
    rw [G1.starProjection_eq_self_iff.mpr (hKG1 _ (G1.starProjection_apply_mem x)),
      G1.starProjection_apply_eq_zero_iff.mpr (hKG1o _ (G1ᗮ.starProjection_apply_mem x)), add_zero]
  have hcomm2 (x : E) :
      G1ᗮ.starProjection (K x) = K (G1ᗮ.starProjection x) := by
    have h1 := G1.starProjection_add_starProjection_orthogonal (K x)
    have h2 := G1.starProjection_add_starProjection_orthogonal x
    have h3 : K (G1.starProjection x) + K (G1ᗮ.starProjection x) = K x := by rw [← map_add, h2]
    rw [hcomm1] at h1; exact add_left_cancel (h1.trans h3.symm)
  refine ⟨hcomm1, hcomm2, ?_, ?_, ?_⟩
  · refine fun x ↦ norm_apply_le_of_diagonal b hKeig hlamMax_nn x fun j ↦ Or.inr ?_
    rw [abs_of_nonneg (hev_nn j)]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (hmin j) hApos.le) 1
  · refine fun x hx ↦ norm_apply_le_of_diagonal b hKeig hlam1_nn x fun j ↦ ?_
    rcases le_or_gt (a j) (E0 + c₁) with hj | hj
    · exact Or.inl ((horth_coord _ _).mp hx j hj)
    · rw [abs_of_nonneg (hev_nn j)]
      exact Or.inr (sub_le_sub_left (div_le_div_of_nonneg_right hj.le hApos.le) 1)
  · intro τ g hgG0 hgnorm
    have hKlow (x : E) (hx : x ∈ G0) : lam0 * ‖x‖ ≤ ‖K x‖ := by
      refine le_norm_apply_of_diagonal b hKeig hlam0_pos.le x fun j ↦ ?_
      rcases le_or_gt (a j) (E0 + c₀) with hj | hj
      · exact Or.inr (sub_le_sub_left (div_le_div_of_nonneg_right hj hApos.le) 1)
      · exact Or.inl ((hmem_coord _ _).mp hx j hj)
    have hKG0 : ∀ x ∈ G0, K x ∈ G0 := fun x hx ↦ (hmem_coord _ _).mpr fun j hj ↦ by
      rw [hKinner, (hmem_coord _ _).mp hx j hj, mul_zero]
    -- `K` is injective on the finite-dimensional space `G0`, hence onto `G0`
    have hsurj : Function.Surjective (K.toLinearMap.restrict hKG0) := by
      refine LinearMap.injective_iff_surjective.mp
        ((injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext (norm_le_zero_iff.mp ?_))
      have hx0 : K x = 0 := congrArg Subtype.val hx
      have h := hKlow x x.property
      rw [hx0, norm_zero] at h
      exact nonpos_of_mul_nonpos_right h hlam0_pos
    -- so every unit vector of `G0` has a unit predecessor in `G0`
    have hpred (y : {y : E // y ∈ G0 ∧ ‖y‖ = 1}) : ∃ (x : {y : E // y ∈ G0 ∧ ‖y‖ = 1}) (c : ℝ),
        lam0 ≤ c ∧ (c⁻¹ : ℝ) • K x = y := by
      obtain ⟨x, hx⟩ := hsurj ⟨y, y.property.1⟩
      have hKx : K x = y := congrArg Subtype.val hx
      have hx0 : 0 < ‖(x : E)‖ := norm_pos_iff.mpr fun h ↦ by
        have := y.property.2
        rw [← hKx, h, map_zero, norm_zero] at this
        exact zero_ne_one this
      refine ⟨⟨((‖(x : E)‖⁻¹ : ℝ) : ℂ) • (x : E), G0.smul_mem _ x.property, ?_⟩,
        ‖(x : E)‖⁻¹, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
      · have h := hKlow x x.property
        rwa [hKx, y.property.2, ← le_div_iff₀ hx0, one_div] at h
      · rw [map_smul, hKx, Complex.coe_smul, smul_smul, inv_inv, mul_inv_cancel₀ hx0.ne', one_smul]
    choose pre c hc hpre using hpred
    refine ⟨fun n ↦ pre^[τ - n] ⟨g, hgG0, hgnorm⟩, fun n ↦ c (pre^[τ - (n + 1)] ⟨g, hgG0, hgnorm⟩),
      fun n _ ↦ (pre^[τ - n] ⟨g, hgG0, hgnorm⟩).property, by simp, fun n hn ↦ ⟨hc _, ?_⟩⟩
    dsimp only
    rw [show τ - n = τ - (n + 1) + 1 by omega, Function.iterate_succ_apply']
    exact hpre _

/-- **Spectral properties and normalized reverse trajectory of `K = 1 - A⁻¹ • H`.** For
`0 ≤ c₀ < c₁ < etaLD` and `A = affineFilterScale L etaLD`, `K` commutes with `G(c₁).starProjection`,
obeys `‖K x‖ ≤ lamMax ‖x‖` globally and `‖K x‖ ≤ lam1 ‖x‖` on `G(c₁)ᗮ`, and for any unit vector
`g ∈ G(c₀)` and `τ : ℕ` admits a unit reverse trajectory `h : ℕ → G(c₀)` with `h τ = g` and
`K (h n) = c_n • h (n + 1)` with `lam0 ≤ c_n` for all `n < τ`. Supporting ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1634–1640. -/
theorem affineFilter_spectral_properties {L q : ℕ} (hq : 0 < q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {etaLD c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hsep : c₀ < c₁) (hc₁ : c₁ < etaLD) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, hq⟩⟩
    let hRaw : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let A := affineFilterScale L etaLD
    let K := affineFilterCLM Φ A
    let G0 := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + c₀)
    let G1 := Submodule.spectralSpanLE hRaw.eigenvectorBasis hRaw.eigenvalues
      (minEigenvalue hRaw + c₁)
    let lam0 := 1 - (minEigenvalue hRaw + c₀) / A
    let lam1 := 1 - (minEigenvalue hRaw + c₁) / A
    let lamMax := 1 - minEigenvalue hRaw / A
    (∀ x, G1.starProjection (K x) = K (G1.starProjection x)) ∧
    (∀ x, G1ᗮ.starProjection (K x) = K (G1ᗮ.starProjection x)) ∧
    (∀ x, ‖K x‖ ≤ lamMax * ‖x‖) ∧
    (∀ x ∈ G1ᗮ, ‖K x‖ ≤ lam1 * ‖x‖) ∧
    ∀ (τ : ℕ) (g : EuclideanSpace ℂ (Fin L → Fin q)), g ∈ G0 → ‖g‖ = 1 →
      ∃ (htraj : ℕ → EuclideanSpace ℂ (Fin L → Fin q)) (ct : ℕ → ℝ),
        (∀ n ≤ τ, htraj n ∈ G0 ∧ ‖htraj n‖ = 1) ∧ htraj τ = g ∧
        ∀ n < τ, lam0 ≤ ct n ∧ ((ct n)⁻¹ : ℝ) • K (htraj n) = htraj (n + 1) := by
  intro config hRaw A K G0 G1 lam0 lam1 lamMax
  let : Nonempty (Fin L → Fin q) := config
  obtain ⟨hE0, hE0L, heig⟩ := bond_hamiltonian_eigenvalues_bounds hq Φ h0 h1
  have hApos : 0 < A := by
    dsimp only [A, affineFilterScale]; linarith only [hc₀, hsep, hc₁, Nat.cast_nonneg (α := ℝ) L]
  have hlam0_pos : 0 < lam0 := by
    dsimp only [lam0]; rw [sub_pos, div_lt_one hApos]
    dsimp only [A, affineFilterScale]
    linarith only [hE0L, hc₀, hsep, hc₁, Nat.cast_nonneg (α := ℝ) L]
  have hlam1_nn : 0 ≤ lam1 := by
    dsimp only [lam1]; rw [sub_nonneg, div_le_one hApos]
    dsimp only [A, affineFilterScale]
    linarith only [hE0L, hc₀, hsep, hc₁, Nat.cast_nonneg (α := ℝ) L]
  have hlamMax_nn : 0 ≤ lamMax := by
    dsimp only [lamMax]; rw [sub_nonneg, div_le_one hApos]
    dsimp only [A, affineFilterScale]
    linarith only [hE0L, hc₀, hsep, hc₁, Nat.cast_nonneg (α := ℝ) L]
  have h1id (u : EuclideanSpace ℂ (Fin L → Fin q)) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin L → Fin q) _ ℂ) u = u := by
    ext x; simp [Matrix.toEuclideanCLM]
  have hKeig (j : Fin L → Fin q) :
      K (hRaw.eigenvectorBasis j) = ((1 - hRaw.eigenvalues j / A : ℝ) : ℂ) •
        hRaw.eigenvectorBasis j := by
    dsimp only [K, affineFilterCLM, affineFilterMatrix]
    rw [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, h1id,
      hRaw.toEuclideanCLM_eigenvectorBasis, smul_smul, Complex.ofReal_sub, Complex.ofReal_one,
      sub_smul, one_smul]
    congr 2; rw [Complex.ofReal_div, div_eq_inv_mul, Complex.ofReal_inv]; rfl
  have hev_nn (j : Fin L → Fin q) : 0 ≤ 1 - hRaw.eigenvalues j / A := by
    rw [sub_nonneg, div_le_one hApos]; dsimp only [A, affineFilterScale]
    linarith only [(heig j).2, hc₀, hsep, hc₁]
  exact affine_diagonal_spectral_properties hRaw.eigenvectorBasis hRaw.eigenvalues hKeig hApos
    (minEigenvalue_le hRaw) hev_nn hlam0_pos hlam1_nn hlamMax_nn

end TrimLeakageAndTrajectory

end TNLean.MPS.AreaLaw.ALVV
