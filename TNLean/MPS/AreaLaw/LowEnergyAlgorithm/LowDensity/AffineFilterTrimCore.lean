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
  let u_vec : Fin (Module.finrank ℂ V) → EuclideanSpace ℂ (interval L 0 L → Fin q) :=
    fun i ↦ (b i : _)
  let Q := Entropy.trimProj (intervalTrimCut L 0 L) xi u_vec (L - 0 - 1)
  let F := Entropy.regionConfigurationSplit q (interval L 0 L)
  let w := F v
  let vloc : EuclideanSpace ℂ (interval L 0 L → Fin q) := (fullIntervalEquiv L q).symm v
  have hvloc : vloc ∈ V := by
    obtain ⟨x, hx, rfl⟩ := hv
    change (fullIntervalEquiv L q).symm (fullIntervalEquiv L q x) ∈ V
    rwa [LinearIsometryEquiv.symm_apply_apply]
  let uloc := Matrix.toEuclideanLin Q vloc
  let u := fullIntervalEquiv L q uloc
  have humem : u ∈ nativeFullIntervalSpace L q (intervalTrimSubspace L q 0 L xi u_vec) := by
    refine ⟨uloc, ?_, rfl⟩
    have hrep := b.sum_repr' ⟨vloc, hvloc⟩
    have hcoe := congrArg (fun x : V ↦ (x : EuclideanSpace ℂ (interval L 0 L → Fin q))) hrep
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hcoe
    change Matrix.toEuclideanLin Q vloc ∈
      Submodule.span ℂ (Set.range (intervalTrimVector L q 0 L xi u_vec))
    rw [← hcoe, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hFu : F u = Matrix.leftApply Q w := by
    ext ⟨a, ext_cfg⟩
    have hslice (x : EuclideanSpace ℂ (interval L 0 L → Fin q))
        (c : interval L 0 L → Fin q) :
        F (fullIntervalEquiv L q x) (c, ext_cfg) = x c := by
      change (fullIntervalEquiv L q x)
        ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) (interval L 0 L)).symm (c, ext_cfg)) = x c
      have heq : (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) (interval L 0 L)).symm (c, ext_cfg) =
          fun j : Fin L ↦ c ⟨j, mem_interval.mpr ⟨Nat.zero_le _, j.isLt⟩⟩ := by
        funext j
        rw [ManyBody.cutEquiv_symm_apply_mem _ _ (mem_interval.mpr ⟨Nat.zero_le _, j.isLt⟩)]
      rw [heq]; rfl
    rw [hslice uloc a]
    simp only [Matrix.leftApply, Matrix.toEuclid, Matrix.mul_apply, uloc, Matrix.ofLp_toLpLin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hv_eq : v = fullIntervalEquiv L q vloc := (LinearIsometryEquiv.apply_symm_apply _ _).symm
    change vloc j = F v (j, ext_cfg)
    rw [hv_eq, hslice vloc j]
  rcases isEmpty_or_nonempty (interval L 0 L → Fin q) with hempty | ⟨⟨σ₀⟩⟩
  · have hv0 : v = 0 := by
      have : vloc = 0 := by ext a; exact isEmptyElim a
      rw [← (fullIntervalEquiv L q).apply_symm_apply v]; change fullIntervalEquiv L q vloc = 0
      rw [this, map_zero]
    have hu0 : u = 0 := by
      have : uloc = 0 := by ext a; exact isEmptyElim a
      simp [u, this]
    exact ⟨u, humem, by simp [hu0, hv0], by simp [hu0, hv0]⟩
  obtain ⟨hQh, hQi, -, -⟩ := Entropy.trimProj_props (u := u_vec) (intervalTrimCut_mono L 0 L) hxi
    σ₀ (L - 0 - 1)
  have hunorm : ‖u‖ ≤ ‖v‖ := by
    rw [← F.norm_map u, ← F.norm_map v, hFu]
    exact Matrix.norm_leftApply_le_of_isHermitian_idem hQh hQi w
  have hdiffnorm : ‖v - u‖ ≤ ‖v‖ := by
    rw [← F.norm_map (v - u), ← F.norm_map v, map_sub, hFu]
    change ‖w - Matrix.leftApply Q w‖ ≤ ‖w‖
    conv_lhs => arg 1; arg 1; rw [← Matrix.leftApply_one w]
    rw [← Matrix.leftApply_sub]
    have h1h : (1 - Q).IsHermitian := isHermitian_one.sub hQh
    have h1i : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hQi]; abel
    exact Matrix.norm_leftApply_le_of_isHermitian_idem h1h h1i w
  refine ⟨u, humem, hunorm, ?_⟩
  set z := G₁.starProjection (v - u) with hzdef
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; positivity
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let y := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hyG : y ∈ G₁ := Submodule.smul_mem G₁ _ (G₁.starProjection_apply_mem _)
  have hynorm : ‖y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le),
      inv_mul_cancel₀ hzpos.ne']
  have hinner_eq : ‖z‖ = ‖inner ℂ (v - u) y‖ := by
    have hzself : G₁.starProjection z = z :=
      G₁.starProjection_eq_self_iff.mpr (G₁.starProjection_apply_mem _)
    have h1 : inner ℂ (v - u) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hzself, ← G₁.inner_starProjection_left_eq_right, ← hzdef, hzself,
        inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [show y = ((‖z‖⁻¹ : ℝ) : ℂ) • z from rfl, inner_smul_right, h1, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le),
      Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc, inv_mul_cancel₀ hzpos.ne', one_mul]
  let r := Uref.starProjection y
  have hrU : r ∈ Uref := Uref.starProjection_apply_mem y
  have hrnorm : ‖r‖ ≤ 1 := (Uref.norm_starProjection_apply_le y).trans_eq hynorm
  have hyr : ‖y - r‖ ≤ Real.sqrt eps := by
    have hclose := (Submodule.isCloseTo_iff.mp hUG) y hyG
    have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection y Uref
    rw [hynorm, one_pow, mul_one] at hclose
    rw [hynorm, one_pow] at hpy
    have hsub : ‖y - r‖ ^ 2 ≤ eps := by
      have : y - r = Urefᗮ.starProjection y := by
        rw [Submodule.starProjection_orthogonal_val]
      rw [this]; linarith only [hclose, hpy]
    exact Real.le_sqrt_of_sq_le hsub
  have hwmem : w ∈ Submodule.prodExt V ({v // v ∉ interval L 0 L} → Fin q) := by
    rw [← map_nativeFullIntervalSpace_regionConfigurationSplit V]
    exact ⟨v, hv, rfl⟩
  have htrim_pair : ‖inner ℂ (v - u) r‖ ≤
      xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) * ‖v‖ := by
    have htel : w - F u = ∑ j ∈ Finset.range (L - 0 - 1),
        Matrix.leftApply (Entropy.trimDiff (intervalTrimCut L 0 L) xi u_vec j) w := by
      rw [hFu]
      have hgen : ∀ m,
          w - Matrix.leftApply (Entropy.trimProj (intervalTrimCut L 0 L) xi u_vec m) w =
            ∑ j ∈ Finset.range m,
              Matrix.leftApply (Entropy.trimDiff (intervalTrimCut L 0 L) xi u_vec j) w := by
        intro m; induction m with
        | zero => simp [Entropy.trimProj_zero, Matrix.leftApply_one]
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih, Entropy.trimDiff, Matrix.leftApply_sub]; abel
      exact hgen (L - 0 - 1)
    rw [← F.inner_map_map, map_sub, htel, sum_inner]
    have hrank (j : ℕ) (hj : j < L - 0 - 1) :
        Matrix.schmidtRank (WithLp.ofLp
          (Entropy.cutEnvVector (n := fun _ : interval L 0 L ↦ q)
            (intervalTrimCut L 0 L j) (F r))) ≤ Dref ^ 2 := by
      simpa only [max_eq_right hDref] using
        schmidtRank_cutEnvVector_interval_le (hU r hrU) 0 L j (by omega)
    calc ‖∑ j ∈ Finset.range (L - 0 - 1),
          inner ℂ (Matrix.leftApply (Entropy.trimDiff (intervalTrimCut L 0 L) xi u_vec j) w) (F r)‖
        ≤ ∑ j ∈ Finset.range (L - 0 - 1),
            xi * Real.sqrt (Dref ^ 2 : ℕ) * ‖w‖ *
              ‖Matrix.leftApply (Entropy.trimDiff (intervalTrimCut L 0 L) xi u_vec j) (F r)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          exact Entropy.norm_inner_leftApply_trimDiff_le (intervalTrimCut_mono L 0 L) hxi σ₀ b
            hwmem j (hrank j (Finset.mem_range.mp hj))
      _ = xi * Real.sqrt (Dref ^ 2 : ℕ) * ‖w‖ *
            ∑ j ∈ Finset.range (L - 0 - 1),
              ‖Matrix.leftApply (Entropy.trimDiff (intervalTrimCut L 0 L) xi u_vec j) (F r)‖ := by
          rw [Finset.mul_sum]
      _ ≤ xi * Real.sqrt (Dref ^ 2 : ℕ) * ‖w‖ * (Real.sqrt ((L - 0 - 1 : ℕ) : ℝ) * ‖F r‖) := by
          gcongr
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (L - 0 - 1)) (fun _ ↦ (1 : ℝ))
            (fun j ↦ ‖Matrix.leftApply (Entropy.trimDiff (intervalTrimCut L 0 L) xi u_vec j) (F r)‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one] at hcs
          have horth := Entropy.sum_norm_leftApply_trimDiff_sq_le (u := u_vec)
            (intervalTrimCut_mono L 0 L) hxi σ₀ (L - 0 - 1) (F r)
          have hsq : (∑ j ∈ Finset.range (L - 0 - 1),
              ‖Matrix.leftApply (Entropy.trimDiff (intervalTrimCut L 0 L) xi u_vec j) (F r)‖) ^ 2 ≤
              (Real.sqrt ((L - 0 - 1 : ℕ) : ℝ) * ‖F r‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            exact hcs.trans (mul_le_mul_of_nonneg_left horth (Nat.cast_nonneg _))
          exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (by positivity) two_ne_zero).mp hsq
      _ ≤ xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) * ‖v‖ := by
          rw [F.norm_map, F.norm_map, Nat.sub_zero,
            Real.sqrt_mul (Nat.cast_nonneg (L - 1))]
          have hle : xi * Real.sqrt (Dref ^ 2 : ℕ) * ‖v‖ * (Real.sqrt ((L - 1 : ℕ) : ℝ) * ‖r‖) ≤
              xi * Real.sqrt (Dref ^ 2 : ℕ) * ‖v‖ * (Real.sqrt ((L - 1 : ℕ) : ℝ) * 1) := by
            gcongr
          linarith only [hle]
  have hrem_pair : ‖inner ℂ (v - u) (y - r)‖ ≤ Real.sqrt eps * ‖v‖ := by
    calc ‖inner ℂ (v - u) (y - r)‖ ≤ ‖v - u‖ * ‖y - r‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * Real.sqrt eps := mul_le_mul hdiffnorm hyr (norm_nonneg _) (norm_nonneg _)
      _ = Real.sqrt eps * ‖v‖ := mul_comm _ _
  calc ‖z‖ = ‖inner ℂ (v - u) y‖ := hinner_eq
    _ = ‖inner ℂ (v - u) r + inner ℂ (v - u) (y - r)‖ := by
        rw [← inner_add_right, add_sub_cancel]
    _ ≤ ‖inner ℂ (v - u) r‖ + ‖inner ℂ (v - u) (y - r)‖ := norm_add_le _ _
    _ ≤ xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) * ‖v‖ + Real.sqrt eps * ‖v‖ :=
        add_le_add htrim_pair hrem_pair
    _ = (xi * Real.sqrt (((L - 1 : ℕ) : ℝ) * (Dref ^ 2 : ℕ)) + Real.sqrt eps) * ‖v‖ := by ring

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
    let ev (j : ι) : ℝ := 1 - a j / A
    have hev_lo (j : ι) (hj : a j ≤ E0 + c₀) :
        lam0 ≤ ev j := by
      dsimp only [ev, lam0]; have := div_le_div_of_nonneg_right hj hApos.le; linarith
    let gtraj (n : ℕ) : E :=
      ∑ j, (((ev j)⁻¹ ^ (τ - n) : ℝ) : ℂ) • (inner ℂ (b j) g •
        b j)
    have hgtraj_G0 (n : ℕ) : gtraj n ∈ G0 := by
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : a j ≤ E0 + c₀
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩))
      · rw [(hmem_coord _ _).mp hgG0 j (lt_of_not_ge hj), zero_smul, smul_zero]; exact zero_mem _
    have hgtraj_tau : gtraj τ = g := by
      simp only [gtraj, Nat.sub_self, pow_zero, Complex.ofReal_one, one_smul]
      exact b.sum_repr' g
    have hgtraj_step (n : ℕ) (hn : n < τ) : K (gtraj n) = gtraj (n + 1) := by
      simp only [gtraj, map_sum, map_smul, hKeig]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : a j ≤ E0 + c₀
      · have hev0 : ev j ≠ 0 := (lt_of_lt_of_le hlam0_pos (hev_lo j hj)).ne'
        have hexp : τ - n = (τ - (n + 1)) + 1 := by omega
        rw [smul_smul, smul_smul, smul_smul, hexp, pow_succ]
        congr 1
        have hreal : (ev j)⁻¹ ^ (τ - (n + 1)) * (ev j)⁻¹ * ev j = (ev j)⁻¹ ^ (τ - (n + 1)) := by
          rw [mul_assoc, inv_mul_cancel₀ hev0, mul_one]
        have hcast : (((ev j)⁻¹ ^ (τ - (n + 1)) * (ev j)⁻¹ : ℝ) : ℂ) * ((ev j : ℝ) : ℂ) =
            (((ev j)⁻¹ ^ (τ - (n + 1)) : ℝ) : ℂ) := by exact_mod_cast hreal
        have hmul_eq : (((ev j)⁻¹ ^ (τ - (n + 1)) * (ev j)⁻¹ : ℝ) : ℂ) *
            (inner ℂ (b j) g * ((1 - a j / A : ℝ) : ℂ)) =
            ((((ev j)⁻¹ ^ (τ - (n + 1)) * (ev j)⁻¹ : ℝ) : ℂ) * ((ev j : ℝ) : ℂ)) *
              inner ℂ (b j) g := by dsimp only [ev]; ring
        rw [mul_assoc, hmul_eq, hcast]
      · simp only [(hmem_coord _ _).mp hgG0 j (lt_of_not_ge hj), zero_smul, smul_zero]
    have hKlow_G0 {x : E} (hx : x ∈ G0) : lam0 * ‖x‖ ≤ ‖K x‖ := by
      refine le_norm_apply_of_diagonal b hKeig hlam0_pos.le x fun j ↦ ?_
      rcases le_or_gt (a j) (E0 + c₀) with hj | hj
      · exact Or.inr (hev_lo j hj)
      · exact Or.inl ((hmem_coord _ _).mp hx j hj)
    have hgtraj_ne (n : ℕ) (hn : n ≤ τ) : gtraj n ≠ 0 := by
      intro hzero
      have hgrow : ∀ m, n + m ≤ τ → gtraj (n + m) = 0 := by
        intro m; induction m with
        | zero => intro _; simpa using hzero
        | succ m ih =>
          intro hm
          rw [show n + (m + 1) = (n + m) + 1 by omega, ← hgtraj_step (n + m) (by omega),
            ih (by omega), map_zero]
      have htau0 := hgrow (τ - n) (by omega)
      rw [Nat.add_sub_of_le hn, hgtraj_tau] at htau0
      rw [htau0, norm_zero] at hgnorm; norm_num at hgnorm
    refine ⟨fun n ↦ ((‖gtraj n‖⁻¹ : ℝ) : ℂ) • gtraj n, fun n ↦ ‖gtraj (n + 1)‖ / ‖gtraj n‖,
      fun n hn ↦ ⟨Submodule.smul_mem G0 _ (hgtraj_G0 n), ?_⟩, ?_, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hpos : 0 < ‖gtraj n‖ := norm_pos_iff.mpr (hgtraj_ne n hn)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    · dsimp only; rw [hgtraj_tau, hgnorm, inv_one, Complex.ofReal_one, one_smul]
    · have hpos : 0 < ‖gtraj n‖ := norm_pos_iff.mpr (hgtraj_ne n (by omega))
      rw [le_div_iff₀ hpos, ← hgtraj_step n hn]; exact hKlow_G0 (hgtraj_G0 n)
    · have hpos : 0 < ‖gtraj n‖ := norm_pos_iff.mpr (hgtraj_ne n (by omega))
      have hpos1 : 0 < ‖gtraj (n + 1)‖ := norm_pos_iff.mpr (hgtraj_ne (n + 1) (by omega))
      dsimp only
      rw [map_smul, hgtraj_step n hn, ← Complex.coe_smul, smul_smul]
      congr 1
      have : (‖gtraj (n + 1)‖ / ‖gtraj n‖)⁻¹ * ‖gtraj n‖⁻¹ = ‖gtraj (n + 1)‖⁻¹ := by
        field_simp [hpos.ne', hpos1.ne']
      exact_mod_cast this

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
