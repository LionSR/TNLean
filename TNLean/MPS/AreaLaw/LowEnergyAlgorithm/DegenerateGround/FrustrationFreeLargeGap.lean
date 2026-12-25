/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Entropy.Cut.RightLocalLift
public import TNLean.MPS.Tensor.VaryingBond.OpenMPS
public import QICLean.Analysis.TraceNorm.TraceDistance
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.LargeGapComparison
import QICLean.Algebra.StarSubalgebra.Isotypic
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Sites.Twirl
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGSharpApproximation

/-!
# Sharp frustration-free gap bound and rank-independent uncapped area law

For any frustration-free nearest-neighbour chain `H = ∑ i, h_i` with local
contraction terms `0 ≤ h_i ≤ 1` and a nontrivial spectral gap `γ` above the
ground energy `μ` (in the sense of Assumption (DG) of Arad, Landau, Vazirani
and Vidick, arXiv:1602.08828v2, lines 275–279), we prove the sharp,
rank-independent upper bound `γ ≤ 2`.

Subtract from each term its least value `e_i`. The shifted terms lie between `0`
and `1` and annihilate the ground space `G`. A single-site operator `K` on `{j}`
commutes with the shifted bonds not touching `j`, so these annihilate `K v` for
`v ∈ G`, and also the component `w` of `K v` orthogonal to `G`. Only the at most
two bonds touching `j` contribute to `⟨w, (H - μ) w⟩`, each by at most `‖w‖²`.
If `γ > 2`, then `w = 0`, so every single-site operator preserves `G`. The
projection onto `G` then commutes with all of them, hence is a scalar, and `G` is
the whole space, against the second spectral value.
The three-qubit interaction `h_0 = h_1 = I ⊗ |1⟩⟨1| ⊗ I` shows that `2` is
sharp.

Consequently `max γ 1 ≤ 2`, which eliminates the rank-dependent factor
`1 + log r / log q` from `LargeGapComparison` and yields the uncapped
fixed-cut, global MPS, simultaneous designated-cut + global MPS, and regional
von Neumann entropy conclusions of Theorem 4.9 (`thm:al-dg`, source lines
1048–1099) for every frustration-free chain. Documented in
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

@[expose] public section

open ManyBody (cutMatrix interval)

open scoped BigOperators TensorProduct ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace TNLean.MPS.AreaLaw.ALVV

section FrustrationFreeGapUpperBound

open scoped Matrix.Norms.L2Operator in
/-- A nonzero subspace of a chain Hilbert space that is invariant under every
single-site placed operator is the whole space. -/
theorem eq_top_of_invariant_singleSite_place {L q : ℕ}
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hGne : G ≠ ⊥)
    (hinv : ∀ (j : Fin L)
      (K : Matrix (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j})
        (ManyBody.RegionConfig (fun _ : Fin L ↦ Fin q) {j}) ℂ)
      (v : EuclideanSpace ℂ (Fin L → Fin q)),
      v ∈ G → Matrix.toEuclideanLin (ManyBody.place {j} K) v ∈ G) :
    G = ⊤ := by
  classical
  -- The projection onto `G` commutes with every single-site operator, so its support is empty.
  set P := G.starProjectionMatrix
  have hP : P ∈ ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) ∅ := by
    have h := ManyBody.norm_sub_regionExpectation_le ∅ P 0 fun j _ U hU _ ↦ by
      have hcomm := StarSubalgebra.starProjection_toEuclideanLin_comm (q := G)
        (S := ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) {j}) (fun A hA v hv ↦ by
          obtain ⟨K, rfl⟩ := ManyBody.mem_supportedOperators_iff_exists_eq_place.mp hA
          exact hinv j K v hv) hU
      rw [show P * U = U * P from Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ by
        simpa [P, Matrix.toLpLin_mul_same] using hcomm x), sub_self, norm_zero]
      rfl
    simp only [Pi.zero_apply, Finset.sum_const_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h ▸ ManyBody.regionExpectation_mem_supportedOperators ∅ P
  -- Hence `P` is a scalar, which is `1` because `P` fixes a nonzero vector.
  obtain ⟨v, hvG, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hGne
  obtain ⟨σ, hσ⟩ : ∃ σ, v σ ≠ 0 := by
    by_contra! h
    exact hv0 (PiLp.ext h)
  have hPσ (τ ρ : Fin L → Fin q) : P τ ρ = P σ σ * (1 : Matrix _ _ ℂ) τ ρ := by
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h; rw [mul_one]; exact hP.2 _ _ _ _ (by simp) (by simp) (by simp) (by simp)
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      rw [mul_zero]; exact hP.1 _ _ ⟨j, by simp, hj⟩
  have hPsmul : P = P σ σ • 1 := Matrix.ext hPσ
  have hPx (x : EuclideanSpace ℂ (Fin L → Fin q)) : G.starProjection x = P σ σ • x := by
    have h : Matrix.toEuclideanLin P x = G.starProjection x := by simp [P]
    rw [← h, hPsmul]; simp
  have hone : P σ σ = 1 := by
    have h := congrArg (· σ) (hPx v)
    rw [Submodule.starProjection_eq_self_iff.mpr hvG] at h
    exact (mul_eq_right₀ hσ).mp h.symm
  exact eq_top_iff.mpr fun x _ ↦ by simpa [hPx, hone] using G.starProjection_apply_mem x

/-- For a positive-semidefinite nearest-neighbour interaction, `0 ∈ spectrum ℝ H`
implies frustration freeness. -/
theorem isFrustrationFree_of_zero_mem_spectrum {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (hzero : (0 : ℝ) ∈ spectrum ℝ Φ.hamiltonian) :
    Φ.IsFrustrationFree := by
  have hpos : ∀ i, (Φ.term i).PosSemidef := fun i ↦ Matrix.nonneg_iff_posSemidef.mp (h0 i)
  have hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  obtain ⟨k, hk⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hzero
  have hmem : hH.eigenvectorBasis k ∈ Φ.zeroSpace := by
    rw [Φ.zeroSpace_eq_groundSpace hpos]
    exact ManyBody.eigenvectorBasis_mem_groundSpace hH hk
  refine Φ.isFrustrationFree_of_zeroSpace_ne_bot hpos ?_
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hH.eigenvectorBasis.orthonormal.ne_zero k hmem

/-- **Sharp frustration-free gap upper bound.** Every frustration-free
nearest-neighbour chain with terms `0 ≤ h_i ≤ 1` and a nontrivial spectral gap
`γ` above the ground energy `μ` (in the sense of Assumption (DG) of ALVV,
arXiv:1602.08828v2, lines 275–279) satisfies `γ ≤ 2`, independently of the
chain length `L`, local dimension `q`, and ground-space degeneracy `r`. -/
theorem gap_le_two_of_isFrustrationFree (L q : ℕ)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ) :
    let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
    mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
    (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
    gamma ≤ 2 := by
  classical
  intro H hmu hnu hmunu hgap
  by_contra! hgamma
  have hH : H.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  obtain ⟨e, ψ₀, hψ₀, he⟩ := hff
  have hspec {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} {x : ℝ}
      (h : ψ₀ ∈ ManyBody.groundSpace A x) : x ∈ spectrum ℝ A :=
    (spectrum.algebraMap_mem_iff ℂ).mp <| Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨h, hψ₀⟩)
  have he0 (i) : 0 ≤ e i := spectrum_nonneg_of_nonneg (h0 i) (hspec (he i).1)
  -- The sum of the local minima is the ground energy.
  have hE : ∑ i, e i = mu := by
    have hground := Φ.mem_groundSpace_hamiltonian fun i ↦ (he i).1
    refine (hgap _ (hspec hground)).resolve_right fun h ↦ ?_
    have hle : algebraMap ℝ (Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (∑ i, e i) ≤ H := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      exact Φ.sum_smul_one_le_hamiltonian fun i ↦ (he i).2
    linarith only [(algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp hle mu hmu, h, hgamma]
  -- Subtract the local minima; the shifted terms lie between `0` and `1`.
  let Ψ : ManyBody.BondInteraction L q :=
    { term := fun i ↦ Φ.term i - (e i : ℂ) • 1
      mem := fun i ↦ sub_mem (Φ.mem i) (SMulMemClass.smul_mem _ (one_mem _)) }
  have hΨ (i) : (Ψ.term i).PosSemidef := Matrix.le_iff.mp (he i).2
  have hΨ1 (i) : (1 - Ψ.term i).PosSemidef := by
    have h := (Matrix.le_iff.mp (h1 i)).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (he0 i)))
    rwa [show 1 - Φ.term i + (e i : ℂ) • 1 = 1 - Ψ.term i by simp only [Ψ]; abel] at h
  have hΨH : Ψ.hamiltonian = H - (mu : ℂ) • 1 := by
    simp only [ManyBody.LocalInteraction.hamiltonian, Ψ, H, Finset.sum_sub_distrib,
      ← Finset.sum_smul, ← hE, Complex.ofReal_sum]
  have hgapped : ManyBody.IsGapped Ψ.hamiltonian 0 gamma := by
    rw [hΨH]
    refine ManyBody.IsGapped.sub_smul_one_self ((ManyBody.isGapped_iff_eigenvalues hH).mpr
      ⟨?_, fun k ↦ hgap _ (hH.eigenvalues_mem_spectrum_real k)⟩)
    exact (Submodule.ne_bot_iff _).mpr
      ⟨ψ₀, hE ▸ Φ.mem_groundSpace_hamiltonian fun i ↦ (he i).1, hψ₀⟩
  obtain ⟨hne, hlow⟩ := (ManyBody.Interaction.isGapped_hamiltonian_zero_iff_inner hΨ).mp hgapped
  -- A single-site operator on `j` cannot move a vector `v` of the zero space `G` out of `G`: only
  -- two shifted terms, each at most `1`, act on the component `w` of its image orthogonal to `G`.
  have htop : Ψ.zeroSpace = ⊤ := by
    refine eq_top_of_invariant_singleSite_place _ hne fun j K v hv ↦ ?_
    set u := Matrix.toEuclideanLin (ManyBody.place {j} K) v
    set w := u - Ψ.zeroSpace.starProjection u
    have hwi (i) (hi : j ∉ interval L i.val (i.val + 2)) :
        Matrix.toEuclideanLin (Ψ.term i) w = 0 := by
      have hcomm := ManyBody.commute_of_mem_supportedOperators_of_disjoint
        (ManyBody.place_mem_supportedOperators (X := fun _ : Fin L ↦ Fin q) K) (Ψ.mem i)
        (Finset.disjoint_singleton_left.mpr hi)
      have hzero (x) (hx : x ∈ Ψ.zeroSpace) : Matrix.toEuclideanLin (Ψ.term i) x = 0 := by
        simpa [Matrix.toLpLin_apply] using ManyBody.Interaction.mem_zeroSpace_iff.mp hx i
      rw [map_sub, hzero _ (Submodule.starProjection_apply_mem _ u), sub_zero]
      change (Matrix.toEuclideanLin (Ψ.term i) ∘ₗ Matrix.toEuclideanLin _) v = 0
      rw [← Matrix.toLpLin_mul_same, ← hcomm.eq, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        hzero v hv, map_zero]
    have hup : (⟪w, Matrix.toEuclideanLin Ψ.hamiltonian w⟫_ℂ).re ≤ 2 * ‖w‖ ^ 2 := by
      have hterm (i) : (⟪w, Matrix.toEuclideanLin (Ψ.term i) w⟫_ℂ).re ≤
          if j ∈ interval L i.val (i.val + 2) then ‖w‖ ^ 2 else 0 := by
        split_ifs with hi
        · have h := (Matrix.isPositive_toEuclideanLin_iff.mpr (hΨ1 i)).re_inner_nonneg_right w
          simpa [inner_sub_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h
        · simp [hwi i hi]
      have hcard : (Finset.univ.filter fun i : Fin (L - 1) ↦
          j ∈ interval L i.val (i.val + 2)).card ≤ 2 := by
        refine (Finset.card_le_card_of_injOn (t := Finset.range 2) (fun i ↦ j.val - i.val)
          (fun i hi ↦ ?_) fun a ha b hb hab ↦ ?_).trans_eq (Finset.card_range 2)
        all_goals simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          ManyBody.mem_interval, Finset.coe_range, Set.mem_Iio] at *
        · omega
        · exact Fin.ext (by omega)
      calc _ = ∑ i, (⟪w, Matrix.toEuclideanLin (Ψ.term i) w⟫_ℂ).re := by
            simp only [ManyBody.LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply,
              inner_sum, Complex.re_sum]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i
        _ ≤ 2 * ‖w‖ ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast hcard
    have hwlow := hlow w (Submodule.sub_starProjection_mem_orthogonal u)
    have hw : w = 0 := by
      by_contra hw
      nlinarith only [hup, hgamma, hwlow, sq_pos_of_pos (norm_pos_iff.mpr hw)]
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hw).symm
  -- So `H = mu`, against the second spectral value.
  rw [ManyBody.Interaction.zeroSpace_eq_groundSpace hΨ, hΨH,
    ManyBody.groundSpace_sub_smul_one_self] at htop
  obtain ⟨k, hk⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hnu
  refine hH.eigenvectorBasis.orthonormal.ne_zero k (inner_self_eq_zero.mp
    (ManyBody.inner_eq_zero_of_mem_groundSpace hH hmunu.ne' ?_ (htop ▸ Submodule.mem_top)))
  simpa [hk, Complex.coe_smul] using hH.mulVec_eigenvectorBasis k

/-- **Sharpness of `γ ≤ 2`.** On three qubits, taking both nearest-neighbour
terms to be `I ⊗ |1⟩⟨1| ⊗ I` gives a frustration-free positive-contraction
chain with spectrum `{0, 2}`, four-dimensional ground space, and exact gap `2`.
Documented in `docs/paper-gaps/alvv16_approximation_parameters.tex`. -/
theorem exists_frustrationFree_bondInteraction_gap_two :
    ∃ Φ : ManyBody.BondInteraction 3 2,
      (∀ i, 0 ≤ Φ.term i) ∧ (∀ i, Φ.term i ≤ 1) ∧ Φ.IsFrustrationFree ∧
      let H : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := Φ.hamiltonian
      (0 : ℝ) ∈ spectrum ℝ H ∧ (2 : ℝ) ∈ spectrum ℝ H ∧
      (∀ z ∈ spectrum ℝ H, z = 0 ∨ 0 + 2 ≤ z) ∧
      Module.finrank ℂ (ManyBody.groundSpace H 0) = 4 := by
  classical
  let Φ : ManyBody.BondInteraction 3 2 :=
    { term := fun _ ↦ Matrix.diagonal fun σ ↦ if σ 1 = 1 then 1 else 0
      mem := fun i ↦ ManyBody.diagonal_mem_supportedOperators fun σ τ h ↦ by
        rw [h 1 (by rw [ManyBody.mem_interval]; fin_cases i <;> simp)] }
  have h0 (i) : 0 ≤ Φ.term i := by
    rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro σ; split_ifs <;> simp
  have h1 (i) : Φ.term i ≤ 1 := by
    rw [Matrix.le_iff, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro σ; dsimp only; split_ifs <;> simp
  let d : (Fin 3 → Fin 2) → ℝ := fun σ ↦ if σ 1 = 1 then 2 else 0
  have hH : Φ.hamiltonian = Matrix.diagonal fun σ ↦ (d σ : ℂ) := by
    change ∑ _i : Fin 2, _ = _
    rw [Fin.sum_univ_two, Matrix.diagonal_add]
    congr 1; ext σ; simp only [d]; split_ifs <;> norm_num
  have hspec (z : ℝ) : z ∈ spectrum ℝ Φ.hamiltonian ↔ ∃ σ, d σ = z := by
    rw [← spectrum.algebraMap_mem_iff ℂ, hH, spectrum_diagonal]
    simp
  have hzero : (0 : ℝ) ∈ spectrum ℝ Φ.hamiltonian := (hspec 0).mpr ⟨fun _ ↦ 0, by simp [d]⟩
  refine ⟨Φ, h0, h1, isFrustrationFree_of_zero_mem_spectrum Φ h0 hzero, hzero,
    (hspec 2).mpr ⟨fun _ ↦ 1, by simp [d]⟩, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨σ, rfl⟩ := (hspec z).mp hz
    simp only [d]; split_ifs <;> simp
  · -- The kernel of the diagonal matrix has the dimension of the number of its zero entries.
    set D : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := Matrix.diagonal fun σ ↦ (d σ : ℂ)
    have hrank : D.rank = 4 := by
      rw [Matrix.rank_diagonal, Fintype.card_congr (Equiv.subtypeEquivRight
        (q := fun σ : Fin 3 → Fin 2 ↦ σ 1 = 1) fun σ ↦ by simp [d])]
      decide
    have hrange : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin D)) = 4 :=
      (Matrix.rank_eq_finrank_range_toLin D (PiLp.basisFun 2 ℂ _)
        (PiLp.basisFun 2 ℂ _)).symm.trans hrank
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin D)
    rw [hrange, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    rw [hH, ManyBody.groundSpace_zero]
    omega

end FrustrationFreeGapUpperBound

section FrustrationFreeUncappedAreaLaw

private theorem uncapped_exponent_le_two_mul {K gamma u x : ℝ} (hK : 0 < K) (hgamma : 0 < gamma)
    (hγ2 : gamma ≤ 2) (hu : 0 ≤ u) (hx : 1 ≤ x) :
    K * max gamma 1 * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
      (1 + Real.log x) ≤
    2 * K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
      (1 + Real.log x) := by
  have hmax2 : max gamma 1 ≤ 2 := max_le hγ2 (by norm_num)
  have hP : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx]
  have hrest : 0 ≤ (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * u) *
      (1 + Real.log x) := by positivity
  have hmul : K * max gamma 1 ≤ 2 * K := by nlinarith only [hK, hmax2]
  have hstep := mul_le_mul_of_nonneg_right hmul hrest
  linarith only [hstep]

private theorem log_u_nonneg {q : ℕ} {gamma : ℝ} (hgamma : 0 < gamma) :
    0 ≤ 1 + Real.log (q : ℝ) + Real.log (1 / min gamma 1) := by
  linarith only [Real.log_natCast_nonneg q, log_one_div_min_one_nonneg hgamma]

/-- **Rank-independent uncapped fixed-cut approximation for frustration-free
chains.** For any frustration-free nearest-neighbour chain with `0 ≤ h_i ≤ 1`,
the sharp bound `γ ≤ 2` absorbs `max γ 1` into the universal constant `K`,
giving the uncapped fixed-cut conclusion of ALVV, arXiv:1602.08828v2,
Theorem 4.9, source lines 1048–1085, with a single factor `r` and no
rank-dependent multiplier in the exponent. -/
theorem exists_physical_dg_interval_normalized_approximation_of_isFrustrationFree :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u : ℝ := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      let J := interval L p r
      let e := Entropy.regionConfigurationSplit q J
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (1 / delta)
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ φ : EuclideanSpace ℂ (Fin L → Fin q), ‖φ‖ = 1 ∧
        1 - delta ≤ ‖⟪φ, ψ⟫_ℂ‖ ∧
        Real.log (Matrix.schmidtRank (WithLp.ofLp (e φ)) : ℝ) ≤
          Real.log (Module.finrank ℂ G : ℝ) +
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) := by
  obtain ⟨K, hK, hunc⟩ := exists_physical_dg_interval_normalized_approximation_uncapped
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap
    G g u J e delta hdelta hdelta1 a ψ hψG hψ
  have hγ2 := gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  obtain ⟨_hmax, hvec⟩ := hunc L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  obtain ⟨φ, hφ, hoverlap, hrank⟩ := hvec delta hdelta hdelta1 ψ (by convert hψG using 0) hψ
  have ha : 1 ≤ a := one_le_dg_log_param hgamma hdelta hdelta1
  refine ⟨φ, hφ, hoverlap, hrank.trans (add_le_add ?_
    (uncapped_exponent_le_two_mul hK hgamma hγ2 (log_u_nonneg (q := q) hgamma) ha))⟩
  convert le_refl (Real.log (Module.finrank ℂ G : ℝ)) using 0

/-- **Rank-independent uncapped global MPS approximation for frustration-free
chains.** Absorbs `max γ 1 ≤ 2` into the universal constant `K` in the global
conclusion of ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines 1080–1086. -/
theorem exists_physical_dg_normalized_isOpenMPS_approximation_of_isFrustrationFree :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let b := 16 + Real.log (1 / g) + Real.log (16 * ((L : ℝ) + 1) / delta)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log b) ∧
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * B) (fun x ↦ Φ x) ∧
        1 - delta ≤ ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 := by
  obtain ⟨K, hK, hunc⟩ := exists_physical_dg_normalized_isOpenMPS_approximation_uncapped
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u
    delta hdelta hdelta1 b
  have hγ2 := gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  obtain ⟨_hmax, hglobal⟩ := hunc L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  obtain ⟨B, hB, hlogB, hvec⟩ := hglobal delta hdelta hdelta1
  have hb : 1 ≤ b := one_le_dg_log_param hgamma hdelta
    (by linarith only [Nat.cast_nonneg (α := ℝ) L, hdelta1])
  exact ⟨B, hB, hlogB.trans
    (uncapped_exponent_le_two_mul hK hgamma hγ2 (log_u_nonneg hgamma) hb),
    by convert hvec using 0⟩

/-- **Rank-independent uncapped designated-cut and global MPS witness for
frustration-free chains.** Every original unit ground vector of a
frustration-free nearest-neighbour chain admits one normalized open-boundary
MPS satisfying both the sharper designated-cut rank bound and the global bond
bound with the uncapped gap and no rank-dependent multiplier in the exponent,
together with strict overlap, squared Euclidean accuracy, and pure-state
trace-distance accuracy. ALVV, arXiv:1602.08828v2, Theorem 4.9, source lines
1048–1086. -/
theorem exists_physical_dg_designated_isOpenMPS_approximation_of_isFrustrationFree :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let a := 16 + Real.log (1 / g) + Real.log (64 / delta)
      let b := 16 + Real.log (1 / g) + Real.log (64 * ((L : ℝ) + 1) / delta)
      ∃ Bs Bg : ℕ, 1 ≤ Bs ∧ Bs ≤ Bg ∧
        Real.log (Bs : ℝ) ≤
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log a) ∧
        Real.log (Bg : ℝ) ≤
          K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) *
            (1 + Real.log b) ∧
      ∀ (k0 : ℕ) (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ∃ Φ : EuclideanSpace ℂ (Fin L → Fin q), ‖Φ‖ = 1 ∧
        IsOpenMPS L q (Module.finrank ℂ G * Bg) (fun x ↦ Φ x) ∧
        (cutMatrix (interval L 0 k0) Φ).rank ≤ Module.finrank ℂ G * Bs ∧
        1 - delta < ‖⟪Φ, ψ⟫_ℂ‖ ∧ ‖Φ - ψ‖ ^ 2 ≤ delta / 2 ∧
        Matrix.traceDistance
          (Matrix.vecMulVec (WithLp.ofLp Φ) (star (WithLp.ofLp Φ)))
          (Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))) ≤ delta := by
  obtain ⟨K, hK, hunc⟩ := exists_physical_dg_designated_isOpenMPS_approximation_uncapped
  refine ⟨2 * K, by positivity, ?_⟩
  intro L q Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G g u
    delta hdelta hdelta1 a b
  have hγ2 := gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  obtain ⟨_hmax, hdes⟩ := hunc L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  obtain ⟨Bs, Bg, hBs, hBsg, hlogBs, hlogBg, hvec⟩ := hdes delta hdelta hdelta1
  have ha : 1 ≤ a := one_le_dg_log_param hgamma hdelta (by linarith only [hdelta1])
  have hb : 1 ≤ b := one_le_dg_log_param hgamma hdelta
    (by linarith only [Nat.cast_nonneg (α := ℝ) L, hdelta1])
  exact ⟨Bs, Bg, hBs, hBsg,
    hlogBs.trans (uncapped_exponent_le_two_mul hK hgamma hγ2 (log_u_nonneg hgamma) ha),
    hlogBg.trans (uncapped_exponent_le_two_mul hK hgamma hγ2 (log_u_nonneg hgamma) hb),
    by convert hvec using 0⟩

/-- **Rank-independent uncapped regional entropy bound for frustration-free
chains.** For any frustration-free nearest-neighbour chain with `0 ≤ h_i ≤ 1`,
every unit ground vector has regional von Neumann entropy at most
`log r + C / γ · (1 + log q + log (1 / min γ 1))³`, with a universal constant
`C > 0` and no rank-dependent multiplier in the remainder. ALVV,
arXiv:1602.08828v2, Theorem 4.9, entropy conclusion, source lines 1085–1099. -/
theorem exists_physical_dg_interval_entropy_bound_of_isFrustrationFree :
    ∃ Cbound : ℝ, 0 < Cbound ∧
      ∀ (L q p r : ℕ), p ≤ r → r ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let g := min gamma 1
      let J := interval L p r
      ∀ (ψ : EuclideanSpace ℂ (Fin L → Fin q)), ψ ∈ G → ‖ψ‖ = 1 →
      ManyBody.regionEntropy ψ J ≤ Real.log (Module.finrank ℂ G : ℝ) +
        Cbound / gamma * (1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 := by
  obtain ⟨Cbound, hC, hunc⟩ := exists_physical_dg_interval_entropy_bound_uncapped
  refine ⟨2 * Cbound, by positivity, ?_⟩
  intro L q p r hpr hrL Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G g J ψ hψG hψ
  have hγ2 := gap_le_two_of_isFrustrationFree L q Φ h0 h1 hff mu nu gamma hmu hnu hmunu hgap
  have hmax2 : max gamma 1 ≤ 2 := max_le hγ2 (by norm_num)
  obtain ⟨_hmax, hent⟩ := hunc L q p r hpr hrL Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  have hbound := hent ψ (by convert hψG using 0) hψ
  have hfrac : Cbound * max gamma 1 / gamma ≤ 2 * Cbound / gamma :=
    div_le_div_of_nonneg_right (by nlinarith only [hC, hmax2]) hgamma.le
  have hstep := mul_le_mul_of_nonneg_right hfrac (pow_nonneg (log_u_nonneg (q := q) hgamma) 3)
  linarith only [h0, hbound, hstep]

end FrustrationFreeUncappedAreaLaw

end TNLean.MPS.AreaLaw.ALVV
