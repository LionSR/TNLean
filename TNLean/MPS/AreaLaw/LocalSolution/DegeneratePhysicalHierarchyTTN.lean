/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LocalSolution.PhysicalPeriodicPairs
public import TNLean.MPS.AreaLaw.LocalSolution.PeriodicPhysicalHierarchy
public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.ManyBody.Hamiltonian.LowEnergyCommutatorSum
public import QICLean.ManyBody.Sites.Hierarchy.SupportedHierarchy
public import TNLean.MPS.AreaLaw.LocalSolution.SupersiteFinalState
public import QICLean.Algebra.Hermitian.OrthogonalProjection
public import QICLean.ManyBody.Sites.Placement.Basic
public import QICLean.Spectral.LowEnergy.Basis.Recursive
public import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Hamiltonian.LowEnergyBasisTruncated
import QICLean.ManyBody.Sites.Lattice.Ring
import QICLean.ManyBody.Sites.RegionUnion
import QICLean.Entropy.VonNeumann.MaximallyMixedSubspace
import QICLean.Algebra.Hermitian.HermitianPartSum
import TNLean.MPS.AreaLaw.LocalSolution.CoordinateSliceHierarchy
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.ManyBody.Hamiltonian.GaussianFilterLocality
import QICLean.ManyBody.Hamiltonian.GaussianFilterTruncation
import QICLean.ManyBody.Hamiltonian.GroundPerturbation

/-!
# Degenerate periodic pair operators and isometric binary-tree tensor networks

Resolves `docs/paper-gaps/hastings05_physical_periodic_pairs.tex` (Hastings,
arXiv:cond-mat/0508554v3, lines 285–387, 596–743, 1678–1708): (1) 1D periodic ring sphere growth
(`K_g = 2, k_g = 0`); (2) degenerate `n`-dimensional periodic pair-operator family with
orthonormal basis, summed off-diagonal bounds, and rank-`n` gap transfer; (3) quantitative
isometric binary-tree TTN realization with root bond dimension `≤ 2 n` (`≤ 2` for `n = 1`).

**Scope restriction (degenerate off-diagonal basis and retained `(low)` premise):** in
`degeneratePeriodicFilteredPair_properties`, the recursive ground-space basis yields a summed
off-diagonal bound over all sites and coarse edges rather than per-site exponential decay, so
`exists_periodicPhysicalHierarchy_isometricTTN` retains Hastings' local residual estimate `(low)`
as a premise for general `n`-dimensional ground spaces (whereas
`exists_periodicPhysicalHierarchy_of_isGapped_isometricTTN` derives `(low)` unconditionally for
`n = 1`). See `https://sirui-lu.com/QICLean/paper-gaps/hastings05_two_dim_ground_basis.pdf` and
`docs/paper-gaps/hastings05_hierarchical_energy.tex`.

**Local fix (periodic hierarchy):** in `HasPeriodicHierarchyTTN`,
`exists_periodicPhysicalHierarchy_isometricTTN`, and
`exists_periodicPhysicalHierarchy_of_isGapped_isometricTTN`, the norm-deficiency estimate uses the
corrected recurrence `2(3^(h+1) - 1) exp(-r/8)` and the closing edge carries one further spectral
window (and the Gaussian filter variance follows the corrected normalization). See
`docs/paper-gaps/hastings05_hierarchical_projection.tex`,
`docs/paper-gaps/hastings05_hierarchical_energy.tex`, and
`https://sirui-lu.com/QICLean/paper-gaps/hastings05_truncated_dynamics.pdf`.
-/

@[expose] public section

open Matrix QuantumCircuit ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder Kronecker
open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw.LocalSolution

noncomputable local instance {ν : Type*} [Fintype ν] [DecidableEq ν]
    (H : Matrix ν ν ℂ) (E₀ : ℝ) : InnerProductSpace ℂ (groundSpace H E₀) :=
  (groundSpace H E₀).innerProductSpace

/-! ## One-dimensional periodic ring sphere growth -/
section RingSphereGrowth
open Fin.CommRing

/-- Every radius-`r` sphere in `cycleGraph M` has at most two vertices.
Hastings, arXiv:cond-mat/0508554v3, lines 169–190 and 1678–1708. -/
theorem card_sphere_cycleGraph_le_two (M : ℕ) (x : Fin M) (r : ℕ) :
    (Finset.univ.filter fun y : Fin M ↦ (SimpleGraph.cycleGraph M).edist x y = r).card ≤ 2 := by
  cases M with
  | zero => exact Fin.elim0 x
  | succ M =>
    let t : Finset (Fin (M + 1)) := {x + (r : Fin (M + 1)), x - (r : Fin (M + 1))}
    have hsub : (Finset.univ.filter fun y : Fin (M + 1) ↦
        (SimpleGraph.cycleGraph (M + 1)).edist x y = r) ⊆ t := fun y hy ↦ by
      have hd : (SimpleGraph.cycleGraph (M + 1)).edist x y = r := (Finset.mem_filter.mp hy).2
      cases r with
      | zero => rw [← SimpleGraph.edist_eq_zero_iff.mp hd]; simp [t]
      | succ k =>
        obtain ⟨x', hx', m, hm, rfl⟩ := ManyBody.mem_graphNeighborhood_cycleGraph.mp
          (ManyBody.mem_graphNeighborhood.mpr ⟨x, Finset.mem_singleton_self x, by rw [hd]⟩)
        rw [Finset.mem_singleton.mp hx'] at *
        have habs : |m| = ((k + 1 : ℕ) : ℤ) := by
          have hm' : |m| ≤ ((k + 1 : ℕ) : ℤ) := by simpa using hm
          by_contra hne
          obtain ⟨z, hz, hdz⟩ := ManyBody.mem_graphNeighborhood.mp
            (ManyBody.mem_graphNeighborhood_cycleGraph.mpr
              ⟨x, Finset.mem_singleton_self x, m, (by omega : |m| ≤ (k : ℤ)), rfl⟩)
          rw [Finset.mem_singleton.mp hz, hd] at hdz
          exact absurd (show k + 1 ≤ k by exact_mod_cast hdz) (by omega)
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl <;> simp only [Nat.cast_add, Nat.cast_one,
            sub_eq_add_neg, neg_add_rev, Int.cast_add, Int.cast_natCast, Int.cast_one,
            Finset.mem_insert, Finset.mem_singleton, add_right_inj, true_or, t, Int.reduceNeg,
            Int.cast_neg, or_true]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- Every graph sphere on `periodicPhysicalGraph N ℓ` contains at most two sites.
Hastings, arXiv:cond-mat/0508554v3, lines 169–190 and 609–639. -/
theorem card_sphere_periodicPhysicalGraph_le_two (N ℓ : ℕ)
    (x : Fin N × Fin (2 * ℓ)) (r : ℕ) :
    (Finset.univ.filter fun y : Fin N × Fin (2 * ℓ) ↦
      (periodicPhysicalGraph N ℓ).edist x y = r).card ≤ 2 := by
  let iso : periodicPhysicalGraph N ℓ ≃g SimpleGraph.cycleGraph (N * (2 * ℓ)) :=
    ⟨finProdFinEquiv, Iff.rfl⟩
  refine (Finset.card_le_card_of_injOn finProdFinEquiv
    (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (iso.edist_eq x y).trans (Finset.mem_filter.mp hy).2⟩)
    fun _ _ _ _ h ↦ finProdFinEquiv.injective h).trans
    (card_sphere_cycleGraph_le_two (N * (2 * ℓ)) (finProdFinEquiv x) r)

/-- Uniform polynomial sphere growth (`K_g = 2, k_g = 0`) on `periodicPhysicalGraph N ℓ`.
Hastings, arXiv:cond-mat/0508554v3, lines 1678–1708. -/
theorem periodicPhysicalGraph_sphere_growth (N ℓ : ℕ) (x : Fin N × Fin (2 * ℓ)) (r : ℕ) :
    ((Finset.univ.filter fun y : Fin N × Fin (2 * ℓ) ↦
      (periodicPhysicalGraph N ℓ).edist x y = r).card : ℝ) ≤
      (2 : ℝ) * ((r : ℝ) + 1) ^ (0 : ℕ) := by
  simp only [pow_zero, mul_one]; exact_mod_cast card_sphere_periodicPhysicalGraph_le_two N ℓ x r

end RingSphereGrowth

/-! ## Projection range isometries and rank-`n` gap transfer -/
section ProjectionIsometry
/-- Any isometric matrix `A` (`Aᴴ A = I`) induces a `LinearIsometry` on Euclidean spaces. -/
noncomputable def matrixLinearIsometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (hA : A.IsIsometry) :
    EuclideanSpace ℂ n →ₗᵢ[ℂ] EuclideanSpace ℂ m where
  toLinearMap := toEuclideanLin A
  norm_map' x := by
    simpa only [toLpLin_one, LinearMap.id_apply] using
      Matrix.norm_toEuclideanLin_apply_eq_of_conjTranspose_mul_eq
        (A := A) (B := (1 : Matrix n n ℂ)) (by simpa [Matrix.IsIsometry] using hA) x

private theorem isIsometry_of_mul_isIsometry {m k n : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] [DecidableEq n] {A : Matrix m k ℂ} {B : Matrix k n ℂ}
    (hA : A.IsIsometry) (hAB : (A * B).IsIsometry) : B.IsIsometry := by
  change Bᴴ * B = 1
  rw [← hAB, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]

private theorem isIsometry_submatrix_equiv {m m' n : Type*} [Fintype m] [Fintype m']
    [DecidableEq n] {A : Matrix m n ℂ} (hA : A.IsIsometry) (e : m' ≃ m) :
    (A.submatrix e id).IsIsometry := by
  change (A.submatrix e id)ᴴ * A.submatrix e id = 1; ext α β
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  exact (e.sum_comp fun σ ↦ star (A σ α) * A σ β).trans (congrFun (congrFun hA α) β)

variable {α : Type*} [Fintype α]

/-- Dimension of the range isometry of an orthogonal projection `P`. -/
noncomputable def projBasisDim {P : Matrix α α ℂ} (hP : IsStarProjection P) : ℕ :=
  Classical.choose hP.exists_matrix_range_isometry

/-- Isometric coordinate matrix `Z` for `P` (`Zᴴ Z = I`, `Z Zᴴ = P`). -/
noncomputable def projBasisMatrix {P : Matrix α α ℂ} (hP : IsStarProjection P) :
    Matrix α (Fin (projBasisDim hP)) ℂ :=
  Classical.choose (Classical.choose_spec hP.exists_matrix_range_isometry)

/-- The range-coordinate matrix of `P` is an isometry: `Zᴴ Z = I`. -/
theorem projBasisMatrix_isIsometry {P : Matrix α α ℂ} (hP : IsStarProjection P) :
    (projBasisMatrix hP).IsIsometry :=
  (Classical.choose_spec (Classical.choose_spec hP.exists_matrix_range_isometry)).1

/-- The outer product of the range-coordinate matrix recovers `P`: `Z Zᴴ = P`. -/
theorem projBasisMatrix_mul_conjTranspose {P : Matrix α α ℂ} (hP : IsStarProjection P) :
    projBasisMatrix hP * (projBasisMatrix hP)ᴴ = P :=
  (Classical.choose_spec (Classical.choose_spec hP.exists_matrix_range_isometry)).2

private theorem mul_projBasisMatrix {P : Matrix α α ℂ} (hP : IsStarProjection P) :
    P * projBasisMatrix hP = projBasisMatrix hP :=
  (congrArg (· * projBasisMatrix hP) (projBasisMatrix_mul_conjTranspose hP).symm).trans
    (by rw [Matrix.mul_assoc, projBasisMatrix_isIsometry hP, Matrix.mul_one])

variable [DecidableEq α]

/-- The range of `toEuclideanLin (projBasisMatrix hP)` equals `range (toEuclideanLin P)`. -/
theorem range_projBasisMatrix {P : Matrix α α ℂ} (hP : IsStarProjection P) :
    LinearMap.range (toEuclideanLin (projBasisMatrix hP)) = LinearMap.range (toEuclideanLin P) :=
  le_antisymm (by rintro _ ⟨c, rfl⟩; exact ⟨toEuclideanLin (projBasisMatrix hP) c, by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_projBasisMatrix hP]⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨toEuclideanLin (projBasisMatrix hP)ᴴ x, by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, projBasisMatrix_mul_conjTranspose hP]⟩)

/-- The range-isometry dimension equals `dim(range P)`. -/
theorem projBasisDim_eq_finrank_range {P : Matrix α α ℂ} (hP : IsStarProjection P) :
    projBasisDim hP = Module.finrank ℂ (LinearMap.range (toEuclideanLin P)) := by
  have hfin := LinearMap.finrank_range_of_inj (f := toEuclideanLin (projBasisMatrix hP))
    (matrixLinearIsometry (projBasisMatrix hP) (projBasisMatrix_isIsometry hP)).injective
  rw [finrank_euclideanSpace_fin, range_projBasisMatrix hP] at hfin; exact hfin.symm

/-- **Rank-`n` quadratic-form spectral gap:**
`Δ (‖v‖² - Re ⟨v, P₀ v⟩) ≤ Re ⟨v, H v⟩ - E₀ ‖v‖²`. -/
theorem isGapped_quadratic_gap_le {H : Matrix α α ℂ} (hH : H.IsHermitian) {E₀ Δ : ℝ}
    (hgap : IsGapped H E₀ Δ) (v : EuclideanSpace ℂ α) :
    Δ * (‖v‖ ^ 2 -
        (⟪v, toEuclideanLin (groundSpace H E₀).starProjectionMatrix v⟫_ℂ).re) ≤
      (⟪v, toEuclideanLin H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2 := by
  let K := groundSpace H E₀
  have h1 : ⟪K.starProjection v, K.starProjection v⟫_ℂ = ⟪v, K.starProjection v⟫_ℂ := by
    rw [K.inner_starProjection_left_eq_right,
      K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)]
  rw [Submodule.toEuclideanLin_starProjectionMatrix,
    show (⟪v, (K.starProjection : _ →ₗ[ℂ] _) v⟫_ℂ).re = ‖K.starProjection v‖ ^ 2 by
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using congrArg Complex.re h1.symm]
  with_reducible_and_instances
    exact ManyBody.groundSpace_gap_le_of_eigenvalues hH
      ((ManyBody.isGapped_iff_eigenvalues hH).mp hgap).2 v

/-- **Rank-`n` operator gap inequality:** `H - E₀ I ≥ Δ (I - P₀)`.
Hastings, arXiv:cond-mat/0508554v3, lines 359–387. -/
theorem isGapped_posSemidef_sub_groundProjector {H : Matrix α α ℂ} (hH : H.IsHermitian)
    {E₀ Δ : ℝ} (hgap : IsGapped H E₀ Δ) :
    (H - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - (groundSpace H E₀).starProjectionMatrix)).PosSemidef := by
  have hsym := isSymmetric_toEuclideanLin_iff.mpr
    ((hH.sub (isHermitian_one.smul (Complex.conj_ofReal E₀))).sub
      ((isHermitian_one.sub
        (Submodule.isStarProjection_starProjectionMatrix (groundSpace H E₀)).isSelfAdjoint).smul
        (Complex.conj_ofReal Δ)))
  rw [← isPositive_toEuclideanLin_iff]; refine ⟨hsym, fun v ↦ ?_⟩
  rw [RCLike.re_to_complex, hsym v v]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
    LinearMap.id_apply, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
    show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v]
  linarith [isGapped_quadratic_gap_le hH hgap v]

/-- **General projection gap transfer:** `‖M - H‖ ≤ ε` transfers `H - E₀ I ≥ Δ (I - P₀)` to
`M - (E₀ - ε) I ≥ Δ (I - P₀)`. Hastings, arXiv:cond-mat/0508554v3, lines 359–387. -/
theorem norm_error_gap_transfer_of_projection {H M P₀ : Matrix α α ℂ} (hH : H.IsHermitian)
    (hM : M.IsHermitian) {E₀ Δ ε : ℝ}
    (hgap : (H - (E₀ : ℂ) • 1 - (Δ : ℂ) • (1 - P₀)).PosSemidef) (herr : ‖M - H‖ ≤ ε) :
    (M - ((E₀ - ε : ℝ) : ℂ) • 1 - (Δ : ℂ) • (1 - P₀)).PosSemidef := by
  have hnorm : (M - H + ((‖M - H‖ : ℝ) : ℂ) • 1).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (by
      simpa only [Complex.coe_smul, Algebra.algebraMap_eq_smul_one] using
        neg_le_iff_add_nonneg.mp (hM.sub hH).isSelfAdjoint.neg_algebraMap_norm_le_self)
  convert (hgap.add hnorm).add
    (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr herr :
      (0 : ℂ) ≤ ((ε - ‖M - H‖ : ℝ) : ℂ))) using 1; push_cast; module

end ProjectionIsometry

/-! ## Degenerate periodic pair operators -/
section DegeneratePeriodicPairs
private abbrev RingSite (N ℓ : ℕ) := Fin N × Fin (2 * ℓ)

/-- The component of `(∑ i ∈ s, a i) x` outside a subspace is bounded termwise. -/
private lemma norm_sum_apply_sub_starProjection_le {κ β : Type*} [Fintype β] [DecidableEq β]
    {s : Finset κ} {m : ℕ} (hs : s.card = m) (a : κ → Matrix β β ℂ)
    (K : Submodule ℂ (EuclideanSpace ℂ β)) (x : EuclideanSpace ℂ β) {c : ℝ}
    (h : ∀ i, ‖toEuclideanLin (a i) x - K.starProjection (toEuclideanLin (a i) x)‖ ≤ c) :
    ‖toEuclideanCLM (n := β) (𝕜 := ℂ) (∑ i ∈ s, a i) x -
        K.starProjection (toEuclideanCLM (n := β) (𝕜 := ℂ) (∑ i ∈ s, a i) x)‖ ≤ m * c := by
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq
    (by rw [Finset.sum_const, hs, nsmul_eq_mul]))

/-- **Degenerate periodic pair-operator family** for an `n`-dimensional gapped ground space
(including scalar terminal classes): orthonormal basis, summed off-diagonal bounds, and rank-`n`
gap transfer. Hastings, arXiv:cond-mat/0508554v3, lines 285–387, 609–639 and 1678–1708. -/
theorem degeneratePeriodicFilteredPair_properties {N ℓ d R S m : ℕ} [NeZero d]
    (hN : 0 < N) (hℓ : 0 < ℓ) (hm : m + 3 * R ≤ ℓ)
    (θ Δ μ J : ℝ) (hθ : 0 ≤ θ) (hΔ : 0 < Δ) (hμ : 0 ≤ μ)
    (h : (Fin N × Fin (2 * ℓ)) → Matrix ((Fin N × Fin (2 * ℓ)) → Fin d)
      ((Fin N × Fin (2 * ℓ)) → Fin d) ℂ) (hherm : ∀ i, (h i).IsHermitian)
    (hsupp : ∀ i, h i ∈ ManyBody.supportedOperators (fun _ ↦ Fin d)
      (ManyBody.graphBall (periodicPhysicalGraph N ℓ) i R : Finset (Fin N × Fin (2 * ℓ))))
    (hJ : ∀ i, ‖h i‖ ≤ J)
    (hS : ∀ i, (ManyBody.graphBall (periodicPhysicalGraph N ℓ) i R).card ≤ S)
    {E₀ : ℝ} (hgap : IsGapped (∑ i, h i) E₀ Δ) :
    let H := ∑ i, h i; let n := Module.finrank ℂ (groundSpace H E₀)
    haveI : NeZero n := ⟨fun h0 ↦ hgap.1 (Submodule.finrank_eq_zero.mp h0)⟩
    let P₀ := (groundSpace H E₀).starProjectionMatrix; let M := periodicFilteredPair R θ Δ h
    let ε := periodicFilterError N ℓ R S m J θ Δ μ
    let γ := ManyBody.commutatorRate (2 * R) S ((S : ℝ) * J) Δ
    let C := ManyBody.commutatorConst (2 * R) S ((S : ℝ) * J) |(2 : ℝ)| 0 *
      Real.exp (γ * (2 * ((2 * R : ℕ) : ℝ) + 1))
    let B₀ := ((n - 1 : ℕ) : ℝ) ^ 2 * LowEnergyBasis.recursiveBasisCoeff n C *
      (|(S : ℝ) * J| * (|(2 : ℝ)| * Real.shellSumConst (γ / 2 ^ (n - 1)) 0))
    ∃ b : OrthonormalBasis (Fin n) ℂ (groundSpace H E₀),
      let v : Fin n → EuclideanSpace ℂ ((Fin N × Fin (2 * ℓ)) → Fin d) :=
        fun c ↦ (b c : _)
      let ctr (j : Fin N) (c : Fin n) :=
        M j - ((⟪v c, toEuclideanLin (M j) (v c)⟫_ℂ).re : ℂ) • 1
      let off (j : Fin N) :=
        LowEnergyBasis.offDiagonalPartFamily v (ManyBody.groundCompression H E₀ (M j))
      IsStarProjection P₀ ∧ P₀.trace = (n : ℂ) ∧
      (∀ j, (M j).IsHermitian ∧
        M j ∈ ManyBody.supportedOperators (fun _ ↦ Fin d)
          (Finset.univ.filter fun u ↦ u.1 = j ∨ finRotate N u.1 = j) ∧
        ‖M j‖ ≤ (2 * ℓ : ℕ) * J ∧
        ∀ c : Fin n, ‖ctr j c‖ ≤ 4 * (ℓ : ℝ) * J ∧
          ‖toEuclideanLin (ctr j c) (v c)‖ ≤
            (2 * ℓ : ℕ) * (J * Real.exp (-θ / 2) + ε) + ‖off j‖) ∧
      ∑ j, ‖off j‖ ≤ B₀ + (n - 1 : ℕ) * ((N * (2 * ℓ) : ℕ) * ε) ∧
      (∀ c : Fin n, ∑ j, ‖toEuclideanLin (ctr j c) (v c)‖ ≤
        (N * (2 * ℓ) : ℕ) * (J * Real.exp (-θ / 2) + ε) +
          B₀ + (n - 1 : ℕ) * ((N * (2 * ℓ) : ℕ) * ε)) ∧
      ‖∑ j, M j - H‖ ≤ (N * (2 * ℓ) : ℕ) * ε ∧
      (∑ j, M j - ((E₀ - (N * (2 * ℓ) : ℕ) * ε : ℝ) : ℂ) • 1 -
        (Δ : ℂ) • (1 - P₀)).PosSemidef := by
  intro H n P₀ M ε γ C B₀
  have : NeZero n := ⟨fun h0 ↦ hgap.1 (Submodule.finrank_eq_zero.mp h0)⟩
  let G := periodicPhysicalGraph N ℓ; let X := fun i ↦ ManyBody.graphBall G i R
  let a := periodicLocalFilter R θ Δ h
  let Φ : ManyBody.Interaction (fun _ ↦ Fin d) X := ⟨h, hsupp⟩
  have hH : H.IsHermitian := Matrix.isHermitian_sum _ fun i _ ↦ hherm i
  have hJ0 : 0 ≤ J := (norm_nonneg (h (⟨0, hN⟩, ⟨0, by omega⟩))).trans (hJ _)
  have hR : R ≤ ℓ := by omega
  have hdiam : ∀ k, ∀ x ∈ X k, ∀ y ∈ X k, G.edist x y ≤ (2 * R : ℕ) :=
    fun k x hx y hy ↦ (G.edist_triangle.trans (add_le_add
      (by simpa only [SimpleGraph.edist_comm] using ManyBody.mem_graphBall.mp hx)
      (ManyBody.mem_graphBall.mp hy))).trans_eq (by push_cast; ring)
  have hbudget : ∀ x,
      ∑ k ∈ Finset.univ.filter (fun k ↦ x ∈ X k), ‖h k‖ ≤ (S : ℝ) * J := fun x ↦ by
    rw [show Finset.univ.filter (fun k ↦ x ∈ X k) = X x by
      ext k; simp only [mem_graphBall, SimpleGraph.edist_comm, Finset.mem_filter, Finset.mem_univ,
          true_and, X]]
    exact (Finset.sum_le_sum fun k _ ↦ hJ k).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS x) hJ0)
  have hd : ∀ i,
      a i ∈ ManyBody.supportedOperators (fun _ ↦ Fin d) (ManyBody.graphBall G i ℓ) ∧
        ‖a i‖ ≤ J ∧ (a i).IsHermitian ∧
        ‖ManyBody.gaussianFilteredTerm θ Δ H (h i) - a i‖ ≤ ε := fun i ↦ by
    let s := ManyBody.graphBall G i (ℓ - R); let K := ManyBody.graphBall G i ℓ
    have hdata := ManyBody.truncated_approx_gaussianFilteredTerm G Φ hherm (2 * R) hdiam S hS
      ((S : ℝ) * J) hbudget (ΔE := Δ) hθ s K
      (fun k hk x hx ↦ ManyBody.mem_graphBall.mpr ((G.edist_triangle.trans (add_le_add
        (ManyBody.mem_graphBall.mp hk) (ManyBody.mem_graphBall.mp hx))).trans_eq
        (by rw [← Nat.cast_add, Nat.sub_add_cancel hR])))
      (X i) (ManyBody.graphBall_mono G i hR) (hsupp i) J hJ μ hμ m
      (fun k hk _ x hx y hy ↦ by
        by_contra hlt
        exact hk (ManyBody.mem_graphBall.mpr
          (((G.edist_triangle (u := i) (v := y) (w := k)).trans
            (add_le_add (G.edist_triangle (u := i) (v := x) (w := y)) le_rfl)).trans
            ((add_le_add (add_le_add (ManyBody.mem_graphBall.mp hx) (lt_of_not_ge hlt).le)
              (by simpa only [SimpleGraph.edist_comm] using ManyBody.mem_graphBall.mp hy)).trans
              (by exact_mod_cast (by omega : R + m + R ≤ ℓ - R))))))
      (τ := θ / Δ) (div_nonneg hθ hΔ.le)
    rw [ManyBody.exp_neg_sq_div_eq_of_time_eq hΔ.ne'] at hdata
    refine ⟨hdata.1, hdata.2.1.trans (hJ i), hdata.2.2.1 (hherm i), hdata.2.2.2.trans ?_⟩
    have hcount : (sᶜ.filter (fun k ↦ ¬Disjoint (X k) K)).card ≤
        periodicTruncationShell N ℓ R := by
      classical
      exact Finset.le_sup (f := fun i : RingSite N ℓ ↦ ((ManyBody.graphBall G i (ℓ - R))ᶜ.filter
        fun k ↦ ¬Disjoint (X k) (ManyBody.graphBall G i ℓ)).card) (Finset.mem_univ i)
    dsimp only [ε]; unfold periodicFilterError; push_cast
    gcongr
    · exact_mod_cast hS i
    · exact hJ i
    · exact hJ i
  obtain ⟨b, hb⟩ :=
    ManyBody.exists_groundSpaceBasis_sum_norm_offDiagonalPartFamily_truncated_perturbation_le
      G (fun i ↦ ManyBody.mem_graphBall.mpr (by simp)) Φ hherm (2 * R) hdiam S hS
      ((S : ℝ) * J) hbudget (2 : ℝ) 0 (periodicPhysicalGraph_sphere_growth N ℓ) hΔ hgap
  refine ⟨b, ?_⟩
  let v : Fin n → EuclideanSpace ℂ (RingSite N ℓ → Fin d) := fun c ↦ (b c : _)
  let off := fun T ↦ LowEnergyBasis.offDiagonalPartFamily v (ManyBody.groundCompression H E₀ T)
  have hv : Orthonormal ℂ v := b.orthonormal.comp_linearIsometry (groundSpace H E₀).subtypeₗᵢ
  have hspan : ∀ u ∈ groundSpace H E₀, u = ∑ c : Fin n, ⟪v c, u⟫_ℂ • v c := fun u hu ↦ by
    have h1 : ∑ c : Fin n, ⟪b c, ⟨u, hu⟩⟫_ℂ • b c = ⟨u, hu⟩ := b.sum_repr' ⟨u, hu⟩
    exact (congrArg (fun x : groundSpace H E₀ ↦
      (x : EuclideanSpace ℂ (RingSite N ℓ → Fin d))) h1).symm.trans (by simp [v])
  have hMherm : ∀ j, (M j).IsHermitian := isHermitian_periodicCoarseOperator a fun i ↦ (hd i).2.2.1
  have hsumErr : ∑ i : RingSite N ℓ,
      ‖ManyBody.gaussianFilteredTerm θ Δ H (h i) - a i‖ ≤ (N * (2 * ℓ) : ℕ) * ε :=
    (Finset.sum_le_sum fun i _ ↦ (hd i).2.2.2).trans_eq (by simp only [Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat, ε])
  have herr : ‖∑ j, M j - H‖ ≤ (N * (2 * ℓ) : ℕ) * ε := by
    change ‖∑ j, periodicCoarseOperator a j - ∑ i, h i‖ ≤ _; rw [sum_periodicCoarseOperator]
    exact (ManyBody.norm_sum_sub_le_of_sum_eq Finset.univ θ Δ hH (W := h) rfl).trans hsumErr
  have hoffSum : ∑ j : Fin N, ‖off (M j)‖ ≤
      B₀ + (n - 1 : ℕ) * ((N * (2 * ℓ) : ℕ) * ε) := by
    refine ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (Finset.sum_fiberwise Finset.univ periodicCoarseEdge _)).trans
      ((hb θ hθ fun i ↦ ManyBody.graphBall G i (ℓ - R)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumErr (Nat.cast_nonneg _))))
    dsimp only [off]
    rw [show ManyBody.groundCompression H E₀ (M j) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ periodicCoarseEdge i = j),
          ManyBody.groundCompression H E₀ (a i) by
      simp only [M, periodicFilteredPair, periodicCoarseOperator, edgePartition, a,
        ManyBody.groundCompression, map_sum, Finset.mul_sum, Finset.sum_mul]]
    simp only [LowEnergyBasis.offDiagonalPartFamily, LowEnergyBasis.shiftPart, FunLike.coe_sum,
      Finset.sum_apply, inner_sum, Finset.sum_smul]
    rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    exact norm_sum_le _ _
  have hedgeRes : ∀ j (c : Fin n),
      ‖toEuclideanLin (M j - ((⟪v c, toEuclideanLin (M j) (v c)⟫_ℂ).re : ℂ) • 1) (v c)‖ ≤
        (2 * ℓ : ℕ) * (J * Real.exp (-θ / 2) + ε) + ‖off (M j)‖ := fun j c ↦ by
    have hreal : ((⟪v c, toEuclideanLin (M j) (v c)⟫_ℂ).re : ℂ) =
        ⟪v c, toEuclideanLin (M j) (v c)⟫_ℂ :=
      (isSymmetric_toEuclideanLin_iff.mpr (hMherm j)).coe_re_inner_self_apply (v c)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply, hreal]
    refine (LowEnergyBasis.norm_apply_sub_inner_smul_le_add_offDiagonalPartFamily
      (groundSpace H E₀) hv (fun c' ↦ (b c').property) hspan
      (toEuclideanCLM (n := RingSite N ℓ → Fin d) (𝕜 := ℂ) (M j)) c).trans
      (add_le_add ?_ le_rfl)
    refine norm_sum_apply_sub_starProjection_le (card_periodicCoarseEdge_fibre j) a _ _ fun i ↦ ?_
    have hsub := ManyBody.norm_sub_starProjection_apply_le_of_gaussianFilteredTerm
      hθ hΔ hH ((ManyBody.isGapped_iff_eigenvalues hH).mp hgap).2 (h i) (a i) (b c).property
    rw [hv.1 c, mul_one] at hsub
    exact hsub.trans (add_le_add
      (mul_le_mul_of_nonneg_right (hJ i) (Real.exp_pos _).le) (hd i).2.2.2)
  refine ⟨Submodule.isStarProjection_starProjectionMatrix _,
    Submodule.trace_starProjectionMatrix _,
    fun j ↦ ⟨hMherm j, ?_,
      norm_edgePartition_le_of_fibre_card periodicCoarseEdge a hJ0 (fun i ↦ (hd i).2.1) j
        (card_periodicCoarseEdge_fibre j).le,
      fun c ↦ ⟨centeredNorm_periodicCoarseOperator_le a (hv.1 c) hJ0 (fun i ↦ (hd i).2.1) j,
        hedgeRes j c⟩⟩, hoffSum, fun c ↦ ?_, herr,
    norm_error_gap_transfer_of_projection hH (Matrix.isHermitian_sum _ fun j _ ↦ hMherm j)
      (isGapped_posSemidef_sub_groundProjector hH hgap) herr⟩
  · exact edgePartition_mem_supportedOperators _ _ _ _ fun i hi ↦
      ManyBody.supportedOperators_mono (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        periodicCoarseEdge_support_all hℓ i u hi (by exact_mod_cast
          (periodicPhysicalDistance_le_edist hN hℓ i u).trans (ManyBody.mem_graphBall.mp hu))⟩)
        (hd i).1
  · calc _ ≤ ∑ j : Fin N, ((2 * ℓ : ℕ) * (J * Real.exp (-θ / 2) + ε) + ‖off (M j)‖) :=
          Finset.sum_le_sum fun j _ ↦ hedgeRes j c
      _ = (N * (2 * ℓ) : ℕ) * (J * Real.exp (-θ / 2) + ε) + ∑ j : Fin N, ‖off (M j)‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by linarith only [hoffSum]

end DegeneratePeriodicPairs

/-! ## Quantitative isometric binary-tree tensor-network realization -/
section HierarchyTTN
/-- Nested hierarchy of orthogonal projections supported on dyadic blocks.
Hastings, arXiv:cond-mat/0508554v3, lines 596–607 and 668–743. -/
structure DyadicProjectionHierarchy (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) where
  blk : ι → ℕ
  proj : ℕ → ℕ → Matrix (ι → Fin d) (ι → Fin d) ℂ
  isStarProjection : ∀ m k, IsStarProjection (proj m k)
  mem_supported : ∀ m k, proj m k ∈ ManyBody.supportedOperators (fun _ ↦ Fin d)
    (Finset.dyadicBlock blk m k)
  nest : ∀ m k, proj m (2 * k) * proj m (2 * k + 1) * proj (m + 1) k = proj (m + 1) k

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Configurations of the sites in the `k`-th dyadic block of level `m`. -/
abbrev BlockCfg (blk : ι → ℕ) (d m k : ℕ) :=
  ManyBody.RegionConfig (fun _ : ι ↦ Fin d) (Finset.dyadicBlock blk m k)

/-- Bijection splitting parent dyadic-block configurations into disjoint child pairs. -/
def dyadicBlockSplitEquiv (blk : ι → ℕ) (m k : ℕ) :
    BlockCfg blk d (m + 1) k ≃ BlockCfg blk d m (2 * k) × BlockCfg blk d m (2 * k + 1) where
  toFun σ := (fun v ↦ σ ⟨v.val, Finset.dyadicBlock_two_mul_subset blk m k v.property⟩,
    fun v ↦ σ ⟨v.val, Finset.dyadicBlock_two_mul_add_one_subset blk m k v.property⟩)
  invFun p v := if h : v.val ∈ Finset.dyadicBlock blk m (2 * k) then p.1 ⟨v.val, h⟩ else
    p.2 ⟨v.val, (Finset.mem_union.mp ((Finset.dyadicBlock_succ blk m k) ▸ v.property)).resolve_left
      h⟩
  left_inv σ := funext fun v ↦ by
    by_cases h : v.val ∈ Finset.dyadicBlock blk m (2 * k) <;> simp [h]
  right_inv p := Prod.ext (funext fun v ↦ dite_eq_left v.property) (funext fun v ↦
    dite_eq_right fun hv ↦
    Finset.disjoint_left.mp (Finset.disjoint_dyadicBlock_two_mul blk m k) hv v.property)

/-- Bijection between global configurations and root dyadic-block configurations. -/
def rootBlockConfigEquiv (blk : ι → ℕ) (h : ℕ) (hblk : ∀ i, blk i < 2 ^ h) :
    (ι → Fin d) ≃ BlockCfg blk d h 0 where
  toFun σ v := σ v.val
  invFun σ i := σ ⟨i, Finset.mem_dyadicBlock.mpr (Nat.div_eq_of_lt (hblk i))⟩
  left_inv _ := rfl; right_inv _ := rfl

section FixedHierarchy
variable (H : DyadicProjectionHierarchy ι d)

/-- Localized projection matrix on dyadic block `(m, k)` placing to `H.proj m k`. -/
noncomputable def hierarchyLocalProjection (m k : ℕ) :
    Matrix (BlockCfg H.blk d m k) (BlockCfg H.blk d m k) ℂ :=
  Classical.choose (ManyBody.exists_eq_place_of_mem_supportedOperators (H.mem_supported m k))

private theorem place_hierarchyLocalProjection (m k : ℕ) :
    ManyBody.place (Finset.dyadicBlock H.blk m k) (hierarchyLocalProjection H m k) = H.proj m k :=
  (Classical.choose_spec
    (ManyBody.exists_eq_place_of_mem_supportedOperators (H.mem_supported m k))).symm

/-- Local retained subspace `V_{m,k}` on dyadic block `(m, k)`. -/
noncomputable def hierarchyLocalSpace (m k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (BlockCfg H.blk d m k)) :=
  LinearMap.range (toEuclideanLin (hierarchyLocalProjection H m k))

variable [NeZero d]

/-- Each localized block projection is an orthogonal projection on its dyadic block. -/
theorem isStarProjection_hierarchyLocalProjection (m k : ℕ) :
    IsStarProjection (hierarchyLocalProjection H m k) :=
  ⟨ManyBody.place_injective _ (by rw [ManyBody.place_mul, place_hierarchyLocalProjection,
      (H.isStarProjection m k).isIdempotentElem.eq]),
   ManyBody.place_injective _ (by rw [Matrix.star_eq_conjTranspose, ManyBody.place_conjTranspose,
      place_hierarchyLocalProjection, ← Matrix.star_eq_conjTranspose,
      (H.isStarProjection m k).isSelfAdjoint.star_eq])⟩

/-- Virtual bond dimension `D_{m,k} = dim V_{m,k}` at node `(m, k)`. -/
noncomputable abbrev hierarchyBondDim (m k : ℕ) : ℕ :=
  projBasisDim (isStarProjection_hierarchyLocalProjection H m k)

/-- The virtual bond dimension equals `dim V_{m,k}` and is at most `d^{|B_{m,k}|}`. -/
theorem hierarchyBondDim_eq_and_le (m k : ℕ) :
    hierarchyBondDim H m k = Module.finrank ℂ (hierarchyLocalSpace H m k) ∧
      hierarchyBondDim H m k ≤ d ^ (Finset.dyadicBlock H.blk m k).card := by
  have heq := projBasisDim_eq_finrank_range (isStarProjection_hierarchyLocalProjection H m k)
  refine ⟨heq, ?_⟩; dsimp only [hierarchyBondDim]; rw [heq]
  exact ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace).trans_eq
    (by simp [BlockCfg, ManyBody.RegionConfig])

/-- Local basis isometry `E_{m,k} : ℂ^{D_{m,k}} → 𝓗(B_{m,k})` of node `(m, k)`. -/
noncomputable def hierarchyLocalBasisMatrix (m k : ℕ) :
    Matrix (BlockCfg H.blk d m k) (Fin (hierarchyBondDim H m k)) ℂ :=
  projBasisMatrix (isStarProjection_hierarchyLocalProjection H m k)

/-- The 3-leg merge tensor `W_{m+1,k} : ℂ^{D_{m+1,k}} → ℂ^{D_{m,2k}} ⊗ ℂ^{D_{m,2k+1}}`. -/
noncomputable def hierarchyMergeTensor (m k : ℕ) :
    Matrix (Fin (hierarchyBondDim H m (2 * k)) × Fin (hierarchyBondDim H m (2 * k + 1)))
      (Fin (hierarchyBondDim H (m + 1) k)) ℂ :=
  ((hierarchyLocalBasisMatrix H m (2 * k))ᴴ ⊗ₖ
      (hierarchyLocalBasisMatrix H m (2 * k + 1))ᴴ) *
    (hierarchyLocalBasisMatrix H (m + 1) k).submatrix
      (dyadicBlockSplitEquiv (d := d) H.blk m k).symm id

/-- Recursive bottom-up contraction from leaves `E_{0,k}` and merge tensors `W_{m+1,k}`. -/
noncomputable def contractHierarchyTTNMatrix :
    (m k : ℕ) → Matrix (BlockCfg H.blk d m k) (Fin (hierarchyBondDim H m k)) ℂ
  | 0, k => hierarchyLocalBasisMatrix H 0 k
  | m + 1, k =>
      ((contractHierarchyTTNMatrix m (2 * k) ⊗ₖ contractHierarchyTTNMatrix m (2 * k + 1)) *
        hierarchyMergeTensor H m k).submatrix (dyadicBlockSplitEquiv (d := d) H.blk m k) id

private theorem kronecker_mul_mergeTensor (m k : ℕ) :
    ((hierarchyLocalBasisMatrix H m (2 * k) ⊗ₖ hierarchyLocalBasisMatrix H m (2 * k + 1)) *
      hierarchyMergeTensor H m k).submatrix (dyadicBlockSplitEquiv (d := d) H.blk m k) id =
      hierarchyLocalBasisMatrix H (m + 1) k := by
  let e := dyadicBlockSplitEquiv (d := d) H.blk m k; let B := hierarchyLocalBasisMatrix H
  let PL := hierarchyLocalProjection H m (2 * k); let PR := hierarchyLocalProjection H m (2 * k + 1)
  rw [show (B m (2 * k) ⊗ₖ B m (2 * k + 1)) * hierarchyMergeTensor H m k =
      (PL ⊗ₖ PR) * (B (m + 1) k).submatrix e.symm id by
    rw [hierarchyMergeTensor, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
    dsimp only [B, hierarchyLocalBasisMatrix]
    rw [projBasisMatrix_mul_conjTranspose, projBasisMatrix_mul_conjTranspose],
    show ((PL ⊗ₖ PR) * (B (m + 1) k).submatrix e.symm id).submatrix e id =
      Matrix.reindex e.symm e.symm (PL ⊗ₖ PR) * B (m + 1) k by
    ext σ α; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.reindex_apply,
      Equiv.symm_symm, id_eq]
    exact (e.sum_comp fun τ ↦ (PL ⊗ₖ PR) (e σ) τ * B (m + 1) k (e.symm τ) α).symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ by simp)]
  have hnest : Matrix.reindex e.symm e.symm (PL ⊗ₖ PR) * hierarchyLocalProjection H (m + 1) k =
      hierarchyLocalProjection H (m + 1) k :=
    ManyBody.place_injective (Finset.dyadicBlock H.blk (m + 1) k) (by
      rw [ManyBody.place_mul, place_hierarchyLocalProjection, show ManyBody.place
        (Finset.dyadicBlock H.blk (m + 1) k) (Matrix.reindex e.symm e.symm (PL ⊗ₖ PR)) =
        H.proj m (2 * k) * H.proj m (2 * k + 1) by
          rw [← place_hierarchyLocalProjection H m (2 * k),
            ← place_hierarchyLocalProjection H m (2 * k + 1),
            ← ManyBody.place_union_kronecker (Finset.disjoint_dyadicBlock_two_mul H.blk m k)]
          ext σ τ; simp only [ManyBody.place_apply, Finset.dyadicBlock_succ, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply]; rfl]
      exact H.nest m k)
  dsimp only [B, hierarchyLocalBasisMatrix]
  rw [← mul_projBasisMatrix (isStarProjection_hierarchyLocalProjection H (m + 1) k),
    ← Matrix.mul_assoc, hnest]

/-- **Every 3-leg merge tensor is an isometry:** `W_{m+1,k}ᴴ W_{m+1,k} = I`.
Hastings, arXiv:cond-mat/0508554v3, lines 596–607 and 668–743. -/
theorem hierarchyMergeTensor_isIsometry (m k : ℕ) : (hierarchyMergeTensor H m k).IsIsometry := by
  let e := dyadicBlockSplitEquiv (d := d) H.blk m k; let B := hierarchyLocalBasisMatrix H
  refine isIsometry_of_mul_isIsometry (A := B m (2 * k) ⊗ₖ B m (2 * k + 1)) (by
    change (_ ⊗ₖ _)ᴴ * (_ ⊗ₖ _) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    dsimp only [B, hierarchyLocalBasisMatrix]
    rw [projBasisMatrix_isIsometry, projBasisMatrix_isIsometry, Matrix.one_kronecker_one]) ?_
  rw [show (B m (2 * k) ⊗ₖ B m (2 * k + 1)) * hierarchyMergeTensor H m k =
      (B (m + 1) k).submatrix e.symm id by
    ext p α; simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq, e, B]
      using congrFun (congrFun (kronecker_mul_mergeTensor H m k) (e.symm p)) α]
  exact isIsometry_submatrix_equiv (projBasisMatrix_isIsometry _) e.symm

/-- The 3-leg merge tensor as a `LinearIsometry`. -/
noncomputable def hierarchyMergeIsometry (m k : ℕ) :
    EuclideanSpace ℂ (Fin (hierarchyBondDim H (m + 1) k)) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (hierarchyBondDim H m (2 * k)) ×
        Fin (hierarchyBondDim H m (2 * k + 1))) :=
  matrixLinearIsometry (hierarchyMergeTensor H m k) (hierarchyMergeTensor_isIsometry H m k)

/-- By induction on tree height `m`, the recursive contraction equals `E_{m,k}`. -/
theorem contractHierarchyTTNMatrix_eq_basisMatrix :
    ∀ m k, contractHierarchyTTNMatrix H m k = hierarchyLocalBasisMatrix H m k
  | 0, _ => rfl
  | m + 1, k => by
      simp only [contractHierarchyTTNMatrix, contractHierarchyTTNMatrix_eq_basisMatrix m]
      exact kronecker_mul_mergeTensor H m k

section RootCap
variable (h : ℕ) (hblk : ∀ i, H.blk i < 2 ^ h)

/-- Root tree-contraction matrix mapping virtual root indices to physical configurations. -/
noncomputable def contractHierarchyTTNRootMatrix :
    Matrix (ι → Fin d) (Fin (hierarchyBondDim H h 0)) ℂ :=
  (contractHierarchyTTNMatrix H h 0).submatrix (rootBlockConfigEquiv (d := d) H.blk h hblk) id

/-- The root tree-contraction matrix is an isometry: `T_hᴴ T_h = I`. -/
theorem contractHierarchyTTNRootMatrix_isIsometry :
    (contractHierarchyTTNRootMatrix H h hblk).IsIsometry := by
  rw [contractHierarchyTTNRootMatrix, contractHierarchyTTNMatrix_eq_basisMatrix H]
  exact isIsometry_submatrix_equiv (projBasisMatrix_isIsometry _) _

/-- The outer product `T_h T_hᴴ` of the root contraction equals the root projection. -/
theorem contractHierarchyTTNRootMatrix_mul_conjTranspose :
    contractHierarchyTTNRootMatrix H h hblk * (contractHierarchyTTNRootMatrix H h hblk)ᴴ =
      H.proj h 0 := by
  let e := rootBlockConfigEquiv (d := d) H.blk h hblk
  rw [show contractHierarchyTTNRootMatrix H h hblk * (contractHierarchyTTNRootMatrix H h hblk)ᴴ =
      (hierarchyLocalProjection H h 0).submatrix e e by
    rw [← projBasisMatrix_mul_conjTranspose (isStarProjection_hierarchyLocalProjection H h 0)]
    ext σ τ; simp only [contractHierarchyTTNRootMatrix,
      contractHierarchyTTNMatrix_eq_basisMatrix H, hierarchyLocalBasisMatrix,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, e],
    ← place_hierarchyLocalProjection H h 0]
  ext σ τ; simp only [ManyBody.place_apply, Finset.dyadicBlock_eq_univ H.blk h hblk,
    Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, ↓reduceIte,
    Matrix.submatrix_apply, e, rootBlockConfigEquiv, Equiv.coe_fn_mk]

/-- **Isometric binary-tree TTN contraction** `T_h : ℂ^{D_{h,0}} →ₗᵢ[ℂ] 𝓗`. -/
noncomputable def contractHierarchyTTN :
    EuclideanSpace ℂ (Fin (hierarchyBondDim H h 0)) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Fin d) :=
  matrixLinearIsometry (contractHierarchyTTNRootMatrix H h hblk)
    (contractHierarchyTTNRootMatrix_isIsometry H h hblk)

/-- **Exact TTN reconstruction:** every `φ` with `IsRetainedHierarchy H.proj h 0 φ` satisfies
`contractHierarchyTTN H h hblk c = φ` and `‖c‖ = ‖φ‖`. Hastings, lines 596–607 and 668–743. -/
theorem exists_contractHierarchyTTN_eq_of_isRetainedHierarchy
    {φ : EuclideanSpace ℂ (ι → Fin d)} (hφ : IsRetainedHierarchy H.proj h 0 φ) :
    ∃ c : EuclideanSpace ℂ (Fin (hierarchyBondDim H h 0)),
      ‖c‖ = ‖φ‖ ∧ contractHierarchyTTN H h hblk c = φ := by
  let c := toEuclideanLin (contractHierarchyTTNRootMatrix H h hblk)ᴴ φ
  have hTc : contractHierarchyTTN H h hblk c = φ := by
    change toEuclideanLin (contractHierarchyTTNRootMatrix H h hblk) c = φ
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
      contractHierarchyTTNRootMatrix_mul_conjTranspose H h hblk]
    cases h with | zero => exact hφ | _ => exact hφ.1
  exact ⟨c, by simpa [hTc] using ((contractHierarchyTTN H h hblk).norm_map c).symm, hTc⟩

variable {R : Matrix (ι → Fin d) (ι → Fin d) ℂ} (hRproj : IsStarProjection R)

/-- Root cap `W_root : ℂ^{D_root} → ℂ^{D_{h,0}}` selecting the closing-window space. -/
noncomputable def hierarchyRootCapMatrix :
    Matrix (Fin (hierarchyBondDim H h 0)) (Fin (projBasisDim hRproj)) ℂ :=
  (contractHierarchyTTNRootMatrix H h hblk)ᴴ * projBasisMatrix hRproj

private theorem root_mul_cap (hRsub : H.proj h 0 * R = R) :
    contractHierarchyTTNRootMatrix H h hblk * hierarchyRootCapMatrix H h hblk hRproj =
      projBasisMatrix hRproj := by
  rw [hierarchyRootCapMatrix, ← Matrix.mul_assoc,
    contractHierarchyTTNRootMatrix_mul_conjTranspose H h hblk, ← mul_projBasisMatrix hRproj,
    ← Matrix.mul_assoc, hRsub, mul_projBasisMatrix hRproj]

/-- The root cap `W_root` is an isometry: `W_rootᴴ W_root = I`. -/
theorem hierarchyRootCapMatrix_isIsometry (hRsub : H.proj h 0 * R = R) :
    (hierarchyRootCapMatrix H h hblk hRproj).IsIsometry :=
  isIsometry_of_mul_isIsometry (contractHierarchyTTNRootMatrix_isIsometry H h hblk)
    (by rw [root_mul_cap H h hblk hRproj hRsub]; exact projBasisMatrix_isIsometry hRproj)

/-- Full periodic isometric TTN contraction `T_close = T_h ∘ W_root`.
Hastings, arXiv:cond-mat/0508554v3, lines 596–607 and 722–743. -/
noncomputable def contractClosingHierarchyTTN (hRsub : H.proj h 0 * R = R) :
    EuclideanSpace ℂ (Fin (projBasisDim hRproj)) →ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Fin d) :=
  (contractHierarchyTTN H h hblk).comp (matrixLinearIsometry
    (hierarchyRootCapMatrix H h hblk hRproj)
    (hierarchyRootCapMatrix_isIsometry H h hblk hRproj hRsub))

/-- The periodic TTN contraction has range equal to `range R`. -/
theorem range_contractClosingHierarchyTTN (hRsub : H.proj h 0 * R = R) :
    LinearMap.range (contractClosingHierarchyTTN H h hblk hRproj hRsub).toLinearMap =
      LinearMap.range (toEuclideanLin R) := by
  rw [show (contractClosingHierarchyTTN H h hblk hRproj hRsub).toLinearMap =
      toEuclideanLin (projBasisMatrix hRproj) by
    ext1 c; change toEuclideanLin (contractHierarchyTTNRootMatrix H h hblk)
      (toEuclideanLin (hierarchyRootCapMatrix H h hblk hRproj) c) = _
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, root_mul_cap H h hblk hRproj hRsub],
    range_projBasisMatrix hRproj]

end RootCap
end FixedHierarchy
end HierarchyTTN

/-! ## Physical periodic hierarchy as a quantitative isometric TTN -/
section PhysicalHierarchyTTN

/-- Operators on a ring of `M` sites of local dimension `d`. -/
abbrev RingOp (M d : ℕ) := Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ

/-- Bundle `hierarchyProjection M c x` as a `DyadicProjectionHierarchy`. -/
noncomputable def mkDyadicProjectionHierarchy {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (blk : ι → ℕ) (M : ℕ → ℕ → Matrix (ι → Fin d) (ι → Fin d) ℂ) (c : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hsupp : ∀ m k, M m k ∈ ManyBody.supportedOperators (fun _ ↦ Fin d)
      (Finset.dyadicBlock blk (m + 1) k)) (hM : ∀ m k, (M m k).IsHermitian) :
    DyadicProjectionHierarchy ι d :=
  let P := hierarchyProjection M c x; let h0 := hierarchyProjection_zero M c x
  let hs := hierarchyProjection_succ M c x
  let hproj := isStarProjection_supersiteHierarchy blk P M c x h0 hs hsupp hM
  { blk, proj := P, isStarProjection := hproj,
    mem_supported := ManyBody.mem_supportedOperators_hierarchy blk P M c x h0 hs hsupp,
    nest := fun m k ↦ by
      have hcomm := ManyBody.commute_hierarchy_halves blk P M c x h0 hs hsupp
      dsimp only [P]
      rw [hs, Matrix.compressedWindowProjection, ← Matrix.mul_assoc,
        ((hproj m (2 * k)).mul (hproj m (2 * k + 1)) (hcomm m k)).isIdempotentElem.eq] }

/-- The hierarchical projection of the rounded periodic edge operators, centred at their expectation
values in `ψ`. -/
noncomputable abbrev roundedTreeProj {M d : ℕ} (ℓ : ℕ) (a : Fin M → RingOp M d)
    (ψ : EuclideanSpace ℂ (Fin M → Fin d)) (Jb r : ℝ) :=
  hierarchyProjection (hierarchyEdge (extendFiniteEdges (roundedPeriodicOperator ℓ a)))
    (fun m k ↦ (⟪ψ, toEuclideanLin
      (hierarchyEdge (extendFiniteEdges (roundedPeriodicOperator ℓ a)) m k) ψ⟫_ℂ).re)
    (hierarchyWindowRadius (8 * (ℓ : ℝ) * Jb) r
      (finiteHierarchyDepth (ManyBody.roundedPeriodicBlockCount M ℓ)))

/-- Quantitative isometric binary-tree TTN realization of `roundedPeriodicProjection ℓ a ψ Jb r`
with root bond dimension at most `B`. Hastings, arXiv:cond-mat/0508554v3, lines 596–743. -/
def HasPeriodicHierarchyTTN {M d : ℕ} [NeZero d] (ℓ : ℕ)
    (a : Fin M → Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin M → Fin d)) (Jb r : ℝ) (B : ℕ) : Prop :=
  let P_close := roundedPeriodicProjection ℓ a ψ Jb r
  let N := ManyBody.roundedPeriodicBlockCount M ℓ
  let blk : Fin M → ℕ := ManyBody.roundedPeriodicBlock N ℓ
  let h := finiteHierarchyDepth N; let P_tree := roundedTreeProj ℓ a ψ Jb r
  ∃ (H : DyadicProjectionHierarchy (Fin M) d) (hblk : ∀ i, H.blk i < 2 ^ h)
    (hRproj : IsStarProjection P_close) (hRsub : H.proj h 0 * P_close = P_close)
    (φ : EuclideanSpace ℂ (Fin M → Fin d))
    (c_root : EuclideanSpace ℂ (Fin (projBasisDim hRproj))),
    H.blk = blk ∧ H.proj = P_tree ∧
    (∀ m k, (hierarchyMergeTensor H m k).IsIsometry ∧
      hierarchyBondDim H m k = Module.finrank ℂ (hierarchyLocalSpace H m k) ∧
      hierarchyBondDim H m k ≤ d ^ (Finset.dyadicBlock blk m k).card) ∧
    (hierarchyRootCapMatrix H h hblk hRproj).IsIsometry ∧
    LinearMap.range (contractClosingHierarchyTTN H h hblk hRproj hRsub).toLinearMap =
      LinearMap.range (toEuclideanLin P_close) ∧
    projBasisDim hRproj = Module.finrank ℂ (LinearMap.range (toEuclideanLin P_close)) ∧
    projBasisDim hRproj ≤ B ∧ ‖φ‖ = 1 ∧ ‖c_root‖ = 1 ∧
    contractClosingHierarchyTTN H h hblk hRproj hRsub c_root = φ ∧
    ‖φ - ψ‖ ≤ 2 * (((3 : ℝ) ^ (h + 1) - 1) * Real.exp (-r / 8)) ∧
    IsRetainedHierarchy P_tree h 0 φ

private theorem hasPeriodicHierarchyTTN_of_physical {M d B : ℕ} [NeZero d] (hM : 0 < M)
    (c₁ R Δ : ℝ) (ℓ : ℕ) (hℓ : 0 < ℓ) (hℓR : R ≤ (ℓ : ℝ)) (g : Fin M → RingOp M d)
    (hg : ∀ i, (g i).IsHermitian)
    (hsupp : ∀ i, g i ∈ ManyBody.supportedOperators (fun _ ↦ Fin d)
      (Finset.univ.filter fun v ↦ (ManyBody.roundedPeriodicDistance i v : ℝ) ≤ R))
    (ψ : EuclideanSpace ℂ (Fin M → Fin d)) (Jb r : ℝ) :
    let a := periodicPhysicalTruncatedTerm c₁ R Δ ℓ g
    let P := roundedPeriodicProjection ℓ a ψ Jb r
    let h := finiteHierarchyDepth (ManyBody.roundedPeriodicBlockCount M ℓ)
    ∀ φ, ‖φ‖ = 1 → toEuclideanLin P φ = φ →
      ‖φ - ψ‖ ≤ 2 * (((3 : ℝ) ^ (h + 1) - 1) * Real.exp (-r / 8)) →
      IsRetainedHierarchy (roundedTreeProj ℓ a ψ Jb r) h 0 φ →
      (∀ {k : ℕ} (Φ : Fin k → EuclideanSpace ℂ (Fin M → Fin d)), Orthonormal ℂ Φ →
        (∀ j, toEuclideanLin P (Φ j) = Φ j) → (k : ℝ) ≤ (B : ℝ)) →
      HasPeriodicHierarchyTTN ℓ a ψ Jb r B := by
  intro a P h φ hφ hkeep hnear htree hcard
  have : NeZero M := ⟨by omega⟩
  have haSupp : ∀ i, a i ∈ ManyBody.supportedOperators (fun _ ↦ Fin d)
      (Finset.univ.filter fun v ↦ ManyBody.roundedPeriodicDistance i v ≤ ℓ) := fun i ↦
    ManyBody.gaussianFilteredTerm_mem_supportedOperators _ _
      (Subalgebra.sum_mem _ fun j hj ↦ ManyBody.supportedOperators_mono (fun v hv ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have htri : (ManyBody.roundedPeriodicDistance i v : ℝ) ≤
              ManyBody.roundedPeriodicDistance i j + ManyBody.roundedPeriodicDistance j v := by
            exact_mod_cast ManyBody.roundedPeriodicDistance_triangle i j v
          exact_mod_cast (by linarith only [
              (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hv).2, hj, hv, htri] :
            (ManyBody.roundedPeriodicDistance i v : ℝ) ≤ ℓ)⟩) (hsupp j))
      (ManyBody.supportedOperators_mono (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by exact_mod_cast (Finset.mem_filter.mp hv).2.trans hℓR⟩) (hsupp i))
  have haHerm : ∀ i, (a i).IsHermitian := fun i ↦ ManyBody.isHermitian_gaussianFilteredTerm _ _
    (Matrix.isHermitian_sum _ fun j _ ↦ hg j) (hg i)
  let b := roundedPeriodicOperator ℓ a; let N := ManyBody.roundedPeriodicBlockCount M ℓ
  let blk : Fin M → ℕ := ManyBody.roundedPeriodicBlock N ℓ
  let H := mkDyadicProjectionHierarchy blk (hierarchyEdge (extendFiniteEdges b))
    (fun m k ↦ (⟪ψ, toEuclideanLin (hierarchyEdge (extendFiniteEdges b) m k) ψ⟫_ℂ).re)
    (hierarchyWindowRadius (8 * (ℓ : ℝ) * Jb) r h)
    (hierarchyEdge_extendFiniteEdges_mem_supportedOperators blk b
      (roundedPeriodicOperator_mem_supportedOperators hℓ a haSupp))
    (fun _ _ ↦ isHermitian_extendFiniteEdges b (isHermitian_roundedPeriodicOperator a haHerm) _)
  have hblk : ∀ i : Fin M, H.blk i < 2 ^ h := fun i ↦
    (ManyBody.roundedPeriodicBlock_lt (ManyBody.roundedPeriodicBlockCount_pos M ℓ) i).trans_le
      (le_two_pow_finiteHierarchyDepth N)
  have hRproj : IsStarProjection P :=
    Matrix.isStarProjection_compressedWindowProjection (H.isStarProjection h 0)
      (isHermitian_extendFiniteEdges b (isHermitian_roundedPeriodicOperator a haHerm) 0) _ _
  have hRsub : H.proj h 0 * P = P := by
    change H.proj h 0 * (H.proj h 0 * _) = H.proj h 0 * _
    rw [← Matrix.mul_assoc, (H.isStarProjection h 0).isIdempotentElem.eq]
  have hTrange := range_contractClosingHierarchyTTN H h hblk hRproj hRsub
  let Tc := contractClosingHierarchyTTN H h hblk hRproj hRsub
  obtain ⟨c_root, hc_eq⟩ : φ ∈ LinearMap.range Tc.toLinearMap := hTrange ▸ ⟨φ, hkeep⟩
  let T := matrixLinearIsometry (projBasisMatrix hRproj) (projBasisMatrix_isIsometry hRproj)
  have hc_norm : ‖c_root‖ = 1 := by
    have hn := Tc.norm_map c_root; change ‖Tc.toLinearMap c_root‖ = _ at hn
    rw [hc_eq, hφ] at hn; exact hn.symm
  exact ⟨H, hblk, hRproj, hRsub, φ, c_root, rfl, rfl,
    fun m k ↦ ⟨hierarchyMergeTensor_isIsometry H m k, hierarchyBondDim_eq_and_le H m k⟩,
    hierarchyRootCapMatrix_isIsometry H h hblk hRproj hRsub, hTrange,
    projBasisDim_eq_finrank_range hRproj,
    by exact_mod_cast hcard (fun j ↦ T (EuclideanSpace.basisFun (Fin (projBasisDim hRproj)) ℂ j))
        ((EuclideanSpace.basisFun _ ℂ).orthonormal.comp_linearIsometry T) fun j ↦ by
          change toEuclideanLin P (toEuclideanLin (projBasisMatrix hRproj) _) =
            toEuclideanLin (projBasisMatrix hRproj) _
          rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_projBasisMatrix hRproj],
    hφ, hc_norm, hc_eq, hnear, htree⟩

/-- **Quantitative isometric binary TTN for a degenerate gapped periodic Hamiltonian** (under
eq. `(low)`), with root bond dimension `≤ 2 n`. Hastings, arXiv:cond-mat/0508554v3, §III. -/
theorem exists_periodicPhysicalHierarchy_isometricTTN {R J Δ : ℝ}
    (hR : 0 ≤ R) (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ c₁ η C : ℝ, 0 < c₁ ∧ 0 < η ∧ 0 ≤ C ∧
      ∀ {M d : ℕ}, 0 < M → [NeZero d] →
        ∀ (g : Fin M → Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ),
          (∀ i, (g i).IsHermitian) →
          (∀ i, g i ∈ ManyBody.supportedOperators (fun _ ↦ Fin d)
              (Finset.univ.filter fun v ↦ (ManyBody.roundedPeriodicDistance i v : ℝ) ≤ R)) →
          (∀ i, ‖g i‖ ≤ J) →
          ∀ (E₀ : ℝ), IsGapped (∑ i, g i) E₀ Δ →
          ∀ (ψ : EuclideanSpace ℂ (Fin M → Fin d)), ‖ψ‖ = 1 →
            ψ ∈ groundSpace (∑ i, g i) E₀ →
          let Jb := max J (J * C); let ℓ := physicalPeriodicProjectionRadius R M Jb η Δ
          let r := η * (ℓ : ℝ); let a := periodicPhysicalTruncatedTerm c₁ R Δ ℓ g
          (∀ i, ‖toEuclideanLin
              (a i - ((⟪ψ, toEuclideanLin (a i) ψ⟫_ℂ).re : ℂ) • 1) ψ‖ ≤
            Jb * Real.exp (-r)) →
          HasPeriodicHierarchyTTN ℓ a ψ Jb r
            (2 * Module.finrank ℂ (groundSpace (∑ i, g i) E₀)) := by
  obtain ⟨c₁, η, C, hc₁, hη, hC, hhier⟩ := exists_periodicPhysicalHierarchy hR hJ hΔ
  refine ⟨c₁, η, C, hc₁, hη, hC, ?_⟩
  intro M d hM _ g hg hsuppG hnorm E₀ hgap ψ hψ hψmem Jb ℓ r a hlow
  obtain ⟨hℓ, hℓR⟩ := physicalPeriodicProjectionRadius_spec R M Jb Δ hη
  obtain ⟨φ, hφ, hkeep, hnear, htree, hcard⟩ := hhier hM g hg hsuppG hnorm ψ hψ
    (groundSpace (∑ i, g i) E₀).starProjectionMatrix
    (Submodule.isStarProjection_starProjectionMatrix _) E₀
    (isGapped_quadratic_gap_le (Matrix.isHermitian_sum _ fun i _ ↦ hg i) hgap)
    (by rw [ManyBody.mem_groundSpace_iff.mp hψmem, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hψ]; simp) hlow
  exact hasPeriodicHierarchyTTN_of_physical hM c₁ R Δ ℓ hℓ hℓR g hg hsuppG ψ Jb r
    φ hφ hkeep hnear htree fun {k} Φ hΦ hfix ↦ by
      have hc := hcard Φ hΦ hfix; rw [Submodule.trace_starProjectionMatrix] at hc
      simpa [Nat.cast_mul] using hc

/-- **Quantitative isometric binary TTN for a unique gapped ground state** (deriving eq. `(low)`
unconditionally), with root bond dimension `≤ 2`. Hastings, arXiv:cond-mat/0508554v3, §III. -/
theorem exists_periodicPhysicalHierarchy_of_isGapped_isometricTTN {R J Δ : ℝ}
    (hR : 0 ≤ R) (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ c₁ η C : ℝ, 0 < c₁ ∧ 0 < η ∧ 0 ≤ C ∧
      ∀ {M d : ℕ}, 0 < M → [NeZero d] →
        ∀ (g : Fin M → Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ),
          (∀ i, (g i).IsHermitian) →
          (∀ i, g i ∈ ManyBody.supportedOperators (fun _ ↦ Fin d)
              (Finset.univ.filter fun v ↦ (ManyBody.roundedPeriodicDistance i v : ℝ) ≤ R)) →
          (∀ i, ‖g i‖ ≤ J) →
          ∀ (Ω : EuclideanSpace ℂ (Fin M → Fin d)) (E₀ : ℝ),
            ‖Ω‖ = 1 → IsGapped (∑ i, g i) E₀ Δ →
            groundSpace (∑ i, g i) E₀ = Submodule.span ℂ {Ω} →
            let Jb := 2 * max J (J * C); let ℓ := physicalPeriodicProjectionRadius R M Jb η Δ
            let r := η * (ℓ : ℝ); let a := periodicPhysicalTruncatedTerm c₁ R Δ ℓ g
            HasPeriodicHierarchyTTN ℓ a Ω Jb r 2 := by
  obtain ⟨c₁, η, C, hc₁, hη, hC, hhier⟩ :=
    exists_periodicPhysicalHierarchy_of_isGapped hR hJ hΔ
  refine ⟨c₁, η, C, hc₁, hη, hC, ?_⟩
  intro M d hM _ g hg hsuppG hnorm Ω E₀ hΩ hgap hspan Jb ℓ r a
  obtain ⟨hℓ, hℓR⟩ := physicalPeriodicProjectionRadius_spec R M Jb Δ hη
  obtain ⟨φ, hφ, hkeep, hnear, htree, hcard⟩ := hhier hM g hg hsuppG hnorm Ω E₀ hΩ hgap hspan
  exact hasPeriodicHierarchyTTN_of_physical hM c₁ R Δ ℓ hℓ hℓR g hg hsuppG Ω Jb r
    φ hφ hkeep hnear htree fun {k} Φ hΦ hfix ↦ by exact_mod_cast hcard Φ hΦ hfix

end PhysicalHierarchyTTN

end TNLean.MPS.AreaLaw.LocalSolution
