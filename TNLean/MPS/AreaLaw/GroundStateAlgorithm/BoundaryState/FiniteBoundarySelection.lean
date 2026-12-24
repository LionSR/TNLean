/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.GluingCoordinates
public import TNLean.MPS.AreaLaw.ViableSet.LeftColumns
public import QICLean.Analysis.Projection.MatrixStarProjection
public import QICLean.Algebra.Matrix.MatrixRankBaseChange
public import QICLean.Algebra.Hermitian.PositiveSemidefiniteNormalization
public import QICLean.Algebra.Hermitian.OrthogonalProjection
public import QICLean.Analysis.Isometry.IsometricDomainExtension
public import QICLean.Analysis.TraceNorm.RectangularTraceNormContraction
public import QICLean.Channel.Gluing.BoundaryDensitySelection
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import QICLean.Channel.Schmidt.Rank
public import QICLean.Analysis.Norm.MatrixL2Contraction
public import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
public import QICLean.Channel.Gluing.BoundaryGluing
public import QICLean.Channel.Gluing.CompressedBoundary

/-!
# A finite family of minimizing boundary states

For every feasible point in a prescribed finite boundary set, choose a density matrix that
globally minimizes the left energy and a unit eigenvector for its largest eigenvalue. The
left columns of these vectors form the named finite family `boundaryMinimizerFamily`,
contained in the prescribed left span. The choices use only that span, the left
Hamiltonian, the bond dimension and the boundary set; no ground vector or physical
extension of the right bond is supplied.

This is an auxiliary construction for Landau, Vazirani and Vidick, arXiv:1307.5143v1,
`References/1307.5143/algo53.tex`, equation `eq:conv`, lines 472–476, the column extraction,
lines 477–478, and Claim `c:2`, lines 520–527. Only feasible boundary points are retained.
The construction concerns a fixed actual bond dimension and asserts neither viability nor
the source's quantitative AKLV bound. It asserts no matrix product state bond budget; the
positive-budget convention of `IsLeftOpenMPS` remains in that definition.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ManyBody (interval_mono)

namespace TNLean.MPS.AreaLaw

variable {L q k : ℕ}

/-- The support projector in the boundary-state minimization has rank at most the number of
retained left vectors times the actual bond dimension. Thus the density matrix in LVV13,
`algo53.tex`, equation `eq:conv`, lines 472--476, is supported on a space of dimension at most
`|S| m`, independently of the exponentially large ambient left Hilbert space. -/
theorem rank_boundarySupportProjection_le (S : Finset (LeftBlockVector L q k)) (m : ℕ) :
    let P := reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k)))
    (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).rank ≤ S.card * m := by
  classical
  intro P
  rw [Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_fin]
  exact Nat.mul_le_mul_right m (by
    simpa only [P, Matrix.rank_reindex] using rank_spanProjection_le_card S)

/-- The support constraint in the boundary-state minimization admits isometric coordinates
of dimension at most the number of retained left vectors times the actual bond dimension.
This is the coordinate reduction implicit in LVV13, `algo53.tex`, equation `eq:conv`, lines
472--476. -/
theorem exists_boundarySupportCoordinates (S : Finset (LeftBlockVector L q k)) (m : ℕ) :
    let P := reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k)))
    let Q := P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    ∃ (n : ℕ) (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ),
      n ≤ S.card * m ∧ Zᴴ * Z = 1 ∧ Z * Zᴴ = Q := by
  classical
  intro P Q
  have hP : IsStarProjection P := Matrix.isStarProjection_reindex _ _
    (isStarProjection_spanProjection (S : Set (LeftBlockVector L q k)))
  have hQ : IsStarProjection Q := by
    constructor
    · change Q * Q = Q
      simp only [Q, ← Matrix.mul_kronecker_mul, hP.isIdempotentElem.eq,
        IsIdempotentElem.one.eq]
    · change (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ = P ⊗ₖ 1
      rw [Matrix.conjTranspose_kronecker, show Pᴴ = P from hP.isSelfAdjoint,
        Matrix.conjTranspose_one]
  obtain ⟨n, Z, hZiso, hZrange⟩ := hQ.exists_matrix_range_isometry
  refine ⟨n, Z, ?_, hZiso, hZrange⟩
  calc
    n = (1 : Matrix (Fin n) (Fin n) ℂ).rank := by simp
    _ = (Zᴴ * Z).rank := congrArg Matrix.rank hZiso.symm
    _ ≤ Z.rank := Matrix.rank_mul_le_right _ _
    _ = (Z * Zᴴ).rank := (Matrix.rank_self_mul_conjTranspose Z).symm
    _ = Q.rank := congrArg Matrix.rank hZrange
    _ ≤ S.card * m := rank_boundarySupportProjection_le S m

/-- Every column of a support isometry has a structured description using one scalar for
each retained left vector and bond coordinate.  After joining the two left regions, each
bond slice is an explicit linear combination of `S`.  Thus the variable part of this
description has `n * m * |S|` complex coefficients, rather than one coefficient for every
ambient left configuration.

This is the coordinate structure implicit in LVV13, `algo53.tex`, equation `eq:conv`,
lines 472--476. -/
theorem exists_boundarySupportCoordinateCoefficients
    (S : Finset (LeftBlockVector L q k)) (m : ℕ) {n : ℕ}
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (hZ : Zᴴ * Z = 1)
    (hZZ : Z * Zᴴ = reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) :
    ∃ c : Fin n → Fin m → S → ℂ, ∀ j a,
      ∑ s : S, c j a s • s.val =
        WithLp.toLp 2 (fun x ↦
          gluingLeftCoordinates L q k m (WithLp.toLp 2 (Z.col j)) (x, a)) := by
  classical
  let Q := reindex
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)
  have hQZ : Q * Z = Z := by
    have hQ : Q = Z * Zᴴ := by simpa only [Q] using hZZ.symm
    rw [hQ, Matrix.mul_assoc, hZ, Matrix.mul_one]
  have hslice : ∀ j a, WithLp.toLp 2 (fun x ↦
      gluingLeftCoordinates L q k m (WithLp.toLp 2 (Z.col j)) (x, a)) ∈
        Submodule.span ℂ (S : Set (LeftBlockVector L q k)) := by
    intro j a
    let u := WithLp.toLp 2 (Z.col j)
    have hcolfix : Q *ᵥ WithLp.ofLp u = WithLp.ofLp u := by
      change Q *ᵥ Z.col j = Z.col j
      rw [← Matrix.col_mul_eq_mulVec_col, hQZ]
    have hfix := (gluingLeftCoordinates_spanProjection_eq_iff
      (S : Set (LeftBlockVector L q k)) u).mp (by simpa only [Q] using hcolfix)
    have hM := congrArg schmidtCoeffMatrix hfix
    rw [schmidtCoeffMatrix_kronecker_one_mulVec] at hM
    have hcol := congrArg (fun M ↦ M.col a) hM
    rw [Matrix.col_mul_eq_mulVec_col] at hcol
    change WithLp.toLp 2 (fun x ↦
      gluingLeftCoordinates L q k m u (x, a)) ∈
        Submodule.span ℂ (S : Set (LeftBlockVector L q k))
    apply (Submodule.starProjection_eq_self_iff).mp
    rw [← toLp_spanProjection_mulVec]
    have hslicecol : (fun x ↦ gluingLeftCoordinates L q k m u (x, a)) =
        (schmidtCoeffMatrix (WithLp.ofLp (gluingLeftCoordinates L q k m u))).col a := rfl
    rw [hslicecol, hcol]
  choose c hc using fun j a ↦ (Submodule.mem_span_finset').mp (hslice j a)
  exact ⟨c, hc⟩

/-- Number of complex coefficients in the structured support-coordinate description:
one coefficient for each compressed column, bond coordinate, and retained vector. -/
def boundarySupportCoordinateCoefficientCount (S : Finset (LeftBlockVector L q k))
    (m n : ℕ) : ℕ :=
  n * m * S.card

/-- Because the compressed dimension is at most `|S| m`, the structured coefficient
count is at most `(|S| m)²`, independently of the ambient left Hilbert-space dimension. -/
theorem boundarySupportCoordinateCoefficientCount_le_sq
    (S : Finset (LeftBlockVector L q k)) (m n : ℕ) (hn : n ≤ S.card * m) :
    boundarySupportCoordinateCoefficientCount S m n ≤ (S.card * m) ^ 2 := by
  unfold boundarySupportCoordinateCoefficientCount
  calc
    n * m * S.card ≤ (S.card * m) * m * S.card := by gcongr
    _ = (S.card * m) ^ 2 := by ring

/-- Every matrix satisfying the support constraint in the boundary-state minimization has
rank at most the number of retained left vectors times the actual bond dimension.  In
particular, this applies to every feasible density matrix in LVV13, `algo53.tex`, equation
`eq:conv`, lines 472--476. -/
theorem rank_boundarySupportedMatrix_le (S : Finset (LeftBlockVector L q k)) (m : ℕ)
    (ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
    (hρ : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ) :
    ρ.rank ≤ S.card * m := by
  let P := reindex
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (spanProjection (S : Set (LeftBlockVector L q k)))
  calc
    ρ.rank = ((P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ).rank := congrArg Matrix.rank hρ.symm
    _ ≤ (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ S.card * m := rank_boundarySupportProjection_le S m

/-- Every positive-semidefinite matrix satisfying the boundary support constraint is the
isometric expansion of a positive-semidefinite matrix of dimension at most `|S| m`.  This
places the density variable of LVV13, `algo53.tex`, equation `eq:conv`, lines 472--476, in
polynomially many coordinates once the viable-family size and bond dimension are polynomial. -/
theorem exists_boundarySupportedDensityCompression
    (S : Finset (LeftBlockVector L q k)) (m : ℕ)
    (ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
    (hρpsd : ρ.PosSemidef)
    (hρ : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ) :
    let P := reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k)))
    let Q := P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    ∃ (n : ℕ) (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
      (τ : Matrix (Fin n) (Fin n) ℂ),
      n ≤ S.card * m ∧ Zᴴ * Z = 1 ∧ Z * Zᴴ = Q ∧ τ.PosSemidef ∧
      ρ = Z * τ * Zᴴ := by
  classical
  intro P Q
  obtain ⟨n, Z, hn, hZiso, hZrange⟩ := exists_boundarySupportCoordinates S m
  have hZrangeQ : Z * Zᴴ = Q := by simpa only [P, Q] using hZrange
  have hρQ : Q * ρ = ρ := by simpa only [P, Q] using hρ
  let τ := Zᴴ * ρ * Z
  have hτpsd : τ.PosSemidef := hρpsd.conjTranspose_mul_mul_same Z
  have hρright : ρ * Q = ρ := by
    have h := congrArg Matrix.conjTranspose hρQ
    simpa only [Matrix.conjTranspose_mul, hρpsd.isHermitian.eq,
      show Qᴴ = Q by rw [← hZrangeQ, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]] using h
  refine ⟨n, Z, τ, hn, hZiso, hZrangeQ, hτpsd, ?_⟩
  calc
    ρ = Q * ρ * Q := by rw [hρQ, hρright]
    _ = (Z * Zᴴ) * ρ * (Z * Zᴴ) := by rw [hZrangeQ]
    _ = Z * τ * Zᴴ := by simp only [τ, Matrix.mul_assoc]

/-- A trace-one supported density has a compression of strictly positive order.  Its
compressed matrix is again a trace-one density, and its order is at most `|S| m`. -/
theorem exists_boundarySupportedDensityCompression_of_trace_eq_one
    (S : Finset (LeftBlockVector L q k)) (m : ℕ)
    (ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
    (hρpsd : ρ.PosSemidef) (hρtrace : ρ.trace = 1)
    (hρ : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ) :
    let P := reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k)))
    let Q := P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    ∃ (n : ℕ) (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
      (τ : Matrix (Fin n) (Fin n) ℂ),
      0 < n ∧ n ≤ S.card * m ∧ Zᴴ * Z = 1 ∧ Z * Zᴴ = Q ∧
      τ.PosSemidef ∧ τ.trace = 1 ∧ ρ = Z * τ * Zᴴ := by
  classical
  intro P Q
  obtain ⟨n, Z, τ, hn, hZ, hZZ, hτ, hρexpand⟩ :=
    exists_boundarySupportedDensityCompression S m ρ hρpsd hρ
  have hτtrace : τ.trace = 1 :=
    (isometricDensityExpansion_trace_and_energy Z hZ ρ τ hρexpand 0).1.trans hρtrace
  have hnpos : 0 < n := by
    by_contra hnpos
    have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnpos
    subst n
    simp at hτtrace
  exact ⟨n, Z, τ, hnpos, hn, hZ, by simpa only [P, Q] using hZZ,
    hτ, hτtrace, hρexpand⟩

/-- A normalized vector in the retained boundary support has a rank-one density in
strictly positive compressed coordinates of order at most `|S| m`. -/
theorem exists_boundarySupportedVectorDensityCompression
    (S : Finset (LeftBlockVector L q k)) (m : ℕ)
    (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ)
    (hxnorm : ‖WithLp.toLp 2 x‖ = 1)
    (hx : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x = x) :
    let P := reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k)))
    let Q := P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    ∃ (n : ℕ) (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
      (τ : Matrix (Fin n) (Fin n) ℂ),
      0 < n ∧ n ≤ S.card * m ∧ Zᴴ * Z = 1 ∧ Z * Zᴴ = Q ∧
      τ.PosSemidef ∧ τ.trace = 1 ∧ vecMulVec x (star x) = Z * τ * Zᴴ := by
  classical
  intro P Q
  let ρ := vecMulVec x (star x)
  have hρpsd : ρ.PosSemidef := posSemidef_vecMulVec_self_star x
  have hρtrace : ρ.trace = 1 := by
    change (vecMulVec (WithLp.ofLp (WithLp.toLp 2 x))
      (star (WithLp.ofLp (WithLp.toLp 2 x)))).trace = 1
    rw [trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hxnorm]
    norm_num
  have hρsupport : Q * ρ = ρ := by
    dsimp only [Q, ρ]
    rw [mul_vecMulVec, hx]
  obtain ⟨n, Z, τ, hnpos, hn, hZ, hZZ, hτ, hτtrace, hρexpand⟩ :=
    exists_boundarySupportedDensityCompression_of_trace_eq_one
      S m ρ hρpsd hρtrace (by simpa only [P, Q] using hρsupport)
  exact ⟨n, Z, τ, hnpos, hn, hZ, by simpa only [P, Q] using hZZ,
    hτ, hτtrace, by simpa only [ρ] using hρexpand⟩

/-- A normalized supported eigenvector of a boundary density can be found in at most
`|S| m` coordinates. Its ambient vector is recovered by the same isometry that expands the
compressed density. This is the finite-dimensional spectral problem underlying the column
extraction in LVV13, `algo53.tex`, lines 477--478. -/
theorem exists_boundarySupportedDensity_eigenvector_coordinates
    (S : Finset (LeftBlockVector L q k)) (m : ℕ)
    (ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
    (hρpsd : ρ.PosSemidef)
    (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) (μ : ℂ)
    (hu : ‖u‖ = 1)
    (hρ : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ)
    (husupp : (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k))) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u = WithLp.ofLp u)
    (heigen : ρ *ᵥ WithLp.ofLp u = μ • WithLp.ofLp u) :
    let P := reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection (S : Set (LeftBlockVector L q k)))
    let Q := P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    ∃ (n : ℕ) (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
      (τ : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)),
      n ≤ S.card * m ∧ Zᴴ * Z = 1 ∧ Z * Zᴴ = Q ∧ τ.PosSemidef ∧
      ρ = Z * τ * Zᴴ ∧ ‖v‖ = 1 ∧
      WithLp.toLp 2 (Z *ᵥ WithLp.ofLp v) = u ∧
      τ *ᵥ WithLp.ofLp v = μ • WithLp.ofLp v := by
  classical
  intro P Q
  obtain ⟨n, Z, τ, hn, hZ, hZZ, hτ, hρexpand⟩ :=
    exists_boundarySupportedDensityCompression S m ρ hρpsd hρ
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Zᴴ *ᵥ WithLp.ofLp u)
  have hcoords := isometricDensityExpansion_eigenvector_coordinates
    Z hZ ρ τ hρexpand u μ (by simpa only [Q, hZZ] using husupp) heigen
  refine ⟨n, Z, τ, v, hn, hZ, ?_, hτ, hρexpand, ?_, ?_, ?_⟩
  · simpa only [P, Q] using hZZ
  · exact (hcoords.1.trans hu)
  · exact hcoords.2.1
  · exact hcoords.2.2

/-- The feasible densities at the boundary point `X`: density matrices on the left block
and a bond of dimension `m`, supported on the span of `S`, whose boundary contraction is
within trace-norm distance `η` of `X`. LVV13, `algo53.tex`, equation `eq:conv`,
lines 472–476. -/
def feasibleBoundaryDensities (S : Set (LeftBlockVector L q k)) (m : ℕ) (η : ℝ)
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :
    Set (Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ ∧
    traceNorm (partialTraceFirst ρ - X) ≤ η}

/-- The feasible points of a finite boundary set: those with a feasible density.
LVV13, `algo53.tex`, lines 476–478. -/
noncomputable def feasibleBoundaryPoints (S : Set (LeftBlockVector L q k)) (m : ℕ) (η : ℝ)
    (N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)) :
    Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :=
  open Classical in N.filter fun X ↦ (feasibleBoundaryDensities S m η X).Nonempty

theorem mem_feasibleBoundaryPoints {S : Set (LeftBlockVector L q k)} {m : ℕ} {η : ℝ}
    {N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)}
    {X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ} :
    X ∈ feasibleBoundaryPoints S m η N ↔
      X ∈ N ∧ (feasibleBoundaryDensities S m η X).Nonempty := by
  classical
  exact Finset.mem_filter

open Classical in
/-- A chosen feasible density of least left energy at the boundary point `X`, and `0`
at an infeasible point. LVV13, `algo53.tex`, equation `eq:conv`, lines 472–476. -/
noncomputable def boundaryMinimizer (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ) (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :
    Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ :=
  if hX : (feasibleBoundaryDensities S m η X).Nonempty then
    Classical.choose (exists_boundary_density_minimizer_max_eigenvector
      (a := CutLeft L q k) (s := CutSite L q k) (b := Fin m) _ HL X η hX)
  else 0

open Classical in
/-- A chosen unit eigenvector of the largest eigenvalue of the chosen minimizer at `X`,
and `0` at an infeasible point. LVV13, `algo53.tex`, lines 477–478. -/
noncomputable def boundaryLeadingVector (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ) (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :
    EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m) :=
  if hX : (feasibleBoundaryDensities S m η X).Nonempty then
    Classical.choose (Classical.choose_spec (exists_boundary_density_minimizer_max_eigenvector
      (a := CutLeft L q k) (s := CutSite L q k) (b := Fin m) _ HL X η hX))
  else 0

open Classical in
/-- The largest eigenvalue of the chosen minimizer at `X`, and `0` at an infeasible point. -/
noncomputable def boundaryLeadingValue (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ) (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) : ℝ :=
  if hX : (feasibleBoundaryDensities S m η X).Nonempty then
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (exists_boundary_density_minimizer_max_eigenvector
        (a := CutLeft L q k) (s := CutSite L q k) (b := Fin m) _ HL X η hX)))
  else 0

/-- At a feasible boundary point, the chosen minimizer is feasible and minimizes the left
energy over the feasible densities, and the chosen leading vector is a unit eigenvector of
its largest eigenvalue, which is positive, fixed by the span projection. LVV13,
`algo53.tex`, equation `eq:conv` and Lemma `l:leading`, lines 472–505. -/
theorem boundaryMinimizer_spec (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ) {X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hX : (feasibleBoundaryDensities S m η X).Nonempty) :
    let P := reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection S)
    let σ := boundaryMinimizer S HL m η X
    let u := boundaryLeadingVector S HL m η X
    let μ := boundaryLeadingValue S HL m η X
    σ.PosSemidef ∧ σ.trace = 1 ∧ (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * σ = σ ∧
      traceNorm (partialTraceFirst σ - X) ≤ η ∧
      (∀ ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
          ((CutLeft L q k × CutSite L q k) × Fin m) ℂ,
        ρ.PosSemidef → ρ.trace = 1 → (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ →
        traceNorm (partialTraceFirst ρ - X) ≤ η →
        (σ * (HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re ≤
          (ρ * (HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) ∧
      ‖u‖ = 1 ∧ 0 < μ ∧ σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u ∧
      (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u = WithLp.ofLp u ∧
      ∀ (ν : ℝ) (w : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)),
        w ≠ 0 → σ *ᵥ WithLp.ofLp w = (ν : ℂ) • WithLp.ofLp w → ν ≤ μ := by
  intro P σ u μ
  simp only [σ, u, μ, boundaryMinimizer, boundaryLeadingVector, boundaryLeadingValue, hX,
    ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_boundary_density_minimizer_max_eigenvector
      (a := CutLeft L q k) (s := CutSite L q k) (b := Fin m) P HL X η hX)))

/-- **A solution of the size-trimming convex program** at the boundary point `X`: a feasible
density `σ` of least left energy among the feasible densities, a unit eigenvector `u` of its
largest eigenvalue `μ > 0`, fixed by the span projection. Every solver returning such data
is admissible; the chosen `boundaryMinimizer` is one. LVV13, `algo53.tex`, equation
`eq:conv` and lines 477--478. -/
def IsBoundaryProgramSolution (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ) (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)
    (σ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
      ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
    (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) (μ : ℝ) : Prop :=
  let P := reindex
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (spanProjection S)
  σ.PosSemidef ∧ σ.trace = 1 ∧ (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * σ = σ ∧
    traceNorm (partialTraceFirst σ - X) ≤ η ∧
    (∀ ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
        ((CutLeft L q k × CutSite L q k) × Fin m) ℂ,
      ρ.PosSemidef → ρ.trace = 1 → (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ →
      traceNorm (partialTraceFirst ρ - X) ≤ η →
      (σ * (HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re ≤
        (ρ * (HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) ∧
    ‖u‖ = 1 ∧ 0 < μ ∧ σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u ∧
    (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u = WithLp.ofLp u ∧
    ∀ (ν : ℝ) (w : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)),
      w ≠ 0 → σ *ᵥ WithLp.ofLp w = (ν : ℂ) • WithLp.ofLp w → ν ≤ μ

/-- The chosen minimizer, leading vector and leading value form a solution at every feasible
point. -/
theorem isBoundaryProgramSolution_boundaryMinimizer (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ) {X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ}
    (hX : (feasibleBoundaryDensities S m η X).Nonempty) :
    IsBoundaryProgramSolution S HL m η X (boundaryMinimizer S HL m η X)
      (boundaryLeadingVector S HL m η X) (boundaryLeadingValue S HL m η X) :=
  boundaryMinimizer_spec S HL m η hX

/-- **An admissible leading-vector assignment**: at every feasible boundary point it returns
the leading vector of some solution of the convex program. This is what a solver of the
program must satisfy for the algorithm to be correct. -/
def IsAdmissibleLeadingVector (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ)
    (sol : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) : Prop :=
  ∀ X, (feasibleBoundaryDensities S m η X).Nonempty →
    ∃ σ μ, IsBoundaryProgramSolution S HL m η X σ (sol X) μ

theorem isAdmissibleLeadingVector_boundaryLeadingVector (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ) :
    IsAdmissibleLeadingVector S HL m η (boundaryLeadingVector S HL m η) :=
  fun _ hX ↦ ⟨_, _, isBoundaryProgramSolution_boundaryMinimizer S HL m η hX⟩

/-- **The family of left columns of a leading-vector assignment** at the feasible points of
the boundary set `N`. LVV13, `algo53.tex`, equation `eq:conv`, lines 472–478, and Claim
`c:2`, lines 520–527. -/
noncomputable def boundaryFamily (S : Set (LeftBlockVector L q k)) (m : ℕ) (η : ℝ)
    (N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ))
    (sol : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) :
    Finset (LeftBlockVector L q k) :=
  leftColumns (feasibleBoundaryPoints S m η N) (fun X ↦ gluingLeftCoordinates L q k m (sol X))

/-- The family has at most `m |N|` members. LVV13, `algo53.tex`, Claim `c:2`, line 525. -/
theorem card_boundaryFamily_le (S : Set (LeftBlockVector L q k)) (m : ℕ) (η : ℝ)
    (N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ))
    (sol : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) :
    (boundaryFamily S m η N sol).card ≤ m * N.card := by
  classical
  calc
    _ ≤ (feasibleBoundaryPoints S m η N).card * m := card_leftColumns_le _ _
    _ ≤ N.card * m := Nat.mul_le_mul_right m (Finset.card_filter_le _ _)
    _ = m * N.card := Nat.mul_comm _ _

/-- The family of an admissible assignment lies in the span of `S`. LVV13, `algo53.tex`,
Claim `c:2`, line 526. -/
theorem boundaryFamily_subset_span (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ)
    (N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ))
    {sol : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ →
      EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)}
    (hsol : IsAdmissibleLeadingVector S HL m η sol) :
    (boundaryFamily S m η N sol : Set (LeftBlockVector L q k)) ⊆ Submodule.span ℂ S :=
  leftColumns_subset_span S _ _ fun X hX ↦ by
    obtain ⟨σ, μ, hsolX⟩ := hsol X (mem_feasibleBoundaryPoints.mp hX).2
    exact (gluingLeftCoordinates_spanProjection_eq_iff S _).mp hsolX.2.2.2.2.2.2.2.2.1

/-- **The family of minimizing boundary states.** The left columns, in the gluing
coordinates, of the chosen leading vectors at the feasible points of the boundary set `N`.
The choices use only `S`, `H_L`, `m`, `η` and `N`. LVV13, `algo53.tex`, equation `eq:conv`,
lines 472–478, and Claim `c:2`, lines 520–527. -/
noncomputable def boundaryMinimizerFamily (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ)
    (N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)) :
    Finset (LeftBlockVector L q k) :=
  boundaryFamily S m η N (boundaryLeadingVector S HL m η)

/-- The family has at most `m |N|` members. LVV13, `algo53.tex`, Claim `c:2`, line 525. -/
theorem card_boundaryMinimizerFamily_le (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ)
    (N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)) :
    (boundaryMinimizerFamily S HL m η N).card ≤ m * N.card :=
  card_boundaryFamily_le S m η N _

/-- The family lies in the span of `S`. LVV13, `algo53.tex`, Claim `c:2`, line 526. -/
theorem boundaryMinimizerFamily_subset_span (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ)
    (N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ)) :
    (boundaryMinimizerFamily S HL m η N : Set (LeftBlockVector L q k)) ⊆
      Submodule.span ℂ S :=
  boundaryFamily_subset_span S HL m η N (isAdmissibleLeadingVector_boundaryLeadingVector S HL m η)

/-- Every column selected from a unit leading vector has norm at most one.
Source: LVV13, `algo53.tex`, column extraction, lines 477–478. -/
theorem norm_le_one_of_mem_boundaryMinimizerFamily
    (S : Set (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ)
    (N : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ))
    {v : LeftBlockVector L q k} (hv : v ∈ boundaryMinimizerFamily S HL m η N) :
    ‖v‖ ≤ 1 := by
  classical
  obtain ⟨⟨X, a⟩, hXa, rfl⟩ := Finset.mem_image.mp hv
  have hX := (mem_feasibleBoundaryPoints.mp (Finset.mem_product.mp hXa).1).2
  have hunit := (boundaryMinimizer_spec S HL m η hX).2.2.2.2.2.1
  exact (norm_euclidean_prod_slice_le
    (gluingLeftCoordinates L q k m (boundaryLeadingVector S HL m η X)) a).trans_eq
      (((gluingLeftCoordinates L q k m).norm_map _).trans hunit)

end TNLean.MPS.AreaLaw
