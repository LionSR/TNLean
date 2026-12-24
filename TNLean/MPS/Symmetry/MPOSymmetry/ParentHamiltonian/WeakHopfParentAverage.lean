/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.WeakHopfRepresentation
public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import TNLean.MPS.Operator.Boundary.BoundaryClosedness
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryProjectionAverage
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryParentCommutation
import QICLean.Algebra.Hermitian.ProjectionMatrixRange

/-!
# The weak-Hopf average of the canonical parent term

Garre-Rubio, Lootens and Molnár symmetrize the canonical parent term of an
MPS under an MPO representation of a C*-weak Hopf algebra by
\[
  E(P)=\sum\rho(\Omega_{(1)})\,P\,\rho(T(\Omega_{(2)})),
\]
where \(\rho\) is the represented coproduct, \(\Omega\) the canonical
integral, and \(T\) the linear map of arXiv:2204.05940v1. They assert that
the average of the support projection \(P\) is Hermitian, has trace
\(\operatorname{tr}(\rho(1)P)\), and is again the projection onto the MPS
support; the key identity is
\(\sum\Delta(\Omega_{(1)})\Delta(T(\Omega_{(2)}))=\Delta(1)\).

Here the average is defined from the comultiplication of the integral, with
no choice of Sweedler decomposition, at every positive chain length `n`.
The weak-Hopf data supply the ingredients of the boundary average: adjoint
closure of the boundary range and the normalized boundary family obtained from
\(\Delta(\Omega)\). For an MPS compatible with the MPO in the sense of GLM23
`eq:compatible`, with no injectivity assumption, this gives
\[
  E_n(P_n)=Q_nP_n=P_nQ_n,\qquad E_n(I)=Q_n,\qquad Q_n=\rho_n(1).
\]
So \(E_n(P_n)\) is a Hermitian projection of trace \(\operatorname{tr}(Q_nP_n)\),
and the symmetrized parent \(I-E_n(P_n)\) commutes with the MPO and is nonzero
when \(d^n>D^2\). It projects onto the MPS support, \(E_n(P_n)=P_n\), exactly
when the represented unit fixes the support. This file proves that it does for
one block injective after blocking some number of sites; then
\(E_n(I-P_n)=Q_n-P_n\) and \(I-E_n(P_n)=I-P_n\). Several blocks are treated in
`TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.WeakHopfBlockInjective`.

The unit-support step \(Q_nP_n=P_n\) uses \(Q_n=I\) only at length one,
where the physical representation is unital. The boundaries whose vectors
\(Q_m\) fixes at every positive length form a two-sided ideal of the bond
matrix algebra, since
\((I\otimes Q_m)Q_{m+1}=Q_{m+1}=(Q_m\otimes I)Q_{m+1}\) and the words of
the blocking length span all matrices; compatibility with the unit boundary
puts a nonzero element in this ideal unless the MPS vanishes.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, `eq:compatible`,
  lines 431--469; Section 5, lines 1276--1320; Appendix B, lines 2463--2466.
* Molnár et al., arXiv:2204.05940v1, Section 4 and Section 6.
-/

@[expose] public section

open scoped Matrix TensorProduct

noncomputable section

namespace MPOTensor.WeakHopfRepresentation

variable {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H] [StarRing H] [StarModule ℂ H]
variable {d D Dₐ L n : ℕ} (W : WeakHopfRepresentation H d D)

/-- The averaging map of GLM23 Appendix B on `n` sites,
\(E_n(P)=\sum\rho_n(\Omega_{(1)})\,P\,\rho_n(T(\Omega_{(2)}))\),
conjugating `NonunitalWeakHopfRepresentation.averageMatrix` to `EuclideanSpace`.
Source: arXiv:2203.12563v3, lines 2463--2466. -/
def weakHopfAverage (n : ℕ)
    (P : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin d))) :
    Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin d)) :=
  Matrix.toEuclideanLin (W.averageMatrix n (Matrix.toEuclideanLin.symm P))

/-- Any Sweedler representation of \(\Delta(\Omega)\) computes the average. -/
theorem weakHopfAverage_eq_sum {ι : Type*} (𝓡 : Coalgebra.Repr ℂ W.integral ι)
    (P : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin d))) :
    W.weakHopfAverage n P = ∑ i ∈ 𝓡.index,
      Matrix.toEuclideanLin (W.rep n (𝓡.left i)) * P *
        Matrix.toEuclideanLin (W.rep n (W.pullThrough (𝓡.right i))) := by
  rw [weakHopfAverage, W.averageMatrix_eq_sum 𝓡, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin_mul, LinearEquiv.apply_symm_apply]
  rfl

/-- The average of the identity is the represented unit,
\(E_n(I)=\rho_n(1)=Q_n\), as stated in GLM23 Appendix B. -/
theorem weakHopfAverage_one (hn : 0 < n) :
    W.weakHopfAverage n 1 = Matrix.toEuclideanLin (W.rep n 1) := by
  rw [weakHopfAverage, show Matrix.toEuclideanLin.symm (1 : Module.End ℂ
      (EuclideanSpace ℂ (Fin n → Fin d))) = 1 from
      Matrix.toEuclideanLin.injective (by simp [Matrix.toEuclideanLin]; rfl),
    W.averageMatrix_one hn]

/-- The average is additive in the averaged operator. -/
theorem weakHopfAverage_sub (P P' : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin d))) :
    W.weakHopfAverage n (P - P') = W.weakHopfAverage n P - W.weakHopfAverage n P' := by
  rw [weakHopfAverage, map_sub, W.averageMatrix_sub, map_sub, weakHopfAverage, weakHopfAverage]

/-! ### Unit support from the module structure of the boundary space -/

omit [StarRing H] [StarModule ℂ H] in
/-- One more site splits off the last physical coefficient through the
comultiplication; the mirror image of `weakHopfRep_succ_apply`. -/
theorem _root_.MPOTensor.weakHopfRep_succ_apply_last
    (φ : H →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (x : H) (σ τ : Fin (N + 1) → Fin d) :
    weakHopfRep φ (N + 1) x σ τ =
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (weakHopfCoeff φ (Fin.init σ) (Fin.init τ)).ofConv
        (dualCoefficient φ (σ (Fin.last N)) (τ (Fin.last N))).ofConv (Coalgebra.comul x)) := by
  simp only [weakHopfRep_apply, weakHopfCoeff, List.ofFn_succ', List.prod_concat]
  rfl

omit [Coalgebra ℂ H] [StarRing H] [StarModule ℂ H] in
/-- A linear combination of functionals in the second tensor factor. -/
private theorem sum_mul_mul'_map_right {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : H →ₗ[ℂ] ℂ) (g : ι → H →ₗ[ℂ] ℂ) (p : H ⊗[ℂ] H) :
    ∑ i, c i * LinearMap.mul' ℂ ℂ (TensorProduct.map f (g i) p) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map f (∑ i, c i • g i) p) := by
  induction p using TensorProduct.inductionOn with
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [Coalgebra ℂ H] [StarRing H] [StarModule ℂ H] in
/-- A linear combination of functionals in the first tensor factor. -/
private theorem sum_mul_mul'_map_left {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : H →ₗ[ℂ] ℂ) (g : ι → H →ₗ[ℂ] ℂ) (p : H ⊗[ℂ] H) :
    ∑ i, c i * LinearMap.mul' ℂ ℂ (TensorProduct.map (g i) f p) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (∑ i, c i • g i) f p) := by
  induction p using TensorProduct.inductionOn with
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The represented unit is a left unit for the coefficient functionals:
\(\sum_\tau(Q_n)_{\sigma\tau}f_{\tau\upsilon}=f_{\sigma\upsilon}\), by
multiplicativity of \(\rho_n\) at positive length. -/
private theorem sum_smul_weakHopfCoeff (hn : 0 < n) (σ υ : Fin n → Fin d) :
    ∑ τ, weakHopfRep W.phys n 1 σ τ •
        (weakHopfCoeff W.phys τ υ).ofConv =
      (weakHopfCoeff W.phys σ υ).ofConv := by
  ext y
  have hy := congrArg (fun M ↦ M σ υ) (W.rep_mul hn 1 y)
  simp only [one_mul, Matrix.mul_apply, NonunitalWeakHopfRepresentation.rep,
    weakHopfRep_apply] at hy
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, weakHopfRep_apply]
  exact hy.symm

/-- A vector fixed by \(Q_{n+1}\) restricts to a vector fixed by \(Q_n\) when
the first site is set to `j`: in the represented algebra
\((I\otimes Q_n)Q_{n+1}=Q_{n+1}\). -/
theorem rep_one_mulVec_cons (hn : 0 < n) {v : (Fin (n + 1) → Fin d) → ℂ}
    (hv : W.rep (n + 1) 1 *ᵥ v = v) (j : Fin d) :
    W.rep n 1 *ᵥ (fun σ ↦ v (Fin.cons j σ)) = fun σ ↦ v (Fin.cons j σ) := by
  have key : ∀ (σ : Fin n → Fin d) (υ : Fin (n + 1) → Fin d),
      ∑ τ, W.rep n 1 σ τ * W.rep (n + 1) 1 (Fin.cons j τ) υ =
        W.rep (n + 1) 1 (Fin.cons j σ) υ := by
    intro σ υ
    simp only [NonunitalWeakHopfRepresentation.rep, weakHopfRep_succ_apply, Fin.cons_zero,
      Fin.tail_cons]
    rw [sum_mul_mul'_map_right, W.sum_smul_weakHopfCoeff hn]
  have hv' : ∀ τ, ∑ υ, W.rep (n + 1) 1 τ υ * v υ = v τ := fun τ ↦ congrFun hv τ
  funext σ
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ τ, W.rep n 1 σ τ * v (Fin.cons j τ)
      = ∑ τ, W.rep n 1 σ τ * ∑ υ, W.rep (n + 1) 1 (Fin.cons j τ) υ * v υ := by
        simp only [hv']
    _ = ∑ υ, (∑ τ, W.rep n 1 σ τ * W.rep (n + 1) 1 (Fin.cons j τ) υ) * v υ := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = v (Fin.cons j σ) := by simp only [key, hv']

/-- A vector fixed by \(Q_{n+1}\) restricts to a vector fixed by \(Q_n\) when
the last site is set to `j`: in the represented algebra
\((Q_n\otimes I)Q_{n+1}=Q_{n+1}\). -/
theorem rep_one_mulVec_snoc (hn : 0 < n) {v : (Fin (n + 1) → Fin d) → ℂ}
    (hv : W.rep (n + 1) 1 *ᵥ v = v) (j : Fin d) :
    W.rep n 1 *ᵥ (fun σ ↦ v (Fin.snoc (α := fun _ ↦ Fin d) σ j)) =
      fun σ ↦ v (Fin.snoc (α := fun _ ↦ Fin d) σ j) := by
  have key : ∀ (σ : Fin n → Fin d) (υ : Fin (n + 1) → Fin d),
      ∑ τ, W.rep n 1 σ τ * W.rep (n + 1) 1 (Fin.snoc (α := fun _ ↦ Fin d) τ j) υ =
        W.rep (n + 1) 1 (Fin.snoc (α := fun _ ↦ Fin d) σ j) υ := by
    intro σ υ
    simp only [NonunitalWeakHopfRepresentation.rep, weakHopfRep_succ_apply_last, Fin.init_snoc,
      Fin.snoc_last]
    rw [sum_mul_mul'_map_left, W.sum_smul_weakHopfCoeff hn]
  have hv' : ∀ τ, ∑ υ, W.rep (n + 1) 1 τ υ * v υ = v τ := fun τ ↦ congrFun hv τ
  funext σ
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ τ, W.rep n 1 σ τ * v (Fin.snoc (α := fun _ ↦ Fin d) τ j)
      = ∑ τ, W.rep n 1 σ τ *
          ∑ υ, W.rep (n + 1) 1 (Fin.snoc (α := fun _ ↦ Fin d) τ j) υ * v υ := by
        simp only [hv']
    _ = ∑ υ, (∑ τ, W.rep n 1 σ τ *
          W.rep (n + 1) 1 (Fin.snoc (α := fun _ ↦ Fin d) τ j) υ) * v υ := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = v (Fin.snoc (α := fun _ ↦ Fin d) σ j) := by simp only [key, hv']

/-- Setting the first site to `j` moves the letter \(A^j\) to the right of
the boundary: \(\Gamma_{n+1}(Z)(j\sigma)=\Gamma_n(ZA^j)(\sigma)\). -/
theorem groundSpaceMap_cons (A : MPSTensor d Dₐ) (Z : Matrix (Fin Dₐ) (Fin Dₐ) ℂ)
    (j : Fin d) (σ : Fin n → Fin d) :
    MPSTensor.groundSpaceMap A (n + 1) Z (Fin.cons j σ) =
      MPSTensor.groundSpaceMap A n (Z * A j) σ := by
  simp only [MPSTensor.groundSpaceMap_apply, List.ofFn_cons, Kraus.evalWord_cons]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Setting the last site to `j` moves the letter \(A^j\) to the left of
the boundary: \(\Gamma_{n+1}(Z)(\sigma j)=\Gamma_n(A^jZ)(\sigma)\). -/
private theorem groundSpaceMap_snoc (A : MPSTensor d Dₐ) (Z : Matrix (Fin Dₐ) (Fin Dₐ) ℂ)
    (j : Fin d) (σ : Fin n → Fin d) :
    MPSTensor.groundSpaceMap A (n + 1) Z (Fin.snoc (α := fun _ ↦ Fin d) σ j) =
      MPSTensor.groundSpaceMap A n (A j * Z) σ := by
  simp only [MPSTensor.groundSpaceMap_apply, List.ofFn_succ', Fin.snoc_castSucc,
    Fin.snoc_last, List.concat_eq_append, Kraus.evalWord_append, Kraus.evalWord_cons,
    Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_assoc]

/-- The represented unit fixes every boundary vector of a compatible state
tensor that is injective after blocking: \(Q_n\psi^n_{A,X}=\psi^n_{A,X}\) at
every positive length, with \(Q_n=\rho_n(1)\).

The boundaries `Z` with \(Q_m\Gamma_m(Z)=\Gamma_m(Z)\) for all \(m>0\) form
a subspace. Because \((I\otimes Q_m)Q_{m+1}=Q_{m+1}=(Q_m\otimes I)Q_{m+1}\),
it is stable under multiplication by every letter on either side, hence,
by block injectivity, a two-sided ideal of the full matrix algebra.
Compatibility with the unit boundary and idempotence of \(Q_m\) put in it,
for each `X`, a boundary agreeing with `X` at one site, where \(Q_1=I\).
So the ideal is everything, unless every one-site vector vanishes, in which
case every boundary vector vanishes. This is the unit-support step of the
projection claim of GLM23 Appendix B, lines 2463--2466, for an MPS
compatible with the MPO as in `eq:compatible`. -/
theorem rep_one_mulVec_mpvWithBoundary {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hInj : Kraus.IsNBlkInjective A L)
    (X : Matrix (Fin Dₐ) (Fin Dₐ) ℂ) (hn : 0 < n) :
    W.rep n 1 *ᵥ MPSTensor.mpvWithBoundary A X =
      (MPSTensor.mpvWithBoundary A X : (Fin n → Fin d) → ℂ) := by
  let F : Submodule ℂ (Matrix (Fin Dₐ) (Fin Dₐ) ℂ) :=
    { carrier := {Z | ∀ m, 0 < m →
        W.rep m 1 *ᵥ MPSTensor.groundSpaceMap A m Z = MPSTensor.groundSpaceMap A m Z}
      add_mem' := fun {Z Z'} hZ hZ' m hm ↦ by
        rw [map_add, Matrix.mulVec_add, hZ m hm, hZ' m hm]
      zero_mem' := fun m _ ↦ by rw [map_zero, Matrix.mulVec_zero]
      smul_mem' := fun c Z hZ m hm ↦ by
        rw [map_smul, Matrix.mulVec_smul, hZ m hm] }
  have hright : ∀ Z ∈ F, ∀ j, Z * A j ∈ F := by
    intro Z hZ j m hm
    have := W.rep_one_mulVec_cons hm (hZ (m + 1) m.succ_pos) j
    simpa only [groundSpaceMap_cons] using this
  have hleft : ∀ Z ∈ F, ∀ j, A j * Z ∈ F := by
    intro Z hZ j m hm
    have := W.rep_one_mulVec_snoc hm (hZ (m + 1) m.succ_pos) j
    simpa only [groundSpaceMap_snoc] using this
  have hwordR : ∀ (w : List (Fin d)) (Z : Matrix (Fin Dₐ) (Fin Dₐ) ℂ), Z ∈ F →
      Z * Kraus.evalWord A w ∈ F := by
    intro w
    induction w with
    | nil => intro Z hZ; rwa [Kraus.evalWord_nil, Matrix.mul_one]
    | cons i w ih =>
      intro Z hZ
      rw [Kraus.evalWord_cons, ← Matrix.mul_assoc]
      exact ih _ (hright Z hZ i)
  have hwordL : ∀ (w : List (Fin d)) (Z : Matrix (Fin Dₐ) (Fin Dₐ) ℂ), Z ∈ F →
      Kraus.evalWord A w * Z ∈ F := by
    intro w
    induction w with
    | nil => intro Z hZ; rwa [Kraus.evalWord_nil, Matrix.one_mul]
    | cons i w ih =>
      intro Z hZ
      rw [Kraus.evalWord_cons, Matrix.mul_assoc]
      exact hleft _ (ih Z hZ) i
  have hspan : ∀ M : Matrix (Fin Dₐ) (Fin Dₐ) ℂ, M ∈ Submodule.span ℂ
      (Set.range fun σ : Fin L → Fin d ↦ Kraus.evalWord A (List.ofFn σ)) := by
    intro M
    rw [hInj.span_eq_top]
    exact Submodule.mem_top
  have hmul : ∀ M N Z : Matrix (Fin Dₐ) (Fin Dₐ) ℂ, Z ∈ F → M * Z * N ∈ F := by
    intro M N Z hZ
    have hMZ : M * Z ∈ F := by
      induction hspan M using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨σ, rfl⟩ := hx
        exact hwordL _ Z hZ
      | zero => rw [Matrix.zero_mul]; exact F.zero_mem
      | add x y _ _ hx hy => rw [Matrix.add_mul]; exact F.add_mem hx hy
      | smul c x _ hx => rw [Matrix.smul_mul]; exact F.smul_mem c hx
    induction hspan N using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, rfl⟩ := hx
      exact hwordR _ _ hMZ
    | zero => rw [Matrix.mul_zero]; exact F.zero_mem
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact F.add_mem hx hy
    | smul c x _ hx => rw [Matrix.mul_smul]; exact F.smul_mem c hx
  have hcompat : ∀ Y, ∃ Z ∈ F,
      MPSTensor.groundSpaceMap A 1 Z = MPSTensor.groundSpaceMap A 1 Y := by
    intro Y
    obtain ⟨Z, hZ⟩ := h (W.boundary 1) Y
    simp only [NonunitalWeakHopfRepresentation.mpoWithBoundary_boundary,
      MPSTensor.mpvWithBoundary_eq_groundSpaceMap] at hZ
    refine ⟨Z, fun m hm ↦ ?_, ?_⟩
    · rw [← hZ m hm, Matrix.mulVec_mulVec, ← W.rep_mul hm, one_mul]
    · rw [← hZ 1 Nat.one_pos, W.rep_one_length_one, Matrix.one_mulVec]
  rw [MPSTensor.mpvWithBoundary_eq_groundSpaceMap]
  suffices hX : X ∈ F from hX n hn
  by_cases hF : ∃ Z ∈ F, Z ≠ 0
  · obtain ⟨Z, hZ, hZ0⟩ := hF
    obtain ⟨c, e, hce⟩ : ∃ c e, Z c e ≠ 0 := by
      by_contra hc
      exact hZ0 (Matrix.ext fun c e ↦ not_not.mp fun hce ↦ hc ⟨c, e, hce⟩)
    rw [Matrix.matrix_eq_sum_single X]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    have hab : Matrix.single a b (X a b) =
        Matrix.single a c (X a b / Z c e) * Z * Matrix.single e b 1 := by
      rw [Matrix.single_mul_mul_single, mul_one, div_mul_cancel₀ _ hce]
    rw [hab]
    exact hmul _ _ _ hZ
  · replace hF : ∀ Z ∈ F, Z = 0 := fun Z hZ ↦ not_not.mp fun hZ0 ↦ hF ⟨Z, hZ, hZ0⟩
    have h1 : ∀ Y, MPSTensor.groundSpaceMap A 1 Y = 0 := by
      intro Y
      obtain ⟨Z, hZ, hZY⟩ := hcompat Y
      rw [← hZY, hF Z hZ, map_zero]
    have hall : ∀ (m : ℕ) (Y : Matrix (Fin Dₐ) (Fin Dₐ) ℂ),
        MPSTensor.groundSpaceMap A (m + 1) Y = 0 := by
      intro m
      induction m with
      | zero => exact h1
      | succ m ih =>
        intro Y
        funext τ
        rw [← Fin.cons_self_tail τ, groundSpaceMap_cons, ih]
        rfl
    intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hall, Matrix.mulVec_zero]


/-- The represented unit fixes the MPS support, \(Q_nP_n=P_n\), for a
compatible state tensor injective after blocking. -/
theorem toEuclideanLin_rep_one_comp_starProjection {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hInj : Kraus.IsNBlkInjective A L) (hn : 0 < n) :
    Matrix.toEuclideanLin (W.rep n 1) ∘ₗ
        ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection.toLinearMap =
      ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection.toLinearMap := by
  apply LinearMap.ext
  intro ψ
  apply (WithLp.linearEquiv 2 ℂ (MPSTensor.NSiteSpace (Fin d) n)).injective
  change W.rep n 1 *ᵥ
      ((WithLp.linearEquiv 2 ℂ (MPSTensor.NSiteSpace (Fin d) n))
        (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection ψ)) =
      (WithLp.linearEquiv 2 ℂ (MPSTensor.NSiteSpace (Fin d) n))
        (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection ψ)
  obtain ⟨X, hX⟩ := (MPSTensor.mem_map_groundSpace_iff A n _).mp
    (Submodule.starProjection_apply_mem ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) ψ)
  rw [← hX]
  simpa only [MPSTensor.mpvWithBoundary_eq_groundSpaceMap] using
    W.rep_one_mulVec_mpvWithBoundary h hInj X hn

/-- The support projection commutes with every represented element. -/
private theorem commute_starProjection_rep {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hn : 0 < n) (x : H) :
    Commute (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) (Matrix.toEuclideanLin (W.rep n x)) := by
  have hc := h.map_groundSpace_starProjection_commute_mpoWithBoundary hn
    (fun Z ↦ let ⟨Z', hZ'⟩ := W.exists_conjTranspose_mpoWithBoundary_eq Z; ⟨Z', hZ' n⟩)
    (W.boundary x)
  rwa [NonunitalWeakHopfRepresentation.mpoWithBoundary_boundary] at hc

/-- The weak-Hopf average of the support projection of a compatible MPS is
\(E_n(P_n)=Q_nP_n\) at every positive length, for every state tensor: no
injectivity is assumed. Since \(Q_n\) and \(P_n\) commute, this is the
projection onto the vectors of the MPS support fixed by the represented unit.
Source: GLM23 Appendix B, lines 2463--2466. -/
theorem weakHopfAverage_starProjection_eq_rep_one_mul {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hn : 0 < n) :
    W.weakHopfAverage n (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) = Matrix.toEuclideanLin (W.rep n 1) *
            (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) := by
  let 𝓡 := Coalgebra.Repr.arbitrary ℂ W.integral
  rw [← W.weakHopfAverage_one hn, W.weakHopfAverage_eq_sum 𝓡, W.weakHopfAverage_eq_sum 𝓡,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_one, mul_assoc, (W.commute_starProjection_rep h hn _).eq, ← mul_assoc]

/-- The weak-Hopf average fixes the MPS support projection,
\(E_n(P_n)=P_n\), exactly when the represented unit fixes every boundary
vector of the MPS. Source: GLM23 Appendix B, lines 2463--2466. -/
theorem weakHopfAverage_starProjection_eq_self_iff {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hn : 0 < n) :
    W.weakHopfAverage n (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) =
            (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) ↔
      ∀ X : Matrix (Fin Dₐ) (Fin Dₐ) ℂ, W.rep n 1 *ᵥ MPSTensor.mpvWithBoundary A X =
        (MPSTensor.mpvWithBoundary A X : (Fin n → Fin d) → ℂ) := by
  rw [W.weakHopfAverage_starProjection_eq_rep_one_mul h hn]
  simp only [MPSTensor.mpvWithBoundary_eq_groundSpaceMap]
  constructor
  · intro hQ X
    let v : EuclideanSpace ℂ (Fin n → Fin d) :=
      (WithLp.linearEquiv 2 ℂ _).symm (MPSTensor.groundSpaceMap A n X)
    have hv : ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection v = v :=
      Submodule.starProjection_eq_self_iff.mpr
        ((MPSTensor.mem_map_groundSpace_iff A n _).mpr ⟨X, rfl⟩)
    have hQv : Matrix.toEuclideanLin (W.rep n 1)
        (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection v) =
            ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection v :=
      LinearMap.congr_fun hQ v
    rw [hv] at hQv
    exact congrArg (WithLp.linearEquiv 2 ℂ (MPSTensor.NSiteSpace (Fin d) n)) hQv
  · intro hQ
    refine LinearMap.ext fun ψ ↦
      (WithLp.linearEquiv 2 ℂ (MPSTensor.NSiteSpace (Fin d) n)).injective ?_
    obtain ⟨X, hX⟩ := (MPSTensor.mem_map_groundSpace_iff A n _).mp
      (Submodule.starProjection_apply_mem ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) ψ)
    change W.rep n 1 *ᵥ WithLp.linearEquiv 2 ℂ (MPSTensor.NSiteSpace (Fin d) n)
        (Submodule.starProjection _ ψ) =
      WithLp.linearEquiv 2 ℂ (MPSTensor.NSiteSpace (Fin d) n) (Submodule.starProjection _ ψ)
    rw [← hX]
    exact hQ X

/-- The weak-Hopf average fixes the MPS support projection of a compatible
MPS injective after blocking: \(E_n(P_n)=P_n\) at every positive length.
This is the projection claim of GLM23 Appendix B, lines 2463--2466, for one
injective block; several blocks are treated in
`TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.WeakHopfBlockInjective`. -/
theorem weakHopfAverage_starProjection {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hInj : Kraus.IsNBlkInjective A L) (hn : 0 < n) :
    W.weakHopfAverage n (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) =
            (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) :=
  (W.weakHopfAverage_starProjection_eq_self_iff h hn).mpr
    fun X ↦ W.rep_one_mulVec_mpvWithBoundary h hInj X hn

/-- The averaged support projection is a Hermitian projection and has trace
\(\operatorname{tr}(Q_nP_n)\), as asserted in GLM23 Appendix B,
lines 2463--2466, for every compatible state tensor. -/
theorem isSymmetricProjection_weakHopfAverage_starProjection {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hn : 0 < n) :
    (W.weakHopfAverage n (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap)).IsSymmetricProjection ∧
      LinearMap.trace ℂ _ (W.weakHopfAverage n
          (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap)) =
        LinearMap.trace ℂ _ (Matrix.toEuclideanLin (W.rep n 1) ∘ₗ
            (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap)) := by
  rw [W.weakHopfAverage_starProjection_eq_rep_one_mul h hn]
  have hQ : (Matrix.toEuclideanLin (W.rep n 1)).IsSymmetricProjection :=
    ⟨by
      rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toEuclideanLin_mul,
        W.rep_one_mul_self hn],
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (W.rep_one_isHermitian n)⟩
  have hP := Submodule.isSymmetricProjection_starProjection
      ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap)
  have hc := (W.commute_starProjection_rep h hn 1).symm
  exact ⟨⟨hQ.isIdempotentElem.mul_of_commute hc hP.isIdempotentElem,
    hQ.isSymmetric.mul_of_commute hP.isSymmetric hc⟩, rfl⟩

/-! ### The averages for the matrix of the canonical parent -/

/-- The literal average of the canonical parent term is
\(E_n(I-P_n)=Q_n-P_n\), which may vanish. Source: arXiv:2203.12563v3,
lines 2463--2466; the distinction from the ambient complement is recorded
in `docs/paper-gaps/glm23_wha_parent_completion.tex`. -/
theorem weakHopfAverage_toEuclideanLin_toMatrix'_parentInteraction {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hInj : Kraus.IsNBlkInjective A L) (hn : 0 < n) :
    W.weakHopfAverage n
        (Matrix.toEuclideanLin (LinearMap.toMatrix' (MPSTensor.parentInteraction A n))) =
      Matrix.toEuclideanLin (W.rep n 1) -
        ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection.toLinearMap := by
  rw [MPSTensor.toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal']
  change W.weakHopfAverage n
      (1 - ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection.toLinearMap) = _
  rw [W.weakHopfAverage_sub, W.weakHopfAverage_one hn,
    W.weakHopfAverage_starProjection h hInj hn]

/-- The ambient complement of the averaged support is the canonical parent
term: \(I-E_n(P_n)=I-P_n\). This is the parent term chosen in GLM23
Appendix B, lines 2463--2466. -/
theorem one_sub_weakHopfAverage_starProjection_eq_toEuclideanLin_toMatrix'_parentInteraction
    {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hInj : Kraus.IsNBlkInjective A L) (hn : 0 < n) :
    1 - W.weakHopfAverage n ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap =
      Matrix.toEuclideanLin (LinearMap.toMatrix' (MPSTensor.parentInteraction A n)) := by
  rw [W.weakHopfAverage_starProjection h hInj hn,
    MPSTensor.toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal']
  rfl

/-- The symmetrized parent term \(I-E_n(P_n)\) is nonzero when
\(d^n>D^2\), the nonvanishing claim of GLM23 Appendix B, lines 2453--2466,
for the ambient complement and for every compatible state tensor. -/
theorem one_sub_weakHopfAverage_starProjection_ne_zero {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hn : 0 < n) (hDim : d ^ n > Dₐ ^ 2) :
    1 - W.weakHopfAverage n (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) ≠ 0 := by
  rw [W.weakHopfAverage_starProjection_eq_rep_one_mul h hn, sub_ne_zero]
  intro h1
  have hP : (1 : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin d))) =
      (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap) := by
    conv_rhs => rw [← one_mul (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap), h1, mul_assoc,
      (Submodule.isSymmetricProjection_starProjection
          ((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap)).isIdempotentElem.eq,
      ← h1]
  refine MPSTensor.toMatrix'_parentInteraction_ne_zero A n (by simpa using hDim)
    (Matrix.toEuclideanLin.injective ?_)
  rw [MPSTensor.toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
    map_zero]
  exact sub_eq_zero.mpr hP

/-- The symmetrized parent term commutes with every boundary operator of the
representation, at every positive length and for every compatible state tensor.
Source: GLM23, Section 5, lines 1276--1320. -/
theorem commute_one_sub_weakHopfAverage_mpoWithBoundary {A : MPSTensor d Dₐ}
    (h : IsBoundaryCompatible W.tensor A) (hn : 0 < n)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Commute (1 - W.weakHopfAverage n (((MPSTensor.groundSpace A n).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.toLinearMap))
      (Matrix.toEuclideanLin (mpoWithBoundary W.tensor X n)) := by
  have : FiniteDimensional ℂ H :=
    have : Module.Finite ℂ (Module.Dual ℂ H) :=
      Module.Finite.of_injective
        (W.virt.toLinearMap ∘ₗ (WithConv.linearEquiv ℂ (H →ₗ[ℂ] ℂ)).symm.toLinearMap)
        (W.virt_injective.comp (WithConv.linearEquiv ℂ (H →ₗ[ℂ] ℂ)).symm.injective)
    Module.finite_dual_iff ℂ |>.mp this
  obtain ⟨x, hx⟩ := exists_weakHopfRep_eq_mpoWithBoundary W.phys W.virt X
  rw [show mpoWithBoundary W.tensor X n = W.rep n x from hx n,
    W.weakHopfAverage_starProjection_eq_rep_one_mul h hn]
  refine (Commute.one_left _).sub_left (Commute.mul_left ?_ (W.commute_starProjection_rep h hn x))
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← Matrix.toEuclideanLin_mul, ← Matrix.toEuclideanLin_mul, ← W.rep_mul hn, ← W.rep_mul hn,
    one_mul, mul_one]

end MPOTensor.WeakHopfRepresentation
