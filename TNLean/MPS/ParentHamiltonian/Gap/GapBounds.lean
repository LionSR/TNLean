/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CoordinateBlocks
public import TNLean.Algebra.PositiveVector
public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Linear conditions for a prescribed ground projection

The eigenvalue equation and the gap inequality are affine in the
Hamiltonian, energy and gap for a fixed projection. Thus they survive
averaging over symmetries and pinching into invariant coordinate blocks.
For a rank-one projection we identify them with the usual spectral
condition and uniqueness of the ground vector.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H K P : Matrix ι ι ℂ} {E F δ γ : ℝ}

/-- Spectral bounds with a prescribed projection `P`. The two conditions
are useful algebraically also for a zero projection or zero gap. -/
structure GapBounds (H P : Matrix ι ι ℂ) (E δ : ℝ) : Prop where
  eigen : H * P = E • P
  lower : E • (1 : Matrix ι ι ℂ) + δ • (1 - P) ≤ H

namespace GapBounds

theorem shift (h : GapBounds H P E δ) (c : ℝ) :
    GapBounds (H + c • 1) P (E + c) δ where
  eigen := by rw [add_mul, Matrix.smul_mul, Matrix.one_mul, h.eigen, add_smul]
  lower := by rw [add_smul, add_right_comm]; exact add_le_add_left h.lower _

theorem add (h : GapBounds H P E δ) (h' : GapBounds K P F γ) :
    GapBounds (H + K) P (E + F) (δ + γ) where
  eigen := by rw [add_mul, h.eigen, h'.eigen, add_smul]
  lower := by
    rw [add_smul, add_smul, add_add_add_comm]
    exact add_le_add h.lower h'.lower

theorem smul (h : GapBounds H P E δ) {c : ℝ} (hc : 0 ≤ c) :
    GapBounds (c • H) P (c * E) (c * δ) where
  eigen := by rw [Matrix.smul_mul, h.eigen, smul_smul]
  lower := by
    rw [mul_smul, mul_smul, ← smul_add]
    exact smul_le_smul_of_nonneg_left h.lower hc

/-- Averaging Hamiltonians with the same projection keeps the common bounds. -/
theorem average {α : Type*} [Fintype α] [Nonempty α] {A : α → Matrix ι ι ℂ}
    (h : ∀ x, GapBounds (A x) P E δ) :
    GapBounds ((Fintype.card α : ℝ)⁻¹ • ∑ x, A x) P E δ := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have he (M : Matrix ι ι ℂ) : (Fintype.card α : ℝ)⁻¹ • ∑ _ : α, M = M := by
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc]
  constructor
  · rw [Matrix.smul_mul, Finset.sum_mul]
    simp only [(h _).eigen, he]
  · exact (he _).symm.trans_le (smul_le_smul_of_nonneg_left
      (sum_le_sum fun i _ ↦ (h i).lower) (by positivity))

/-- Simultaneous change of configuration labels on the Hamiltonian
and the prescribed ground projection. -/
theorem submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (h : GapBounds H P E δ)
    (e : κ ≃ ι) : GapBounds (H.submatrix e e) (P.submatrix e e) E δ where
  eigen := by rw [submatrix_mul_equiv, h.eigen, submatrix_smul]; rfl
  lower := by
    have ht := Matrix.submatrix_mono e h.lower
    simpa only [submatrix_add, submatrix_smul, submatrix_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, Matrix.submatrix_one e e.injective] using ht

/-- Conjugating by a basis permutation preserving the projection. -/
theorem submatrix (h : GapBounds H P E δ) (e : Equiv.Perm ι)
    (hp : P.submatrix e e = P) : GapBounds (H.submatrix e e) P E δ := by
  simpa only [hp] using h.submatrix_equiv e

/-- Discarding couplings between coordinate blocks preserves the same
gap whenever the ground projection is block diagonal. -/
theorem pinch {κ : Type*} [DecidableEq κ] (h : GapBounds H P E δ) (g : ι → κ)
    (hp : ∀ i j, g i ≠ g j → P i j = 0) : GapBounds (coordinateBlockPinch g H) P E δ where
  eigen := by
    rw [← coordinateBlockPinch_mul g _ hp, h.eigen, coordinateBlockPinch_smul,
      coordinateBlockPinch_eq_self g hp]
  lower := by
    have ht := coordinateBlockPinch_mono g h.lower
    simpa only [coordinateBlockPinch_add, coordinateBlockPinch_smul, coordinateBlockPinch_one,
      coordinateBlockPinch_sub, coordinateBlockPinch_eq_self g hp] using ht

/-- A larger Hamiltonian with the same action on the range of `P`
inherits the prescribed lower bound. -/
theorem of_le (h : GapBounds H P E δ) (hle : H ≤ K) (hk : K * P = E • P) :
    GapBounds K P E δ := ⟨hk, h.lower.trans hle⟩

end GapBounds

/-- **Rank-one spectral criterion.** At positive gap, the two matrix
conditions with a unit vector are equivalent to Hermiticity, the
spectral gap and a ground space equal to the specified line. -/
theorem gapBounds_vecMulVec_iff {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hδ : 0 < δ) :
    GapBounds H (vecMulVec ψ.ofLp (star ψ.ofLp)) E δ ↔
      H.IsHermitian ∧ IsGapped H E δ ∧ groundSpace H E = Submodule.span ℂ {ψ} := by
  have hi : ∃ i, ψ i ≠ 0 := by
    by_contra! hn
    have hz : ψ = 0 := by ext; apply hn
    simp [hz] at hψ
  obtain ⟨i, hi⟩ := hi
  let P := vecMulVec ψ.ofLp (star ψ.ofLp)
  have he : H * P = E • P ↔ ψ ∈ groundSpace H E := by
    unfold P
    rw [Matrix.mul_vecMulVec, mem_groundSpace_iff_mulVec, Complex.coe_smul, ← smul_vecMulVec]
    refine ⟨fun hm ↦ ?_, fun hv ↦ by rw [hv]⟩
    funext j
    exact mul_right_cancel₀ (star_ne_zero.mpr hi) (congrArg
      (fun M : Matrix ι ι ℂ ↦ M j i) hm)
  have hh (A : Matrix ι ι ℂ) : toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ = toEuclideanLin A ψ := by
    rw [← coe_toEuclideanCLM_eq_toEuclideanLin]
    rfl
  have hs := isGapped_and_groundSpace_eq_span_iff (H := H) (E₀ := E) hδ ψ
  rw [and_iff_right hψ, and_iff_right hψ, hh, ← mem_groundSpace_iff,
    Complex.coe_smul E (1 : Matrix ι ι ℂ), Complex.coe_smul δ, sub_sub,
    ← Matrix.le_iff] at hs
  rw [← hs, ← he]
  exact ⟨fun h ↦ ⟨h.eigen, h.lower⟩, fun h ↦ ⟨h.1, h.2⟩⟩


/-- **Rank-one comparison in a coordinate sector.** If a unit
eigenvector is supported in a sector where that energy is simple,
the gap there gives the sharp lower bound on that compression. The
couplings between the other sectors are immaterial. -/
theorem gapBounds_subtype_of_finrank_one {ψ : EuclideanSpace ℂ ι}
    (p : ι → Prop) [DecidablePred p] (hH : H.IsHermitian)
    (hψ : ‖ψ‖ = 1) (hp : ∀ i, ¬ p i → ψ i = 0) (he : ψ ∈ groundSpace H E)
    (hδ : 0 < δ) (hg : IsGapped (H.submatrix (Subtype.val : Subtype p → ι) Subtype.val) E δ)
    (hr : Module.finrank ℂ
      (groundSpace (H.submatrix (Subtype.val : Subtype p → ι) Subtype.val) E) = 1) :
    GapBounds (H.submatrix (Subtype.val : Subtype p → ι) Subtype.val)
      ((vecMulVec ψ.ofLp (star ψ.ofLp)).submatrix Subtype.val Subtype.val) E δ := by
  let v : EuclideanSpace ℂ (Subtype p) := WithLp.toLp 2 fun i ↦ ψ i
  have hn : ‖v‖ = 1 := by
    have h : ‖v‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Fintype.sum_subtype_add_sum_subtype p, eq_comm, add_eq_left]
      exact sum_eq_zero fun i _ ↦ by simp [hp i i.property]
    nlinarith [norm_nonneg v]
  have hv : v ∈ groundSpace (H.submatrix (Subtype.val : Subtype p → ι) Subtype.val) E := by
    rw [mem_groundSpace_iff_mulVec] at he ⊢
    funext i
    refine Eq.trans ?_ (congrFun he i.val)
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      ← Fintype.sum_subtype_add_sum_subtype p, eq_comm]
    refine add_eq_left.mpr ?_
    exact sum_eq_zero fun j _ ↦ by simp [hp j j.property]
  have hv' : v ≠ 0 := by intro h; simp [h] at hn
  refine (gapBounds_vecMulVec_iff hn hδ).mpr ⟨hH.submatrix _, hg, ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    (by rw [finrank_span_singleton hv', hr])).symm

end ManyBody
