/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Product.ProductVector
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Tensor powers of a faithful representation contain every representation

Let `U` be a unitary representation of a finite group on a space of dimension at least two, such
that no `U g` with `g ≠ 1` is a multiple of the identity. Then every finite-dimensional
representation `W` of the group is a subrepresentation of `U^{⊗ N}` for all large `N`
(`TNLean.exists_injective_intertwiner_tensorPower`). For a faithful `U` whose character is
nonnegative, in particular for a faithful representation `V ⊗ V̄`, the condition on `U` holds
(`TNLean.exists_injective_intertwiner_tensorPower_of_trace_nonneg`).

Source: arXiv:1010.3732, Section "Definition with restricted symmetry representations",
lines 1826–1843. The source argues with characters. The proof here averages a product vector: for
`ψ` that is an eigenvector of no `U g`, `g ≠ 1`, the overlaps `⟨ψ, U g ψ⟩ ^ M` tend to zero.

**Scope restriction (finite groups):** the source also asserts this for compact Lie groups, with a
reference. The dimension of `U` is assumed to be at least two, because the assertion fails for the
trivial group and a one-dimensional `U`. See
`docs/paper-gaps/spc11_faithful_power_finite_group.tex`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder Topology
open Matrix Filter

namespace TNLean

variable {G ι κ : Type*} [Group G] [Finite G] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

omit [Group G] [Finite G] [Fintype κ] [DecidableEq κ] in
/-- A finite family of matrices, none of them a multiple of the identity, has a common nonzero
vector that is an eigenvector of none of them. -/
private theorem exists_forall_mulVec_ne_smul [Nonempty ι] {S : Type*} [Finite S]
    (A : S → Matrix ι ι ℂ) (hA : ∀ s, ∀ c : ℂ, A s ≠ c • 1) :
    ∃ ψ : ι → ℂ, ψ ≠ 0 ∧ ∀ s, ∀ c : ℂ, A s *ᵥ ψ ≠ c • ψ := by
  let p : Option (Σ s, Module.End.Eigenvalues (A s).mulVecLin) → Submodule ℂ (ι → ℂ)
    | none => ⊥
    | some x => Module.End.eigenspace (A x.1).mulVecLin x.2.val
  have hne : (⋃ x, (p x : Set (ι → ℂ))) ≠ Set.univ := fun hcov ↦ by
    obtain ⟨x, hx⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
    match x, hx with
    | none, hx => exact bot_ne_top hx
    | some ⟨s, c⟩, hx =>
      refine hA s c.val (toLin'.injective (LinearMap.ext fun v ↦ ?_))
      have hv : v ∈ Module.End.eigenspace (A s).mulVecLin c.val := by
        rw [show Module.End.eigenspace (A s).mulVecLin c.val = ⊤ from hx]; trivial
      change A s *ᵥ v = (c.val • (1 : Matrix ι ι ℂ)) *ᵥ v
      rw [smul_mulVec, one_mulVec]
      exact Module.End.mem_eigenspace_iff.mp hv
  obtain ⟨ψ, hψ⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at hψ
  have h0 : ψ ≠ 0 := fun h ↦ hψ none (by rw [h]; exact Submodule.zero_mem _)
  refine ⟨ψ, h0, fun s c h ↦ ?_⟩
  have hmem : ψ ∈ Module.End.eigenspace (A s).mulVecLin c :=
    Module.End.mem_eigenspace_iff.mpr h
  exact hψ (some ⟨s, c, Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, h0⟩⟩) hmem

omit [Finite G] [Fintype κ] [DecidableEq κ] in
/-- For a unit vector that is not an eigenvector of the unitary `u`, the overlap `⟨ψ, u ψ⟩` has
modulus less than one. -/
private theorem norm_overlap_lt_one (u : unitaryGroup ι ℂ) {ψ : ι → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (h : ∀ c : ℂ, (u : Matrix ι ι ℂ) *ᵥ ψ ≠ c • ψ) :
    ‖star ψ ⬝ᵥ ((u : Matrix ι ι ℂ) *ᵥ ψ)‖ < 1 := by
  have hnorm {φ : ι → ℂ} (hφ : star φ ⬝ᵥ φ = 1) : ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖ = 1 := by
    have h1 : (‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖ ^ 2 : ℂ) = 1 := by
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (WithLp.toLp 2 φ : EuclideanSpace ℂ ι)).symm.trans ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact hφ
    have h2 : ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have hu : star ((u : Matrix ι ι ℂ) *ᵥ ψ) ⬝ᵥ ((u : Matrix ι ι ℂ) *ᵥ ψ) = 1 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp u.property, one_mulVec, hψ]
  have hx := hnorm hψ
  have hy := hnorm hu
  set x : EuclideanSpace ℂ ι := WithLp.toLp 2 ψ
  set y : EuclideanSpace ℂ ι := WithLp.toLp 2 ((u : Matrix ι ι ℂ) *ᵥ ψ)
  have hin : star ψ ⬝ᵥ ((u : Matrix ι ι ℂ) *ᵥ ψ) = inner ℂ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hle : ‖inner ℂ x y‖ ≤ 1 := by simpa [hx, hy] using norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hin]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  obtain ⟨c, -, hc⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) hx0 hy0).mp (by rw [heq, hx, hy, mul_one])
  exact h c (congrArg WithLp.ofLp hc)

/-- **Tensor powers contain every representation.** Let `U` be a unitary representation of a
finite group on a space of dimension at least two such that `U g` is a multiple of the identity
only for `g = 1`. For every representation `W` and all large `N` there is an injective linear map
`J` with `U(g)^{⊗ N} J = J W(g)`. Source: arXiv:1010.3732, lines 1832–1843. -/
theorem exists_injective_intertwiner_tensorPower (U : G →* unitaryGroup ι ℂ)
    (hU : ∀ g, g ≠ 1 → ∀ c : ℂ, (U g : Matrix ι ι ℂ) ≠ c • 1) (hι : 1 < Fintype.card ι)
    (W : G →* Matrix κ κ ℂ) :
    ∃ N₀, ∀ N ≥ N₀, ∃ J : Matrix (Fin N → ι) κ ℂ, Function.Injective J.mulVec ∧
      ∀ g, piKronecker (fun _ : Fin N ↦ (U g : Matrix ι ι ℂ)) * J = J * W g := by
  classical
  have := Fintype.ofFinite G
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  -- A unit vector with overlaps less than one.
  obtain ⟨ψ, hψ1, hψ⟩ : ∃ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
      ∀ g, g ≠ 1 → ‖star ψ ⬝ᵥ ((U g : Matrix ι ι ℂ) *ᵥ ψ)‖ < 1 := by
    obtain ⟨φ, hφ0, hφ⟩ := exists_forall_mulVec_ne_smul
      (fun g : {g : G // g ≠ 1} ↦ (U g.val : Matrix ι ι ℂ)) fun g ↦ hU g.val g.property
    have hpos : 0 < ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖ :=
      norm_pos_iff.mpr fun h ↦ hφ0 (congrArg WithLp.ofLp h)
    set r := ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖ with hr
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hφφ : star φ ⬝ᵥ φ = (r : ℂ) ^ 2 := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 φ : EuclideanSpace ℂ ι)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
      exact this
    have h1 : star ((r : ℂ)⁻¹ • φ) ⬝ᵥ ((r : ℂ)⁻¹ • φ) = 1 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, hφφ]
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      field_simp
    refine ⟨(r : ℂ)⁻¹ • φ, h1, fun g hg ↦ norm_overlap_lt_one (U g) h1 fun c hc ↦ ?_⟩
    rw [mulVec_smul, smul_comm c] at hc
    exact hφ ⟨g, hg⟩ c (smul_right_injective _ (inv_ne_zero hr0) hc)
  -- Distinct basis configurations for the indices of `W`.
  obtain ⟨s, ⟨a⟩⟩ : ∃ s : ℕ, Nonempty (κ ↪ (Fin s → ι)) := by
    refine ⟨Fintype.card κ, Function.Embedding.nonempty_of_card_le ?_⟩
    rw [Fintype.card_fun, Fintype.card_fin]
    exact (Nat.lt_pow_self hι).le
  let c (g : G) : ℂ := star ψ ⬝ᵥ ((U g : Matrix ι ι ℂ) *ᵥ ψ)
  let P (g : G) : Matrix κ κ ℂ := of fun i j ↦ ∏ k, (U g : Matrix ι ι ℂ) (a i k) (a j k)
  let F (M : ℕ) : Matrix κ κ ℂ := ∑ g, c g ^ M • (P g * W g⁻¹)
  have hP1 : P 1 = 1 := by
    ext i j
    have h1 : ((U 1 : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1 := by rw [map_one]; rfl
    simp only [P, h1, of_apply, Matrix.one_apply, Fintype.prod_boole, ← funext_iff,
      a.injective.eq_iff]
  have hF : Tendsto F atTop (𝓝 1) := by
    have hlim : ∑ g, (if g = 1 then (1 : ℂ) else 0) • (P g * W g⁻¹) = 1 := by
      simp [ite_smul, hP1]
    rw [← hlim]
    refine tendsto_finsetSum _ fun g _ ↦ Tendsto.smul_const ?_ _
    by_cases hg : g = 1
    · subst hg
      have h1 : ((U 1 : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1 := by rw [map_one]; rfl
      have hc : c 1 = 1 := by simp only [c, h1, one_mulVec, hψ1]
      rw [ite_eq_left rfl]
      exact (tendsto_const_nhds (x := (1 : ℂ))).congr fun M ↦ by rw [hc, one_pow]
    · simpa [hg] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hψ g hg)
  have hdet : ∀ᶠ M in atTop, (F M).det ≠ 0 := by
    have h1 : Tendsto (fun M ↦ (F M).det) atTop (𝓝 1) := by
      have := ((continuous_id.matrix_det).tendsto (1 : Matrix κ κ ℂ)).comp hF
      rwa [id, det_one] at this
    exact h1.eventually_ne one_ne_zero
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hdet
  refine ⟨s + M₀, fun N hN ↦ ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = s + M := ⟨N - s, by omega⟩
  let f (i : κ) : Fin (s + M) → ι → ℂ := Fin.append (fun k ↦ Pi.single (a i k) 1) fun _ ↦ ψ
  let X : Matrix (Fin (s + M) → ι) κ ℂ := of fun σ i ↦ QuantumCircuit.productVector (f i) σ
  let T (g : G) := piKronecker (fun _ : Fin (s + M) ↦ (U g : Matrix ι ι ℂ))
  have hTmul (g h : G) : T g * T h = T (g * h) := by
    simp only [T, piKronecker_mul, map_mul, Submonoid.coe_mul]
  have hXTX (g : G) : Xᴴ * (T g * X) = c g ^ M • P g := by
    ext i j
    have hentry : (Xᴴ * (T g * X)) i j = star (QuantumCircuit.productVector (f i)) ⬝ᵥ
        (T g *ᵥ QuantumCircuit.productVector (f j)) := rfl
    rw [hentry, QuantumCircuit.piKronecker_mulVec_productVector,
      QuantumCircuit.star_productVector_dotProduct, Fin.prod_univ_add]
    simp only [f, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, P, of_apply, c]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one]
    rfl
  let J := ∑ g, T g * X * W g⁻¹
  have hXJ : Xᴴ * J = F M := by
    simp only [J, F, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Matrix.mul_assoc, hXTX, smul_mul_assoc]
  refine ⟨J, fun v w hvw ↦ ?_, fun h ↦ ?_⟩
  · have hinj : Function.Injective (F M).mulVec :=
      mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hM₀ M (by omega))))
    refine hinj ?_
    rw [← hXJ, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (Xᴴ *ᵥ ·) hvw
  · change T h * J = J * W h
    simp only [J, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    rw [Equiv.coe_mulLeft, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTmul,
      Matrix.mul_assoc (_ * X), ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

/-- **Faithful representations with nonnegative character.** If a faithful unitary representation
`U` of a finite group on a space of dimension at least two has a nonnegative character, every
representation of the group is contained in `U^{⊗ N}` for all large `N`. The character of
`V ⊗ V̄` is `|tr V|²`, so this covers the symmetries of matrix product states in isometric form.
Source: arXiv:1010.3732, lines 1826–1843. -/
theorem exists_injective_intertwiner_tensorPower_of_trace_nonneg (U : G →* unitaryGroup ι ℂ)
    (hinj : Function.Injective U) (htr : ∀ g, 0 ≤ (U g : Matrix ι ι ℂ).trace)
    (hι : 1 < Fintype.card ι) (W : G →* Matrix κ κ ℂ) :
    ∃ N₀, ∀ N ≥ N₀, ∃ J : Matrix (Fin N → ι) κ ℂ, Function.Injective J.mulVec ∧
      ∀ g, piKronecker (fun _ : Fin N ↦ (U g : Matrix ι ι ℂ)) * J = J * W g := by
  refine exists_injective_intertwiner_tensorPower U (fun g hg c hc ↦ hg ?_) hι W
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have h1 : star c * c = 1 := by
    have := congrFun₂ (mem_unitaryGroup_iff'.mp (U g).property) (Classical.arbitrary ι)
      (Classical.arbitrary ι)
    rw [hc] at this
    simpa [mul_comm] using this
  have h2 := htr g
  rw [hc, trace_smul, trace_one, smul_eq_mul, Complex.le_def] at h2
  have him : c.im = 0 := by
    have := h2.2
    simp only [Complex.zero_im, Complex.mul_im, Complex.natCast_im, Complex.natCast_re, mul_zero,
      zero_add] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hcard.ne'
  have hre : 0 ≤ c.re := by
    have := h2.1
    simp only [Complex.zero_re, Complex.mul_re, Complex.natCast_im, Complex.natCast_re, mul_zero,
      sub_zero] at this
    exact nonneg_of_mul_nonneg_left this hcard
  have hc1 : c = 1 := by
    have h3 := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, him, mul_zero,
      sub_zero, Complex.one_re] at h3
    exact Complex.ext (by simp; nlinarith) him
  exact hinj (Subtype.ext (by rw [hc, hc1, one_smul, map_one]; rfl))

end TNLean
