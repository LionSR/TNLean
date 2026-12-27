/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.BlockComparison
public import TNLean.PEPS.Examples.HiddenSpin.EdgeResampling
public import TNLean.PEPS.ParentHamiltonian.Gap.DiagonalFluctuations

/-!
# Local moves of an arbitrary exact parent

Between matched configurations a term supported in S can only change edges
with both ends in S. We use the variational resampling bound to control
these transitions without assumptions on their signs or on frustration freeness.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.PEPS.HiddenSpin

variable {V α : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q d : ℕ} [Fintype α]
  (L : (v : V) → (IncidentEdge G v → Fin q) ≃ Fin d)
  (w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ)

/-- Internal edges, in the ambient edge index set. -/
def internal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Edge G) :=
  Finset.univ.filter fun e ↦ e.val.1 ∈ S ∧ e.val.2 ∈ S

theorem card_internal_le (S : Finset V) : (internal G S).card ≤ S.card ^ 2 := by
  rw [sq, ← Finset.card_product]
  exact Finset.card_le_card_of_injOn Subtype.val (fun e h ↦
    Finset.mem_product.mpr (Finset.mem_filter.mp h).2) Subtype.val_injective.injOn

variable {w} [Nonempty α] (hw : ∀ v t a, 0 < w v t a)
  {κ : ℝ} (hκ : 1 ≤ κ)
  (hcond : ∀ v t s, (∑ a, w v t a) ≤ κ * ∑ a, w v s a)

include hw hcond hκ in
/-- A bound on the squared condition numbers gives a size-independent comparison
of weights inside any fixed-size region. -/
theorem edgeWeight_le_of_fiber {k : ℕ} (S : Finset V) (hk : S.card ≤ k)
    (t : Edge G → Fin q) (s : Edge G → Fin q) (hs : s ∈ fiber (internal G S) t) :
    edgeWeight w t ≤ κ ^ k * edgeWeight w s := by
  let W (v : V) (z : Edge G → Fin q) := ∑ a, w v (fun e ↦ z e.val) a
  have hp (v z) : 0 ≤ W v z := Finset.sum_nonneg fun a _ ↦ (hw _ _ _).le
  have he (v : V) : W v t ≤ (if v ∈ S then κ else 1) * W v s := by
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv]
      exact hcond _ _ _
    · have hf : (fun e : IncidentEdge G v ↦ t e.val) = fun e ↦ s e.val := by
        funext e
        refine (mem_fiber _).mp hs e.val fun h ↦ hv ?_
        obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp h).2
        exact e.property.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)
      simp [W, hv, hf]
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ ↦ hp v t) (fun v _ ↦ he v)).trans ?_
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ hk) (edgeWeight_pos hw s).le

variable {ι : Type*} [Fintype ι] {S : ι → Finset V}
  (Φ : Interaction (fun _ : V ↦ Fin d) S) {E δ : ℝ}
  (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ)
  (hline : groundSpace Φ.hamiltonian E =
    Submodule.span ℂ {WithLp.toLp 2 (stateCoeff (tensor L w))})

omit [Nonempty α] in
include hw hH hgap hline in
private lemma gap_mul_le_moves_real (f : (Edge G → Fin q) → ℝ)
    (hf : (∑ t, edgeWeight w t * f t) = 0) :
    2 * (δ * ∑ t, edgeWeight w t * f t ^ 2) ≤ ∑ i, ‖Φ.term i‖ *
      ∑ t, ∑ s ∈ fiber (internal G (S i)) t, edgeWeight w t * (f t - f s) ^ 2 := by
  classical
  let ψ := WithLp.toLp 2 (stateCoeff (tensor L w))
  let F (σ : V → Fin d) := f (readEdges L σ)
  let R (i : ι) (σ τ : V → Fin d) : ℝ := if τ ∈ Set.range (matched L) ∧
      readEdges L τ ∈ fiber (internal G (S i)) (readEdges L σ) then 1 else 0
  have hr (i σ τ) : 0 ≤ R i σ τ := by unfold R; split <;> norm_num
  have hs (σ) (h : ψ σ ≠ 0) : matched L (readEdges L σ) = σ :=
    matched_readEdges L fun e ↦ by
      by_contra he
      exact h (stateCoeff_eq_zero_of_mismatch L w he)
  have hmin (i σ τ) (hx : ψ σ ≠ 0) (hy : ψ τ ≠ 0)
      (he : ∀ v ∉ S i, σ v = τ v) : 1 ≤ R i σ τ := by
    apply le_of_eq
    symm
    refine ite_eq_left ⟨⟨_, hs τ hy⟩, (mem_fiber _).mpr fun e h ↦ ?_⟩
    apply eq_of_exterior L (R := S i)
    · rwa [hs σ hx, hs τ hy]
    · exact fun h' ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have hψ : ψ ∈ groundSpace Φ.hamiltonian E := hline ▸ Submodule.mem_span_singleton_self _
  have ho : toEuclideanLin (diagonal fun σ ↦ (F σ : ℂ)) ψ ∈ (groundSpace Φ.hamiltonian E)ᗮ := by
    rw [hline]
    refine diagonal_mem_orthogonal_of_disjoint_sectors _ _ (by simp [ψ]) ?_
    simpa only [F, readEdges_matched, edgeWeight, ψ, WithLp.ofLp_toLp] using
      (diagonal_moment L hw F).trans (by simpa only [F, readEdges_matched, edgeWeight] using hf)
  have hh := gap_mul_diagonal_sq_le_resampling Φ hH hgap hψ F ho R hr hmin
  have hn (σ) : ‖ψ σ‖ = ‖stateCoeff (tensor L w) σ‖ := rfl
  simp_rw [hn] at hh
  rw [diagonal_moment L hw (fun σ ↦ F σ ^ 2)] at hh
  simp only [F, readEdges_matched] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun i _ ↦ congrArg (‖Φ.term i‖ * ·) ?_)
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [diagonal_moment L hw]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg (edgeWeight w t * ·) ?_
  rw [fiber, Finset.sum_filter]
  symm
  refine Fintype.sum_of_injective (matched L) (matched_injective L) _ _ ?_ ?_
  · intro τ hτ
    simp only [R, hτ, false_and, ite_false, zero_mul]
  · intro s
    simp [R, fiber, ite_mul]

omit [Nonempty α] in
include hw hH hgap hline in
/-- Every exact parent is bounded above on the matched test vectors by the form
of arbitrary changes inside the supports of its terms. -/
theorem gap_mul_le_moves (f : (Edge G → Fin q) → ℂ)
    (hf : (∑ t, (edgeWeight w t : ℂ) * f t) = 0) :
    2 * (δ * ∑ t, edgeWeight w t * ‖f t‖ ^ 2) ≤ ∑ i, ‖Φ.term i‖ *
      ∑ t, ∑ s ∈ fiber (internal G (S i)) t, edgeWeight w t * ‖f t - f s‖ ^ 2 := by
  have hr := gap_mul_le_moves_real L hw Φ hH hgap hline (fun t ↦ (f t).re)
    (by simpa [Complex.re_sum] using congrArg Complex.re hf)
  have hi := gap_mul_le_moves_real L hw Φ hH hgap hline (fun t ↦ (f t).im)
    (by simpa [Complex.im_sum] using congrArg Complex.im hf)
  have he (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    linarith only [Complex.sq_norm_sub_sq_re z]
  simp only [he, Complex.sub_re, Complex.sub_im, mul_add, Finset.sum_add_distrib]
  exact add_le_add hr hi

end TNLean.PEPS.HiddenSpin
