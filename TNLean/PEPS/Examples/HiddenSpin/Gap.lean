/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.Tensor
public import TNLean.PEPS.ParentHamiltonian.Gap.DiagonalFluctuations

/-!
# An upper bound for every local parent of a hidden-spin PEPS

The conditional mean of a hidden spin is a bounded physical one-site observable.
Its total variance is large whenever the hidden susceptibility is large.
Applying the double commutator to this observable gives a gap upper bound, with
no positivity or frustration-freeness required of the individual terms.
-/

public section

open ManyBody Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.HiddenSpin

variable {V α ι : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q d : ℕ} [Fintype α] [Nonempty α]
  (L : (v : V) → (IncidentEdge G v → Fin q) ≃ Fin d)
  {w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ}
  (hw : ∀ v t a, 0 < w v t a) (x : V → α → ℝ) (hx : ∀ v a, |x v a| ≤ 1)

include hw hx

/-- Each conditional variance is at most one. -/
theorem second_moment_le :
    (∑ s, hiddenWeight w s * (∑ v, x v (s v)) ^ 2) ≤
      (∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 * (∑ v, estimate L w x v (σ v)) ^ 2) +
      (Fintype.card V : ℝ) * (∑ s, hiddenWeight w s) := by
  rw [second_moment L hw x, sum_hiddenWeight L hw, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [mul_add, mul_comm (Fintype.card V : ℝ)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun v _ ↦
    (sub_le_self _ (sq_nonneg _)).trans ?_).trans_eq (by simp)
  refine (le_abs_self _).trans (abs_mean_le_one (hw v _) fun a ↦ ?_)
  change |x v a ^ 2| ≤ 1
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hx v a)

variable [Fintype ι] {S : ι → Finset V} (Φ : Interaction (fun _ : V ↦ Fin d) S) {E δ R : ℝ}

private lemma gap_mul_moment_le
    (hcenter : (∑ s, hiddenWeight w s * ∑ v, x v (s v)) = 0)
    (hfluct : R * (∑ s, hiddenWeight w s) ≤
      ∑ σ, ‖stateCoeff (tensor L w) σ‖ ^ 2 * (∑ v, estimate L w x v (σ v)) ^ 2)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hline : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {WithLp.toLp 2 (stateCoeff (tensor L w))}) :
    δ * R ≤ ∑ i, 2 * ((S i).card : ℝ) ^ 2 * ‖Φ.term i‖ := by
  let ψ := WithLp.toLp 2 (stateCoeff (tensor L w))
  have hψ : ψ ∈ groundSpace Φ.hamiltonian E := by
    rw [hline]
    exact Submodule.mem_span_singleton_self _
  have hn : 0 < ‖ψ‖ ^ 2 := by
    have hne := hgap.1
    rw [hline, Ne, Submodule.span_singleton_eq_bot] at hne
    exact pow_pos (norm_pos_iff.mpr hne) _
  have hZ : (∑ s, hiddenWeight w s) = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_hiddenWeight L hw]
  rw [hZ] at hfluct
  have ha (v : V) (k : Fin d) : |estimate L w x v k| ≤ 1 :=
    abs_mean_le_one (hw v _) (hx v)
  have ho : toEuclideanLin (diagonal fun σ : V → Fin d ↦
      ((∑ v, estimate L w x v (σ v) - 0 : ℝ) : ℂ)) ψ ∈ (groundSpace Φ.hamiltonian E)ᗮ := by
    rw [hline]
    refine diagonal_mem_orthogonal_of_disjoint_sectors _ _ (by simp [ψ]) ?_
    rw [first_moment L hw x] at hcenter
    simpa only [sub_zero] using hcenter
  have hb := gap_mul_diagonal_fluctuation_le Φ hH hgap hψ _ ha 0 ho
  simp only [sub_zero] at hb
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hfluct hδ).trans hb

/-- A centered hidden sum with variance at least `|V| + R` gives a gap upper bound for
every interaction with the PEPS as its unique ground state. -/
theorem gap_mul_excess_le
    (hcenter : (∑ s, hiddenWeight w s * ∑ v, x v (s v)) = 0)
    (hvar : ((Fintype.card V : ℝ) + R) * (∑ s, hiddenWeight w s) ≤
      ∑ s, hiddenWeight w s * (∑ v, x v (s v)) ^ 2)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hline : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {WithLp.toLp 2 (stateCoeff (tensor L w))}) :
    δ * R ≤ ∑ i, 2 * ((S i).card : ℝ) ^ 2 * ‖Φ.term i‖ := by
  refine gap_mul_moment_le L hw x hx Φ hcenter ?_ hH hgap hδ hline
  have hh := hvar.trans (second_moment_le L hw x hx)
  rw [add_mul, add_comm] at hh
  exact le_of_add_le_add_right hh

omit hw hx [Fintype V] in
private lemma cross_le_sq {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (hp : ∀ σ, 0 ≤ ρ σ)
    (f : V → Ω → ℝ) (A B : Finset V) (hab : Disjoint A B)
    (h : ∀ i ∈ A, ∀ j ∈ B, R ≤ ∑ σ, ρ σ * (f i σ * f j σ)) :
    4 * (A.card : ℝ) * B.card * R ≤
      ∑ σ, ρ σ * (∑ v ∈ A ∪ B, f v σ) ^ 2 := by
  have hsum := Finset.sum_le_sum (s := A) fun i hi ↦
    Finset.sum_le_sum (s := B) fun j hj ↦ h i hi j hj
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [Finset.sum_comm (s := B) (t := (Finset.univ : Finset Ω))] at hsum
  rw [Finset.sum_comm (s := A)] at hsum
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [show 4 * (A.card : ℝ) * B.card * R = 4 * (A.card * (B.card * R)) by ring]
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [Finset.sum_union hab, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hp σ)
  nlinarith only [sq_nonneg ((∑ v ∈ A, f v σ) - (∑ v ∈ B, f v σ))]

/-- **Two disjoint regions.** Every cross-pair contributes to the gap bound with no
one-site variance subtraction. No estimate on pairs inside either region is needed. -/
theorem gap_mul_cross_le (A B : Finset V) (hab : Disjoint A B)
    (hcenter : (∑ s, hiddenWeight w s * ∑ v ∈ A ∪ B, x v (s v)) = 0)
    (hpair : ∀ i ∈ A, ∀ j ∈ B, R * (∑ s, hiddenWeight w s) ≤
      ∑ s, hiddenWeight w s * (x i (s i) * x j (s j)))
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hline : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {WithLp.toLp 2 (stateCoeff (tensor L w))}) :
    δ * (4 * (A.card : ℝ) * B.card * R) ≤ ∑ i, 2 * ((S i).card : ℝ) ^ 2 * ‖Φ.term i‖ := by
  let y (v : V) (a : α) := if v ∈ A ∪ B then x v a else 0
  have hy (v : V) (a : α) : |y v a| ≤ 1 := by
    unfold y
    split
    · exact hx _ _
    · simp
  refine gap_mul_moment_le L hw y hy Φ ?_ ?_ hH hgap hδ hline
  · simpa only [y, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      using hcenter
  have he (σ : V → Fin d) : (∑ v, estimate L w y v (σ v)) =
      ∑ v ∈ A ∪ B, estimate L w x v (σ v) := by
    refine (Finset.sum_subset (Finset.subset_univ (A ∪ B)) ?_).symm.trans ?_
    · intro v _ hv
      simp only [estimate, mean, y, ite_eq_right hv, mul_zero, Finset.sum_const_zero, zero_div]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [estimate, y, ite_eq_left hv]
  simp only [he]
  rw [mul_assoc (4 * _ * _)]
  refine cross_le_sq (fun σ ↦ ‖stateCoeff (tensor L w) σ‖ ^ 2)
    (fun σ ↦ sq_nonneg _) (fun v σ ↦ estimate L w x v (σ v))
    A B hab fun i hi j hj ↦ ?_
  rw [← pair_moment L hw x (show i ≠ j from fun h ↦ Finset.disjoint_left.mp hab hi (h ▸ hj))]
  exact hpair i hi j hj

end TNLean.PEPS.HiddenSpin
