/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.LocalComparison
public import TNLean.PEPS.ParentHamiltonian.Gap.DiagonalFluctuations

/-!
# All exact parents compared with errors in predicting a current test

A test in the zero-period sector is orthogonal to the other sectors by
disjoint support. Apply the diagonal resampling estimate to an arbitrary
exact parent, then close the bonds at all affected sites.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace TNLean.PEPS.ColouredCurrent

open ManyBody
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} [NeZero n]

local notation "T" => TorusVertex n n

local notation "X" => (T → Fin (12 ^ 4))
local notation "ψ" => (WithLp.toLp 2 (sector charge number (n := n) 0))

open Classical in
/-- An unnormalized expectation in the zero-period vector is a counting sum. -/
theorem sector_sum (f : X → ℝ) :
    (∑ σ, ‖sector charge number 0 σ‖ ^ 2 * f σ) =
      ∑ z : ZeroSector n, f (record number z.val) := by
  symm
  refine Fintype.sum_of_injective (fun z : ZeroSector n ↦ record number z.val)
    ((record_injective number).comp Subtype.val_injective) _ _ ?_ ?_
  · intro σ hσ
    have h : sector charge number 0 σ = 0 := by
      by_contra hn
      obtain ⟨z, hz, he⟩ := exists_of_sector_ne_zero charge number hn
      exact hσ ⟨⟨z,hz⟩, he⟩
    simp [h]
  · intro z
    simp [sector_record charge number 0 z.val z.property]

/-- Read the current test from the top and right physical records. -/
def observe (f : Bonds n (ZMod 9) → ℝ) (σ : X) : ℝ :=
  f (fun u ↦ charge (number.symm (σ u)).2.1, fun u ↦ charge (number.symm (σ u)).1)

theorem observe_record (f : Bonds n (ZMod 9) → ℝ) (z : ZeroSector n) :
    observe f (record number z.val) = f (currents z) := by
  simp [observe, record, legs, currents, Function.comp_def]

open Classical in
private theorem double_sum_le (S : Finset T) (f : Bonds n (ZMod 9) → ℝ) (b : Bonds n Bool → ℝ) :
    (∑ σ : X, ∑ τ : X, ‖ψ σ‖ ^ 2 *
      (‖ψ τ‖ ^ 2 * (if ∀ u ∉ S, σ u = τ u then 1 else 0)) * (observe f σ - observe f τ) ^ 2) ≤
      4 * ((144 : ℝ) ^ S.card) ^ 2 *
        ∑ x : ZeroSector n, (f (currents x) - b (openBonds x)) ^ 2 := by
  conv_lhs => simp only [mul_assoc, ← Finset.mul_sum]
  rw [sector_sum]
  refine le_trans ?_ (local_change_le S f b)
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [sector_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [observe_record, observe_record]
  split_ifs with h h'
  · simp
  · exfalso
    apply h'
    intro u hu
    have he := number.injective (h u hu)
    exact Prod.ext (congrArg (fun p ↦ p.2.1) he) (congrArg Prod.fst he)
  · simp [sq_nonneg]
  · simp

variable {ι : Type*} [Fintype ι] [Fact (1 < n)] {S : ι → Finset (TorusVertex n n)}
variable (Φ : ManyBody.Interaction (fun _ : TorusVertex n n ↦ Fin (12 ^ 4)) S) {E δ : ℝ}

open Classical in
/-- For any current function centered on the zero sector and any open-bond
predictor, the prediction error controls the variational energy. -/
theorem gap_current_le (hH : Φ.hamiltonian.IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ)
    (hker : groundSpace Φ.hamiltonian E = (toEuclideanLin (parent charge number n)).ker)
    (f : Bonds n (ZMod 9) → ℝ) (b : Bonds n Bool → ℝ)
    (hc : ∑ z : ZeroSector n, f (currents z) = 0) :
    δ * (∑ z : ZeroSector n, f (currents z) ^ 2) ≤
      (∑ i : ι, ‖Φ.term i‖ * (2 * ((144 : ℝ) ^ (S i).card) ^ 2)) *
        ∑ z : ZeroSector n, (f (currents z) - b (openBonds z)) ^ 2 := by
  rw [(kernel_nine n).1] at hker
  have hψ : ψ ∈ groundSpace Φ.hamiltonian E := by
    rw [hker]
    exact Submodule.subset_span (Set.mem_range_self 0)
  have ho : toEuclideanLin (diagonal fun σ ↦ (observe f σ : ℂ)) ψ ∈
      (groundSpace Φ.hamiltonian E)ᗮ := by
    rw [hker]
    refine diagonal_mem_orthogonal_of_disjoint_sectors _ _ ?_ ?_
    · rintro _ ⟨p, rfl⟩ hne σ
      exact sector_disjoint charge number (show 0 ≠ p from fun h ↦ hne (h ▸ rfl)) σ
    · simpa only [WithLp.ofLp_toLp, sector_sum, observe_record] using hc
  let R (i : ι) (σ τ : X) := ‖ψ τ‖ ^ 2 * (if ∀ u ∉ S i, σ u = τ u then (1 : ℝ) else 0)
  have hr (i σ τ) : 0 ≤ R i σ τ := by unfold R; split <;> positivity
  have hm (i σ τ) (_ : ψ σ ≠ 0) (hτ : ψ τ ≠ 0) (he : ∀ u ∉ S i, σ u = τ u) :
      1 ≤ R i σ τ := by
    have ht : sector charge number 0 τ = 1 := by
      obtain ⟨x, hx, rfl⟩ := exists_of_sector_ne_zero charge number hτ
      exact sector_record charge number 0 x hx
    simp only [R, ite_eq_left he, ht, norm_one, one_pow, one_mul, le_refl]
  have hg := gap_mul_diagonal_sq_le_resampling Φ hH hgap hψ (observe f) ho R hr hm
  simp only [sector_sum, observe_record] at hg
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine hg.trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (mul_le_mul_of_nonneg_left (double_sum_le (S i) f b) (norm_nonneg _)).trans_eq (by ring)

end TNLean.PEPS.ColouredCurrent
