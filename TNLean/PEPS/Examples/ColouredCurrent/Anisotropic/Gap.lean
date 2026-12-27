/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.Moments
public import TNLean.PEPS.ParentHamiltonian.Gap.DiagonalFluctuations

/-!
# Testing every exact four-sector parent by occupation fluctuations
-/

@[expose] public section

noncomputable section

open Matrix

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

namespace Weights

variable (p : Weights) {L : ℕ} [NeZero L]

local notation "T" => TorusVertex L L
local notation "B" => TorusLabelledBond L L

open ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-- Vertical coefficient on the critical temperature path. -/
def c : ℝ := 2 * p.a / (1 - p.a ^ 2)

theorem c_pos : 0 < p.c := by
  have ha := p.critical.1
  have hb := p.critical.2.1
  exact div_pos (by positivity) (by nlinarith)

def observable (j : B → ZMod 2) : ℝ :=
  occupation false j + p.c * occupation true j

def Z (L : ℕ) [NeZero L] : ℝ := ∑ s : TorusVertex L L → ZMod 2, p.ising s

theorem ising_pos (s : T → ZMod 2) : 0 < p.ising s := by
  have ha := p.critical.1
  have hb := p.critical.2.2.1
  unfold ising
  positivity

theorem Z_pos : 0 < p.Z L :=
  Finset.sum_pos (fun s _ ↦ p.ising_pos s) Finset.univ_nonempty

def mean (L : ℕ) [NeZero L] : ℝ :=
  (∑ s : TorusVertex L L → ZMod 2, p.ising s * p.observable (wall s)) / p.Z L

def variance (L : ℕ) [NeZero L] : ℝ :=
  (∑ s : TorusVertex L L → ZMod 2,
    p.ising s * (p.observable (wall s) - p.mean L) ^ 2) / p.Z L

private def siteTest (u : T) (x : p.Phys u) : ℝ :=
  ((if p.parity false (p.tuple u x).2.1 = 0 then 0 else 1) +
    p.c * (if p.parity true (p.tuple u x).1 = 0 then 0 else 1)) / (1 + p.c)

omit [NeZero L] in
private theorem siteTest_bound (u : T) (x : p.Phys u) : |p.siteTest u x| ≤ 1 := by
  have hc := p.c_pos
  unfold siteTest
  rw [abs_of_nonneg (by split_ifs <;> positivity), div_le_one (by positivity)]
  split_ifs <;> linarith

private theorem siteTest_sum (σ : Config (p.Phys (L := L))) :
    (∑ u, p.siteTest u (σ u)) - p.mean L / (1 + p.c) =
      (p.observable (p.read σ) - p.mean L) / (1 + p.c) := by
  simp [siteTest, observable, occupation, read, ← Finset.sum_div, ← sub_div,
    Finset.sum_add_distrib, Finset.mul_sum]

variable [Fact (1 < L)]

theorem norm_zero_winding :
    2 * ‖WithLp.toLp 2 (p.state (L := L) 0)‖ ^ 2 =
      ((p.m : ℝ) * (p.m + (p.n : ℝ))) ^ (L ^ 2) * p.Z L := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [mul_one, Z] using p.moment_identity (L := L) (fun _ ↦ 1)

private theorem center :
    (∑ σ, ‖p.state (L := L) 0 σ‖ ^ 2 *
      ((∑ u, p.siteTest u (σ u)) - p.mean L / (1 + p.c))) = 0 := by
  have h := p.moment_identity (L := L) (fun j ↦ p.observable j - p.mean L)
  have hz : (∑ s : T → ZMod 2, p.ising s * (p.observable (wall s) - p.mean L)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mean]
    rw [← show p.Z L = ∑ s : T → ZMod 2, p.ising s from rfl,
      mul_div_cancel₀ _ p.Z_pos.ne', sub_self]
  rw [hz, mul_zero] at h
  simp only [siteTest_sum, ← mul_div_assoc, ← Finset.sum_div,
    (mul_eq_zero.mp h).resolve_left (by norm_num), zero_div]

variable {ι : Type*} [Fintype ι] {S : ι → Finset (TorusVertex L L)}
  (Φ : Interaction (p.Phys (L := L)) S) {E δ : ℝ}

/-- No commutation or frustration freeness is required. Only the full ground space
of the translated labelled plaquette parent is fixed. -/
theorem gap_mul_variance_le (hH : Φ.hamiltonian.IsHermitian)
    (hgap : IsGapped Φ.hamiltonian E δ)
    (hker : groundSpace Φ.hamiltonian E = (toEuclideanLin (p.parent L)).ker) :
    δ * p.variance L ≤ (1 + p.c) ^ 2 * ∑ i, 2 * ((S i).card : ℝ) ^ 2 * ‖Φ.term i‖ := by
  let ψ := WithLp.toLp 2 (p.state (L := L) 0)
  rw [p.kernel_eq.1] at hker
  have hψ : ψ ∈ groundSpace Φ.hamiltonian E := by
    rw [hker]
    exact Submodule.subset_span (Set.mem_range_self 0)
  have ho : toEuclideanLin (diagonal fun σ : Config (p.Phys (L := L)) ↦
      ((∑ u, p.siteTest u (σ u) - p.mean L / (1 + p.c) : ℝ) : ℂ)) ψ ∈
        (groundSpace Φ.hamiltonian E)ᗮ := by
    rw [hker]
    refine diagonal_mem_orthogonal_of_disjoint_sectors _ _ ?_ p.center
    rintro _ ⟨w,rfl⟩ hn σ
    exact p.state_disjoint (show 0 ≠ w from fun h ↦ hn (h ▸ rfl)) σ
  have hg := gap_mul_diagonal_fluctuation_le Φ hH hgap hψ _ p.siteTest_bound _ ho
  have hc := p.c_pos
  have hm : (0 : ℝ) < p.m := by exact_mod_cast p.pos.trans p.lt
  have hz := p.Z_pos (L := L)
  have hv := p.moment_identity (L := L) (fun j ↦ (p.observable j - p.mean L) ^ 2)
  simp only [siteTest_sum, div_pow, ← mul_div_assoc, ← Finset.sum_div] at hg
  rw [div_le_iff₀ (by positivity)] at hg
  let C := ((p.m : ℝ) * (p.m + (p.n : ℝ))) ^ (L ^ 2)
  apply le_of_mul_le_mul_right _ (show 0 < C * p.Z L by unfold C; positivity)
  unfold variance
  rw [show C * p.Z L = 2 * ‖ψ‖ ^ 2 from p.norm_zero_winding.symm]
  conv_lhs =>
    rw [show 2 * ‖ψ‖ ^ 2 = C * p.Z L from p.norm_zero_winding, mul_mul_mul_comm,
      div_mul_cancel₀ _ hz.ne', mul_assoc, ← hv]
  convert mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ 2 by norm_num) using 1 <;> ring

end Weights
end TNLean.PEPS.ColouredCurrent.Anisotropic
