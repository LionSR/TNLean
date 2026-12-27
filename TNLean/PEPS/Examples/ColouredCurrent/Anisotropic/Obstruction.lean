/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.SpinProduct
public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.TorusProduct

/-!
# The inverse-logarithmic gap obstruction

The only external input is the finite periodic partition identity in a
neighbourhood of the critical coupling. Hobrecht and Hucht,
arXiv:1803.10155v3, Eqs. (2.3), (2.24), (3.19), (4.2), (4.8) and (4.9).
All differentiation and the harmonic lower bound are proved here.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

namespace Weights

variable (p : Weights) {L : ℕ} [NeZero L]

open Filter Topology ManyBody Real TorusIsing
open scoped Matrix.Norms.L2Operator

/-- The external finite torus identity after clearing the vertical denominators.
It involves no variance or gap estimate. -/
def PeriodicProduct (L : ℕ) [NeZero L] : Prop :=
  p.tilted L =ᶠ[𝓝 0] fun t ↦ ((2 * p.a) ^ (L ^ 2) / 2) * periodic L p.c⁻¹ t

variable [Fact (1 < L)]

/-- The two losses of one area come from the signed zero mode and from
clearing the vertical denominators. -/
theorem variance_lower (h : p.PeriodicProduct L) :
    lower L p.c⁻¹ - 2 * L ^ 2 ≤ p.variance L := by
  let K := (2 * p.a) ^ (L ^ 2) / 2
  have ha := p.critical.1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨a,d,e,ht,ha',he⟩ := p.tilted_jet L
  obtain ⟨u,v,hp,hu,hv⟩ := periodic_jet (Fact.out : 1 < L) (inv_pos.mpr p.c_pos)
  obtain ⟨h₁,h₂,h₃⟩ := ht.unique (hp.scale K) h
  have hd : d ^ 2 ≤ L ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos ha' 2)
    rw [← mul_pow, h₂, h₁, mul_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg K)).trans_eq (by ring)
  have hv' : lower L p.c⁻¹ * a ≤ e := by
    rw [h₃,h₁,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv hK.le
  rw [mul_comm] at hv'
  have hg := le_of_mul_le_mul_left (hv'.trans he) ha'
  linarith

variable {ι : Type*} [Fintype ι] {S : ι → Finset (TorusVertex L L)}
  (Φ : Interaction (p.Phys (L := L)) S) {E δ J : ℝ} {r : ℕ}

/-- For bounded support sizes and extensive total term strength, an explicit
inverse-logarithmic gap bound above the exact four-dimensional space. -/
theorem gap_le_inverse_log (h : p.PeriodicProduct L)
    (hsize : 2 * (coeff p.c⁻¹ * log 8 + 2) ≤ coeff p.c⁻¹ * log L)
    (hr : ∀ i, (S i).card ≤ r) (hJ : (∑ i, ‖Φ.term i‖) ≤ J * (L : ℝ) ^ 2)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ) (hδ : 0 ≤ δ)
    (hker : groundSpace Φ.hamiltonian E = (toEuclideanLin (p.parent L)).ker) :
    δ ≤ 4 * (1 + p.c) ^ 2 * r ^ 2 * J / (coeff p.c⁻¹ * log L) := by
  have hL : (1 : ℝ) < L := by exact_mod_cast (Fact.out : 1 < L)
  have hl : (0 : ℝ) < L := by linarith
  have hc := coeff_pos (inv_pos.mpr p.c_pos)
  have hv : coeff p.c⁻¹ * log L * L^2 / 2 ≤ p.variance L := by
    refine le_trans ?_ (p.variance_lower h)
    unfold lower
    linarith only [mul_le_mul_of_nonneg_right hsize (sq_nonneg (L : ℝ))]
  have ht : (∑ i, 2 * ((S i).card : ℝ) ^ 2 * ‖Φ.term i‖) ≤
      2 * (r : ℝ)^2 * (J * L^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hJ (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have : ((S i).card : ℝ) ≤ r := by exact_mod_cast hr i
      gcongr
  have hg := (mul_le_mul_of_nonneg_left hv hδ).trans
    ((p.gap_mul_variance_le Φ hH hgap hker).trans
      (mul_le_mul_of_nonneg_left ht (sq_nonneg _)))
  rw [le_div_iff₀ (mul_pos hc (log_pos hL))]
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  linarith only [hg]

end Weights
end TNLean.PEPS.ColouredCurrent.Anisotropic
