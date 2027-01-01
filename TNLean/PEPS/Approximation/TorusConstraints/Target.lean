/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Sum
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Signed comparison on the target volume

On the forward volume keep the gap above the ground line. On the
reverse volume the variational lower bound alone suffices.
-/

@[expose] public section

open Matrix ManyBody SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusConstraints

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {H K A : Matrix ι ι ℂ} {δ J E Δ e ε c : ℝ}

variable {κ : Type} [Fintype κ] {a k : κ → Matrix ι ι ℂ} {u : ℝ}
  {Ω : EuclideanSpace ℂ ι}

/-- Cost of cutting every term, scaled by the common normalizer. -/
noncomputable def cost (N : ℕ) (δ J ε : ℝ) := N * ε / positiveNormalization 1 δ J

/-- Signed target minus reference energy, in the units of the probes. -/
noncomputable def shift (N : ℕ) (δ J u e : ℝ) := N * (u - e) / positiveNormalization 1 δ J

theorem cost_nonneg (N : ℕ) (δ J : ℝ) (hε : 0 ≤ ε) : 0 ≤ cost N δ J ε :=
  div_nonneg (by positivity) (positiveNormalization_pos ..).le

variable {N : ℕ}

private theorem combine {ι : Type} [Finite ι] [DecidableEq ι] {H B G : Matrix ι ι ℂ}
    (hb : H ≤ positiveNormalization 1 δ J • B +
    (N * (ε + e) : ℝ) • 1) (hl : G ≤ H - (N * u : ℝ) • 1) :
    (positiveNormalization 1 δ J)⁻¹ • G ≤
      B + (cost N δ J ε - shift N δ J u e) • 1 := by
  let _ := Fintype.ofFinite ι
  set c := positiveNormalization 1 δ J
  have hc : 0 < c := positiveNormalization_pos ..
  have hi : G ≤ c • B + (N * (ε + e) - N * u : ℝ) • 1 := by
    rw [sub_smul, ← add_sub_assoc]
    exact hl.trans (sub_le_sub hb le_rfl)
  have hw : c⁻¹ * (N * (ε + e) - N * u) = cost N δ J ε - shift N δ J u e := by
    change _ = N * ε / c - N * (u - e) / c
    ring
  have h := smul_le_smul_of_nonneg_left hi (inv_nonneg.mpr hc.le)
  rw [smul_add, inv_smul_smul₀ hc.ne', smul_smul, hw] at h
  exact h

/-- The target spectral lower bound with the signed shift retained. -/
theorem forward (hδ : 0 < δ) (hH : H.IsHermitian) (hs : ∑ i, a i = H)
    (ha : ∀ i, (a i).IsHermitian) (hk : ∀ i, (k i).IsHermitian)
    (hd : ∀ i, ‖filterIntegral 1 δ H (a i) - filterIntegral 1 δ (k i) (a i)‖ ≤ ε)
    (hu : ‖Ω‖ = 1) (hg : IsGapped H (Fintype.card κ * u) δ)
    (hl : groundSpace H (Fintype.card κ * u) = ℂ ∙ Ω) :
    ((δ / positiveNormalization 1 δ J : ℝ) : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
      (∑ i, probe δ J e (k i) (a i)) +
        ((cost (Fintype.card κ) δ J ε - shift (Fintype.card κ) δ J u e : ℝ) : ℂ) • 1 := by
  have h := Matrix.le_iff.mpr (IsGapped.posSemidef_sub_smul_one hH hu hg hl)
  simp only [Complex.coe_smul] at h ⊢
  rw [div_eq_inv_mul, mul_smul]
  exact combine (sum_probes hδ hH hs ha hk hd) h

/-- The volume in the reverse row only needs a ground-energy bound. -/
theorem reverse (hδ : 0 < δ) (hH : H.IsHermitian) (hs : ∑ i, a i = H)
    (ha : ∀ i, (a i).IsHermitian) (hk : ∀ i, (k i).IsHermitian)
    (hd : ∀ i, ‖filterIntegral 1 δ H (a i) - filterIntegral 1 δ (k i) (a i)‖ ≤ ε)
    (hg : IsGapped H (Fintype.card κ * u) δ) :
    ((shift (Fintype.card κ) δ J u e - cost (Fintype.card κ) δ J ε : ℝ) : ℂ) • 1 ≤
      ∑ i, probe δ J e (k i) (a i) := by
  have h := Matrix.nonneg_iff_posSemidef.mpr (IsGapped.posSemidef_sub_ground hH hg hδ.le)
  rw [Complex.coe_smul] at h ⊢
  have hb := combine (sum_probes (J := J) (e := e) hδ hH hs ha hk hd) h
  rw [smul_zero, ← neg_sub, neg_smul, ← sub_eq_add_neg, sub_nonneg] at hb
  exact hb

end TNLean.PEPS.TorusConstraints
