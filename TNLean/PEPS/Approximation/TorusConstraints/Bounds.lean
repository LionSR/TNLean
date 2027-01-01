/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Uniform
public import TNLean.PEPS.Approximation.TorusConstraints.Source
public import TNLean.PEPS.Approximation.TorusConstraints.Target

/-!
# Source and target inequalities for a fixed interaction

Both inequalities use the actual translated finite-range model.
In the target inequalities the center `e` is arbitrary. In particular
it can be chosen to be the energy density on a different square.
-/

@[expose] public section

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusConstraints

open Approximation.Periodic Approximation.Projection TorusInformation

variable {k q d m n : ℕ} [NeZero m] [NeZero n]

variable {h : Density (Point k) q} {J Δ ε e : ℝ}

variable {hs : k ≤ n} {Ω : Ket (Site n) q}

open SpectralFilter
open scoped MatrixOrder ComplexOrder

variable {hk : 0 < k} {hn : side k d ≤ n}

theorem localTest_nonneg : 0 ≤ localTest d h Δ J e := probe_nonneg

theorem localTest_le_one (d : ℕ) (hΔ : 0 < Δ) (hh : h.IsHermitian)
    (hJ : ‖h‖ ≤ J) (he : |e| ≤ J) : localTest d h Δ J e ≤ 1 :=
  probe_le_one hΔ (local_hermitian d hh)
    ((Interaction.norm_ofPlaceAlong_term_le _ (fun _ ↦ h) _).trans hJ) he

theorem torusTest_nonneg (hm : side k d ≤ m) (hn : side k d ≤ n) (x : TorusVertex m n) :
    0 ≤ torusTest hm hn h Δ J e x :=
  nonneg_iff_posSemidef.mpr
    (posSemidef_placeAlong _ (nonneg_iff_posSemidef.mp localTest_nonneg))

theorem torusTest_le_one (hm : side k d ≤ m) (hn : side k d ≤ n) (hΔ : 0 < Δ)
    (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J) (he : |e| ≤ J) (x : TorusVertex m n) :
    torusTest hm hn h Δ J e x ≤ 1 := by
  simpa only [torusTest, placeAlong_one] using
    placeAlong_le_placeAlong (X := Qudits _ q) (patch hm hn x) (localTest_le_one d hΔ hh hJ he)

/-- One source probe costs one cut error on the unit ground vector. -/
theorem Accurate.source (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) (x : Site n) :
    ‖toEuclideanLin (torusTest hn hn h Δ J (density hs h Ω) x) Ω‖ ≤
      ε / positiveNormalization 1 Δ J := by
  obtain ⟨hgap, hl⟩ := density_ground hg
  rw [torusTest_eq hk hn hh hΔ]
  exact source_action hΔ (model_hermitian hs hh) hg.1 hgap hl (density_eq hg x) (ha x)

private theorem probe_sum (hk : 0 < k) (hn : side k d ≤ n) (hh : h.IsHermitian)
    (hΔ : 0 < Δ) :
    ∑ x, torusTest hn hn h Δ J e x =
      ∑ x, probe Δ J e (truncated hk hn h x) ((model ((fits k d).trans hn) h).term x) :=
  Finset.sum_congr rfl (fun x _ ↦ torusTest_eq hk hn hh hΔ x)

theorem square_card (n : ℕ) [NeZero n] : Fintype.card (Site n) = n ^ 2 := by
  simp [Site, TorusVertex, sq]

/-- Signed comparison on the forward square. -/
theorem Accurate.forward (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) :
    ((Δ / positiveNormalization 1 Δ J : ℝ) : ℂ) •
        (1 - vecMulVec Ω.ofLp (star Ω.ofLp)) ≤
      (∑ x, torusTest hn hn h Δ J e x) +
        ((cost (n ^ 2) Δ J ε - shift (n ^ 2) Δ J (density hs h Ω) e : ℝ) : ℂ) • 1 := by
  obtain ⟨hgap, hl⟩ := density_ground hg
  rw [probe_sum hk hn hh hΔ, ← square_card n]
  exact TorusConstraints.forward hΔ (model_hermitian hs hh) rfl (term_hermitian hs hh)
    (truncated_hermitian hk hn hh) ha hg.1 hgap hl

/-- The variational comparison in the reverse direction. -/
theorem Accurate.reverse (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) :
    ((shift (n ^ 2) Δ J (density hs h Ω) e - cost (n ^ 2) Δ J ε : ℝ) : ℂ) • 1 ≤
      ∑ x, torusTest hn hn h Δ J e x := by
  rw [probe_sum hk hn hh hΔ, ← square_card n]
  exact TorusConstraints.reverse hΔ (model_hermitian hs hh) rfl (term_hermitian hs hh)
    (truncated_hermitian hk hn hh) ha (density_ground hg).1

end TNLean.PEPS.TorusConstraints
