/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Bounds
public import TNLean.PEPS.Approximation.TorusSeams.Strips
public import TNLean.PEPS.Approximation.TorusSweep.Tests

/-!
# Reading a translated test through strip charts

The auxiliary system may contain any number of extra spins.
Every estimate is made through the chosen physical embedding.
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

open Function TorusSeams TorusCover TorusSweep

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {g : TorusVertex m n ↪ W} {z : Ket W q} {b t : ℕ}
  {hk : 0 < k} {hn : side k d ≤ n} {hm : side k d ≤ m} {μ η : ℝ}

/-- Hypotheses for the strip construction from the fixed model. -/
theorem strip_input (hk : 0 < k) (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J)
    (hg : Ground hs h Δ Ω) :
    IsTorusGround k ((k : ℝ) ^ 2 * J) Δ Ω ∧
      ∀ t, Commute (vecMulVec Ω.ofLp (star Ω.ofLp)) (sitePermOp (Equiv.addLeft t)) := by
  obtain ⟨hu, E, hgap, hl⟩ := hg
  exact ⟨(fixed_terms hk hs hh hJ).ground hu hgap hl,
    translates_invariant _ (fun i : Point k ↦ (i.1.val, i.2.val))
      (fun _ _ ↦ rfl) hu hl⟩

/-- Read the probe at a rectangular site through the given physical embedding. -/
noncomputable def readTest (g : TorusVertex m n ↪ W) (hm : side k d ≤ m)
    (hn : side k d ≤ n) (h : Density (Point k) q) (Δ J e : ℝ) (x : TorusVertex m n) :=
  placeAlong (X := Qudits _ q) g (torusTest hm hn h Δ J e x)

theorem readTest_eq (x : TorusVertex m n) : readTest g hm hn h Δ J e x =
    placeAlong (X := Qudits _ q) ((patch hm hn x).trans g) (localTest d h Δ J e) :=
  placeAlong_placeAlong _ _ _

theorem localTest_norm (d : ℕ) (hΔ : 0 < Δ) (hh : h.IsHermitian)
    (hJ : ‖h‖ ≤ J) (he : |e| ≤ J) : ‖localTest d h Δ J e‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ localTest_nonneg).mpr
    (localTest_le_one d hΔ hh hJ he)

/-- Small energy on a matching patch. Only the initial square is assumed gapped. -/
theorem Accurate.matching (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J)
    (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω) {x : Site n} {f : Point (side k d) ↪ W}
    (ht : Matches (patch hn hn x) f Ω z μ) :
    ‖⟪z, toEuclideanLin (placeAlong (X := Qudits _ q) f
      (localTest d h Δ J (density hs h Ω))) z⟫_ℂ‖ ≤ ε / positiveNormalization 1 Δ J + μ := by
  have h₁ := ht _ (localTest_norm d hΔ hh hJ (density_bound hg hJ))
  have h₂ : ‖⟪Ω, toEuclideanLin (torusTest hn hn h Δ J (density hs h Ω) x) Ω⟫_ℂ‖ ≤
      ε / positiveNormalization 1 Δ J := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hg.1, one_mul]
    exact ha.source hh hΔ hg x
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add ((norm_sub_rev _ _).le.trans h₁) h₂).trans_eq (add_comm _ _))

/-- The square centered at the same height, with horizontal anchor zero. -/
theorem strip_patch (hz : Strips n m b g Ω z μ) (hsz : side k d + 8 * b ≤ min m n)
    (x : TorusVertex m n) :
    Matches (patch hn hn (0, x.2)) ((patch hm hn x).trans g) Ω z μ := by
  apply hz hsz (x.1 - d) (0 - d) 0
  intro i
  exact ⟨i.1.val, i.1.isLt, rfl, rfl, (zero_add _).symm⟩

/-- The same probe has small expectation at every rectangular anchor. -/
theorem Accurate.rectangle (ha : Accurate hk hn h Δ ε) (hh : h.IsHermitian)
    (hJ : ‖h‖ ≤ J) (hΔ : 0 < Δ) (hg : Ground hs h Δ Ω)
    (hz : Strips n m b g Ω z μ) (hsz : side k d + 8 * b ≤ min m n)
    (x : TorusVertex m n) :
    ‖⟪z, toEuclideanLin (readTest g hm hn h Δ J (density hs h Ω) x) z⟫_ℂ‖ ≤
      ε / positiveNormalization 1 Δ J + μ := by
  rw [readTest_eq]
  exact ha.matching hh hJ hΔ hg (strip_patch hz hsz x)

end TNLean.PEPS.TorusConstraints
