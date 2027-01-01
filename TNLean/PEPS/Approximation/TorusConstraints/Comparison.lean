/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusConstraints.Experiment

/-!
# Finite-size comparison for the original periodic Hamiltonian

Two geometric experiments with a nonvanishing overlap suffice.
The probe and spectral hypotheses of the sweep criterion are proved
from the model. Only the geometric data and the two overlaps remain.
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

variable {N : ℕ} [NeZero N] {hN : side k d ≤ N} {hL : k ≤ N}
  {i : Site N ↪ W} {j : Site n ↪ V} {u : Ket (Site N) q}
  {x y : Ket W q} {x' y' : Ket V q} {S T : Finset (Site N)} {S' T' : Finset (Site n)}
  {κ r r' : ℝ}

variable {B : Type} [Fintype B] [DecidableEq B] {a : B ↪ Site N} {a' : B ↪ Site n}
  {U : Finset W} {ν ρ : ℝ}

open ManyBody.GlobalMarkov

/-- Compare the original labelled density matrices through a common
physical extension. The spectator size does not enter the error. -/
theorem read_marginals (hr : readout i z = vecMulVec u.ofLp (star u.ofLp))
    (hc : AgreesOn (Finset.univ.map (a.trans i)) z y η)
    (hm : Matches a' (a.trans i) Ω y μ) :
    traceNorm (marginal a u - marginal a' Ω) ≤ η + μ := by
  apply (matches_iff (f := a) (g := a') (Ω := u) (ψ := Ω) (δ := η + μ)).mp
  intro M hM
  have h₁ := hc _ (placeAlong_mem_supportedOperators (X := Qudits W q) (a.trans i) M)
    ((norm_placeAlong_le _ _).trans hM)
  have hv := congrArg (fun X ↦ trace (X * M)) (marginal_extension hr a)
  rw [trace_marginal_mul, trace_marginal_mul] at hv
  rw [amplitude_apply, amplitude_apply, hv] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₁ ((norm_sub_rev _ _).le.trans (hm M hM)))

/-- Clearance of the tested register from the left part of the sweep. -/
def FitsInside (i : Site N ↪ W) (S : Finset (Site N)) (s : ℕ) (U : Finset W) : Prop :=
  ∀ x ∈ S, (torusBox id x s).map i ⊆ U

/-- The comparison error as a function of the information bound `ν`. -/
noncomputable def error (k d n N t : ℕ) (κ Δ J ε μ r r' ν : ℝ) :=
  (4 * (leakage k d n N t κ Δ J ε r' + disturbance N t Δ J ε μ) +
    Real.sqrt (2 * ν)) / r ^ 2 + μ

/-- **Comparison from two sets of charts for one fixed interaction.**
The first ground state lives on the smaller square. The first pair of
trial states lives on the larger, with possible spectators, and reads
small-square marginals. The other pair exchanges these roles. -/
theorem compare [NeZero q] (ha : Accurate hk hn h Δ ε) (ha' : Accurate hk hN h Δ ε)
    (hh : h.IsHermitian) (hJ : ‖h‖ ≤ J) (hΔ : 0 < Δ)
    (hg : Ground hs h Δ Ω) (hg' : Ground hL h Δ u)
    (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (ht : 0 < t)
    (hκ : 0 < κ) (hsize : (N : ℝ) ^ 2 = κ * (n : ℝ) ^ 2)
    (hf : Charts hn hN i S T t Ω x y μ) (hb : Charts hN hn j S' T' t u x' y' μ)
    (hr' : 0 < r') (hz' : r' + 2 * disturbance n t Δ J ε μ ≤ ‖⟪x', y'⟫_ℂ‖)
    (hr : 0 < r) (hz : r + 2 * disturbance N t Δ J ε μ +
      leakage k d n N t κ Δ J ε r' ≤ ‖⟪x, y⟫_ℂ‖)
    (hu : FitsInside i S (d + k) U) (hd : Disjoint (Finset.univ.map (a.trans i)) U)
    (hi : regionMutualInformation y (Finset.univ.map (a.trans i)) U ≤ ν)
    (hm : Matches a' (a.trans i) Ω y μ) :
    traceNorm (marginal a u - marginal a' Ω) ≤ error k d n N t κ Δ J ε μ r r' ν := by
  have he := hf.experiment ha hh hJ hΔ hg hε hμ ht
  have hc := hb.controls ha ha' hh hJ hΔ hg hg' hε hμ ht hκ hsize hr' hz' i
  obtain ⟨_, hw⟩ := he.filter
  obtain ⟨z, -, hzout⟩ := exists_extension i hg'.1
  have hsub : Finset.univ.map (a.trans i) ⊆ Finset.univ.map i := by
    rw [← Finset.map_map]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hag := hw.agrees he.nonneg he.le_one
    (fun x hx ↦ supportedOperators_mono (hu x hx) (read_support x)) hf.bra hf.ket hc
    (gap_pos hΔ J) (physical_projection i hg'.1) (represents hzout hsub) hd hr hz
  refine (read_marginals hzout hag hm).trans ?_
  unfold error leakage disturbance
  gcongr

end TNLean.PEPS.TorusConstraints
