/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.GraphSweeps
public import QICLean.Circuit.Geometry.Graph
public import QICLean.Circuit.Model.Unitary
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Exact refinement forces strict separation of excited-space correlations

A refinement dilates sites, pads the old system, then runs a bounded-depth circuit
on the new graph. The padded circuit intertwines the two ground projections. Each
refinement increases the separation of perturbations beyond the light-cone scale,
without changing the matrix element through the excited space. A uniform gap and
the finite-graph sweep estimate force that matrix element to be exactly zero.

There is no rank bound and the supports can wind around a torus. This result does
not assert locality of a strip projector in the transverse direction.
-/

public section

open Matrix ManyBody SimpleGraph QuantumCircuit
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS

noncomputable section

/-- One level of a refinement tower. The checks have diameter at most `R`, their
overlap graph has degree at most `g`, and the energy on the orthogonal complement
of the specified ground space is bounded below by `γ` times the squared norm. -/
structure RefinementModel (R g : ℕ) (γ : ℝ) where
  V : Type
  [fv : Fintype V]
  [dv : DecidableEq V]
  graph : SimpleGraph V
  [adj : DecidableRel graph.Adj]
  dim : V → ℕ
  count : ℕ
  support : Fin count → Finset V
  check : Fin count → Matrix (Config fun v ↦ Fin (dim v)) (Config fun v ↦ Fin (dim v)) ℂ
  ground : EuclideanSpace ℂ (Config fun v ↦ Fin (dim v)) →L[ℂ]
    EuclideanSpace ℂ (Config fun v ↦ Fin (dim v))
  projection : IsStarProjection ground
  local_proj : ∀ i, IsStarProjection (check i)
  local_mem : ∀ i, check i ∈ supportedOperators (fun v ↦ Fin (dim v)) (support i)
  degree : ∀ i, (overlapGraph support).degree i ≤ g
  diameter : ∀ i, ∀ x ∈ support i, ∀ y ∈ support i, graph.edist x y ≤ R
  annihilate : ∀ i x, check i *ᵥ (ground x).ofLp = 0
  gap : ∀ x, ground x = 0 → γ * ‖x‖ ^ 2 ≤
    (⟪x, toEuclideanCLM (n := Config fun v ↦ Fin (dim v)) (𝕜 := ℂ) (∑ i, check i) x⟫_ℂ).re

attribute [instance] RefinementModel.fv RefinementModel.dv RefinementModel.adj

namespace RefinementModel

variable {R g D : ℕ} {γ : ℝ} (M N : RefinementModel R g γ)

/-- The local spin alphabet. -/
abbrev spins (v : M.V) := Fin (M.dim v)

/-- The Hilbert space of one level. -/
abbrev space := EuclideanSpace ℂ (Config M.spins)

/-- Matrices on the Hilbert space of one level. -/
abbrev obs := Matrix (Config M.spins) (Config M.spins) ℂ

/-- Action of a spin matrix on the Hilbert space. -/
abbrev act := toEuclideanCLM (n := Config M.spins) (𝕜 := ℂ)

/-- A physical refinement with a dilating placement, an isometric padding and a depth
bound on a graph circuit. `place` is the local tensor-factor property of padding.
`ground` requires intertwining on **every** input, including excited vectors.
It follows in particular if the circuit maps the padded code onto the new code. -/
structure Step (D : ℕ) where
  site : M.V → N.V
  dilate : ∀ x y (r : ℕ), (r : ℕ∞) < M.graph.edist x y →
    ((r + r : ℕ) : ℕ∞) < N.graph.edist (site x) (site y)
  pad : M.space →ₗᵢ[ℂ] N.space
  place : ∀ (S : Finset M.V) (A : M.obs), A ∈ supportedOperators M.spins S →
    ∃ B ∈ supportedOperators N.spins (S.image site), ∀ x, N.act B (pad x) = pad (M.act A x)
  U : N.obs
  circuit : IsUnitaryCircuit (X := N.spins) (Geometry.graph N.graph) D U
  ground : ∀ x, N.ground (N.act U (pad x)) = N.act U (pad (M.ground x))

namespace Step

variable {M N} (s : M.Step N D)

private theorem unitary_cancel (x : N.space) : N.act s.Uᴴ (N.act s.U x) = x := by
  change (N.act s.Uᴴ * N.act s.U) x = x
  have hu : s.Uᴴ * s.U = 1 := mem_unitaryGroup_iff'.mp s.circuit.mem_unitaryGroup
  rw [← map_mul, hu, map_one]
  rfl

/-- The coarse-to-fine isometry implemented by this step. -/
def embed : M.space →ₗᵢ[ℂ] N.space :=
  ((N.act s.U).toLinearMap.comp s.pad.toLinearMap).isometryOfInner fun x y ↦ by
    change ⟪N.act s.U (s.pad x), N.act s.U (s.pad y)⟫_ℂ = _
    rw [inner_toEuclideanCLM_left, s.unitary_cancel, s.pad.inner_map_map]

/-- The support bound after the site placement and the circuit. -/
def cone (S : Finset M.V) := graphNeighborhood N.graph (S.image s.site) D

/-- Every observable has an intertwined lift inside its circuit cone. -/
theorem exists_lift {S : Finset M.V} {A : M.obs} (hA : A ∈ supportedOperators M.spins S) :
    ∃ B ∈ supportedOperators N.spins (s.cone S),
      ∀ x, N.act B (s.embed x) = s.embed (M.act A x) := by
  obtain ⟨B, hB, h⟩ := s.place S A hA
  refine ⟨s.U * B * s.Uᴴ, ?_, fun x ↦ ?_⟩
  · have hc := s.circuit.conjTranspose.conjTranspose_mul_mul_mem_supportedOperators
      Geometry.graph_cost_pos hB
    rwa [conjTranspose_conjTranspose, Geometry.iterate_neighbourhood_graph] at hc
  · change N.act _ (N.act s.U (s.pad x)) = N.act s.U (s.pad _)
    rw [map_mul, map_mul]
    change N.act s.U (N.act B (N.act s.Uᴴ (N.act s.U (s.pad x)))) = _
    rw [s.unitary_cancel, h]

/-- Beyond twice the circuit depth the cones gain at least one unit of separation. -/
theorem separated {S T : Finset M.V} {r : ℕ} (hr : 2 * D < r)
    (h : IsGraphSeparated M.graph S T r) :
    IsGraphSeparated N.graph (s.cone S) (s.cone T) (r + 1) := by
  intro x hx y hy
  obtain ⟨a, ha, hax⟩ := mem_graphNeighborhood.mp hx
  obtain ⟨b, hb, hby⟩ := mem_graphNeighborhood.mp hy
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
  rw [N.graph.edist_comm] at hby
  by_contra! hxy
  apply (s.dilate a b r (h a ha' b hb')).not_ge
  calc
    _ ≤ N.graph.edist (s.site a) x + N.graph.edist x (s.site b) := N.graph.edist_triangle
    _ ≤ (D : ℕ∞) + (↑(r + 1 : ℕ) + (D : ℕ∞)) :=
      add_le_add hax (N.graph.edist_triangle.trans (add_le_add hxy hby))
    _ ≤ _ := by exact_mod_cast (by omega : D + (r + 1 + D) ≤ r + r)

end Step

variable (L : ℕ → RefinementModel R g γ) (step : ∀ n, (L n).Step (L (n + 1)) D)

include step in
private theorem tower_bound (hγ : 0 < γ) (m n k : ℕ) {r : ℕ} (hr : 2 * D < r)
    (hm : 2 * R * (g + 1) * m ≤ r + n)
    {A B : (L k).obs} {S T : Finset (L k).V}
    (hA : A ∈ supportedOperators (L k).spins S) (hB : B ∈ supportedOperators (L k).spins T)
    (hd : IsGraphSeparated (L k).graph S T r) (x y : (L k).space) :
    let Q := (L k).ground
    let a := (L k).act A (Q x)
    let b := (1 - Q) ((L k).act B (Q y))
    ‖⟪a, b⟫_ℂ‖ ≤ ‖a‖ * ((√(1 + γ / ((g : ℝ) + 1) ^ 2))⁻¹ ^ m * ‖b‖) := by
  induction n generalizing k r with
  | zero =>
    apply norm_inner_excited_le_of_separated (L k).local_proj (L k).local_mem
      (L k).projection (L k).annihilate (L k).degree (L k).diameter hγ.le (L k).gap hA hB _ x y
    exact fun a ha b hb ↦ lt_of_le_of_lt (Nat.cast_le.mpr (by simpa using hm)) (hd a ha b hb)
  | succ n ih =>
    let s := step k
    obtain ⟨A', hA', ha⟩ := s.exists_lift hA
    obtain ⟨B', hB', hb⟩ := s.exists_lift hB
    have hg : ∀ z, (L (k + 1)).ground (s.embed z) = s.embed ((L k).ground z) := s.ground
    have h := ih (k + 1) (r := r + 1) (by omega) (by omega) hA' hB' (s.separated hr hd)
      (s.embed x) (s.embed y)
    dsimp only at h ⊢
    have hsub : ∀ z, (1 - (L (k + 1)).ground) (s.embed z) =
        s.embed ((1 - (L k).ground) z) := by
      intro z
      change s.embed z - (L (k + 1)).ground (s.embed z) = s.embed (z - (L k).ground z)
      rw [map_sub, hg]
    simpa only [hg, ha, hb, hsub, LinearIsometry.inner_map_map, LinearIsometry.norm_map] using h

include step in
/-- A gapped exact refinement tower has no excited-space correlation between supports
separated by more than `2 * D + 1`. The two ground vectors may belong to different sectors. -/
theorem inner_excited_eq_zero (hγ : 0 < γ) (k : ℕ)
    {A B : (L k).obs} {S T : Finset (L k).V}
    (hA : A ∈ supportedOperators (L k).spins S) (hB : B ∈ supportedOperators (L k).spins T)
    (hd : IsGraphSeparated (L k).graph S T (2 * D + 1)) (x y : (L k).space) :
    ⟪(L k).act A ((L k).ground x),
      (1 - (L k).ground) ((L k).act B ((L k).ground y))⟫_ℂ = 0 := by
  let a := (L k).act A ((L k).ground x)
  let b := (1 - (L k).ground) ((L k).act B ((L k).ground y))
  let θ := (√(1 + γ / ((g : ℝ) + 1) ^ 2))⁻¹
  have hθ : θ < 1 := by
    have hp : 0 < γ / ((g : ℝ) + 1) ^ 2 := by positivity
    apply inv_lt_one_of_one_lt₀
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      (lt_add_of_pos_right 1 hp)
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ θ by unfold θ; positivity) hθ).mul_const ‖b‖).const_mul ‖a‖
  rw [zero_mul, mul_zero] at hlim
  apply norm_le_zero_iff.mp
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦
    tower_bound L step hγ m (2 * R * (g + 1) * m) k (Nat.lt_succ_self _) (Nat.le_add_left _ _)
      hA hB hd x y)

include step in
/-- Operator form of strict separation, with the **whole** ground projection subtracted. -/
theorem ground_mul_excited_mul_ground_eq_zero (hγ : 0 < γ) (k : ℕ)
    {A B : (L k).obs} {S T : Finset (L k).V}
    (hA : A ∈ supportedOperators (L k).spins S) (hB : B ∈ supportedOperators (L k).spins T)
    (hd : IsGraphSeparated (L k).graph S T (2 * D + 1)) :
    let Q := (L k).ground
    Q * (L k).act A * (1 - Q) * (L k).act B * Q = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  refine ext_inner_left ℂ fun x ↦ ?_
  have h := inner_excited_eq_zero L step hγ k (A := Aᴴ) (star_mem hA) hB hd x y
  rw [inner_toEuclideanCLM_left, conjTranspose_conjTranspose] at h
  change ⟪x, (L k).ground ((L k).act A ((1 - (L k).ground)
    ((L k).act B ((L k).ground y))))⟫_ℂ = ⟪x, (0 : (L k).space)⟫_ℂ
  rw [inner_zero_right, ← ContinuousLinearMap.IsStarProjection.inner_apply_left (L k).projection]
  exact h

end RefinementModel

end

end TNLean.PEPS
