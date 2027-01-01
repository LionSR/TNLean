/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargedThreshold

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Testing a fixed boundary algebra at a fixed energy resolution

Continuity is available on local matrix elements. The representations,
their sector decompositions and even the purity of an extended state can
change in a limit. We use *all* local tests on a common extension.

An excluded simple sector is detected by any nonzero intertwiner from
that sector into the complementary subspace. The intertwiner need not be
normalized. Its weight cancels from the energy inequality by irreducibility.
Compactness of possible extension states then gives closedness of
the embedding test, assuming the stated algebraic separation property.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace

namespace MPOTensor.ChargeResolution

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {τ X : Type*}

private lemma scaled {A : τ → H →L[ℂ] H} {B : τ → K →L[ℂ] K}
    (irr : ∀ S : H →L[ℂ] H, (∀ i, A i * S = S * A i) → ∃ c : ℂ, S = c • 1)
    {T : H →L[ℂ] K} (nz : T ≠ 0)
    (move : ∀ i, B i ∘L T = T ∘L A i)
    (back : ∀ i, A i ∘L T.adjoint = T.adjoint ∘L B i) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, ⟪T x, T y⟫_ℂ = r * ⟪x, y⟫_ℂ := by
  have comm (i) :
      A i * (T.adjoint ∘L T) = (T.adjoint ∘L T) * A i := by
    change A i ∘L (T.adjoint ∘L T) = (T.adjoint ∘L T) ∘L A i
    rw [← ContinuousLinearMap.comp_assoc, back, ContinuousLinearMap.comp_assoc,
      move, ContinuousLinearMap.comp_assoc]
  obtain ⟨c, hc⟩ := irr _ comm
  have ip (x y : H) : ⟪T x, T y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change ⟪x, (T.adjoint ∘L T) y⟫_ℂ = _
    rw [hc]
    exact inner_smul_right _ _ _
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact nz (ContinuousLinearMap.ext h)
  have hx' : x ≠ 0 := fun h ↦ hx (by simp [h])
  have eq : (↑(‖T x‖ ^ 2 / ‖x‖ ^ 2) : ℂ) = c := by
    have hne : (↑(‖x‖ ^ 2) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx'))
    rw [Complex.ofReal_div, div_eq_iff hne]
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      using ip x x
  exact ⟨_, div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx')), fun v w ↦ by rw [eq, ip]⟩

/-- For each local field record its full vector, energy derivative and
vector in the excluded subspace. A corner is a copy of a simple charge
with all of its trial pairs in the operator-graph closure and the
entire output in the excluded subspace. -/
structure SectorCorner (X τ H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (energy mass : X → ℝ) where
  /-- Observable action on a simple charge. -/
  source : τ → H →L[ℂ] H
  /-- Observable action on the tested representation. -/
  target : τ → K →L[ℂ] K
  /-- Irreducibility on the source. -/
  irreducible : ∀ S : H →L[ℂ] H, (∀ i, source i * S = S * source i) → ∃ c : ℂ, S = c • 1
  /-- A trial vector paired with its energy derivative. -/
  trial : H → H → Prop
  /-- An unnormalized inclusion, possibly zero. -/
  insert : H →L[ℂ] K
  /-- Pull observables back through the inclusion. -/
  move : ∀ i, target i ∘L insert = insert ∘L source i
  /-- Pull observables back through its adjoint. -/
  back : ∀ i, source i ∘L insert.adjoint = insert.adjoint ∘L target i
  /-- Local preparations, energy derivatives and excluded components. -/
  prepare : X → K × K × K
  /-- Local energy reading. -/
  read : ∀ i, energy i = (⟪(prepare i).2.1, (prepare i).1⟫_ℂ).re
  /-- Squared norm in the excluded component. -/
  norm : ∀ i, mass i = ‖(prepare i).2.2‖ ^ 2
  /-- Approximation of trial pairs in the excluded subspace. -/
  core : ∀ v w, trial v w →
    (insert v, insert w, insert v) ∈ closure (Set.range prepare)

variable {energy mass : X → ℝ} {δ : ℝ}

/-- A fixed floor on local tests persists in every nonzero excluded
corner. No division by the number of copies appears. -/
theorem SectorCorner.threshold (C : SectorCorner X τ H K energy mass)
    (nz : C.insert ≠ 0) (floor : ∀ i, δ * mass i ≤ energy i) :
    HasEnergyThreshold C.trial 0 δ := by
  obtain ⟨r, hr, ip⟩ := scaled C.irreducible nz C.move C.back
  have norm (u) : ‖C.insert u‖ ^ 2 = r * ‖u‖ ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using congrArg Complex.re (ip u u)
  let S : Set (K × K × K) :=
    {q | δ * ‖q.2.2‖ ^ 2 ≤ (⟪q.2.1, q.1⟫_ℂ).re}
  have cover : closure (Set.range C.prepare) ⊆ S := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop))
    rintro _ ⟨i, rfl⟩
    change δ * ‖(C.prepare i).2.2‖ ^ 2 ≤ (⟪(C.prepare i).2.1, (C.prepare i).1⟫_ℂ).re
    rw [← C.norm, ← C.read]
    exact floor i
  intro v w h
  have le : δ * ‖C.insert v‖ ^ 2 ≤ (⟪C.insert w, C.insert v⟫_ℂ).re := cover (C.core v w h)
  rw [norm, ip, Complex.re_ofReal_mul, mul_left_comm] at le
  simpa using (mul_le_mul_iff_right₀ hr).mp le

omit [CompleteSpace K] in
/-- Compression by a possibly singular extension map preserves
approximation of trial pairs. Only its values on the chosen corner
matter. In particular no estimate on the inverse map is needed. -/
theorem compressed_core {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (x y : X → G) (Q D : G →L[ℂ] K) (v w : G)
    (hv : (v, w) ∈ closure (Set.range fun i ↦ (x i, y i))) (eq : D v = Q v) :
    (Q v, Q w, Q v) ∈ closure (Set.range fun i ↦ (Q (x i), Q (y i), D (x i))) := by
  let f : G × G → K × K × K := fun a ↦ (Q a.1, Q a.2, D a.1)
  have cont : Continuous f := by unfold f; fun_prop
  have mem := image_closure_subset_closure_image cont
    (Set.mem_image_of_mem f hv)
  simpa only [← Set.range_comp, Function.comp_def, f, eq] using mem

/-- Existence of a compatible extension satisfying every local energy
test is closed. The index of the local fields may be infinite. -/
theorem tests_closed {T W : Type*} [TopologicalSpace T] [TopologicalSpace W] [CompactSpace W]
    {fit : T → W → Prop} {E M : T → W → X → ℝ}
    (marginal : IsClosed {p : T × W | fit p.1 p.2})
    (read : ∀ i, Continuous fun p : T × W ↦ E p.1 p.2 i)
    (norm : ∀ i, Continuous fun p : T × W ↦ M p.1 p.2 i) (δ : ℝ) :
    IsClosed {t | ∃ z, fit t z ∧ ∀ i, δ * M t z i ≤ E t z i} := by
  let S := {p : T × W | fit p.1 p.2} ∩
    ⋂ i, {p : T × W | δ * M p.1 p.2 i ≤ E p.1 p.2 i}
  have hs : IsClosed S := marginal.inter (isClosed_iInter fun i ↦
    isClosed_le (continuous_const.mul (norm i)) (read i))
  have eq : {t | ∃ z, fit t z ∧ ∀ i, δ * M t z i ≤ E t z i} = Prod.fst '' S := by
    ext t
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Set.mem_inter_iff,
      Set.mem_iInter]
    simp
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hs

/-- Sufficient algebraic input for closedness of a fixed embedding.
Every actual embedding must yield a test state. If the embedding is
impossible, each compatible state, even a mixed one, must expose
some nonzero excluded corner of a sector below the chosen resolution. -/
theorem embedding_closed {T W V : Type*} [TopologicalSpace T] [TopologicalSpace W]
    [CompactSpace W] [LE V] {q : T → V} {v : V}
    {fit : T → W → Prop} {E M : T → W → X → ℝ}
    (marginal : IsClosed {p : T × W | fit p.1 p.2})
    (read : ∀ i, Continuous fun p : T × W ↦ E p.1 p.2 i)
    (norm : ∀ i, Continuous fun p : T × W ↦ M p.1 p.2 i)
    (realize : ∀ t, v ≤ q t → ∃ z, fit t z ∧ ∀ i, δ * M t z i ≤ E t z i)
    (separate : ∀ t z, fit t z → ¬ v ≤ q t →
      ∃ C : SectorCorner X τ H K (E t z) (M t z),
        C.insert ≠ 0 ∧ ¬ HasEnergyThreshold C.trial 0 δ) :
    IsClosed {t | v ≤ q t} := by
  have eq : {t | v ≤ q t} = {t | ∃ z, fit t z ∧ ∀ i, δ * M t z i ≤ E t z i} := by
    ext t
    refine ⟨realize t, ?_⟩
    rintro ⟨z, hz, le⟩
    by_contra h
    obtain ⟨C, nz, low⟩ := separate t z hz h
    exact low (C.threshold nz le)
  rw [eq]
  exact tests_closed marginal read norm δ

end MPOTensor.ChargeResolution
