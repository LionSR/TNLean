/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryChargeTest
public import TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargePath

import Mathlib.Data.Finset.Sum

/-!
# Finite rejection certificates for the boundary graph

Test candidate boundary algebras by looking for compatible extension
states. When every such state exposes a low excluded sector, finitely
many local tests suffice to reject the candidate, even for nearby data.

The path obstruction can be decided from these *negative* certificates
in the following precise sense. Assume the spectral and algebraic inputs
for the given model. Its initial vertex admits no directed walk to the
target set if and only if every candidate with the same allowed support
and a walk to the target can be rejected on one finite family of tests.
Passing a finite family is not a positive certificate.
-/

@[expose] public section

noncomputable section

open Filter Topology Relation

namespace MPOTensor.ChargeResolution

variable {T W X : Type*} [TopologicalSpace T] [TopologicalSpace W] [CompactSpace W]
  {δ : ℝ} {t : T}

/-- A finite family of violations valid in a neighborhood of the
observed data. The compatible extensions at nearby points need not be
related to those at the starting point. -/
theorem finite_violation {fit : T → W → Prop} {E M : T → W → X → ℝ}
    (marginal : IsClosed {p : T × W | fit p.1 p.2})
    (read : ∀ i, Continuous fun p : T × W ↦ E p.1 p.2 i)
    (norm : ∀ i, Continuous fun p : T × W ↦ M p.1 p.2 i)
    (bad : ∀ z, fit t z → ¬ ∀ i, δ * M t z i ≤ E t z i) :
    ∃ F : Finset X, ∀ᶠ u in 𝓝 t, ∀ z, fit u z → ∃ i ∈ F, E u z i < δ * M u z i := by
  have cont : Continuous fun z : W ↦ (t, z) := continuous_const.prodMk continuous_id
  have comp : IsCompact {z | fit t z} := (marginal.preimage cont).isCompact
  let U (i : X) := {z | E t z i < δ * M t z i}
  have o (i) : IsOpen (U i) :=
    isOpen_lt ((read i).comp cont) (continuous_const.mul ((norm i).comp cont))
  have cover : {z | fit t z} ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i, hi⟩ := not_forall.mp (bad z hz)
    exact Set.mem_iUnion.mpr ⟨i, lt_of_not_ge hi⟩
  obtain ⟨F, hF⟩ := comp.elim_finite_subcover U o cover
  have closed : IsClosed {u | ∃ z, fit u z ∧ ∀ i : F, δ * M u z i ≤ E u z i} :=
    tests_closed (E := fun u z (i : F) ↦ E u z i) (M := fun u z (i : F) ↦ M u z i)
      marginal (fun i ↦ read i) (fun i ↦ norm i) δ
  have miss : ¬ ∃ z, fit t z ∧ ∀ i : F, δ * M t z i ≤ E t z i := by
    rintro ⟨z, hz, le⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hF hz)
    obtain ⟨mem, fail⟩ := Set.mem_iUnion.mp hi
    exact (le ⟨i, mem⟩).not_gt fail
  refine ⟨F, ?_⟩
  filter_upwards [closed.isOpen_compl.mem_nhds miss] with u hu
  intro z hz
  have notall : ¬ ∀ i : F, δ * M u z i ≤ E u z i := fun h ↦ hu ⟨z, hz, h⟩
  obtain ⟨i, hi⟩ := not_forall.mp notall
  exact ⟨i, i.property, lt_of_not_ge hi⟩

variable {V χ : Type*} [PartialOrder V] {Γ : V → Set χ}
  {count : V → ℕ} {k : ℕ} {goal : Set V} {b q : V}

/-- The target may consist of all Lagrangians, or any selected subset. -/
def Reaches (Γ : V → Set χ) (count : V → ℕ) (k : ℕ) (goal : Set V) (b : V) : Prop :=
  ∃ c ∈ goal, ReflTransGen (Edge Γ count k) b c

/-- Instead of knowing the initial zero-set vertex, it suffices to test
inclusions into its finite-resolution subalgebra. -/
theorem reaches_iff (anti : Antitone Γ) (mono : Monotone count) (cap : count b ≤ k)
    (below : q ≤ b) (support : Γ q ⊆ Γ b) :
    Reaches Γ count k goal b ↔
      ∃ v, Γ v ⊆ Γ b ∧ Reaches Γ count k goal v ∧ v ≤ q := by
  constructor
  · rintro ⟨c, hc, path⟩
    have step : Edge Γ count k q b :=
      ⟨(mono below).trans cap, cap, .inl below, anti below⟩
    exact ⟨q, support, ⟨c, hc, path.head step⟩, le_rfl⟩
  · rintro ⟨v, hs, ⟨c, hc, path⟩, le⟩
    have hv := le.trans below
    have step : Edge Γ count k b v := ⟨cap, (mono hv).trans cap, .inr hv, hs⟩
    exact ⟨c, hc, path.head step⟩

variable {D τ H K : Type*}

/-- Only finitely many marginal readings are needed as well as finitely
many energy tests. The discrepancies vanish on a compatible marginal. -/
theorem finite_local {A : T → W → D → ℝ} {E M : T → W → X → ℝ}
    (marginal : ∀ d, Continuous fun p : T × W ↦ A p.1 p.2 d)
    (read : ∀ i, Continuous fun p : T × W ↦ E p.1 p.2 i)
    (norm : ∀ i, Continuous fun p : T × W ↦ M p.1 p.2 i)
    (bad : ∀ z, (∀ d, A t z d = 0) → ¬ ∀ i, δ * M t z i ≤ E t z i) :
    ∃ (F : Finset D) (G : Finset X), ∀ᶠ u in 𝓝 t, ∀ z,
      (∀ d ∈ F, A u z d = 0) → ∃ i ∈ G, E u z i < δ * M u z i := by
  let e (u : T) (z : W) : D ⊕ X → ℝ := Sum.elim (fun d ↦ -|A u z d|) (E u z)
  let m (u : T) (z : W) : D ⊕ X → ℝ := Sum.elim (fun _ ↦ 0) (M u z)
  have ce (i) : Continuous fun p : T × W ↦ e p.1 p.2 i := by
    cases i with
    | inl d => exact (marginal d).abs.neg
    | inr j => exact read j
  have cm (i) : Continuous fun p : T × W ↦ m p.1 p.2 i := by
    cases i with
    | inl d => exact continuous_const
    | inr j => exact norm j
  have fail (z : W) (_ : True) : ¬ ∀ i, δ * m t z i ≤ e t z i := by
    intro h
    apply bad z _ (fun i ↦ h (.inr i))
    intro d
    simpa [e, m] using h (.inl d)
  obtain ⟨F, hF⟩ := finite_violation (fit := fun _ _ ↦ True)
    (by simp) ce cm fail
  refine ⟨F.toLeft, F.toRight, ?_⟩
  filter_upwards [hF] with u hu
  intro z compatible
  obtain ⟨i, hi, lt⟩ := hu z trivial
  cases i with
  | inl d =>
    have zero := compatible d (Finset.mem_toLeft.mpr hi)
    simp [e, m, zero] at lt
  | inr i => exact ⟨i, Finset.mem_toRight.mpr hi, lt⟩

variable [Finite V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The graph obstruction has a robust finite certificate. Both the
marginal and the energy tests can be truncated. The algebraic input is
realizability in one direction, and a low excluded corner for every
attempted extension of a forbidden embedding in the other direction. -/
theorem finite_obstruction_iff (anti : Antitone Γ) (mono : Monotone count)
    (cap : count b ≤ k) (below : q ≤ b) (support : Γ q ⊆ Γ b)
    {A : V → T → W → D → ℝ} {E M : V → T → W → X → ℝ}
    (marginal : ∀ v d, Continuous fun p : T × W ↦ A v p.1 p.2 d)
    (read : ∀ v i, Continuous fun p : T × W ↦ E v p.1 p.2 i)
    (norm : ∀ v i, Continuous fun p : T × W ↦ M v p.1 p.2 i)
    (realize : ∀ v, v ≤ q → ∃ z, (∀ d, A v t z d = 0) ∧ ∀ i, δ * M v t z i ≤ E v t z i)
    (separate : ∀ v z, (∀ d, A v t z d = 0) → ¬ v ≤ q →
      ∃ C : SectorCorner X τ H K (E v t z) (M v t z),
        C.insert ≠ 0 ∧ ¬ HasEnergyThreshold C.trial 0 δ) :
    ¬ Reaches Γ count k goal b ↔
      ∃ (F : V → Finset D) (G : V → Finset X), ∀ᶠ u in 𝓝 t,
        ∀ v, Γ v ⊆ Γ b → Reaches Γ count k goal v →
        ∀ z, (∀ d ∈ F v, A v u z d = 0) →
          ∃ i ∈ G v, E v u z i < δ * M v u z i := by
  rw [reaches_iff anti mono cap below support]
  constructor
  · intro no
    have each (v) : ∃ (F : Finset D) (G : Finset X), ∀ᶠ u in 𝓝 t,
        Γ v ⊆ Γ b → Reaches Γ count k goal v →
        ∀ z, (∀ d ∈ F, A v u z d = 0) → ∃ i ∈ G, E v u z i < δ * M v u z i := by
      by_cases hv : Γ v ⊆ Γ b ∧ Reaches Γ count k goal v
      · have bad (z) (hz : ∀ d, A v t z d = 0) : ¬ ∀ i, δ * M v t z i ≤ E v t z i := by
          obtain ⟨C, nz, low⟩ := separate v z hz (fun h ↦ no ⟨v, hv.1, hv.2, h⟩)
          exact fun h ↦ low (C.threshold nz h)
        obtain ⟨F, G, h⟩ := finite_local (marginal v) (read v) (norm v) bad
        exact ⟨F, G, h.mono fun _ good _ _ ↦ good⟩
      · exact ⟨∅, ∅, Eventually.of_forall fun _ h1 h2 ↦ (hv ⟨h1, h2⟩).elim⟩
    choose F G h using each
    exact ⟨F, G, eventually_all.mpr h⟩
  · rintro ⟨F, G, h⟩ ⟨v, hv, path, le⟩
    obtain ⟨z, hz, ok⟩ := realize v le
    obtain ⟨i, _, lt⟩ := h.self_of_nhds v hv path z (fun d _ ↦ hz d)
    exact lt.not_ge (ok i)

end MPOTensor.ChargeResolution
