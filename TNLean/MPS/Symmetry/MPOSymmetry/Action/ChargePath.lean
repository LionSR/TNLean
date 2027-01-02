/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargeResolution
public import Mathlib.Topology.UnitInterval

/-!
# Paths preserving positive charge thresholds

A finite poset of possible boundary algebras carries an antitone set of
tracked soft labels. Inclusion may always be followed in its forward
direction. The reverse direction is available when it keeps every
tracked absence. We prove that a continuously parameterized family with
closed embedding tests at each fixed energy resolution forces a walk in
this directed graph. The bound on the number of physical sectors applies
also to all intermediate vertices in the walk.

The input about algebras is explicitly separated from the threshold
test. In particular the zero-resolution assignment need not be continuous,
and the fusion rings and their ranks can vary with time.
-/

@[expose] public section

noncomputable section

open Filter Topology Relation
open scoped unitInterval

namespace MPOTensor.ChargeResolution

variable {V χ : Type*} [PartialOrder V]

/-- An inclusion in either direction respecting the count bound and
introducing no previously absent tracked labels. -/
def Edge (Γ : V → Set χ) (count : V → ℕ) (k : ℕ) (v w : V) : Prop :=
  count v ≤ k ∧ count w ≤ k ∧ (v ≤ w ∨ w ≤ v) ∧ Γ w ⊆ Γ v

variable [Finite V] {q : I → ℝ → V} {b : I → V} {Γ : V → Set χ}
  {count : V → ℕ} {k : ℕ}

/-- The closed sets of times admitting a specified embedding determine
a local upper bound, with no topology needed on the algebra poset. -/
theorem near_le (closed : ∀ δ > 0, ∀ v, IsClosed {t | v ≤ q t δ})
    (t : I) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in 𝓝 t, q u δ ≤ q t δ := by
  have all : ∀ᶠ u in 𝓝 t, ∀ v, v ≤ q u δ → v ≤ q t δ := by
    refine eventually_all.mpr fun v ↦ ?_
    by_cases h : v ≤ q t δ
    · exact Eventually.of_forall fun _ _ ↦ h
    · have avoid : ∀ᶠ u in 𝓝 t, ¬ v ≤ q u δ :=
        (closed δ hd v).isOpen_compl.mem_nhds h
      exact avoid.mono fun _ hu le ↦ (hu le).elim
  exact all.mono fun u hu ↦ hu (q u δ) le_rfl

/-- A uniform bound in every future interval on the detectable labels
forces reachability in the finite graph. We require closedness only at
a *fixed* positive resolution. -/
theorem walk (anti : Antitone Γ) (mono : Monotone count)
    (cap : ∀ t, count (b t) ≤ k)
    (below : ∀ t δ, 0 < δ → q t δ ≤ b t)
    (stable : ∀ t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), q t δ = b t)
    (closed : ∀ δ > 0, ∀ v, IsClosed {t | v ≤ q t δ})
    (future : ∀ t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ≥ t, Γ (q u δ) ⊆ Γ (b t)) :
    ReflTransGen (Edge Γ count k) (b 0) (b 1) := by
  let R : Set I := {u | ReflTransGen (Edge Γ count k) (b 0) (b u)}
  have init : (0 : I) ∈ R := ReflTransGen.refl
  obtain ⟨t, ht, top⟩ := isClosed_closure.isCompact.exists_isGreatest
    (show (closure R).Nonempty from ⟨0, subset_closure init⟩)
  -- A frequently occurring vertex lets us choose the resolution once,
  -- even when the individual thresholds are not continuous.
  have arrived : t ∈ R := by
    by_contra miss
    have frequent : ∃ᶠ u in 𝓝 t, ∃ v, u ∈ R ∧ b u = v :=
      (mem_closure_iff_frequently.mp ht).mono fun u hu ↦ ⟨b u, hu, rfl⟩
    obtain ⟨v, hv⟩ := frequently_exists.mp frequent
    obtain ⟨s, hs, hsv⟩ := hv.exists
    have st : s < t := lt_of_le_of_ne (top (subset_closure hs))
      (fun h ↦ miss (h ▸ hs))
    have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hd, eq, keep⟩ := (pos.and ((stable t).and (future s))).exists
    obtain ⟨u, ⟨hu, huv⟩, su, le⟩ :=
      (hv.and_eventually ((eventually_gt_nhds st).and (near_le closed t hd))).exists
    have low := below u δ hd
    have high : q u δ ≤ b t := le.trans_eq eq
    have cost := (mono low).trans (cap u)
    have small : Γ (q u δ) ⊆ Γ (b u) := (huv.trans hsv.symm).symm ▸ keep u su.le
    have r : ReflTransGen (Edge Γ count k) (b 0) (b u) := hu
    exact miss ((r.tail ⟨cap u, cost, .inr low, small⟩).tail
      ⟨cost, cap t, .inl high, anti high⟩)
  -- Unless this was the final time, a resolution at t extends the walk.
  by_cases last : t = 1
  · exact (show (1 : I) ∈ R from last ▸ arrived)
  have lt : t < 1 := lt_of_le_of_ne (unitInterval.le_one t) last
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hd, eq, keep⟩ := (pos.and ((stable t).and (future t))).exists
  obtain ⟨v, tv, inside⟩ := exists_Ico_subset_of_mem_nhds (near_le closed t hd) ⟨1, lt⟩
  obtain ⟨u, tu, uv⟩ := exists_between tv
  have high : q u δ ≤ b t := (inside (show u ∈ Set.Ico t v from ⟨tu.le, uv⟩)).trans_eq eq
  have low := below u δ hd
  have cost := (mono low).trans (cap u)
  have r : ReflTransGen (Edge Γ count k) (b 0) (b t) := arrived
  have next : u ∈ R :=
    (r.tail ⟨cap t, cost, .inr high, keep u tu.le⟩).tail
      ⟨cost, cap u, .inl low, anti low⟩
  exact (tu.not_ge (top (subset_closure next))).elim

variable [Finite χ] {g : I → χ → ℝ} {M : ℝ}

omit [Finite V] [PartialOrder V] in
/-- The tracked labels may be all charges, or just a list initially
absent. Holding each positive full threshold away from zero on its
remaining time interval gives one resolution valid on that interval. -/
theorem future_support
    (soft : ∀ t x, x ∈ Γ (b t) ↔ g t x = 0)
    (nn : ∀ t x, 0 ≤ g t x)
    (persist : ∀ t x, 0 < g t x → ∃ ε > 0, ∀ u ≥ t, ε ≤ g u x)
    (bound : ∀ t δ, 0 < δ → ∀ x ∈ Γ (q t δ), g t x < M * δ)
    (t : I) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ≥ t, Γ (q u δ) ⊆ Γ (b t) := by
  have all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, ∀ u ≥ t, x ∈ Γ (q u δ) → x ∈ Γ (b t) := by
    refine eventually_all.mpr fun x ↦ ?_
    by_cases h : x ∈ Γ (b t)
    · exact Eventually.of_forall fun _ _ _ _ ↦ h
    have pos := lt_of_le_of_ne (nn t x) (Ne.symm (mt (soft t x).mpr h))
    obtain ⟨ε, he, low⟩ := persist t x pos
    have small : ∀ᶠ δ in 𝓝 (0 : ℝ), M * δ < ε :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_lt_nhds (by simpa using he : M * 0 < ε))
    have right : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    filter_upwards [right, small.filter_mono nhdsWithin_le_nhds] with δ hd hδ
    exact fun u tu hx ↦ ((hδ.trans_le (low u tu)).not_ge (bound u δ hd x hx).le).elim
  exact all.mono fun _ h u tu x hx ↦ h x u tu hx

/-- A path with a persistent charge floor yields a graph walk. The
finite fusion rules and price table may change with time, including
changes in the number of simple sectors. The hit hypothesis supplies a
constituent of the full bulk label in the generated subcategory. -/
theorem walk_of_fusion {ι : I → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    {N : ∀ t, ι t → ι t → ι t → ℕ} {e : ∀ t, ι t} {dual : ∀ t, ι t → ι t}
    {p : ∀ t, ι t → ℝ} (hN : ∀ t, IsFusionRing (N t) (e t) (dual t))
    (unit : ∀ t, p t (e t) = 0)
    (sub : ∀ t i j l, 0 < N t i j l → p t l ≤ p t i + p t j)
    (rank : ∀ t, (Fintype.card (ι t) : ℝ) ≤ M)
    (anti : Antitone Γ) (mono : Monotone count) (cap : ∀ t, count (b t) ≤ k)
    (below : ∀ t δ, 0 < δ → q t δ ≤ b t)
    (stable : ∀ t, ∀ᶠ δ in 𝓝[>] (0 : ℝ), q t δ = b t)
    (closed : ∀ δ > 0, ∀ v, IsClosed {t | v ≤ q t δ})
    (soft : ∀ t x, x ∈ Γ (b t) ↔ g t x = 0)
    (nn : ∀ t x, 0 ≤ g t x)
    (persist : ∀ t x, 0 < g t x → ∃ ε > 0, ∀ u ≥ t, ε ≤ g u x)
    (hit : ∀ t δ, 0 < δ → ∀ x ∈ Γ (q t δ),
      ∃ a ∈ generated (N t) (e t) (p t) δ, g t x ≤ p t a) :
    ReflTransGen (Edge Γ count k) (b 0) (b 1) := by
  refine walk anti mono cap below stable closed
    (future_support (M := M) soft nn persist ?_)
  exact fun t δ hd x hx ↦ full_lt (hN t) (unit t) (sub t) hd (rank t) (hit t δ hd x hx)

end MPOTensor.ChargeResolution
