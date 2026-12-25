/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.ExplicitClusterMPOSegments
public import TNLean.MPS.Operator.Periodic.TraceChainOperator

/-!
# Explicit piecewise signaling MPO tensor for the cluster expansion (`eq:Atensor`)

This file constructs the explicit piecewise finite-bond matrix product operator tensor
(`eq:Atensor`) for the nearest-neighbour interaction-label cluster truncation on `N + 1` sites
of local dimension `q ≥ 1` with cutoff `r ≥ 1`, following Arad, Landau, Vazirani and Vidick (ALVV),
arXiv:1602.08828v2, Theorem `thm:cluster`, lines 1298–1302 and proof lines 2036–2118
(`eq:Atensor`, lines 2078–2094).

**Local fix (interaction-label cutoff):** this formalization targets the interaction-label
truncation `ClusterExpansion.truncatedExp (SimpleGraph.pathGraph N) (fun C ↦ r ≤ C.card) h β`,
whose connected clusters of `1 ≤ m < r` consecutive bond labels correspond to physical segments
of width `2 ≤ ℓ = m + 1 ≤ r` sites; it does not formalize the source's minimal physical-support
selector or computational running time. Also, in Case 1 of `eq:Atensor` (line 2082), the segment
starting site is `a - k₁` in 0-based coordinates (matching `a - k₁` in 1-based coordinates for
`k₁` transmitted from site `a - 1`, correcting the printed `a - k₁ + 1`).
See `docs/paper-gaps/alvv16_cluster_approximation.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ClusterSignalState`: the virtual signaling bond index `(ℓ, k, α)`.
* `TNLean.MPS.AreaLaw.explicitClusterBulkTensor`: the explicit 4-case piecewise signaling tensor
  `eq:Atensor` (lines 2078–2094).
* `TNLean.MPS.AreaLaw.explicitClusterMPOTensorOnStates`: the chain of signaling tensors with
  left-boundary projection and right-boundary collapse (lines 2102–2112).
* `TNLean.MPS.AreaLaw.explicitClusterMPOTensor`: the same explicit tensor zero-padded into
  `MPOTensor q (r ^ 2 * q ^ r)`.

## Main results

* `TNLean.MPS.AreaLaw.card_clusterSignalState_le`: `Fintype.card (ClusterSignalState r q) ≤
  r ^ 2 * q ^ r` for `0 < r`.
* `TNLean.MPS.AreaLaw.trace_explicitClusterMPOTensorOnStates_eq`: exact trace contraction of
  `explicitClusterMPOTensorOnStates` to the cluster truncation.
* `TNLean.MPS.AreaLaw.traceChainOperator_explicitClusterMPOTensor_eq`: exact contraction of
  `explicitClusterMPOTensor` via `MPOTensor.traceChainOperator · 1`.
-/

@[expose] public section

open Finset Matrix SimpleGraph ClusterExpansion

namespace TNLean.MPS.AreaLaw

/-! ## Virtual signaling states and explicit `eq:Atensor` -/

section SignalingTensor

/-- The virtual signaling bond index `(ℓ, k, α)` of `eq:Atensor`:
either idle (`width = 0, pos = 0`) or active (`2 ≤ width ≤ r, 1 ≤ pos ≤ width`), together with
a local segment virtual bond index `bond : Fin (q ^ r)`.
ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines 2044–2058. -/
@[ext]
structure ClusterSignalState (r q : ℕ) where
  /-- Width `ℓ` of the active segment, or `0` when idle. -/
  width : ℕ
  /-- 1-based position `k` within the active segment, or `0` when idle. -/
  pos : ℕ
  /-- Either idle `(0, 0)` or `2 ≤ width ≤ r` and `1 ≤ pos ≤ width`. -/
  valid : (width = 0 ∧ pos = 0) ∨ (2 ≤ width ∧ width ≤ r ∧ 1 ≤ pos ∧ pos ≤ width)
  /-- Local segment MPO virtual bond index `α`. -/
  bond : Fin (q ^ r)
  deriving DecidableEq

namespace ClusterSignalState

variable {r q : ℕ}

instance : Fintype (ClusterSignalState r q) :=
  Fintype.ofEquiv
    ({ p : Fin (r + 1) × Fin (r + 1) //
        (p.1.val = 0 ∧ p.2.val = 0) ∨
        (2 ≤ p.1.val ∧ 1 ≤ p.2.val ∧ p.2.val ≤ p.1.val) } × Fin (q ^ r))
    { toFun := fun x ↦
        ⟨x.1.val.1.val, x.1.val.2.val, by
          rcases x.1.property with h0 | h2
          · exact Or.inl h0
          · exact Or.inr ⟨h2.1, Nat.le_of_lt_succ x.1.val.1.isLt, h2.2.1, h2.2.2⟩, x.2⟩
      invFun := fun s ↦
        ⟨⟨(⟨s.width, by rcases s.valid with ⟨h0, _⟩ | h2 <;> omega⟩,
           ⟨s.pos, by rcases s.valid with ⟨_, h0⟩ | h2 <;> omega⟩), by
          rcases s.valid with h0 | h2
          · exact Or.inl h0
          · exact Or.inr ⟨h2.1, h2.2.2.1, h2.2.2.2⟩⟩, s.bond⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- The distinguished idle state `(ℓ = 0, k = 0, α = 0)`. -/
def idle (hq : 1 ≤ q) : ClusterSignalState r q :=
  ⟨0, 0, Or.inl ⟨rfl, rfl⟩, ⟨0, pow_pos hq r⟩⟩

end ClusterSignalState

/-- The virtual signaling space has cardinality at most `r ^ 2 * q ^ r` for every `r ≥ 1`.
ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines 2114–2115. -/
theorem card_clusterSignalState_le {r q : ℕ} (hr : 0 < r) :
    Fintype.card (ClusterSignalState r q) ≤ r ^ 2 * q ^ r := by
  let f : ClusterSignalState r q → (Fin r × Fin r) × Fin (q ^ r) := fun s ↦
    (if h0 : s.width = 0 then (⟨0, hr⟩, ⟨0, hr⟩)
     else
       (⟨s.width - 1, by rcases s.valid with ⟨hw, _⟩ | h2 <;> omega⟩,
        ⟨s.pos - 1, by rcases s.valid with ⟨hw, _⟩ | h2 <;> omega⟩),
     s.bond)
  have hinj : Function.Injective f := by
    intro s t hst
    have hbond : s.bond = t.bond := congrArg Prod.snd hst
    have hpair := congrArg Prod.fst hst
    dsimp only [f] at hpair
    split_ifs at hpair with hs ht ht
    · rcases s.valid with ⟨_, hs0⟩ | _
      · rcases t.valid with ⟨_, ht0⟩ | _
        · exact ClusterSignalState.ext (hs.trans ht.symm) (hs0.trans ht0.symm) hbond
        · omega
      · omega
    · have h1 := congrArg (fun p : Fin r × Fin r ↦ p.1.val) hpair
      dsimp only at h1; rcases t.valid with ⟨_, _⟩ | _ <;> omega
    · have h1 := congrArg (fun p : Fin r × Fin r ↦ p.1.val) hpair
      dsimp only at h1; rcases s.valid with ⟨_, _⟩ | _ <;> omega
    · have h1 := congrArg (fun p : Fin r × Fin r ↦ p.1.val) hpair
      have h2 := congrArg (fun p : Fin r × Fin r ↦ p.2.val) hpair
      dsimp only at h1 h2
      rcases s.valid with ⟨_, _⟩ | _
      · omega
      · rcases t.valid with ⟨_, _⟩ | _
        · omega
        · exact ClusterSignalState.ext (by omega) (by omega) hbond
  simpa [Fintype.card_prod, Fintype.card_fin, pow_two] using
    Fintype.card_le_of_injective f hinj

/-- The explicit 4-case piecewise signaling tensor `eq:Atensor` at site `a : Fin (N + 1)`:
1. Continuing a segment (`k₁ < ℓ₁`, `ℓ₂ = ℓ₁`, `k₂ = k₁ + 1`): applies the local tensor of
   `I(ℓ₁, a - k₁)` at local site `k₁`.
2. Starting a new segment (`k₁ = ℓ₁`, `2 ≤ ℓ₂ ≤ r`, `a + ℓ₂ ≤ N + 1`, `k₂ = 1`): applies the
   local tensor of `I(ℓ₂, a)` at local site `0`.
3. Empty site (`k₁ = ℓ₁`, `ℓ₂ = k₂ = 0`, `α₁ = α₂ = 0`): Kronecker delta `δ_{i, j}`.
4. Otherwise `0`.
ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, `eq:Atensor`, lines 2078–2094. -/
noncomputable def explicitClusterBulkTensor {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (a : Fin (N + 1)) :
    MPTensor (Fin q × Fin q) (ClusterSignalState r q) :=
  fun (i, j) s₁ s₂ ↦
    if hcont : s₁.pos < s₁.width ∧ s₁.pos ≤ a.val ∧
        a.val - s₁.pos + s₁.width ≤ N + 1 ∧
        s₂.width = s₁.width ∧ s₂.pos = s₁.pos + 1 then
      let I : ClusterSegment N r :=
        ⟨a.val - s₁.pos, s₁.width,
          by rcases s₁.valid with ⟨h0, _⟩ | h2 <;> omega,
          by rcases s₁.valid with ⟨h0, _⟩ | h2 <;> omega,
          hcont.2.2.1⟩
      clusterSegmentMPOTensor hq h hs I β ⟨s₁.pos, hcont.1⟩ (i, j) s₁.bond s₂.bond
    else if hstart : s₁.pos = s₁.width ∧ 2 ≤ s₂.width ∧
        a.val + s₂.width ≤ N + 1 ∧ s₂.pos = 1 then
      let I : ClusterSegment N r :=
        ⟨a.val, s₂.width, hstart.2.1,
          by rcases s₂.valid with ⟨h0, _⟩ | h2 <;> omega,
          hstart.2.2.1⟩
      clusterSegmentMPOTensor hq h hs I β ⟨0, by dsimp only [I]; omega⟩ (i, j) s₁.bond s₂.bond
    else if s₁.pos = s₁.width ∧ s₂.width = 0 ∧ s₂.pos = 0 ∧
        s₁.bond.val = 0 ∧ s₂.bond.val = 0 then
      if i = j then 1 else 0
    else
      0

private theorem explicitClusterBulkTensor_apply_idle {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (a : Fin (N + 1)) (i j : Fin q) (s₁ s₂ : ClusterSignalState r q)
    (hs₂0 : s₂.width = 0) :
    explicitClusterBulkTensor hq h hs β a (i, j) s₁ s₂ =
      if s₁.pos = s₁.width ∧ s₁.bond.val = 0 ∧ s₂.bond.val = 0 ∧ i = j then 1 else 0 := by
  have hs₂p : s₂.pos = 0 := by rcases s₂.valid with ⟨_, hp⟩ | h2 <;> omega
  dsimp only [explicitClusterBulkTensor]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  by_cases h1 : s₁.pos = s₁.width ∧ s₁.bond.val = 0 ∧ s₂.bond.val = 0
  · rw [ite_eq_left ⟨h1.1, hs₂0, hs₂p, h1.2.1, h1.2.2⟩]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, hij⟩]
    · rw [ite_eq_right hij, ite_eq_right fun h' ↦ hij h'.2.2.2]
  · rw [ite_eq_right fun h' ↦ h1 ⟨h'.1, h'.2.2.2.1, h'.2.2.2.2⟩,
      ite_eq_right fun h' ↦ h1 ⟨h'.1, h'.2.1, h'.2.2.1⟩]

private theorem explicitClusterBulkTensor_apply_start {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (a : Fin (N + 1)) (i j : Fin q) (s₁ s₂ : ClusterSignalState r q)
    (hw2 : 2 ≤ s₂.width) (hp1 : s₂.pos = 1) :
    explicitClusterBulkTensor hq h hs β a (i, j) s₁ s₂ =
      if hst : s₁.pos = s₁.width ∧ a.val + s₂.width ≤ N + 1 then
        let I : ClusterSegment N r :=
          ⟨a.val, s₂.width, hw2, by rcases s₂.valid with ⟨h0, _⟩ | h2 <;> omega, hst.2⟩
        clusterSegmentMPOTensor hq h hs I β ⟨0, by dsimp only [I]; omega⟩ (i, j) s₁.bond s₂.bond
      else 0 := by
  dsimp only [explicitClusterBulkTensor]
  have hnc1 : ¬ (s₁.pos < s₁.width ∧ s₁.pos ≤ a.val ∧
      a.val - s₁.pos + s₁.width ≤ N + 1 ∧ s₂.width = s₁.width ∧ s₂.pos = s₁.pos + 1) := by
    rintro ⟨_, _, _, _, hp⟩; rcases s₁.valid with ⟨_, h0⟩ | h2 <;> omega
  rw [dite_eq_right hnc1]
  by_cases hst : s₁.pos = s₁.width ∧ a.val + s₂.width ≤ N + 1
  · rw [dite_eq_left ⟨hst.1, hw2, hst.2, hp1⟩, dite_eq_left hst]
  · rw [dite_eq_right fun h' ↦ hst ⟨h'.1, h'.2.2.1⟩, ite_eq_right (by omega), dite_eq_right hst]

private theorem explicitClusterBulkTensor_apply_cont {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (a : Fin (N + 1)) (i j : Fin q) (s₁ s₂ : ClusterSignalState r q)
    (hp2 : 2 ≤ s₂.pos) :
    explicitClusterBulkTensor hq h hs β a (i, j) s₁ s₂ =
      if hcont : s₁.pos < s₁.width ∧ s₁.pos ≤ a.val ∧
          a.val - s₁.pos + s₁.width ≤ N + 1 ∧
          s₂.width = s₁.width ∧ s₂.pos = s₁.pos + 1 then
        let I : ClusterSegment N r :=
          ⟨a.val - s₁.pos, s₁.width,
            by rcases s₁.valid with ⟨_, _⟩ | h2 <;> omega,
            by rcases s₁.valid with ⟨_, _⟩ | h2 <;> omega,
            hcont.2.2.1⟩
        clusterSegmentMPOTensor hq h hs I β ⟨s₁.pos, hcont.1⟩ (i, j) s₁.bond s₂.bond
      else 0 := by
  dsimp only [explicitClusterBulkTensor]
  by_cases hcont : s₁.pos < s₁.width ∧ s₁.pos ≤ a.val ∧
      a.val - s₁.pos + s₁.width ≤ N + 1 ∧ s₂.width = s₁.width ∧ s₂.pos = s₁.pos + 1
  · rw [dite_eq_left hcont, dite_eq_left hcont]
  · rw [dite_eq_right hcont, dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right hcont]

/-- Left-boundary projector onto the idle state `(0, 0, 0)`.
ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines 2102–2107. -/
def leftBoundaryProj {r q : ℕ} (hq : 1 ≤ q) :
    Matrix (ClusterSignalState r q) (ClusterSignalState r q) ℂ :=
  fun s₁ s₂ ↦ if s₁ = ClusterSignalState.idle hq ∧ s₂ = ClusterSignalState.idle hq then 1 else 0

/-- Right-boundary collapse mapping the unique nonzero terminal state at site `N` to `(0, 0, 0)`.
ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines 2107–2112. -/
def rightBoundaryCollapse {r q : ℕ} (hq : 1 ≤ q) :
    Matrix (ClusterSignalState r q) (ClusterSignalState r q) ℂ :=
  fun _ s₂ ↦ if s₂ = ClusterSignalState.idle hq then 1 else 0

/-- The explicit site-dependent signaling MPO tensor on `ClusterSignalState r q`, with the
left-boundary restriction at `a = 0`, bulk `eq:Atensor` at interior sites `0 < a < N`, and
right-boundary collapse at `a = N` (combining both boundaries when `N = 0`).
ALVV, arXiv:1602.08828v2, proof of `thm:cluster`, lines 2078–2112. -/
noncomputable def explicitClusterMPOTensorOnStates {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (a : Fin (N + 1)) :
    MPTensor (Fin q × Fin q) (ClusterSignalState r q) :=
  fun xy ↦
    (if a.val = 0 then leftBoundaryProj hq else 1) *
      explicitClusterBulkTensor hq h hs β a xy *
      (if a.val = N then rightBoundaryCollapse hq else 1)

/-- At interior sites `0 < a < N`, `explicitClusterMPOTensorOnStates` is identically
`explicitClusterBulkTensor` (`eq:Atensor`). -/
theorem explicitClusterMPOTensorOnStates_interior {N q r : ℕ} (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) {a : Fin (N + 1)} (h0 : 0 < a.val) (hN : a.val < N) :
    explicitClusterMPOTensorOnStates (r := r) hq h hs β a =
      explicitClusterBulkTensor (r := r) hq h hs β a := by
  funext xy
  simp [explicitClusterMPOTensorOnStates, Nat.ne_of_gt h0, Nat.ne_of_lt hN]

/-- The explicit `eq:Atensor` MPO reindexed and zero-padded into `MPOTensor q (r ^ 2 * q ^ r)`.
ALVV, arXiv:1602.08828v2, Theorem `thm:cluster` and `eq:Atensor`, lines 1298–1302 and
2078–2118. -/
noncomputable def explicitClusterMPOTensor {N q r : ℕ} (hq : 1 ≤ q) (_hr : 0 < r)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (a : Fin (N + 1)) : MPOTensor q (r ^ 2 * q ^ r) :=
  fun xy ↦
    Matrix.zeroPad (r ^ 2 * q ^ r)
      ((explicitClusterMPOTensorOnStates hq h hs β a xy).reindex
        (Fintype.equivFin (ClusterSignalState r q))
        (Fintype.equivFin (ClusterSignalState r q)))

end SignalingTensor

/-! ## Prefix contraction proof and main theorems -/

section Contraction

variable {N q r : ℕ}

private noncomputable def segmentPrefixProd (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q)
    (I : ClusterSegment N r) (k : ℕ) (hk : k ≤ I.width) :
    Matrix (Fin (q ^ r)) (Fin (q ^ r)) ℂ :=
  (List.ofFn (fun p : Fin k ↦
    clusterSegmentMPOTensor hq h hs I β ⟨p.val, by omega⟩
      (σ ⟨I.start + p.val, by have := I.end_le; omega⟩,
       τ ⟨I.start + p.val, by have := I.end_le; omega⟩))).prod

private theorem segmentPrefixProd_congr_len (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) (I : ClusterSegment N r)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ I.width) (hk₂ : k₂ ≤ I.width) (heq : k₁ = k₂) :
    segmentPrefixProd hq h hs β σ τ I k₁ hk₁ = segmentPrefixProd hq h hs β σ τ I k₂ hk₂ := by
  subst heq; rfl

private theorem segmentPrefixProd_one (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) (I : ClusterSegment N r) :
    segmentPrefixProd hq h hs β σ τ I 1 (by have := I.two_le_width; omega) =
      clusterSegmentMPOTensor hq h hs I β ⟨0, by have := I.two_le_width; omega⟩
        (σ ⟨I.start, by have := I.two_le_width; have := I.end_le; omega⟩,
         τ ⟨I.start, by have := I.two_le_width; have := I.end_le; omega⟩) := by
  simp [segmentPrefixProd, List.ofFn_succ]

private theorem segmentPrefixProd_succ (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) (I : ClusterSegment N r) {k : ℕ} (hk : k + 1 ≤ I.width) :
    segmentPrefixProd hq h hs β σ τ I (k + 1) hk =
      segmentPrefixProd hq h hs β σ τ I k (by omega) *
        clusterSegmentMPOTensor hq h hs I β ⟨k, hk⟩
          (σ ⟨I.start + k, by have := I.end_le; omega⟩,
           τ ⟨I.start + k, by have := I.end_le; omega⟩) := by
  unfold segmentPrefixProd
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  rfl

private theorem segmentPrefixProd_full_apply_zero_zero (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) (I : ClusterSegment N r) :
    segmentPrefixProd hq h hs β σ τ I I.width le_rfl ⟨0, pow_pos hq r⟩ ⟨0, pow_pos hq r⟩ =
      clusterSegmentReducedOp h hs I β (σ ∘ I.window) (τ ∘ I.window) :=
  clusterSegmentMPOTensor_prod_apply_zero_zero hq h hs I β (σ ∘ I.window) (τ ∘ I.window)

private theorem segmentPrefixProd_full_apply_eq_zero_of_ne (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) (I : ClusterSegment N r)
    (α₁ α₂ : Fin (q ^ r)) (hα : α₂.val ≠ 0) :
    segmentPrefixProd hq h hs β σ τ I I.width le_rfl α₁ α₂ = 0 := by
  have hw := I.two_le_width
  rw [segmentPrefixProd_congr_len hq h hs β σ τ I le_rfl (by omega)
      (by omega : I.width = I.width - 1 + 1),
    segmentPrefixProd_succ hq h hs β σ τ I (k := I.width - 1) (by omega), Matrix.mul_apply]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [clusterSegmentMPOTensor_last_eq_zero hq h hs I β _ _ γ α₂ hα, mul_zero]

private noncomputable def bulkPrefixProd (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) (m : ℕ) (hm : m ≤ N + 1) :
    Matrix (ClusterSignalState r q) (ClusterSignalState r q) ℂ :=
  (List.ofFn (fun a : Fin m ↦
    explicitClusterBulkTensor (r := r) hq h hs β ⟨a.val, by omega⟩
      (σ ⟨a.val, by omega⟩, τ ⟨a.val, by omega⟩))).prod

private theorem bulkPrefixProd_succ (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) {m : ℕ} (hm : m + 1 ≤ N + 1) :
    bulkPrefixProd (r := r) hq h hs β σ τ (m + 1) hm =
      bulkPrefixProd (r := r) hq h hs β σ τ m (by omega) *
        explicitClusterBulkTensor (r := r) hq h hs β ⟨m, hm⟩ (σ ⟨m, hm⟩, τ ⟨m, hm⟩) := by
  unfold bulkPrefixProd
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  rfl

private noncomputable def bulkPrefixExpected (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q)
    (m : ℕ) (hm : m ≤ N + 1) (s : ClusterSignalState r q) : ℂ :=
  if _h0 : s.width = 0 then
    if _hm0 : m = 0 then
      if s.bond.val = 0 then 1 else 0
    else
      if s.bond.val = 0 ∧ σ ⟨m - 1, by omega⟩ = τ ⟨m - 1, by omega⟩ then
        clusterPrefixSegmentSum (r := r) h hs β σ τ (m - 1)
      else 0
  else if hfit : s.pos ≤ m ∧ m - s.pos + s.width ≤ N + 1 then
    let I : ClusterSegment N r :=
      ⟨m - s.pos, s.width,
        by rcases s.valid with ⟨hw, _⟩ | h2 <;> omega,
        by rcases s.valid with ⟨hw, _⟩ | h2 <;> omega,
        hfit.2⟩
    clusterPrefixSegmentSum (r := r) h hs β σ τ (m - s.pos) *
      segmentPrefixProd hq h hs β σ τ I s.pos
        (by dsimp only [I]; rcases s.valid with ⟨hw, _⟩ | h2 <;> omega)
        ⟨0, pow_pos hq r⟩ s.bond
  else 0

private theorem sum_finished_bulkPrefixExpected (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) (m : ℕ) (hm : m ≤ N + 1) :
    ∑ s₁ : ClusterSignalState r q with s₁.pos = s₁.width ∧ s₁.bond.val = 0,
        bulkPrefixExpected (r := r) hq h hs β σ τ m hm s₁ =
      clusterPrefixSegmentSum (r := r) h hs β σ τ m := by
  have hidleMem : ClusterSignalState.idle hq ∈
      (Finset.univ : Finset (ClusterSignalState r q)).filter
        (fun s₁ ↦ s₁.pos = s₁.width ∧ s₁.bond.val = 0) := by
    simp [ClusterSignalState.idle]
  rw [← Finset.add_sum_erase _ _ hidleMem]
  have hrest :
      ∑ s₁ ∈ ((Finset.univ : Finset (ClusterSignalState r q)).filter
          (fun s₁ ↦ s₁.pos = s₁.width ∧ s₁.bond.val = 0)).erase
          (ClusterSignalState.idle hq),
        bulkPrefixExpected (r := r) hq h hs β σ τ m hm s₁ =
      ∑ ℓ ∈ Finset.Icc 2 r,
        if hℓ : 2 ≤ ℓ ∧ ℓ ≤ r ∧ ℓ ≤ m then
          let I : ClusterSegment N r := ⟨m - ℓ, ℓ, hℓ.1, hℓ.2.1, by omega⟩
          clusterPrefixSegmentSum (r := r) h hs β σ τ (m - ℓ) *
            clusterSegmentReducedOp h hs I β (σ ∘ I.window) (τ ∘ I.window)
        else 0 := by
    refine Finset.sum_nbij' (fun s₁ ↦ s₁.width)
      (fun ℓ ↦ if hℓ : 2 ≤ ℓ ∧ ℓ ≤ r then
        ⟨ℓ, ℓ, Or.inr ⟨hℓ.1, hℓ.2, by omega, le_rfl⟩, ⟨0, pow_pos hq r⟩⟩
      else ClusterSignalState.idle hq) ?_ ?_ ?_ ?_ ?_
    · intro s₁ hs₁
      have hne := Finset.ne_of_mem_erase hs₁
      have hcond := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs₁)).2
      rcases s₁.valid with ⟨hw, hp⟩ | h2
      · exact absurd (ClusterSignalState.ext hw hp (Fin.ext hcond.2)) hne
      · exact Finset.mem_Icc.mpr ⟨h2.1, h2.2.1⟩
    · intro ℓ hℓ
      have h2 := Finset.mem_Icc.mp hℓ
      rw [dite_eq_left h2]
      refine Finset.mem_erase.mpr ⟨fun heq ↦ by
        have := congrArg ClusterSignalState.width heq
        dsimp [ClusterSignalState.idle] at this; omega,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    · intro s₁ hs₁
      have hne := Finset.ne_of_mem_erase hs₁
      have hcond := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs₁)).2
      rcases s₁.valid with ⟨hw, hp⟩ | h2
      · exact absurd (ClusterSignalState.ext hw hp (Fin.ext hcond.2)) hne
      · rw [dite_eq_left ⟨h2.1, h2.2.1⟩]
        exact ClusterSignalState.ext rfl hcond.1.symm (Fin.ext hcond.2.symm)
    · intro ℓ hℓ; rw [dite_eq_left (Finset.mem_Icc.mp hℓ)]
    · intro s₁ hs₁
      have hne := Finset.ne_of_mem_erase hs₁
      have hcond := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs₁)).2
      rcases s₁.valid with ⟨hw, hp⟩ | h2
      · exact absurd (ClusterSignalState.ext hw hp (Fin.ext hcond.2)) hne
      · unfold bulkPrefixExpected
        rw [dite_eq_right (by omega)]
        by_cases hle : s₁.width ≤ m
        · have hfit : s₁.pos ≤ m ∧ m - s₁.pos + s₁.width ≤ N + 1 := by omega
          have hℓ : 2 ≤ s₁.width ∧ s₁.width ≤ r ∧ s₁.width ≤ m := ⟨h2.1, h2.2.1, hle⟩
          rw [dite_eq_left hfit, dite_eq_left hℓ]
          have hsb : s₁.bond = ⟨0, pow_pos hq r⟩ := Fin.ext hcond.2
          have hsp : s₁.pos = s₁.width := hcond.1
          simp only [hsp, hsb]
          rw [segmentPrefixProd_full_apply_zero_zero]
        · rw [dite_eq_right (by omega), dite_eq_right fun h' ↦ hle h'.2.2]
  rw [hrest]
  cases m with
  | zero =>
    have hzero : (∑ ℓ ∈ Finset.Icc 2 r,
        if hℓ : 2 ≤ ℓ ∧ ℓ ≤ r ∧ ℓ ≤ 0 then
          let I : ClusterSegment N r := ⟨0 - ℓ, ℓ, hℓ.1, hℓ.2.1, by omega⟩
          clusterPrefixSegmentSum (r := r) h hs β σ τ (0 - ℓ) *
            clusterSegmentReducedOp h hs I β (σ ∘ I.window) (τ ∘ I.window)
        else 0) = 0 := Finset.sum_eq_zero fun _ _ ↦ dite_eq_right (by omega)
    rw [hzero, add_zero, clusterPrefixSegmentSum_zero]
    simp [bulkPrefixExpected, ClusterSignalState.idle]
  | succ k =>
    rw [clusterPrefixSegmentSum_succ h hs β σ τ hm]
    simp [bulkPrefixExpected, ClusterSignalState.idle]

private theorem bulkPrefixProd_apply_idle (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) :
    ∀ (m : ℕ) (hm : m ≤ N + 1) (s : ClusterSignalState r q),
      bulkPrefixProd (r := r) hq h hs β σ τ m hm (ClusterSignalState.idle hq) s =
        bulkPrefixExpected (r := r) hq h hs β σ τ m hm s := by
  intro m
  induction m with
  | zero =>
    intro hm s
    have hprod : bulkPrefixProd (r := r) hq h hs β σ τ 0 hm = 1 := by simp [bulkPrefixProd]
    rw [hprod, Matrix.one_apply]
    unfold bulkPrefixExpected
    by_cases h0 : s.width = 0
    · rw [dite_eq_left h0, dite_eq_left rfl]
      have hs0 : s.pos = 0 := by rcases s.valid with ⟨_, hp⟩ | h2 <;> omega
      exact if_congr
        ⟨fun heq ↦ by rw [← heq]; rfl,
         fun hb ↦ ClusterSignalState.ext h0.symm hs0.symm (Fin.ext hb.symm)⟩ rfl rfl
    · rw [dite_eq_right h0]
      have hpos : 1 ≤ s.pos := by rcases s.valid with ⟨hw, _⟩ | h2 <;> omega
      rw [dite_eq_right (by omega), ite_eq_right]
      exact fun heq ↦ h0 (by rw [← heq]; rfl)
  | succ m ih =>
    intro hm s₂
    have hm' : m ≤ N + 1 := by omega
    have hfinSum :
        ∑ s₁ : ClusterSignalState r q with s₁.pos = s₁.width ∧ s₁.bond.val = 0,
            bulkPrefixProd (r := r) hq h hs β σ τ m hm' (ClusterSignalState.idle hq) s₁ =
          clusterPrefixSegmentSum (r := r) h hs β σ τ m := by
      simp_rw [ih hm']; exact sum_finished_bulkPrefixExpected hq h hs β σ τ m hm'
    rw [bulkPrefixProd_succ hq h hs β σ τ hm, Matrix.mul_apply]
    unfold bulkPrefixExpected
    by_cases hs₂0 : s₂.width = 0
    · -- Case A: `s₂` is idle (`width = 0, pos = 0`).
      rw [dite_eq_left hs₂0, dite_eq_right (Nat.succ_ne_zero m)]
      simp only [Nat.add_sub_cancel]
      simp_rw [explicitClusterBulkTensor_apply_idle hq h hs β ⟨m, hm⟩ _ _ _ s₂ hs₂0]
      by_cases hcond2 : s₂.bond.val = 0 ∧ σ ⟨m, hm⟩ = τ ⟨m, hm⟩
      · rw [ite_eq_left hcond2, ← hfinSum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        by_cases h1 : s₁.pos = s₁.width ∧ s₁.bond.val = 0
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, hcond2.1, hcond2.2⟩, mul_one]
        · rw [ite_eq_right h1, ite_eq_right fun h' ↦ h1 ⟨h'.1, h'.2.1⟩, mul_zero]
      · rw [ite_eq_right hcond2]
        refine Finset.sum_eq_zero fun s₁ _ ↦ ?_
        rw [ite_eq_right fun h' ↦ hcond2 ⟨h'.2.2.1, h'.2.2.2⟩, mul_zero]
    · rw [dite_eq_right hs₂0]
      have hs₂valid : 2 ≤ s₂.width ∧ s₂.width ≤ r ∧ 1 ≤ s₂.pos ∧ s₂.pos ≤ s₂.width := by
        rcases s₂.valid with ⟨hw, _⟩ | h2
        · exact absurd hw hs₂0
        · exact h2
      by_cases hs₂1 : s₂.pos = 1
      · -- Case B: `s₂.pos = 1`, starting a new segment `I(s₂.width, m)`.
        simp_rw [explicitClusterBulkTensor_apply_start hq h hs β ⟨m, hm⟩ _ _ _ s₂ hs₂valid.1 hs₂1]
        by_cases hfit : s₂.pos ≤ m + 1 ∧ m + 1 - s₂.pos + s₂.width ≤ N + 1
        · rw [dite_eq_left hfit]
          have hIstart : m + 1 - s₂.pos = m := by omega
          have hmfit : m + s₂.width ≤ N + 1 := by omega
          let I : ClusterSegment N r := ⟨m, s₂.width, hs₂valid.1, hs₂valid.2.1, hmfit⟩
          have hseg1 : segmentPrefixProd hq h hs β σ τ I s₂.pos hs₂valid.2.2.2
              ⟨0, pow_pos hq r⟩ s₂.bond =
              clusterSegmentMPOTensor hq h hs I β ⟨0, by dsimp only [I]; omega⟩
                (σ ⟨m, hm⟩, τ ⟨m, hm⟩) ⟨0, pow_pos hq r⟩ s₂.bond := by
            rw [segmentPrefixProd_congr_len hq h hs β σ τ I hs₂valid.2.2.2
              (by dsimp only [I]; omega) hs₂1]
            exact congrFun (congrFun (segmentPrefixProd_one hq h hs β σ τ I) _) _
          simp only [hIstart]
          rw [hseg1, ← hfinSum, Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          by_cases h1 : s₁.pos = s₁.width
          · rw [dite_eq_left ⟨h1, hmfit⟩]
            by_cases hb : s₁.bond.val = 0
            · rw [ite_eq_left ⟨h1, hb⟩, (Fin.ext hb : s₁.bond = ⟨0, pow_pos hq r⟩)]
            · rw [ite_eq_right fun h' ↦ hb h'.2,
                clusterSegmentMPOTensor_first_eq_zero hq h hs I β _ _ s₁.bond s₂.bond hb,
                mul_zero]
          · rw [ite_eq_right fun h' ↦ h1 h'.1,
              dite_eq_right fun h' ↦ h1 h'.1, mul_zero]
        · rw [dite_eq_right hfit]
          refine Finset.sum_eq_zero fun s₁ _ ↦ ?_
          rw [dite_eq_right (by omega), mul_zero]
      · -- Case C: `2 ≤ s₂.pos`, continuing an active segment `I(s₂.width, m + 1 - s₂.pos)`.
        have hs₂ge2 : 2 ≤ s₂.pos := by omega
        simp_rw [explicitClusterBulkTensor_apply_cont hq h hs β ⟨m, hm⟩ _ _ _ s₂ hs₂ge2]
        by_cases hfit : s₂.pos ≤ m + 1 ∧ m + 1 - s₂.pos + s₂.width ≤ N + 1
        · rw [dite_eq_left hfit]
          let b := m + 1 - s₂.pos
          let I : ClusterSegment N r := ⟨b, s₂.width, hs₂valid.1, hs₂valid.2.1, hfit.2⟩
          have hI_w : I.width = s₂.width := rfl
          have hsegSucc : segmentPrefixProd hq h hs β σ τ I s₂.pos hs₂valid.2.2.2
              ⟨0, pow_pos hq r⟩ s₂.bond =
              ∑ α₁ : Fin (q ^ r),
                segmentPrefixProd hq h hs β σ τ I (s₂.pos - 1) (by omega) ⟨0, pow_pos hq r⟩ α₁ *
                  clusterSegmentMPOTensor hq h hs I β ⟨s₂.pos - 1, by omega⟩
                    (σ ⟨m, hm⟩, τ ⟨m, hm⟩) α₁ s₂.bond := by
            have hstep := segmentPrefixProd_succ hq h hs β σ τ I (k := s₂.pos - 1) (by omega)
            have hfin_eq : (⟨b + (s₂.pos - 1), by have := I.end_le; dsimp [I, b] at this ⊢; omega⟩ :
                Fin (N + 1)) = ⟨m, hm⟩ := Fin.ext (by dsimp [b]; omega)
            rw [hfin_eq] at hstep
            rw [segmentPrefixProd_congr_len hq h hs β σ τ I hs₂valid.2.2.2 (by omega)
              (by omega : s₂.pos = s₂.pos - 1 + 1), hstep, Matrix.mul_apply]
          rw [hsegSucc, Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.filter_subset
            (fun s₁ : ClusterSignalState r q ↦ s₁.width = s₂.width ∧ s₁.pos = s₂.pos - 1)
            Finset.univ)]
          · symm
            refine Finset.sum_nbij'
              (fun α₁ : Fin (q ^ r) ↦
                ⟨s₂.width, s₂.pos - 1,
                  Or.inr ⟨hs₂valid.1, hs₂valid.2.1, by omega, by omega⟩, α₁⟩)
              (fun s₁ ↦ s₁.bond) ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
            · intro _ _; exact Finset.mem_univ _
            · intro _ _; rfl
            · intro s₁ hs₁
              have h1 := (Finset.mem_filter.mp hs₁).2
              exact ClusterSignalState.ext h1.1.symm h1.2.symm rfl
            · intro α₁ _
              let s₁ : ClusterSignalState r q :=
                ⟨s₂.width, s₂.pos - 1,
                  Or.inr ⟨hs₂valid.1, hs₂valid.2.1, by omega, by omega⟩, α₁⟩
              have hfit1 : s₁.pos ≤ m ∧ m - s₁.pos + s₁.width ≤ N + 1 := by dsimp [s₁]; omega
              have hcont : s₁.pos < s₁.width ∧ s₁.pos ≤ m ∧ m - s₁.pos + s₁.width ≤ N + 1 ∧
                  s₂.width = s₁.width ∧ s₂.pos = s₁.pos + 1 := by dsimp [s₁]; omega
              rw [ih hm' s₁]
              unfold bulkPrefixExpected
              rw [dite_eq_right (by dsimp [s₁]; omega), dite_eq_left hfit1, dite_eq_left hcont]
              have hb1 : m - s₁.pos = b := by dsimp [s₁, b]; omega
              have hSegEq : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (h1 : a₁ + s₂.width ≤ N + 1)
                  (h2 : a₂ + s₂.width ≤ N + 1),
                  clusterSegmentMPOTensor hq h hs
                      ⟨a₁, s₂.width, hs₂valid.1, hs₂valid.2.1, h1⟩ β
                      ⟨s₂.pos - 1, by dsimp only; omega⟩ =
                    clusterSegmentMPOTensor hq h hs
                      ⟨a₂, s₂.width, hs₂valid.1, hs₂valid.2.1, h2⟩ β
                      ⟨s₂.pos - 1, by dsimp only; omega⟩ := by
                intro a₁ a₂ ha h1 h2; subst ha; rfl
              simp only [hb1, s₁, I, b, mul_assoc]
              rw [hSegEq (by omega : m + 1 - s₂.pos = m - (s₂.pos - 1))]
          · intro s₁ _ hs₁
            have hne : ¬ (s₁.width = s₂.width ∧ s₁.pos = s₂.pos - 1) := by
              simpa [Finset.mem_filter] using hs₁
            rw [dite_eq_right fun ⟨_, _, _, hw, hp⟩ ↦ hne ⟨hw.symm, by omega⟩, mul_zero]
        · rw [dite_eq_right hfit]
          refine Finset.sum_eq_zero fun s₁ _ ↦ ?_
          rw [dite_eq_right (by omega), mul_zero]

private theorem prod_boundary_factors {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Matrix α α ℂ) (M : Fin (N + 1) → Matrix α α ℂ) :
    (List.ofFn (fun a : Fin (N + 1) ↦
        (if a.val = 0 then U else 1) * M a * (if a.val = N then V else 1))).prod =
      U * (List.ofFn M).prod * V := by
  cases N with
  | zero => simp [List.ofFn_succ]
  | succ n =>
    conv_lhs => rw [List.ofFn_succ, List.prod_cons]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]
    have hfirst : (if (0 : Fin (n + 2)).val = 0 then U else 1) * M 0 *
        (if (0 : Fin (n + 2)).val = n + 1 then V else 1) = U * M 0 := by simp
    have htail : (List.ofFn (fun a : Fin (n + 1) ↦
        (if a.succ.val = 0 then U else 1) * M a.succ *
          (if a.succ.val = n + 1 then V else 1))).prod =
        (List.ofFn (fun a : Fin (n + 1) ↦ M a.succ)).prod * V := by
      conv_lhs => rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      conv_rhs => rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      have hmid : (List.ofFn (fun a : Fin n ↦
          (if a.castSucc.succ.val = 0 then U else 1) * M a.castSucc.succ *
            (if a.castSucc.succ.val = n + 1 then V else 1))).prod =
          (List.ofFn (fun a : Fin n ↦ M a.castSucc.succ)).prod := by
        congr 1
        exact congrArg List.ofFn (funext fun a : Fin n ↦ by simp [Nat.ne_of_lt a.isLt])
      have hlast : (if (Fin.last n).succ.val = 0 then U else 1) * M (Fin.last n).succ *
          (if (Fin.last n).succ.val = n + 1 then V else 1) = M (Fin.last n).succ * V := by simp
      rw [hmid, hlast, Matrix.mul_assoc]
    rw [hfirst, htail]
    simp only [Matrix.mul_assoc]

private theorem trace_leftBoundaryProj_mul_rightBoundaryCollapse (hq : 1 ≤ q)
    (P : Matrix (ClusterSignalState r q) (ClusterSignalState r q) ℂ) :
    Matrix.trace (leftBoundaryProj (r := r) hq * P * rightBoundaryCollapse (r := r) hq) =
      ∑ t : ClusterSignalState r q, P (ClusterSignalState.idle hq) t := by
  have hentry : ∀ s₁ s₂,
      (leftBoundaryProj (r := r) hq * P * rightBoundaryCollapse (r := r) hq) s₁ s₂ =
        if s₁ = ClusterSignalState.idle hq ∧ s₂ = ClusterSignalState.idle hq then
          ∑ t : ClusterSignalState r q, P (ClusterSignalState.idle hq) t
        else 0 := fun s₁ s₂ ↦ by
    rw [Matrix.mul_apply]
    by_cases hs₂ : s₂ = ClusterSignalState.idle hq
    · by_cases hs₁ : s₁ = ClusterSignalState.idle hq
      · rw [ite_eq_left ⟨hs₁, hs₂⟩]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [rightBoundaryCollapse, ite_eq_left hs₂, mul_one, Matrix.mul_apply,
          Finset.sum_eq_single (ClusterSignalState.idle hq)]
        · rw [leftBoundaryProj, ite_eq_left ⟨hs₁, rfl⟩, one_mul]
        · exact fun u _ hu ↦ by rw [leftBoundaryProj, ite_eq_right (fun h ↦ hu h.2), zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [ite_eq_right fun h ↦ hs₁ h.1]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have h0 : (leftBoundaryProj (r := r) hq * P) s₁ t = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun u _ ↦ by
            rw [leftBoundaryProj, ite_eq_right (fun h ↦ hs₁ h.1), zero_mul]
        rw [h0, zero_mul]
    · rw [ite_eq_right fun h ↦ hs₂ h.2]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [rightBoundaryCollapse, ite_eq_right hs₂, mul_zero]
  rw [Matrix.trace, Finset.sum_eq_single (ClusterSignalState.idle hq)]
  · exact (hentry _ _).trans (ite_eq_left ⟨rfl, rfl⟩)
  · exact fun s _ hs ↦ (hentry s s).trans (ite_eq_right fun h ↦ hs h.1)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Exact trace contraction of `explicitClusterMPOTensorOnStates` (`eq:Atensor`).**
On a chain of `N + 1` sites of local dimension `q ≥ 1`, the trace contraction of the explicit
piecewise signaling MPO tensor `explicitClusterMPOTensorOnStates` equals the nearest-neighbour
interaction-label cluster truncation.
ALVV, arXiv:1602.08828v2, Theorem `thm:cluster` and `eq:Atensor`, lines 1298–1302 and
2078–2118. -/
theorem trace_explicitClusterMPOTensorOnStates_eq (hq : 1 ≤ q)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) (σ τ : Fin (N + 1) → Fin q) :
    Matrix.trace
        ((List.ofFn (fun a : Fin (N + 1) ↦
          explicitClusterMPOTensorOnStates (r := r) hq h hs β a (σ a, τ a))).prod) =
      truncatedExp (pathGraph N) (fun C ↦ r ≤ C.card) h β σ τ := by
  have hprod : (List.ofFn (fun a : Fin (N + 1) ↦
      explicitClusterMPOTensorOnStates (r := r) hq h hs β a (σ a, τ a))).prod =
      leftBoundaryProj hq *
        bulkPrefixProd (r := r) hq h hs β σ τ (N + 1) le_rfl *
        rightBoundaryCollapse hq := by
    simpa only [explicitClusterMPOTensorOnStates, bulkPrefixProd] using
      prod_boundary_factors (leftBoundaryProj (r := r) hq) (rightBoundaryCollapse (r := r) hq)
        (fun a : Fin (N + 1) ↦ explicitClusterBulkTensor (r := r) hq h hs β a (σ a, τ a))
  rw [hprod, trace_leftBoundaryProj_mul_rightBoundaryCollapse,
    ← clusterPrefixSegmentSum_eq_truncatedExp_apply (r := r) h hs β σ τ]
  simp_rw [bulkPrefixProd_apply_idle hq h hs β σ τ (N + 1) le_rfl]
  rw [← Finset.sum_subset (Finset.filter_subset
    (fun s : ClusterSignalState r q ↦ s.pos = s.width ∧ s.bond.val = 0) Finset.univ)]
  · exact sum_finished_bulkPrefixExpected hq h hs β σ τ (N + 1) le_rfl
  · intro t _ ht
    have hnot : ¬ (t.pos = t.width ∧ t.bond.val = 0) := by
      simpa [Finset.mem_filter] using ht
    unfold bulkPrefixExpected
    by_cases h0 : t.width = 0
    · rw [dite_eq_left h0, dite_eq_right (Nat.succ_ne_zero N)]
      have hp0 : t.pos = 0 := by rcases t.valid with ⟨_, hp⟩ | h2 <;> omega
      have hbne : t.bond.val ≠ 0 := fun hb ↦ hnot ⟨hp0.trans h0.symm, hb⟩
      rw [ite_eq_right fun h' ↦ hbne h'.1]
    · rw [dite_eq_right h0]
      rcases t.valid with ⟨hw, _⟩ | h2
      · exact absurd hw h0
      · by_cases hfit : t.pos ≤ N + 1 ∧ N + 1 - t.pos + t.width ≤ N + 1
        · rw [dite_eq_left hfit]
          have hpw : t.pos = t.width := by omega
          have hbne : t.bond.val ≠ 0 := fun hb ↦ hnot ⟨hpw, hb⟩
          simp only [hpw]
          rw [segmentPrefixProd_full_apply_eq_zero_of_ne hq h hs β σ τ _ _ t.bond hbne, mul_zero]
        · rw [dite_eq_right hfit]

private theorem zeroPad_list_prod {a D : ℕ} (ha : a ≤ D) :
    ∀ l : List (Matrix (Fin a) (Fin a) ℂ), l ≠ [] →
      (l.map (Matrix.zeroPad D)).prod = Matrix.zeroPad D l.prod
  | [], h => absurd rfl h
  | [X], _ => by simp
  | X :: Y :: xs, _ => by
    rw [List.map_cons, List.prod_cons, List.prod_cons,
      zeroPad_list_prod ha (Y :: xs) (List.cons_ne_nil _ _),
      ← Matrix.zeroPad_mul X (Y :: xs).prod ha]

private theorem trace_zeroPad_of_le {a D : ℕ} (ha : a ≤ D) (M : Matrix (Fin a) (Fin a) ℂ) :
    Matrix.trace (Matrix.zeroPad D M) = Matrix.trace M := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp [Matrix.trace, Matrix.zeroPad]
  · simp only [Matrix.trace, Matrix.diag_apply]
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin D ↦ i.val < a) Finset.univ)]
    · refine Finset.sum_nbij'
        (fun i : Fin D ↦ if hi : i.val < a then ⟨i.val, hi⟩ else ⟨0, ha0⟩)
        (Fin.castLE ha) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro i hi
        have hlt : i.val < a := (Finset.mem_filter.mp hi).2
        rw [dite_eq_left hlt]; exact Fin.ext rfl
      · intro i _; simp [Fin.castLE]
      · intro i hi
        have hlt : i.val < a := (Finset.mem_filter.mp hi).2
        rw [dite_eq_left hlt, Matrix.zeroPad_apply_of_lt M hlt hlt]
    · intro i _ hi
      have hnot : ¬ i.val < a := by simpa [Finset.mem_filter] using hi
      exact Matrix.zeroPad_apply_eq_zero M fun h ↦ hnot h.1

/-- **Exact trace contraction of `explicitClusterMPOTensor` (`thm:cluster`, `eq:Atensor`).**
On a chain of `N + 1` sites of local dimension `q ≥ 1` with cluster cutoff `r ≥ 1`, the explicit
piecewise signaling MPO tensor `explicitClusterMPOTensor` of virtual bond dimension
`r ^ 2 * q ^ r` contracts under `MPOTensor.traceChainOperator · 1` to the nearest-neighbour
interaction-label cluster truncation.
ALVV, arXiv:1602.08828v2, Theorem `thm:cluster` and `eq:Atensor`, lines 1298–1302 and
2078–2118. -/
theorem traceChainOperator_explicitClusterMPOTensor_eq (hq : 1 ≤ q) (hr : 0 < r)
    (h : Fin N → Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ)
    (hs : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (h i) {i.castSucc, i.succ})
    (β : ℝ) :
    MPOTensor.traceChainOperator (explicitClusterMPOTensor hq hr h hs β) 1 =
      truncatedExp (pathGraph N) (fun C ↦ r ≤ C.card) h β := by
  ext σ τ
  change Matrix.trace ((1 : Matrix (Fin (r ^ 2 * q ^ r)) (Fin (r ^ 2 * q ^ r)) ℂ) *
    (List.ofFn (fun a : Fin (N + 1) ↦
      explicitClusterMPOTensor hq hr h hs β a (σ a, τ a))).prod) = _
  rw [Matrix.one_mul]
  let e := Fintype.equivFin (ClusterSignalState r q)
  have hmap : List.ofFn (fun a : Fin (N + 1) ↦
      explicitClusterMPOTensor hq hr h hs β a (σ a, τ a)) =
      (List.ofFn (fun a : Fin (N + 1) ↦
        (explicitClusterMPOTensorOnStates (r := r) hq h hs β a (σ a, τ a)).reindex e e)).map
        (Matrix.zeroPad (r ^ 2 * q ^ r)) := by
    rw [List.map_ofFn]; rfl
  rw [hmap, zeroPad_list_prod (card_clusterSignalState_le hr) _ (by simp),
    trace_zeroPad_of_le (card_clusterSignalState_le hr)]
  have hre : (List.ofFn (fun a : Fin (N + 1) ↦
      (explicitClusterMPOTensorOnStates (r := r) hq h hs β a (σ a, τ a)).reindex e e)).prod =
      ((List.ofFn (fun a : Fin (N + 1) ↦
        explicitClusterMPOTensorOnStates (r := r) hq h hs β a (σ a, τ a))).prod).reindex e e := by
    have hhom := map_list_prod (Matrix.reindexAlgEquiv ℂ ℂ e)
      (List.ofFn (fun a : Fin (N + 1) ↦
        explicitClusterMPOTensorOnStates (r := r) hq h hs β a (σ a, τ a)))
    simpa only [List.map_ofFn, Matrix.coe_reindexAlgEquiv, Function.comp_def] using hhom.symm
  rw [hre, Matrix.trace_reindex]
  exact trace_explicitClusterMPOTensorOnStates_eq hq h hs β σ τ

end Contraction

end TNLean.MPS.AreaLaw
