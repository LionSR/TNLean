/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.FusionChannel

/-!
# A neutral spectral gap bounds charged excitations

A local vector and its energy derivative give a pair of Hilbert space
vectors. Insert a second charge far away, fuse to a specified channel and
apply the product rule. The new vector need not have norm one. Its norm
and its energy are controlled by a finite test family coming from a cup for the moving charge.

This file proves the analytic implication of the cup identities. It uses
irreducibility of the source charge and absence of intertwiners into the
vacuum. Iteration along a first return of length n bounds the energy of
the inserted unit vector below by the vacuum gap divided by n. The
categorical construction of the test family is in the accompanying note.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace MPOTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A lower bound on local trial vectors and their energy derivatives.
Use the zero vector for the vacuum in a nontrivial charge sector. -/
def HasEnergyThreshold (P : H → H → Prop) (Ω : H) (g : ℝ) : Prop :=
  ∀ v w, P v w → g * (‖v‖ ^ 2 - ‖⟪v, Ω⟫_ℂ‖ ^ 2) ≤ (⟪w, v⟫_ℂ).re

/-- Adding a distant charge of energy `e` and fusing to a fixed output.
The Hilbert spaces of the sectors are expressed in common coordinates.
No normalization of the channel weight is needed. -/
structure ChargeInsertion (τ X G : Type*) [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (P Q : H → H → Prop) (Ω : H) (e : ℝ) where
  /-- Source action of each local observable. -/
  source : τ → H →L[ℂ] H
  /-- Target action of each local observable. -/
  target : τ → H →L[ℂ] H
  /-- The initial charge is irreducible. -/
  irreducible : ∀ S : H →L[ℂ] H, (∀ i, source i * S = S * source i) → ∃ c : ℂ, S = c • 1
  /-- When the target is the vacuum, no intertwiner reaches its vacuum line. -/
  disjoint : ∀ T : H →L[ℂ] H, (∀ i, target i * T = T * source i) → ∀ v, ⟪T v, Ω⟫_ℂ = 0
  /-- Insert the distant charge. -/
  insert : ℕ → H →L[ℂ] H
  /-- Insert the derivative of the distant charge. -/
  derivative : ℕ → H →L[ℂ] H
  /-- Moving the support does not increase the insertion norms without bound. -/
  bounded : ∃ C, ∀ n, ‖insert n‖ ≤ C ∧ ‖derivative n‖ ≤ C
  /-- Off the support, the two insertions and the first adjoint intertwine. -/
  separated : ∀ i, ∀ᶠ n in atTop,
    target i * insert n = insert n * source i ∧
    target i * derivative n = derivative n * source i ∧
    source i * (insert n).adjoint = (insert n).adjoint * target i
  /-- The energy derivative satisfies the product rule. -/
  trial : ∀ v w, P v w → ∀ n, Q (insert n v) (derivative n v + insert n w)
  /-- A single normalized local probe in the source sector. -/
  probe : H
  /-- Its norm is one. -/
  unit : ‖probe‖ = 1
  /-- Vary the moving charge with the probe fixed. -/
  channel : FusionChannel τ X G H
  /-- Projection to the selected channel has positive weight. -/
  positive : 0 < channel.weight
  /-- A preparation for this charge. -/
  preparation : X
  /-- Apply the energy derivation to the preparation. -/
  velocity : X
  /-- The moving charge starts normalized. -/
  normalized : ‖channel.input preparation‖ = 1
  /-- Its energy is real and equals `e`. -/
  energy : ⟪channel.input velocity, channel.input preparation⟫_ℂ = (e : ℂ)
  /-- The two calculations describe the same insertions on the fixed probe. -/
  at_probe : ∀ n, insert n probe = channel.output n preparation ∧
    derivative n probe = channel.output n velocity

namespace ChargeInsertion

variable {τ X G : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [CompleteSpace H] {P Q : H → H → Prop} {Ω : H} {e g : ℝ}
  (D : ChargeInsertion τ X G P Q Ω e)

private theorem limit_pair (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (A : ℕ → H →L[ℂ] H) {b : ℂ} (hb : ∃ C, ∀ n, ‖A n‖ ≤ C)
    (hA : ∀ i, ∀ᶠ n in atTop, D.target i * A n = A n * D.source i)
    (ht : Tendsto (fun n ↦ ⟪A n D.probe, D.insert n D.probe⟫_ℂ) atTop (𝓝 b)) :
    ∀ u v, Tendsto (fun n ↦ ⟪A n u, D.insert n v⟫_ℂ) l (𝓝 (b * ⟪u, v⟫_ℂ)) := by
  let S (n : ℕ) := (D.insert n).adjoint * A n
  have hS : ∃ C, ∀ n, ‖S n‖ ≤ C := by
    obtain ⟨C, hc⟩ := D.bounded
    obtain ⟨B, hB⟩ := hb
    refine ⟨C * B, fun n ↦ (norm_mul_le _ _).trans ?_⟩
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul (hc n).1 (hB n) (norm_nonneg _) ((norm_nonneg _).trans (hc n).1)
  have hloc (i) : ∀ᶠ n in atTop, D.source i * S n = S n * D.source i := by
    filter_upwards [D.separated i, hA i] with n hn hn'
    dsimp only [S]
    rw [← mul_assoc, hn.2.2, mul_assoc, hn', mul_assoc]
  obtain ⟨T, hT, h⟩ := exists_weak_intertwiner l hl D.source D.source S hS hloc
  obtain ⟨c, rfl⟩ := D.irreducible T hT
  have hv (u v : H) :
      Tendsto (fun n ↦ ⟪A n u, D.insert n v⟫_ℂ) l (𝓝 (conj c * ⟪u, v⟫_ℂ)) := by
    have h' : Tendsto (fun n ↦ ⟪(D.insert n).adjoint (A n u), v⟫_ℂ) l (𝓝 ⟪c • u, v⟫_ℂ) :=
      h u v
    simpa only [ContinuousLinearMap.adjoint_inner_left, inner_smul_left] using h'
  have hc : conj c = b := by
    apply tendsto_nhds_unique _ (ht.mono_left hl)
    simpa [inner_self_eq_norm_sq_to_K, D.unit] using hv D.probe D.probe
  rw [← hc]
  exact hv

/-- A lower threshold on the fused output gives a threshold on the source
after subtracting the energy of the distant charge. -/
theorem lower (D : ChargeInsertion τ X G P Q Ω e) (h : HasEnergyThreshold Q Ω g) :
    HasEnergyThreshold P 0 (g - e) := by
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨C, hC⟩ := D.bounded
  have hi : ∃ B, ∀ n, ‖D.insert n‖ ≤ B := ⟨C, fun n ↦ (hC n).1⟩
  have hd : ∃ B, ∀ n, ‖D.derivative n‖ ≤ B := ⟨C, fun n ↦ (hC n).2⟩
  have hsep (i) := (D.separated i).mono fun _ h ↦ h.1
  obtain ⟨T, hT, ht⟩ := exists_weak_intertwiner l hl D.source D.target D.insert hi hsep
  have hp (n) := (D.at_probe n).1
  have hd' (n) := (D.at_probe n).2
  have hn := D.limit_pair l hl D.insert (b := D.channel.weight) hi hsep (by
    simpa [hp, inner_self_eq_norm_sq_to_K, D.normalized] using
      D.channel.inner_tendsto D.preparation D.preparation)
  have he := D.limit_pair l hl D.derivative (b := D.channel.weight * (e : ℂ)) hd
    (fun i ↦ (D.separated i).mono fun _ h ↦ h.2.1) (by
      simpa only [hp, hd', D.energy] using D.channel.inner_tendsto D.velocity D.preparation)
  intro v w hv
  have hzero := ht v Ω
  rw [D.disjoint T hT] at hzero
  have hn' : Tendsto (fun n ↦ ‖D.insert n v‖ ^ 2) l (𝓝 (D.channel.weight * ‖v‖ ^ 2)) := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using (hn v v).re
  have hb := le_of_tendsto_of_tendsto'
    ((hn'.sub (hzero.norm.pow 2)).const_mul g) (((he v v).add (hn w v)).re)
    (fun n ↦ by
      have hq := h _ _ (D.trial v w hv n)
      rw [inner_add_left] at hq
      exact hq)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] at hb
  apply (mul_le_mul_iff_right₀ D.positive).mp
  simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  linarith only [hb]

/-- A first return past `n` intermediate charges takes `n+1` copies of
the initial trial vector. Sectors are numbered backwards, starting
with the vacuum. -/
theorem gap_le_return_mul {n : ℕ} (trial : ℕ → H → H → Prop)
    {v w : H} (hv : trial n v w) (hunit : ‖v‖ = 1)
    (hgap : HasEnergyThreshold (trial 0) Ω g)
    (hstep : ∀ k, k < n → Nonempty (ChargeInsertion τ X G (trial (k + 1)) (trial k)
      (if k = 0 then Ω else 0) (⟪w, v⟫_ℂ).re)) (hn : 0 < n) :
    g ≤ ((n : ℝ) + 1) * (⟪w, v⟫_ℂ).re := by
  have bound (k : ℕ) (hk : k ≤ n) : HasEnergyThreshold (trial k) (if k = 0 then Ω else 0)
      (g - (k : ℝ) * (⟪w, v⟫_ℂ).re) := by
    induction k with
    | zero => simpa using hgap
    | succ k ih =>
      obtain ⟨T⟩ := hstep k hk
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ, add_mul, one_mul,
        ← sub_sub] using T.lower (ih (Nat.le_of_succ_le hk))
  have h := bound n le_rfl v w hv
  simpa [hn.ne', hunit, sub_le_iff_le_add, add_mul, add_comm] using h

end ChargeInsertion

end MPOTensor
