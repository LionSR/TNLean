/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.MarginalBounds
public import TNLean.PEPS.Approximation.Periodic.OpenSample
public import QICLean.ManyBody.Hamiltonian.RectangleInteraction

/-!
# A single local interaction on every torus

Use the QICLean interaction of all translates of one Hermitian matrix.
An arbitrary finite list of local terms fits into one square after
padding by identities. A unique ground line is enough for homogeneity,
even if a unit ket transforms by a phase.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

variable {n k r q : ℕ} [NeZero n] {W : Type} [Fintype W]

/-- The QICLean translates of one local matrix over a square torus. -/
noncomputable abbrev model (hs : k ≤ n) (h : Density (Point k) q) :=
  Interaction.translates (Window.atSite (Function.Embedding.refl _) hs) h

/-- The gap and line conditions refer only to this finite periodic Hamiltonian. -/
def Ground (hs : k ≤ n) (h : Density (Point k) q) (Δ : ℝ) (Ω : Ket (Site n) q) : Prop :=
  ‖Ω‖ = 1 ∧ ∃ E, IsGapped (model hs h).hamiltonian E Δ ∧
    groundSpace (model hs h).hamiltonian E = ℂ ∙ Ω

omit [Fintype W] in
private theorem translate (w : W ↪ Point r) (hr : r ≤ n) (t v : Site n) :
    (Window.atSite w hr v).trans (Equiv.addLeft t).toEmbedding =
      Window.atSite w hr (t + v) := by
  ext i
  · exact (add_assoc t.1 v.1 ((w i).1.val : ZMod n)).symm
  · exact (add_assoc t.2 v.2 ((w i).2.val : ZMod n)).symm

theorem invariant (hs : k ≤ n) (h : Density (Point k) q) (t : Site n) :
    let f := siteConfigurationEquiv (X := Qudits _ q) (X' := Qudits _ q)
      (Equiv.addLeft t) (fun _ ↦ Equiv.refl _)
    reindex f f (model hs h).hamiltonian = (model hs h).hamiltonian := by
  dsimp only
  rw [← placeAlong_equiv (X := Qudits _ q) (Equiv.addLeft t)]
  unfold model Interaction.translates
  rw [Interaction.hamiltonian_ofPlaceAlong, placeAlong_sum]
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun i ↦ ?_
  rw [placeAlong_placeAlong, translate]
  rfl

/-- Homogeneity of every labelled marginal at the original site dimension. -/
theorem Ground.homogeneous {hs : k ≤ n} {h : Density (Point k) q} {Δ : ℝ}
    {Ω : Ket (Site n) q} (hg : Ground hs h Δ Ω)
    (w : W ↪ Point r) (hr : r ≤ n) (v u : Site n) :
    marginal (Window.atSite w hr v) Ω = marginal (Window.atSite w hr u) Ω := by
  let t := v - u
  let f := siteConfigurationEquiv (X := Qudits _ q) (X' := Qudits _ q)
    (Equiv.addLeft t) (fun _ ↦ Equiv.refl _)
  let ψ := relabelVector (X' := Qudits _ q) (Equiv.addLeft t) (fun _ ↦ Equiv.refl _) Ω
  obtain ⟨hu, E, -, hline⟩ := hg
  have he : ℂ ∙ Ω = ℂ ∙ ψ := by
    have hh := groundSpace_reindex_eq_span f hline
    rw [show reindex f f _ = _ from invariant hs h t, hline] at hh
    exact hh
  have hmem : ψ ∈ ℂ ∙ Ω := he.symm ▸ Submodule.mem_span_singleton_self ψ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hn : ‖c‖ = 1 := by
    have hψ : ‖ψ‖ = 1 := (norm_relabelVector ..).trans hu
    rwa [← hc, norm_smul, hu, mul_one] at hψ
  have hr' : marginal (Window.atSite w hr v) ψ = marginal (Window.atSite w hr u) Ω := by
    refine marginal_relabel (Equiv.addLeft t) _ _ (fun i ↦ ?_) Ω
    have ht := DFunLike.congr_fun (translate w hr t u) i
    rwa [show t + u = v from sub_add_cancel _ _] at ht
  rwa [← hc, marginal_smul, hn, one_pow, one_smul] at hr'

end TNLean.PEPS.Approximation.Projection
