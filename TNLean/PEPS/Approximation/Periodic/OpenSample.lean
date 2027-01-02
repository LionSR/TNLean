/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Interior
public import QICLean.ManyBody.Sites.Relabel

/-!
# Opening a finite torus as a single patch

For existence one may use the entire vector at any sufficiently
accurate finite size. Only the labelling of sites changes. No
interaction is removed and no gap for an open boundary is needed.
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Periodic

variable {V U W : Type} [Fintype W] {q m r : ℕ}

/-- Read a labelled region after transporting the ambient system. -/
theorem marginal_relabel [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (e : V ≃ U) (w : W ↪ V) (u : W ↪ U) (he : ∀ i, e (w i) = u i) (Ω : Ket V q) :
    marginal u (relabelVector (X' := Qudits U q) e (fun _ ↦ Equiv.refl _) Ω) =
      marginal w Ω := by
  let D := Finset.univ.map w
  let D' := Finset.univ.map u
  have hD : ∀ v, v ∈ D ↔ e v ∈ D' := by
    intro v
    simp only [D, D', Finset.mem_map, Finset.mem_univ, true_and, ← he, e.injective.eq_iff]
  let E := regionConfigurationEquiv (X := Qudits V q) (X' := Qudits U q)
    D D' e hD (fun _ ↦ Equiv.refl _)
  have hc (x : W → Fin q) :
      E.symm (windowConfigEquiv u x) = windowConfigEquiv w x := by
    apply (windowConfigEquiv (X := Qudits V q) w).symm.injective
    rw [Equiv.symm_apply_apply]
    funext i
    have hi : e.subtypeEquiv hD (windowEquiv w i) = windowEquiv u i := Subtype.ext (he i)
    change windowConfigEquiv (X := Qudits U q) u x
      (e.subtypeEquiv hD (windowEquiv w i)) = x i
    rw [hi, windowConfigEquiv_apply_windowEquiv]
  unfold marginal
  rw [regionState_relabel D D' e hD]
  ext x y
  exact congrArg₂ (regionState Ω D) (hc x) (hc y)

variable [NeZero m]

/-- Cut the coordinate cycles at zero without modifying any spin. -/
def cutAxis (m : ℕ) [NeZero m] : ZMod m ≃ Fin m where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := i.val
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

noncomputable def sample (Ω : Ket (Site m) q) : Ket (Point m) q :=
  relabelVector ((cutAxis m).prodCongr (cutAxis m)) (fun _ ↦ Equiv.refl _) Ω

@[simp]
theorem norm_sample (Ω : Ket (Site m) q) : ‖sample Ω‖ = ‖Ω‖ :=
  norm_relabelVector _ _ Ω

theorem marginal_sample (w : W ↪ Point r) (hr : r ≤ m) (a : Window.Offset r m)
    (Ω : Ket (Site m) q) :
    marginal (w.trans (Window.inside hr a)) (sample Ω) =
      marginal (Window.atSite w hr (a.1.val, a.2.val)) Ω := by
  refine marginal_relabel _ _ _ (fun i ↦ ?_) Ω
  apply ((cutAxis m).prodCongr (cutAxis m)).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Prod.ext (Nat.cast_add _ _).symm (Nat.cast_add _ _).symm

end TNLean.PEPS.Approximation.Periodic
