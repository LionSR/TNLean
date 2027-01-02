/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.TracePattern

/-!
# A window meeting at most one patch

Its state is a partial observation of that patch, supplemented by
known basis letters. Neither other copies nor the size of the torus
enter the result. The case of no patch hit is included.
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Periodic

namespace Test

variable {W V : Type} {q m r n : ℕ}

/-- Observed spins missed by the patch must agree with the prescribed letters. -/
def Match (S : W → V → Prop) (c x y : W → Fin q) : Prop :=
  ∀ i, (¬∃ p, S i p) → (c i, c i) = (x i, y i)

open Classical in
noncomputable def padded [Fintype V] [DecidableEq V] (S : W → V → Prop) (c : W → Fin q)
    (ψ : Ket V q) : Density W q :=
  fun x y ↦ evaluate S ψ x y * if Match S c x y then 1 else 0

/-- When all sites land on the patch, padding has no effect. -/
theorem padded_full [Fintype V] [DecidableEq V] [Fintype W]
    (e : W ↪ V) (c : W → Fin q) (ψ : Ket V q) :
    padded (fun i p ↦ e i = p) c ψ = marginal e ψ := by
  rw [marginal_eq]
  ext x y
  have he : Match (fun i p ↦ e i = p) c x y := fun i h ↦ (h ⟨e i, rfl⟩).elim
  rw [padded, ite_eq_left he, mul_one]

variable [NeZero n] {hq : 2 ≤ q} {g : Grid (period r m) n}
    {S : W → Point m → Prop} {c : W → Fin q} {e : W ↪ Site n} {t : g.Tile}

open Classical in
private theorem filler_product
    (hit : ∀ i a p, e i = g.layout (a, p) ↔ a = t ∧ S i p)
    (label : ∀ i, record hq r (g.read (e i)) = c i) (x y : W → Fin q) :
    (∏ v : g.layout.Filler, factor (fun i w ↦ e i = w) x y v.val
      (record hq r (g.read v.val), record hq r (g.read v.val))) =
      if Match S c x y then 1 else 0 := by
  split
  · rename_i h
    refine Finset.prod_eq_one fun v _ ↦ factor_one ⟨fun i hi ↦ ?_, fun _ ↦ rfl⟩
    have hd : ¬∃ p, S i p := by
      rintro ⟨p, hp⟩
      exact v.property ⟨(t, p), ((hit i t p).mpr ⟨rfl, hp⟩).symm.trans hi⟩
    rw [← hi, label]
    exact h i hd
  · rename_i h
    unfold Match at h
    push Not at h
    obtain ⟨i, hi, hd⟩ := h
    have hv : e i ∉ Set.range g.layout := by
      rintro ⟨⟨a, p⟩, hp⟩
      exact hi p ((hit i a p).mp hp.symm).2
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨e i, hv⟩ : g.layout.Filler)) ?_
    apply factor_zero
    intro hf
    exact hd (by simpa only [label] using hf.1 i rfl)

/-- All dependence on the grid has been reduced to `S` and `c`. -/
theorem one_patch [Fintype W]
    (hit : ∀ i a p, e i = g.layout (a, p) ↔ a = t ∧ S i p)
    (label : ∀ i, record hq r (g.read (e i)) = c i)
    (ψ : Ket (Point m) q) (hψ : ‖ψ‖ = 1) :
    marginal e (branchKet hq g ψ) = padded S c ψ := by
  rw [marginal_eq]
  ext x y
  rw [branch_product, filler_product hit label, padded]
  apply congrArg (· * _)
  rw [Fintype.prod_eq_single t]
  · simp only [hit, true_and]
  · intro a ha
    exact evaluate_missed _ (fun i p h ↦ ha ((hit i a p).mp h).1) ψ hψ x y

end Test

end TNLean.PEPS.Approximation.Periodic
