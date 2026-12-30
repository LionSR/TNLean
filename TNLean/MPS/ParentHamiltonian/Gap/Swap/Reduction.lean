/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Scalar Poincaré inequalities under elimination of sites

An edge of conductance `pq/(p+q)` may be split into two edges of
conductances `p,q` in series. A function on the original vertices extends
harmonically with exactly the same energy. Thus a scalar Poincaré lower
bound persists when the middle site is eliminated. The formulation
with a free constant avoids tracking the change of the mean.

These are the scalar estimates for the swap gap comparison.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ManyBody.Swap

/-- A weighted edge. Its orientation is immaterial for symmetric costs.
The same edge can occur several times. -/
structure Edge (V : Type*) where
  src : V
  dst : V
  weight : ℝ

variable {V : Type*} {S : Finset V} {G : List (Edge V)} {δ : ℝ}

/-- Sum of the costs of all edges with their weights. -/
def edgeSum (G : List (Edge V)) (f : V → V → ℝ) : ℝ :=
  (G.map fun e ↦ e.weight * f e.src e.dst).sum

/-- All endpoints lie in the specified set of active sites. -/
def SupportedOn (G : List (Edge V)) (S : Finset V) : Prop :=
  ∀ e ∈ G, e.src ∈ S ∧ e.dst ∈ S

/-- A lower bound `δ` for the unnormalized scalar graph Laplacian
on `S`. The shift may depend on the function. -/
def HasPoincareBound (G : List (Edge V)) (S : Finset V) (δ : ℝ) : Prop :=
  ∀ f : V → ℂ, ∃ c : ℂ, δ * ∑ i ∈ S, ‖f i - c‖ ^ 2 ≤
    edgeSum G fun a b ↦ ‖f a - f b‖ ^ 2

theorem edgeSum_cons (e : Edge V) (G : List (Edge V)) (f : V → V → ℝ) :
    edgeSum (e :: G) f = e.weight * f e.src e.dst + edgeSum G f := by
  simp [edgeSum]

theorem supportedOn_cons {e : Edge V} :
    SupportedOn (e :: G) S ↔ (e.src ∈ S ∧ e.dst ∈ S) ∧ SupportedOn G S := by
  simp [SupportedOn]

/-- In the mean-zero subspace the norm itself is controlled. -/
theorem HasPoincareBound.of_sum_eq_zero (h : HasPoincareBound G S δ) (hδ : 0 ≤ δ)
    {f : V → ℂ} (hf : ∑ i ∈ S, f i = 0) :
    δ * ∑ i ∈ S, ‖f i‖ ^ 2 ≤ edgeSum G fun a b ↦ ‖f a - f b‖ ^ 2 := by
  obtain ⟨c, hc⟩ := h f
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hδ) hc
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hf,
    zero_mul, Complex.zero_re, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

private theorem exists_series_extension (x y : ℂ) {p q : ℝ} (h : 0 < p + q) :
    ∃ z : ℂ, p * ‖x - z‖ ^ 2 + q * ‖z - y‖ ^ 2 = p * q / (p + q) * ‖x - y‖ ^ 2 := by
  have hp : (p : ℂ) + q ≠ 0 := by exact_mod_cast h.ne'
  let z := ((p : ℂ) * x + q * y) / (p + q)
  have hx : x - z = (q : ℂ) * (x - y) / (p + q) := by unfold z; field_simp; ring
  have hy : z - y = (p : ℂ) * (x - y) / (p + q) := by unfold z; field_simp; ring
  refine ⟨z, ?_⟩
  rw [hx, hy, ← Complex.ofReal_add]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  field_simp
  ring

variable [DecidableEq V] {a b v : V} {p q : ℝ}

/-- Eliminating a degree-two site preserves every nonnegative lower
bound on the scalar Poincaré constant. One incident weight may vanish. -/
theorem HasPoincareBound.series
    (h : HasPoincareBound (⟨a, v, p⟩ :: ⟨v, b, q⟩ :: G) (insert v S) δ) (hδ : 0 ≤ δ)
    (hs : SupportedOn G S) (ha : a ∈ S) (hb : b ∈ S) (hv : v ∉ S) (hpq : 0 < p + q) :
    HasPoincareBound (⟨a, b, p * q / (p + q)⟩ :: G) S δ := by
  intro f
  obtain ⟨z, hz⟩ := exists_series_extension (f a) (f b) hpq
  let g := Function.update f v z
  have hg (i) (hi : i ∈ S) : g i = f i :=
    Function.update_of_ne (show i ≠ v by rintro rfl; contradiction) _ _
  have ht : edgeSum G (fun a b ↦ ‖g a - g b‖ ^ 2) =
      edgeSum G (fun a b ↦ ‖f a - f b‖ ^ 2) := by
    unfold edgeSum
    congr 1
    exact List.map_congr_left fun e he ↦ by simp only [hg _ (hs e he).1, hg _ (hs e he).2]
  obtain ⟨c, hc⟩ := h g
  refine ⟨c, ?_⟩
  simp only [edgeSum_cons, hg a ha, hg b hb, show g v = z from Function.update_self ..,
    ht, ← add_assoc, hz] at hc ⊢
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_left _ hδ
  rw [Finset.sum_insert hv, Finset.sum_congr rfl (fun i hi ↦
    show ‖f i - c‖ ^ 2 = ‖g i - c‖ ^ 2 by rw [hg _ hi])]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Reduction by series elimination and identities of undirected
weighted edge sums. The last constructor allows reordering, combining
parallel edges and dropping loops or zero-weight edges. -/
inductive IsSeriesReducible : Finset V → List (Edge V) → Prop
  | single (a : V) (p : ℝ) : IsSeriesReducible {a} [⟨a, a, p⟩]
  | series {S : Finset V} {G : List (Edge V)} {a b v : V} {p q : ℝ}
      (hv : v ∉ S) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
      (h : IsSeriesReducible S (⟨a, b, p * q / (p + q)⟩ :: G)) :
      IsSeriesReducible (insert v S) (⟨a, v, p⟩ :: ⟨v, b, q⟩ :: G)
  | congr {S : Finset V} {G G' : List (Edge V)}
      (h : IsSeriesReducible S G) (hs : SupportedOn G' S)
      (he : ∀ f : V → V → ℝ, (∀ i, f i i = 0) → (∀ i j, f i j = f j i) →
        edgeSum G f = edgeSum G' f) : IsSeriesReducible S G'

/-- The active set contains the endpoints at each step. -/
theorem IsSeriesReducible.supportedOn (h : IsSeriesReducible S G) : SupportedOn G S := by
  induction h with
  | single => simp [SupportedOn]
  | series _ _ _ _ _ ih =>
    obtain ⟨⟨ha, hb⟩, hG⟩ := supportedOn_cons.mp ih
    rw [supportedOn_cons, supportedOn_cons]
    exact ⟨⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self ..⟩,
      ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem hb⟩, fun e he ↦
        ⟨Finset.mem_insert_of_mem (hG e he).1, Finset.mem_insert_of_mem (hG e he).2⟩⟩
  | congr _ hs _ _ => exact hs

end ManyBody.Swap
