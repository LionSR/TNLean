/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.Chain.Defs

/-!
# Arc products and window injectivity for site-dependent closed chains

This file provides the site-dependent vocabulary for the overlapping-window
route to the closed-chain corollaries of the Fundamental Theorem for normal
PEPS (arXiv:1804.04964, Section `normal_alt`, lines 1915--2295 of
`Papers/1804.04964/paper_normal.tex`).  The source states its Lemma 5 (lines
2045--2255) for site-dependent tensors `A_1, …, A_5` on five sites whose
two-site windows are injective; the previously landed development
(`TNLean/PEPS/FundamentalTheorem/Cycle/CycleMPSOverlapCapstone.lean` and its consumers) specializes
to one site-independent tensor.  Here the closed chain carries a family of
tensors, one per site (`MPSChainTensor (Fin d) (Fin D) n`), and the basic objects are

* `MPSChainTensor.arcEval`: the ordered product of the letters of a word
  along an arc of consecutive sites, starting at a given site of the closed
  chain; site indices wrap around the chain.
* `MPSChainTensor.IsWindowInjective`: every window of `L` consecutive sites
  is injective — the word products of the window span the full matrix
  algebra (the source's "the blocking of any two consecutive tensors is
  injective", lines 1928--1940, for the general window length `L`).
* `MPSChainTensor.GaugeEquiv.sameState`: cyclic virtual gauges preserve the
  closed-chain state.

The general varying-dimension arc-spanning, trace-stripping, and overlapping-window
machinery lives in `TNLean/PEPS/FundamentalTheorem/Cycle/VaryingChainOverlapWindow.lean`.

**Scope restriction (uniform physical and bond dimensions):** the source
poses no restriction on the local dimensions of the site-dependent tensors,
while here all sites share one physical dimension `d` and all bonds one bond
dimension `D`, matching the chain vocabulary of `TNLean/MPS/Tensor/Chain/Defs.lean`.
Documented in `docs/paper-gaps/peps_normal_ft_section3_route.tex`.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section `normal_alt`, lines 1915--2295 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

open scoped Matrix
open scoped Fin.NatCast

namespace MPSChainTensor

variable {d D n : ℕ}

/-! ### Arc products along the closed chain -/

/-- **The arc product of a site-dependent chain** (arXiv:1804.04964, the
site-dependent windows of Section `normal_alt`, lines 1915--2255 of
`Papers/1804.04964/paper_normal.tex`).  The word `w` is read on the arc of
consecutive sites starting at site `s` of the closed chain: the first letter
is contracted with the tensor at site `s`, the second with the tensor at
site `s + 1`, and so on, indices wrapping around the chain. -/
def arcEval [NeZero n] (A : MPSChainTensor (Fin d) (Fin D) n) :
    ℕ → List (Fin d) → Matrix (Fin D) (Fin D) ℂ
  | _, [] => 1
  | s, i :: w => A (s : Fin n) i * arcEval A (s + 1) w

@[simp] lemma arcEval_nil [NeZero n] (A : MPSChainTensor (Fin d) (Fin D) n) (s : ℕ) :
    arcEval A s [] = 1 := rfl

@[simp] lemma arcEval_cons [NeZero n] (A : MPSChainTensor (Fin d) (Fin D) n) (s : ℕ)
    (i : Fin d) (w : List (Fin d)) :
    arcEval A s (i :: w) = A (s : Fin n) i * arcEval A (s + 1) w := rfl

/-- Concatenation splits the arc product at the matching intermediate
site. -/
lemma arcEval_append [NeZero n] (A : MPSChainTensor (Fin d) (Fin D) n) (s : ℕ)
    (w₁ w₂ : List (Fin d)) :
    arcEval A s (w₁ ++ w₂) = arcEval A s w₁ * arcEval A (s + w₁.length) w₂ := by
  induction w₁ generalizing s with
  | nil => simp
  | cons i w₁ ih =>
      rw [List.cons_append, arcEval_cons, arcEval_cons, ih (s + 1),
        Matrix.mul_assoc, List.length_cons,
        show s + (w₁.length + 1) = s + 1 + w₁.length by omega]

/-- On the constant chain the arc product is the word product of the
repeated tensor. -/
lemma arcEval_const [NeZero n] (B : MPSTensor d D) (s : ℕ) (w : List (Fin d)) :
    arcEval (fun _ : Fin n => B) s w = Kraus.evalWord B w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => rw [arcEval_cons, Kraus.evalWord_cons, ih (s + 1)]

/-- **Arc products telescope under a cyclic gauge**
(arXiv:1804.04964, Applications section, lines 1863--1889).

If two site-dependent chains are related by a cyclic virtual gauge, then every
arc product of the second chain is the corresponding arc product of the first
chain conjugated by the gauges at the two boundary bonds.  For a full closed
chain this is the cancellation mechanism behind the source's substitution of
the \(L_i,R_i\) expression into the trace. -/
theorem arcEval_eq_gauge_conj [NeZero n] {A B : MPSChainTensor (Fin d) (Fin D) n}
    {Z : Fin n → GL (Fin D) ℂ}
    (hZ : ∀ (k : Fin n) (i : Fin d),
      B k i = (Z k : Matrix (Fin D) (Fin D) ℂ) * A k i *
        (((Z (cyclicSucc k))⁻¹ : GL (Fin D) ℂ) :
          Matrix (Fin D) (Fin D) ℂ))
    (s : ℕ) (w : List (Fin d)) :
    arcEval B s w =
      (Z (s : Fin n) : Matrix (Fin D) (Fin D) ℂ) * arcEval A s w *
        (((Z ((s + w.length : ℕ) : Fin n))⁻¹ : GL (Fin D) ℂ) :
          Matrix (Fin D) (Fin D) ℂ) := by
  induction w generalizing s with
  | nil =>
      simp only [arcEval_nil, List.length_nil, Nat.add_zero, Matrix.mul_one,
        Units.mul_inv]
  | cons i w ih =>
      have hsucc : cyclicSucc (s : Fin n) = ((s + 1 : ℕ) : Fin n) := by
        rw [cyclicSucc_eq_add_one]
        norm_num [Nat.cast_add]
      have hlen : s + (i :: w).length = s + 1 + w.length := by
        rw [List.length_cons]
        omega
      rw [arcEval_cons, arcEval_cons, hZ (s : Fin n) i, hsucc, ih (s + 1), hlen]
      simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]

/-! ### Window injectivity -/

/-- **Window injectivity of a site-dependent chain** (arXiv:1804.04964,
Section `normal_alt`: "the blocking of any two consecutive tensors … is
injective", lines 1928--1940 of `Papers/1804.04964/paper_normal.tex`, for a
general window length `L`). Every window of `L` consecutive sites of the
closed chain is injective: the arc products of the window span the full
matrix algebra. -/
def IsWindowInjective [NeZero n] (A : MPSChainTensor (Fin d) (Fin D) n) (L : ℕ) : Prop :=
  ∀ s : ℕ, Submodule.span ℂ (Set.range fun a : Fin L → Fin d =>
    arcEval A s (List.ofFn a)) = ⊤

/-- A site-independent block-injective tensor is window injective as a
constant chain. -/
theorem isWindowInjective_const [NeZero n] {B : MPSTensor d D} {L : ℕ}
    (hB : Kraus.IsNBlkInjective B L) :
    IsWindowInjective (fun _ : Fin n => B) L := by
  intro s
  have hcast : (fun a : Fin L → Fin d =>
      arcEval (fun _ : Fin n => B) s (List.ofFn a)) =
      fun a : Fin L → Fin d => Kraus.evalWord B (List.ofFn a) := by
    funext a
    exact arcEval_const B s (List.ofFn a)
  rw [hcast]
  exact hB

/-- Sitewise algebraic injectivity is window injectivity at length one.

This is the `L = 1` specialization used for the injective closed-chain
Fundamental Theorem in arXiv:1804.04964, Theorem `thm:inj_MPS`
(lines 688--725). -/
theorem isWindowInjective_one_of_isInjective [NeZero n] {A : MPSChainTensor (Fin d) (Fin D) n}
    (hA : IsInjective A) : IsWindowInjective A 1 := by
  intro s
  have hrange : (Set.range fun a : Fin 1 → Fin d => arcEval A s (List.ofFn a)) =
      Set.range (A (s : Fin n)) := by
    ext M
    constructor
    · rintro ⟨a, hM⟩
      refine ⟨a 0, ?_⟩
      simpa only [List.ofFn_succ, List.ofFn_zero, arcEval_cons, arcEval_nil,
        Matrix.mul_one] using hM
    · rintro ⟨i, hM⟩
      refine ⟨fun _ => i, ?_⟩
      simpa only [List.ofFn_succ, List.ofFn_zero, arcEval_cons, arcEval_nil,
        Matrix.mul_one] using hM
  rw [hrange]
  exact hA (s : Fin n)

/-! ### Closed-chain coefficients and gauge invariance -/

/-- The arc product of a word of tuple letters is the ordered product of the
matrices selected at the rebased sites. -/
private theorem arcEval_ofFn_eq_prod [NeZero n] (A : MPSChainTensor (Fin d) (Fin D) n) :
    ∀ {m : ℕ} (g : Fin m → Fin n) (τ : Fin m → Fin d) (s : ℕ),
      (∀ k : Fin m, ((s + k.val : ℕ) : Fin n) = g k) →
      arcEval A s (List.ofFn τ) = Fin.prod fun k => A (g k) (τ k) := by
  intro m
  induction m with
  | zero =>
      intro g τ s hg
      rw [List.ofFn_zero, arcEval_nil, Fin.prod_zero]
  | succ m ih =>
      intro g τ s hg
      rw [List.ofFn_succ, arcEval_cons,
        Fin.prod_succ fun k => A (g k) (τ k)]
      congr 1
      · rw [← hg 0]
        norm_num
      · exact ih (fun k => g k.succ) (fun k => τ k.succ) (s + 1) fun k => by
          rw [← hg k.succ]
          congr 1
          rw [Fin.val_succ]
          omega

/-- The closed-chain coefficient is the trace of the arc product based at
site `0`. -/
lemma coeff_eq_trace_arcEval [NeZero n] (A : MPSChainTensor (Fin d) (Fin D) n)
    (σ : Fin n → Fin d) :
    coeff A σ = Matrix.trace (arcEval A 0 (List.ofFn σ)) := by
  rw [coeff_eq]
  congr 1
  rw [arcEval_ofFn_eq_prod A (fun k => k) σ 0 fun k => by
    rw [Nat.zero_add, Fin.cast_val_eq_self]]
  exact eval_eq_finProd A σ

/-- A cyclic virtual gauge leaves the closed-chain state unchanged
(arXiv:1804.04964, Applications section, lines 1863--1889). -/
theorem GaugeEquiv.sameState [NeZero n] {A B : MPSChainTensor (Fin d) (Fin D) n}
    (hAB : GaugeEquiv A B) : SameState A B := by
  obtain ⟨Z, hZ⟩ := hAB
  intro σ
  rw [coeff_eq_trace_arcEval A σ, coeff_eq_trace_arcEval B σ]
  have hEval := arcEval_eq_gauge_conj (A := A) (B := B) (Z := Z) hZ 0 (List.ofFn σ)
  rw [hEval, List.length_ofFn]
  simpa using (Kraus.trace_conj_eq (Z 0) (arcEval A 0 (List.ofFn σ))).symm

end MPSChainTensor
