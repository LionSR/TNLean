/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.TangentUpper
public import Mathlib.LinearAlgebra.Trace

/-!
# Cyclic states of finite-dimensional algebras

A finite-dimensional complex algebra, letters \(a_i\), and a cyclic functional
\(\tau(xy)=\tau(yx)\) give the amplitudes \(\tau(a_{i_1}\cdots a_{i_N})\).
The left regular action realizes the functional by a boundary matrix. Inserting
the boundary at every site gives the same state \(N\) times. Hence a single W
clock suffices to turn the boundary into a periodic trace.
-/

@[expose] public section

noncomputable section

open MPTensor Module

namespace MPSTensor.CyclicWord

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] {d D L N : ℕ}

/-- The product of the letters in a physical configuration, in site order. -/
def product (a : Fin d → 𝒜) (σ : Cfg d N) : 𝒜 := ((List.ofFn σ).map a).prod

/-- The amplitude with boundary functional \(\tau\). -/
def state (a : Fin d → 𝒜) (τ : 𝒜 →ₗ[ℂ] ℂ) (σ : Cfg d N) : ℂ := τ (product a σ)

/-- A single exact length spans the whole algebra. -/
def IsSpanning (a : Fin d → 𝒜) (L : ℕ) : Prop :=
  Submodule.span ℂ (Set.range fun σ : Cfg d L ↦ product a σ) = ⊤

omit [Algebra ℂ 𝒜] in
theorem product_append (a : Fin d → 𝒜) (u : Cfg d L) (v : Cfg d N) :
    product a (Fin.append u v) = product a u * product a v := by
  simp only [product, List.ofFn_fin_append, List.map_append, List.prod_append]

omit [Algebra ℂ 𝒜] in
private lemma product_cons (a : Fin d → 𝒜) (i : Fin d) (v : Cfg d N) :
    product a (Fin.cons i v) = a i * product a v := by
  simp [product, List.ofFn_succ]

/-- Exact-length spanning persists when sites are added. -/
theorem IsSpanning.mono {a : Fin d → 𝒜} (h : IsSpanning a L) (hL : 0 < L) (hN : L ≤ N) :
    IsSpanning a N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  unfold IsSpanning at *
  induction N, hN using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [eq_top_iff, ← h]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, rfl⟩
    let i := σ 0
    let v := σ ∘ Fin.succ
    have he : product a σ = a i * product a v := by
      simp [product, List.ofFn_succ, i, v, Function.comp_def]
    beta_reduce
    rw [he]
    have hv : product a v ∈ Submodule.span ℂ (Set.range fun u : Cfg d n ↦ product a u) := by
      rw [ih]; exact Submodule.mem_top
    generalize product a v = x at hv ⊢
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      exact Submodule.subset_span ⟨Fin.cons i u, product_cons a i u⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- Realize an arbitrary algebra element as a physical covector. -/
theorem IsSpanning.exists_combination {a : Fin d → 𝒜} (h : IsSpanning a L) (y : 𝒜) :
    ∃ x : Cfg d L → ℂ, ∑ u, x u • product a u = y := by
  let f := Fintype.linearCombination ℂ fun σ : Cfg d L ↦ product a σ
  have hf : LinearMap.range f = ⊤ := by rw [Fintype.range_linearCombination]; exact h
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp hf y
  exact ⟨x, hx⟩

theorem evalWord_hom (a : Fin d → 𝒜)
    (π : 𝒜 →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ) (w : List (Fin d)) :
    Kraus.evalWord (fun i ↦ π (a i)) w = π (w.map a).prod := by
  induction w with
  | nil => simp
  | cons i w ih => rw [Kraus.evalWord_cons, ih, List.map_cons, List.prod_cons, map_mul]

variable [FiniteDimensional ℂ 𝒜]

/-- The regular action represents every linear functional by a boundary matrix. -/
theorem exists_trace_representation (τ : 𝒜 →ₗ[ℂ] ℂ) :
    ∃ (π : 𝒜 →ₐ[ℂ] Matrix (Fin (finrank ℂ 𝒜)) (Fin (finrank ℂ 𝒜)) ℂ)
      (C : Matrix (Fin (finrank ℂ 𝒜)) (Fin (finrank ℂ 𝒜)) ℂ),
      ∀ x, (C * π x).trace = τ x := by
  let b := finBasis ℂ 𝒜
  let E := LinearMap.toMatrixAlgEquiv b
  refine ⟨E.toAlgHom.comp (Algebra.lmul ℂ 𝒜), E (τ.smulRight 1), fun x ↦ ?_⟩
  change (E (τ.smulRight 1) * E (Algebra.lmul ℂ 𝒜 x)).trace = _
  rw [← map_mul]
  change (LinearMap.toMatrix b b ((τ ∘ₗ LinearMap.mulLeft ℂ x).smulRight 1)).trace = _
  rw [← LinearMap.trace_eq_matrix_trace, LinearMap.trace_smulRight, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, mul_one]

/-- A cyclic functional requires at most the regular dimension times the cost of
a single W tensor. Neither semisimplicity nor a spanning hypothesis is needed. -/
theorem exists_mpv_eq_state (a : Fin d → 𝒜) (τ : 𝒜 →ₗ[ℂ] ℂ)
    (ht : ∀ x y, τ (x * y) = τ (y * x)) (hN : 0 < N) :
    ∃ R ≤ 6 * N.sqrt * finrank ℂ 𝒜, ∃ T : MPSTensor d R,
      ∀ σ : Cfg d N, mpv T σ = state a τ σ := by
  obtain ⟨π, C, hC⟩ := exists_trace_representation τ
  let A : MPSTensor d (finrank ℂ 𝒜) := fun i ↦ π (a i)
  let f := fun w : List (Fin d) ↦ τ (w.map a).prod
  have hc (x y) : f (x ++ y) = f (y ++ x) := by
    simp only [f, List.map_append, List.prod_append]
    exact ht _ _
  have he (w : List (Fin d)) (_ : w.length = N) : (C * Kraus.evalWord A w).trace = f w := by
    rw [evalWord_hom a π w, hC]
  obtain ⟨R, hR, c, hw⟩ := exists_isPeriodicWState_lt_six_mul_sqrt hN
  obtain ⟨T, hT⟩ := exists_mpv_eq_cyclic_boundary hw hN A C f hc he
  exact ⟨R * finrank ℂ 𝒜, Nat.mul_le_mul_right _ hR.le, T, hT⟩

end MPSTensor.CyclicWord
