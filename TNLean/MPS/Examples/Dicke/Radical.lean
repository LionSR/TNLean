/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dicke.CyclicWord
public import TNLean.MPS.Examples.Dicke.LocalExcitation
public import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import TNLean.MPS.Tensor.DirectSum.BlockAssembly

/-!
# A radical criterion for the periodic cost of cyclic states

Let the exact length-\(L\) words span a finite-dimensional complex algebra and let
\(\tau\) be a cyclic functional. The exact periodic bond cost of \(\tau(a_w)\)
is bounded if \(\tau\) vanishes on the Jacobson radical. Otherwise it has order
\(\sqrt N\). The letters of a competing periodic representation may depend on the
length and need not satisfy any of the multiplication relations of the original algebra.

The mechanism is local. Choose \(x\) in the radical with \(\tau(x)\ne0\) such that
\(\tau(xy)=0\) on the radical. Nilpotence guarantees such an \(x\). On the complement
of an insertion of \(x\) the state factors through the semisimple quotient. This
gives a detector to which the single-mark lower bound applies.
-/

@[expose] public section

noncomputable section

open MPTensor Module

namespace MPSTensor.CyclicWord

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] {d L N R : ℕ}

private lemma factor_through {I : Ideal 𝒜} [I.IsTwoSided] (τ : 𝒜 →ₗ[ℂ] ℂ)
    (hz : ∀ x ∈ I, τ x = 0) :
    ∃ f : (𝒜 ⧸ I) →ₗ[ℂ] ℂ, ∀ x, f (Ideal.Quotient.mkₐ ℂ I x) = τ x := by
  let q := Ideal.Quotient.mkₐ ℂ I
  have hq : LinearMap.range q.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℂ I)
  obtain ⟨g, hg⟩ := q.toLinearMap.exists_rightInverse_of_surjective hq
  refine ⟨τ ∘ₗ g, fun x ↦ ?_⟩
  have hx : q (g (q x) - x) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hg (q x))
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  exact hz _ (Ideal.Quotient.eq_zero_iff_mem.mp hx)

private lemma exists_mark {I : Ideal 𝒜} [I.IsTwoSided] (hnil : IsNilpotent I)
    (τ : 𝒜 →ₗ[ℂ] ℂ) (ht : ∀ x y, τ (x * y) = τ (y * x)) (hne : ∃ x ∈ I, τ x ≠ 0) :
    ∃ x ∈ I, τ x ≠ 0 ∧ ∀ y ∈ I, τ (x * y) = 0 := by
  by_contra! h
  have hpow (n : ℕ) : ∃ x ∈ I ^ (n + 1), x ∈ I ∧ τ x ≠ 0 := by
    induction n with
    | zero =>
      obtain ⟨x, hx, hτ⟩ := hne
      exact ⟨x, by simpa [Submodule.pow_one] using hx, hx, hτ⟩
    | succ n ih =>
      obtain ⟨x, hx, hx', hτ⟩ := ih
      obtain ⟨y, hy, hy'⟩ := h x hx' hτ
      refine ⟨y * x, ?_, I.mul_mem_left y hx', by rwa [ht]⟩
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hy hx
  obtain ⟨n, hn⟩ := hnil
  obtain ⟨x, hx, _, hτ⟩ := hpow n
  rw [Ideal.IsTwoSided.pow_succ, hn, Ideal.zero_eq_bot, Ideal.mul_bot, Submodule.mem_bot] at hx
  exact hτ (by rw [hx, map_zero])

private lemma cyclic_matrix {r : ℕ} [NeZero r]
    (f : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ) (hf : ∀ x y, f (x * y) = f (y * x))
    (x : Matrix (Fin r) (Fin r) ℂ) : f x = f (Matrix.single 0 0 1) * x.trace := by
  induction x using Matrix.induction_on with
  | h_add x y hx hy => rw [map_add, Matrix.trace_add, hx, hy, mul_add]
  | h_std_basis i j z =>
    have he := hf (Matrix.single i 0 z) (Matrix.single 0 j 1)
    rw [Matrix.single_mul_single_same, mul_one] at he
    rw [he]
    by_cases hij : i = j
    · subst j
      rw [Matrix.single_mul_single_same, one_mul, Matrix.trace_single_eq_same, mul_comm _ z,
        ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hij) _, map_zero,
        Matrix.trace_single_eq_of_ne _ _ _ hij, mul_zero]

private lemma weighted_traces [FiniteDimensional ℂ 𝒜] [IsSemisimpleRing 𝒜]
    (τ : 𝒜 →ₗ[ℂ] ℂ) (ht : ∀ x y, τ (x * y) = τ (y * x)) :
    ∃ (r : ℕ) (D : Fin r → ℕ) (π : ∀ i, 𝒜 →ₐ[ℂ] Matrix (Fin (D i)) (Fin (D i)) ℂ)
      (w : Fin r → ℂ), ∀ x, τ x = ∑ i, w i * (π i x).trace := by
  obtain ⟨r, D, hD, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ 𝒜
  let M := fun i ↦ Matrix (Fin (D i)) (Fin (D i)) ℂ
  let f := τ ∘ₗ e.symm.toLinearMap
  let g := fun i ↦ f ∘ₗ LinearMap.single ℂ M i
  have hg (i) (x y : M i) : g i (x * y) = g i (y * x) := by
    simp only [g, f, LinearMap.comp_apply, LinearMap.single_apply, AlgEquiv.toLinearMap_apply,
      Pi.single_mul, map_mul]
    exact ht _ _
  refine ⟨r, D, fun i ↦ (Pi.evalAlgHom ℂ M i).comp e.toAlgHom,
    fun i ↦ g i (Matrix.single 0 0 1), fun x ↦ ?_⟩
  calc
    _ = f (e x) := by simp [f]
    _ = ∑ i, g i (e x i) := by
      simp only [g, LinearMap.comp_apply, LinearMap.single_apply, ← map_sum,
        Finset.univ_sum_single]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ cyclic_matrix (g i) (hg i) _

variable [FiniteDimensional ℂ 𝒜]

/-- When the boundary vanishes on the radical, one fixed bond dimension suffices
at every positive length. Each simple summand absorbs a scalar by an \(N\)-th root. -/
theorem exists_fixed_bond_of_vanishes_jacobson (a : Fin d → 𝒜) (τ : 𝒜 →ₗ[ℂ] ℂ)
    (ht : ∀ x y, τ (x * y) = τ (y * x)) (hz : ∀ x ∈ Ring.jacobson 𝒜, τ x = 0) :
    ∃ R, ∀ N : ℕ, 0 < N → ∃ T : MPSTensor d R, ∀ σ : Cfg d N, mpv T σ = state a τ σ := by
  let := IsArtinianRing.of_finite ℂ 𝒜
  let J := Ring.jacobson 𝒜
  let q := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨f, hf⟩ := factor_through τ hz
  have ht' (x y : 𝒜 ⧸ J) : f (x * y) = f (y * x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ J x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ J y
    rw [← map_mul, ← map_mul, hf, hf, ht]
  obtain ⟨r, D, π, w, hw⟩ := weighted_traces f ht'
  refine ⟨∑ i, D i, fun N hN ↦ ?_⟩
  choose μ hμ using fun i ↦ IsAlgClosed.exists_pow_nat_eq (w i) hN
  let A := fun i (b : Fin d) ↦ (π i).comp q (a b)
  refine ⟨toTensorFromBlocks μ A, fun σ ↦ ?_⟩
  rw [mpv_toTensorFromBlocks_eq_sum, state, ← hf, hw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hμ, smul_eq_mul, mpv_eq, coeff_eq, evalWord_hom]
  rfl

/-- A nonzero radical component forces square-root cost. The prefactor uses only
the size of the chosen block and the dimension of the semisimple quotient. -/
theorem le_sq_of_nonzero_jacobson {a : Fin d → 𝒜} (hL : 0 < L) (ha : IsSpanning a L)
    (τ : 𝒜 →ₗ[ℂ] ℂ) (ht : ∀ x y, τ (x * y) = τ (y * x))
    (hne : ∃ x ∈ Ring.jacobson 𝒜, τ x ≠ 0) (hN : 2 * L ≤ N)
    (T : MPSTensor d R) (hT : ∀ σ : Cfg d N, mpv T σ = state a τ σ) :
    N ≤ (L * (R * finrank ℂ (𝒜 ⧸ Ring.jacobson 𝒜))) ^ 2 := by
  let := IsArtinianRing.of_finite ℂ 𝒜
  let J := Ring.jacobson 𝒜
  let q := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show L ≤ N by omega)
  obtain ⟨z, hz, hτ, hkill⟩ := exists_mark (IsArtinianRing.isNilpotent_jacobson 𝒜) τ ht hne
  obtain ⟨x, hx⟩ := ha.exists_combination z
  obtain ⟨f, hf⟩ := factor_through (τ ∘ₗ LinearMap.mulLeft ℂ z) hkill
  obtain ⟨π, C, hC⟩ := exists_trace_representation f
  let A := fun i ↦ π (q (a i))
  have hr (v : Cfg d n) : (C * Kraus.evalWord A (List.ofFn v)).trace = τ (z * product a v) := by
    change (C * Kraus.evalWord (fun i ↦ π.comp q (a i)) (List.ofFn v)).trace = _
    rw [evalWord_hom, AlgHom.comp_apply, hC, hf]
    rfl
  refine le_sq_of_local_excitation hL T A C x ?_ ?_ ?_
  · change (∑ u, x u • Kraus.evalWord (fun i ↦ π.comp q (a i)) (List.ofFn u)) = 0
    simp only [evalWord_hom, ← map_smul, ← map_sum]
    change π (q (∑ u, x u • product a u)) = 0
    rw [hx, show q z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  · intro v
    rw [hr, ← hx]
    simp only [hT, state, product_append, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul]
  · by_contra! h
    obtain ⟨y, hy⟩ := (ha.mono hL (show L ≤ n by omega)).exists_combination 1
    apply hτ
    rw [← mul_one z, ← hy, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [mul_smul_comm, map_smul, ← hr, h, smul_zero]

/-- The exact periodic cost stays bounded along arbitrarily large rings if and
only if the functional annihilates the Jacobson radical. The full-span hypothesis
is at one fixed length. Algebra generation by words of mixed lengths would be weaker. -/
theorem bounded_mpv_iff_vanishes_jacobson {a : Fin d → 𝒜} (hL : 0 < L) (ha : IsSpanning a L)
    (τ : 𝒜 →ₗ[ℂ] ℂ) (ht : ∀ x y, τ (x * y) = τ (y * x)) :
    (∃ M : ℕ, ∀ n : ℕ, ∃ N ≥ n, ∃ R ≤ M, ∃ T : MPSTensor d R,
      ∀ σ : Cfg d N, mpv T σ = state a τ σ) ↔ ∀ x ∈ Ring.jacobson 𝒜, τ x = 0 := by
  constructor
  · rintro ⟨M, hM⟩
    by_contra! h
    let b := finrank ℂ (𝒜 ⧸ Ring.jacobson 𝒜)
    obtain ⟨N, hN, R, hR, T, hT⟩ := hM (2 * L + (L * (M * b)) ^ 2 + 1)
    have hl : N ≤ (L * (R * b)) ^ 2 := le_sq_of_nonzero_jacobson hL ha τ ht h (by omega) T hT
    have hm : (L * (R * b)) ^ 2 ≤ (L * (M * b)) ^ 2 := by gcongr
    omega
  · intro hz
    obtain ⟨M, hM⟩ := exists_fixed_bond_of_vanishes_jacobson a τ ht hz
    exact ⟨M, fun n ↦ ⟨n + 1, by omega, M, le_rfl, hM _ (Nat.succ_pos _)⟩⟩

end MPSTensor.CyclicWord
