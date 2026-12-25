/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import TNLean.MPS.Tensor.Defs
import Mathlib.LinearAlgebra.Matrix.Bilinear
import QICLean.ManyBody.Hamiltonian.FrustrationFree

/-!
# The unique ground state on a ring of site-dependent tensors

On a ring of \(N\) sites let the tensor, the physical alphabet and the bond dimensions vary from
site to site. If the products over every window of \(L_0\) consecutive sites span the full space
of rectangular matrices, then the parent Hamiltonian of every range \(L\) with
\(L_0<L\le N\) has the matrix product vector as its unique ground state, up to scalars.

## Proof outline

A vector has a *boundary matrix* on the window of \(n\) sites starting at \(c\) when its
coefficients are \(\operatorname{tr}(X_\sigma A^{[c]}_{\sigma_c}\cdots
A^{[c+n-1]}_{\sigma_{c+n-1}})\) with \(X_\sigma\) depending only on the letters outside the window.

* Two windows of \(m+1\) sites that share \(m\ge L_0\) sites give
  \(X_\sigma A_x=B_{\sigma}Y_{x,\sigma}\), with \(A\), \(B\) the first and last tensors. Since
  \(\sum_xA_xC_x=\mathbb 1\) for some \(C_x\), this gives
  \(X_\sigma=B_\sigma\sum_xY_{x,\sigma}C_x\), so there is a boundary matrix on the union.
* Hence there is a boundary matrix \(X_c\) at every cut \(c\) of the whole ring. Moving the cut
  by one site gives \(X_cA^{[c]}_x=A^{[c]}_xX_{c+1}\), because the products over the other
  \(N-1\ge L_0\) sites span. After one circuit \(X_c\) commutes with a spanning family.

Source: arXiv:2011.12127, Section IV.C, lines 2048--2095, the matrix product state part of the
theorem `thm:4:unique-gs-L0_plus_1`, which holds independent of translational invariance.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {ι : Type*} {D : ι → ℕ} {X : ι → Type*} {s : ι → ι}

/-- The site reached from `c` after `n` moves to the right, where `s` is one move. -/
@[reducible] def siteAfter (s : ι → ι) : ℕ → ι → ι
  | 0, c => c
  | n + 1, c => siteAfter s n (s c)

theorem siteAfter_eq_iterate (n : ℕ) (c : ι) : siteAfter s n c = s^[n] c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [siteAfter, Function.iterate_succ_apply, ih]

/-- The ordered product of the tensors over the `n` sites starting at `c`, for a configuration
of the whole ring. -/
noncomputable def ringWord (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ) :
    ∀ (n : ℕ) (c : ι), (∀ k, X k) → Matrix (Fin (D c)) (Fin (D (siteAfter s n c))) ℂ
  | 0, c, _ => (1 : Matrix (Fin (D c)) (Fin (D c)) ℂ)
  | n + 1, c, σ => A c (σ c) * ringWord A n (s c) σ

/-- The identification of the bond spaces at two equal sites, as a matrix. -/
def bondCast (D : ι → ℕ) {a b : ι} (h : a = b) : Matrix (Fin (D a)) (Fin (D b)) ℂ :=
  Matrix.of fun i j ↦ if Fin.cast (congrArg D h) i = j then 1 else 0

theorem bondCast_rfl (a : ι) : bondCast D (rfl : a = a) = 1 := by
  ext i j
  simp [bondCast, Matrix.one_apply]

private theorem bondCast_mul_bondCast {a b c : ι} (h : a = b) (h' : b = c) :
    bondCast D h * bondCast D h' = bondCast D (h.trans h') := by
  subst h h'
  simp [bondCast_rfl]

private theorem bondCast_mul_tensor (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ)
    (σ : ∀ k, X k) {a b : ι} (h : a = b) :
    bondCast D h * A b (σ b) = A a (σ a) * bondCast D (congrArg s h) := by
  subst h
  simp [bondCast_rfl]

private theorem bondCast_mul (T : ∀ k, Matrix (Fin (D k)) (Fin (D k)) ℂ) {a b : ι}
    (h : a = b) : bondCast D h * T b = T a * bondCast D h := by
  subst h
  simp [bondCast_rfl]

section Words

variable (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ)

private theorem ringWord_succ (n : ℕ) (c : ι) (σ : ∀ k, X k) :
    ringWord A (n + 1) c σ = A c (σ c) * ringWord A n (s c) σ := rfl

private theorem siteAfter_succ' (n : ℕ) (c : ι) :
    s (siteAfter s n c) = siteAfter s (n + 1) c := by
  simp only [siteAfter_eq_iterate, Function.iterate_succ_apply']

private theorem ringWord_congr {n : ℕ} {c : ι} {σ τ : ∀ k, X k}
    (h : ∀ u < n, σ (siteAfter s u c) = τ (siteAfter s u c)) :
    ringWord A n c σ = ringWord A n c τ := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ringWord_succ, ringWord_succ, ih fun u hu ↦ h (u + 1) (by omega),
      show σ c = τ c from h 0 n.succ_pos]

/-- The tensor at the site after a window of `n` sites, ending in the bond of the window with
`n + 1` sites. -/
private noncomputable def lastTensor (n : ℕ) (c : ι) (σ : ∀ k, X k) :
    Matrix (Fin (D (siteAfter s n c))) (Fin (D (siteAfter s (n + 1) c))) ℂ :=
  A (siteAfter s n c) (σ (siteAfter s n c)) * bondCast D (siteAfter_succ' n c)

private theorem ringWord_succ' (n : ℕ) (c : ι) (σ : ∀ k, X k) :
    ringWord A (n + 1) c σ = ringWord A n c σ * lastTensor A n c σ := by
  induction n generalizing c with
  | zero =>
    change A c (σ c) * (1 : Matrix (Fin (D (s c))) (Fin (D (s c))) ℂ) =
      (1 : Matrix (Fin (D c)) (Fin (D c)) ℂ) * (A c (σ c) * bondCast D rfl)
    rw [bondCast_rfl, Matrix.one_mul]
  | succ n ih =>
    rw [ringWord_succ, ih, ringWord_succ, Matrix.mul_assoc]
    rfl

/-- Tensors with spanning products over a nonempty window have a joint right inverse at the first
site of the window. -/
private theorem exists_rightInverse [∀ k, Fintype (X k)] [∀ k, NeZero (D k)] {n : ℕ} (hn : 0 < n)
    {c : ι} (h : Submodule.span ℂ (Set.range (ringWord A n c)) = ⊤) :
    ∃ C : X c → Matrix (Fin (D (s c))) (Fin (D c)) ℂ, ∑ x, A c x * C x = 1 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let T : (X c → Matrix (Fin (D (s c))) (Fin (D (siteAfter s n (s c)))) ℂ) →ₗ[ℂ]
      Matrix (Fin (D c)) (Fin (D (siteAfter s n (s c)))) ℂ :=
    ∑ x, (mulLeftLinearMap _ ℂ (A c x)).comp (LinearMap.proj x)
  have hT (C) : T C = ∑ x, A c x * C x := by simp [T]
  have hsurj : LinearMap.range T = ⊤ := by
    rw [eq_top_iff, ← h, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    refine ⟨Pi.single (σ c) (ringWord A n (s c) σ), ?_⟩
    rw [hT, Finset.sum_eq_single (σ c) (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
      (by simp), Pi.single_eq_same, ringWord_succ]
  let j : Fin (D (siteAfter s n (s c))) := 0
  choose C hC using fun i ↦ LinearMap.range_eq_top.mp hsurj (Matrix.single i j (1 : ℂ))
  refine ⟨fun x ↦ ∑ i, C i x * Matrix.single j i (1 : ℂ), ?_⟩
  simp_rw [Matrix.mul_sum, ← Matrix.mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Matrix.sum_mul, ← hT, hC, Matrix.single_mul_single_same, mul_one]
  exact Matrix.sum_single_one

/-- Products over longer windows also span. -/
private theorem span_ringWord_of_le [∀ k, Finite (X k)] [∀ k, NeZero (D k)] {m n N : ℕ}
    (hm : 0 < m) (h : ∀ c, Submodule.span ℂ (Set.range (ringWord A m c)) = ⊤)
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N)) (hmn : m ≤ n) (hnN : n ≤ N)
    (c : ι) : Submodule.span ℂ (Set.range (ringWord A n c)) = ⊤ := by
  classical
  have := fun k ↦ Fintype.ofFinite (X k)
  induction n, hmn using Nat.le_induction generalizing c with
  | base => exact h c
  | succ n _ ih =>
    obtain ⟨C, hC⟩ := exists_rightInverse A hm (h c)
    refine eq_top_iff.mpr fun M _ ↦ ?_
    rw [← Matrix.one_mul M, ← hC, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    rw [Matrix.mul_assoc]
    have hle : (⊤ : Submodule ℂ _) ≤ (Submodule.span ℂ (Set.range (ringWord A (n + 1) c))).comap
        (mulLeftLinearMap (Fin (D (siteAfter s n (s c)))) ℂ (A c x)) := by
      rw [← ih (by omega) (s c), Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      refine Submodule.subset_span ⟨Function.update σ c x, ?_⟩
      rw [ringWord_succ, Function.update_self]
      refine congrArg _ (ringWord_congr A fun u hu ↦ Function.update_of_ne (fun he ↦ ?_) _ _)
      exact absurd (hinj c (show u + 1 < N by omega) (show 0 < N by omega) he) u.succ_ne_zero
    exact hle (Submodule.mem_top (x := C x * M))

end Words

/-! ### Boundary matrices on windows -/

private theorem eq_of_trace_mul_ringWord
    {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ} {n : ℕ} {c : ι}
    (h : Submodule.span ℂ (Set.range (ringWord A n c)) = ⊤)
    {M M' : Matrix (Fin (D (siteAfter s n c))) (Fin (D c)) ℂ}
    (hM : ∀ σ, (M * ringWord A n c σ).trace = (M' * ringWord A n c σ).trace) : M = M' :=
  Matrix.ext_iff_trace_mul_right.mpr fun T ↦ DFunLike.congr_fun (LinearMap.ext_on_range h
    (f := (Matrix.traceLinearMap _ ℂ ℂ).comp (mulLeftLinearMap _ ℂ M))
    (g := (Matrix.traceLinearMap _ ℂ ℂ).comp (mulLeftLinearMap _ ℂ M')) hM) T

/-- The boundary matrices `Y σ` represent the coefficients of `ψ` on the window of `n` sites
starting at `c`, and depend only on the letters outside the window. -/
private structure IsBoundary (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ) (n : ℕ) (c : ι)
    (ψ : (∀ k, X k) → ℂ)
    (Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s n c))) (Fin (D c)) ℂ) : Prop where
  congr : ∀ σ τ, (∀ k, (∀ u < n, siteAfter s u c ≠ k) → σ k = τ k) → Y σ = Y τ
  coeff : ∀ σ, ψ σ = (Y σ * ringWord A n c σ).trace

section Boundary

variable {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ} {ψ : (∀ k, X k) → ℂ}

/-- Comparison of the boundary matrices on two windows shifted by one site. -/
private theorem IsBoundary.mul_eq {m N : ℕ} {c : ι}
    (hspan : Submodule.span ℂ (Set.range (ringWord A m (s c))) = ⊤)
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N)) (hm : m < N)
    {Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s (m + 1) c))) (Fin (D c)) ℂ}
    {Z : (∀ k, X k) → Matrix (Fin (D (siteAfter s (m + 1) (s c)))) (Fin (D (s c))) ℂ}
    (hY : IsBoundary A (m + 1) c ψ Y) (hZ : IsBoundary A (m + 1) (s c) ψ Z) (σ : ∀ k, X k) :
    Y σ * A c (σ c) = lastTensor A m (s c) σ * Z σ := by
  classical
  refine eq_of_trace_mul_ringWord hspan fun τ ↦ ?_
  let ρ : ∀ k, X k := fun k ↦ if ∃ u < m, siteAfter s u (s c) = k then τ k else σ k
  have hρ (k) (hk : ∀ u < m, siteAfter s u (s c) ≠ k) : ρ k = σ k :=
    ite_eq_right fun ⟨u, hu, h⟩ ↦ hk u hu h
  have hw : ringWord A m (s c) ρ = ringWord A m (s c) τ :=
    ringWord_congr A fun u hu ↦ ite_eq_left ⟨u, hu, rfl⟩
  have hρc : ρ c = σ c := hρ c fun u hu he ↦
    absurd (hinj c (show u + 1 < N by omega) (show 0 < N by omega) he) u.succ_ne_zero
  have hlast : lastTensor A m (s c) ρ = lastTensor A m (s c) σ := by
    rw [lastTensor, hρ _ fun u hu he ↦
      hu.ne (hinj (s c) (show u < N by omega) (show m < N by omega) he), lastTensor]
  have h := (hY.coeff ρ).symm.trans (hZ.coeff ρ)
  rw [ringWord_succ, ringWord_succ', hw, hρc, hlast,
    hY.congr ρ σ fun k hk ↦ hρ k fun u hu ↦ hk (u + 1) (by omega),
    hZ.congr ρ σ fun k hk ↦ hρ k fun u hu ↦ hk u (by omega), ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (lastTensor A m (s c) σ),
    ← Matrix.mul_assoc] at h
  exact h

/-- **The intersection property.** Boundary matrices on two windows shifted by one site, whose
overlap has spanning products, give a boundary matrix on the union. -/
private theorem IsBoundary.exists_succ [∀ k, Fintype (X k)] {m N : ℕ} {c : ι}
    (hspan : Submodule.span ℂ (Set.range (ringWord A m (s c))) = ⊤)
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N)) (hm : m + 1 < N)
    (hC : ∃ C : X c → Matrix (Fin (D (s c))) (Fin (D c)) ℂ, ∑ x, A c x * C x = 1)
    {Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s (m + 1) c))) (Fin (D c)) ℂ}
    {Z : (∀ k, X k) → Matrix (Fin (D (siteAfter s (m + 1) (s c)))) (Fin (D (s c))) ℂ}
    (hY : IsBoundary A (m + 1) c ψ Y) (hZ : IsBoundary A (m + 1) (s c) ψ Z) :
    ∃ W, IsBoundary A (m + 2) c ψ W := by
  classical
  obtain ⟨C, hC⟩ := hC
  let W (σ : ∀ k, X k) := ∑ x, Z (Function.update σ c x) * C x
  have hYW (σ) : Y σ = lastTensor A m (s c) σ * W σ := by
    rw [← Matrix.mul_one (Y σ), ← hC, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h := hY.mul_eq hspan hinj (by omega) hZ (Function.update σ c x)
    have hne : siteAfter s m (s c) ≠ c := fun he ↦
      absurd (hinj c (show m + 1 < N by omega) (show 0 < N by omega) he) m.succ_ne_zero
    rw [Function.update_self, hY.congr _ σ fun k hk ↦
      Function.update_of_ne (hk 0 m.succ_pos).symm _ _, lastTensor,
      Function.update_of_ne hne] at h
    rw [← Matrix.mul_assoc, h, ← Matrix.mul_assoc, lastTensor]
  refine ⟨W, fun σ τ h ↦ Finset.sum_congr rfl fun x _ ↦ ?_, fun σ ↦ ?_⟩
  · refine congrArg (· * C x) (hZ.congr _ _ fun k hk ↦ ?_)
    rcases eq_or_ne k c with rfl | hkc
    · simp
    rw [Function.update_of_ne hkc, Function.update_of_ne hkc]
    refine h k fun u hu ↦ ?_
    cases u with
    | zero => exact hkc.symm
    | succ u => exact hk u (by omega)
  · rw [hY.coeff, hYW, ringWord_succ' A (m + 1), Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc]
    rfl

/-- A boundary matrix on a window restricts to the window without its last site. -/
private theorem IsBoundary.pred {n N : ℕ} {c : ι}
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N)) (hn : n < N)
    {Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s (n + 1) c))) (Fin (D c)) ℂ}
    (hY : IsBoundary A (n + 1) c ψ Y) :
    IsBoundary A n c ψ fun σ ↦ lastTensor A n c σ * Y σ := by
  refine ⟨fun σ τ h ↦ ?_, fun σ ↦ ?_⟩
  · rw [hY.congr σ τ fun k hk ↦ h k fun u hu ↦ hk u (by omega), lastTensor, h _ fun u hu he ↦
      hu.ne (hinj c (show u < N by omega) (show n < N from hn) he), lastTensor]
  · rw [hY.coeff, ringWord_succ', ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

end Boundary

/-! ### Closing the ring -/

section Closing

variable {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ} {ψ : (∀ k, X k) → ℂ} {N : ℕ}

/-- The matrix product vector of the ring, cut open at the site `c`:
\(\sigma\mapsto\operatorname{tr}(A^{[c]}_{\sigma_c}A^{[c+1]}_{\sigma_{c+1}}\cdots)\) over the
`N` sites of one circuit. -/
noncomputable def ringState (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ) (c : ι)
    (hc : siteAfter s N c = c) (σ : ∀ k, X k) : ℂ :=
  (ringWord A N c σ * bondCast D hc).trace

/-- Moving the cut by one site does not change the vector. -/
theorem ringState_succ (hs : ∀ c, siteAfter s N c = c) (hN : 0 < N) (c : ι) :
    ringState A (s c) (hs (s c)) = ringState A c (hs c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN.ne'
  funext σ
  have h := bondCast_mul_tensor A σ (hs c)
  rw [ringState, ringWord_succ', lastTensor, ringState, ringWord_succ, Matrix.mul_assoc,
    Matrix.mul_assoc, bondCast_mul_bondCast, Matrix.mul_assoc, Matrix.trace_mul_comm (A c _),
    Matrix.mul_assoc, h]

/-- Boundary matrices at every cut of the whole ring make the vector a multiple of the matrix
product vector. -/
private theorem eq_smul_ringState (hs : ∀ c, siteAfter s N c = c)
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N))
    (hsurj : ∀ c k, ∃ u < N, siteAfter s u c = k) (hN : 0 < N)
    (hspan : ∀ c, Submodule.span ℂ (Set.range (ringWord A (N - 1) c)) = ⊤)
    (hspan' : ∀ c, Submodule.span ℂ (Set.range (ringWord A N c)) = ⊤)
    (h : ∀ c, ∃ Y, IsBoundary A N c ψ Y) (c : ι) :
    ∃ t : ℂ, ψ = t • ringState A c (hs c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN.ne'
  by_cases hne : Nonempty (∀ k, X k)
  swap
  · exact ⟨0, funext fun σ ↦ (hne ⟨σ⟩).elim⟩
  obtain ⟨σ₀⟩ := hne
  choose Y hY using h
  have hconst (c σ) : Y c σ = Y c σ₀ := (hY c).congr _ _ fun k hk ↦ by
    obtain ⟨u, hu, he⟩ := hsurj c k
    exact absurd he (hk u hu)
  let T (c : ι) : Matrix (Fin (D c)) (Fin (D c)) ℂ := bondCast D (hs c).symm * Y c σ₀
  have hstep (c) (σ : ∀ k, X k) : T c * A c (σ c) = A c (σ c) * T (s c) := by
    have h := (hY c).mul_eq (m := m) (hspan (s c)) hinj m.lt_succ_self (hY (s c)) σ
    rw [hconst, hconst] at h
    have h' := bondCast_mul_tensor A σ (hs c).symm
    simp only [T]
    rw [Matrix.mul_assoc, h, lastTensor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h',
      Matrix.mul_assoc (A c _), bondCast_mul_bondCast, Matrix.mul_assoc, hconst]
  have hword (n c) (σ : ∀ k, X k) :
      T c * ringWord A n c σ = ringWord A n c σ * T (siteAfter s n c) := by
    induction n generalizing c with
    | zero =>
      change T c * (1 : Matrix (Fin (D c)) (Fin (D c)) ℂ) = 1 * T c
      rw [Matrix.mul_one, Matrix.one_mul]
    | succ n ih =>
      rw [ringWord_succ, ← Matrix.mul_assoc, hstep, Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hall : ∀ M : Matrix (Fin (D c)) (Fin (D (siteAfter s (m + 1) c))) ℂ,
      T c * M = M * T (siteAfter s (m + 1) c) := fun M ↦
    DFunLike.congr_fun (LinearMap.ext_on_range (hspan' c)
      (f := mulLeftLinearMap _ ℂ (T c))
      (g := mulRightLinearMap _ ℂ (T (siteAfter s (m + 1) c)))
      (hword (m + 1) c)) M
  have hcomm (M : Matrix (Fin (D c)) (Fin (D c)) ℂ) : T c * M = M * T c := by
    have h := congrArg (· * bondCast D (hs c)) (hall (M * bondCast D (hs c).symm))
    simpa only [Matrix.mul_assoc, ← bondCast_mul T (hs c), bondCast_mul_bondCast,
      ← Matrix.mul_assoc (bondCast D _) (bondCast D _), bondCast_rfl, Matrix.mul_one,
      Matrix.one_mul] using h
  obtain ⟨t, ht⟩ : ∃ t, Matrix.scalar (Fin (D c)) t = T c :=
    Matrix.mem_range_scalar_of_commute_single fun i j _ ↦ (hcomm _).symm
  have hYc : Y c σ₀ = t • bondCast D (hs c) := by
    have h : bondCast D (hs c) * T c = Y c σ₀ := by
      rw [← Matrix.mul_assoc, bondCast_mul_bondCast, bondCast_rfl, Matrix.one_mul]
    rw [← h, ← ht, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one]
  refine ⟨t, funext fun σ ↦ ?_⟩
  rw [(hY c).coeff, hconst, hYc, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm]
  rfl

/-- The matrix product vector does not vanish if the products over the whole ring span. -/
theorem ringState_ne_zero {c : ι} (hc : siteAfter s N c = c) [NeZero (D c)]
    (hspan : Submodule.span ℂ (Set.range (ringWord A N c)) = ⊤) : ringState A c hc ≠ 0 := by
  intro h
  have h0 := eq_of_trace_mul_ringWord hspan (M := bondCast D hc) (M' := 0) fun σ ↦ by
    rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.trace_mul_comm]
    exact congrFun h σ
  have h1 := congrArg (bondCast D hc.symm * ·) h0
  simp only [bondCast_mul_bondCast, bondCast_rfl, Matrix.mul_zero] at h1
  exact one_ne_zero h1

end Closing

/-! ### Parent Hamiltonians -/

section Hamiltonian

variable [DecidableEq ι]

/-- The window of `n` sites starting at `c`. -/
def ringWindow (s : ι → ι) (n : ℕ) (c : ι) : Finset ι :=
  (Finset.range n).image (siteAfter s · c)

private theorem forall_ne_iff_notMem_ringWindow {n : ℕ} {c k : ι} :
    (∀ u < n, siteAfter s u c ≠ k) ↔ k ∉ ringWindow s n c := by
  simp [ringWindow]

/-- The ground space of a window: the vectors
\(\operatorname{tr}(YA^{[c]}_{\sigma_c}\cdots A^{[c+n-1]}_{\sigma_{c+n-1}})\) for all boundary
matrices \(Y\). Source: arXiv:2011.12127, Section IV.C, equation `eq:4:GL-for-parent`, with
tensors depending on the site. -/
noncomputable def ringWindowGroundSpace (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ)
    (n : ℕ) (c : ι) : Submodule ℂ (ManyBody.RegionConfig X (ringWindow s n c) → ℂ) where
  carrier := {φ | ∃ Y : Matrix (Fin (D (siteAfter s n c))) (Fin (D c)) ℂ,
    ∀ σ : ∀ k, X k, φ (fun v ↦ σ v) = (Y * ringWord A n c σ).trace}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro φ φ' ⟨Y, hY⟩ ⟨Y', hY'⟩
    exact ⟨Y + Y', fun σ ↦ by
      rw [Pi.add_apply, hY, hY', Matrix.add_mul, Matrix.trace_add]⟩
  smul_mem' := by
    rintro t φ ⟨Y, hY⟩
    exact ⟨t • Y, fun σ ↦ by rw [Pi.smul_apply, hY, Matrix.smul_mul, Matrix.trace_smul]⟩

private theorem place_mulVec_eq_zero_iff [Fintype ι] [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] (R : Finset ι)
    (K : Matrix (ManyBody.RegionConfig X R) (ManyBody.RegionConfig X R) ℂ)
    (ψ : ManyBody.Config X → ℂ) :
    ManyBody.place R K *ᵥ ψ = 0 ↔
      ∀ τ, K *ᵥ (fun a ↦ ψ ((ManyBody.cutEquiv X R).symm (a, τ))) = 0 := by
  have key (a) (τ) : (ManyBody.place R K *ᵥ ψ) ((ManyBody.cutEquiv X R).symm (a, τ)) =
      (K *ᵥ fun a ↦ ψ ((ManyBody.cutEquiv X R).symm (a, τ))) a := by
    rw [ManyBody.place_mulVec_apply, Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun b _ ↦ congrArg (K · b * _) ?_
    exact congrArg Prod.fst ((ManyBody.cutEquiv X R).apply_symm_apply (a, τ))
  refine ⟨fun h τ ↦ funext fun a ↦ (key a τ).symm.trans (congrFun h _), fun h ↦ funext fun σ ↦ ?_⟩
  obtain ⟨⟨a, τ⟩, rfl⟩ := (ManyBody.cutEquiv X R).symm.surjective σ
  exact (key a τ).trans (congrFun (h τ) a)

private theorem exists_isBoundary_iff {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ}
    {n : ℕ} {c : ι} {ψ : (∀ k, X k) → ℂ} :
    (∃ Y, IsBoundary A n c ψ Y) ↔
      ∀ τ, (fun a ↦ ψ ((ManyBody.cutEquiv X (ringWindow s n c)).symm (a, τ))) ∈
        ringWindowGroundSpace A n c := by
  let e := ManyBody.cutEquiv X (ringWindow s n c)
  have hin (a τ) (k) (hk : k ∈ ringWindow s n c) : e.symm (a, τ) k = a ⟨k, hk⟩ :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply (a, τ))) ⟨k, hk⟩
  have hout (a τ) (k) (hk : k ∉ ringWindow s n c) : e.symm (a, τ) k = τ ⟨k, hk⟩ :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (a, τ))) ⟨k, hk⟩
  constructor
  · rintro ⟨Y, hY⟩ τ
    by_cases hne : Nonempty (ManyBody.RegionConfig X (ringWindow s n c))
    swap
    · exact ⟨0, fun σ ↦ (hne ⟨fun v ↦ σ v⟩).elim⟩
    obtain ⟨a₀⟩ := hne
    refine ⟨Y (e.symm (a₀, τ)), fun σ ↦ (hY.coeff _).trans ?_⟩
    rw [hY.congr _ (e.symm (a₀, τ)) fun k hk ↦ ?_, ringWord_congr A fun u hu ↦ ?_]
    · exact hin _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hu))
    · have hk := forall_ne_iff_notMem_ringWindow.mp hk
      exact (hout _ _ k hk).trans (hout _ _ k hk).symm
  · intro h
    choose Y hY using h
    refine ⟨fun σ ↦ Y (e σ).2, fun σ τ h ↦ congrArg Y (funext fun k ↦
      h k (forall_ne_iff_notMem_ringWindow.mpr k.property)), fun σ ↦ ?_⟩
    rw [← hY]
    exact congrArg ψ (e.symm_apply_apply σ).symm

end Hamiltonian

/-! ### Uniqueness -/

section Uniqueness

variable {N : ℕ} [NeZero N] {D : Fin N → ℕ} {X : Fin N → Type*}

open Fin.NatCast in
private theorem siteAfter_add_one (n : ℕ) (c : Fin N) :
    siteAfter (· + 1) n c = c + (n : Fin N) := by
  rw [siteAfter_eq_iterate, add_right_iterate]
  simp

open Fin.NatCast in
/-- One circuit of the ring returns to the starting site. -/
theorem siteAfter_ring (c : Fin N) : siteAfter (· + 1) N c = c := by
  simp [siteAfter_add_one]

open Fin.NatCast in
private theorem injOn_siteAfter_ring (c : Fin N) :
    Set.InjOn (siteAfter (· + 1) · c) (Set.Iio N) := by
  intro a ha b hb h
  simp only [siteAfter_add_one] at h
  have h := congrArg Fin.val (add_left_cancel h)
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

open Fin.NatCast in
private theorem exists_siteAfter_ring (c k : Fin N) : ∃ u < N, siteAfter (· + 1) u c = k :=
  ⟨(k - c).val, (k - c).isLt, by simp [siteAfter_add_one]⟩

/-- **Uniqueness of the ground state on a ring of site-dependent tensors.** Let the products of
the tensors over every window of `L₀ > 0` consecutive sites span the full space of rectangular
matrices. For every range `L₀ < L ≤ N`, let each term of the Hamiltonian be a positive operator on
`L` consecutive sites whose kernel is the ground space of that window. Then the kernel of the
Hamiltonian is the line spanned by the matrix product vector, which is nonzero.
The bond dimensions are positive by convention: if one of them is zero, the vector is zero.

Source: arXiv:2011.12127, theorem `thm:4:unique-gs-L0_plus_1`, lines 2087--2095, for matrix
product states without translational invariance; the source range is `L = L₀ + 1`. -/
theorem ker_hamiltonian_ringWindow_eq_span [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    [∀ k, NeZero (D k)] (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (k + 1))) ℂ) {L₀ L : ℕ}
    (hL₀ : 0 < L₀)
    (hInj : ∀ c, Submodule.span ℂ (Set.range (ringWord (s := (· + 1)) A L₀ c)) = ⊤)
    (hL : L₀ < L) (hLN : L ≤ N)
    (h : ∀ c, Matrix (ManyBody.RegionConfig X (ringWindow (· + 1) L c))
      (ManyBody.RegionConfig X (ringWindow (· + 1) L c)) ℂ)
    (hpos : ∀ c, (h c).PosSemidef)
    (hker : ∀ c, (h c).mulVecLin.ker = ringWindowGroundSpace (s := (· + 1)) A L c) :
    (ManyBody.Interaction.ofPlace (ringWindow (· + 1) L) h).hamiltonian.mulVecLin.ker =
        ℂ ∙ ringState (s := (· + 1)) A 0 (siteAfter_ring 0) ∧
      ringState (s := (· + 1)) A 0 (siteAfter_ring 0) ≠ 0 := by
  have hN : 0 < N := by omega
  have hspan {n : ℕ} (hn : L₀ ≤ n) (hnN : n ≤ N) :=
    span_ringWord_of_le (s := (· + 1)) A hL₀ hInj injOn_siteAfter_ring hn hnN
  have hmem (ψ) : ψ ∈ (ManyBody.Interaction.ofPlace
      (ringWindow (· + 1) L) h).hamiltonian.mulVecLin.ker ↔
        ∀ c, ∃ Y, IsBoundary (s := (· + 1)) A L c ψ Y := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
        fun c ↦ ManyBody.posSemidef_place (hpos c)]
    refine forall_congr' fun c ↦ ?_
    rw [exists_isBoundary_iff, ← hker, ManyBody.Interaction.ofPlace_term,
      place_mulVec_eq_zero_iff]
    rfl
  refine ⟨le_antisymm (fun ψ hψ ↦ ?_) ?_, ringState_ne_zero _ (hspan (by omega) le_rfl 0)⟩
  · have hall : ∀ n, L ≤ n → n ≤ N → ∀ c, ∃ Y, IsBoundary (s := (· + 1)) A n c ψ Y := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ ↦ (hmem ψ).mp hψ
      | succ n hn ih =>
        intro hnN c
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨Y, hY⟩ := ih (by omega) c
        obtain ⟨Z, hZ⟩ := ih (by omega) (c + 1)
        exact hY.exists_succ (hspan (by omega) (by omega) _) injOn_siteAfter_ring (by omega)
          (exists_rightInverse A hL₀ (hInj c)) hZ
    obtain ⟨t, rfl⟩ := eq_smul_ringState (s := (· + 1)) siteAfter_ring injOn_siteAfter_ring
      exists_siteAfter_ring hN (hspan (by omega) (by omega)) (hspan (by omega) le_rfl)
      (hall N hLN le_rfl) 0
    exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, hmem]
    intro c
    have hcut : ringState (s := (· + 1)) A 0 (siteAfter_ring 0) =
        ringState (s := (· + 1)) A c (siteAfter_ring c) := by
      obtain ⟨u, -, rfl⟩ := exists_siteAfter_ring 0 c
      generalize (0 : Fin N) = c₀
      induction u generalizing c₀ with
      | zero => rfl
      | succ u ih => exact (ringState_succ siteAfter_ring hN c₀).symm.trans (ih (c₀ + 1))
    have hdown : ∀ j n, n + j = N → ∃ Y, IsBoundary (s := (· + 1)) A n c
        (ringState (s := (· + 1)) A 0 (siteAfter_ring 0)) Y := by
      intro j
      induction j with
      | zero =>
        rintro n rfl
        exact ⟨fun _ ↦ bondCast D (siteAfter_ring c), fun _ _ _ ↦ rfl, fun σ ↦
          (congrFun hcut σ).trans (Matrix.trace_mul_comm _ _)⟩
      | succ j ih =>
        intro n hn
        obtain ⟨Y, hY⟩ := ih (n + 1) (by omega)
        exact ⟨_, hY.pred injOn_siteAfter_ring (by omega)⟩
    exact hdown (N - L) L (by omega)

/-- For the same tensor at every site the vector of the ring is the periodic matrix product
vector \(\sigma\mapsto\operatorname{tr}(A^{\sigma_0}\cdots A^{\sigma_{N-1}})\). -/
theorem ringState_const {α : Type*} {d : ℕ} (A : MPTensor α (Fin d)) :
    ringState (s := (· + 1)) (D := fun _ : Fin N ↦ d) (fun _ ↦ A) 0 (siteAfter_ring 0) =
      MPTensor.mpv A := by
  have hword (n : ℕ) (c : Fin N) (σ : Fin N → α) :
      ringWord (s := (· + 1)) (D := fun _ : Fin N ↦ d) (fun _ ↦ A) n c σ =
        Kraus.evalWord A (List.ofFn fun u : Fin n ↦ σ (siteAfter (· + 1) u c)) := by
    induction n generalizing c with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ, Kraus.evalWord_cons]
      exact congrArg (A (σ c) * ·) (ih (c + 1))
  funext σ
  have hcast : bondCast (fun _ : Fin N ↦ d) (siteAfter_ring (0 : Fin N)) = 1 := by
    ext i j
    simp [bondCast, Matrix.one_apply]
  rw [ringState, hword, hcast]
  refine (congrArg Matrix.trace (Matrix.mul_one _)).trans ?_
  have hσ : (fun u : Fin N ↦ σ (siteAfter (· + 1) u 0)) = σ := by
    funext u
    simp [siteAfter_add_one]
  rw [hσ]
  rfl

end Uniqueness

end MPSTensor
