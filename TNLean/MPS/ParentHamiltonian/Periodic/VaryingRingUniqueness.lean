/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import TNLean.MPS.Tensor.Defs
public import TNLean.Algebra.IntertwiningMatrices
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import QICLean.Representation.Character.Twirl
import QICLean.ManyBody.Hamiltonian.FrustrationFree

/-!
# The unique ground state on a ring of site-dependent tensors

On a ring of \(N\) sites let the tensor, the physical alphabet and the bond dimensions vary from
site to site. If the products over every window of \(L_0\) consecutive sites span the full space
of rectangular matrices, then the parent Hamiltonian of every range \(L\) with
\(L_0<L\le N\) has the matrix product vector as its unique ground state, up to scalars.

More generally, let a finite group act on every bond by its own representation, and let the products
span only the matrices that intertwine the representations. Then the ground space is spanned by the
matrix product vectors with the closures \(U_g\)
(`MPSTensor.ker_hamiltonian_ringWindow_eq_span_ringClosure`). The first statement is the case of the
trivial group.

**Scope restriction (equal irreducible representations):** for a nontrivial group the same
irreducible representations are assumed to occur on all bonds; see
`docs/paper-gaps/scp10_bond_dependent_representations.tex`.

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

open Matrix Representation
open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {ι : Type*} {D : ι → ℕ} {X : ι → Type*} {s : ι → ι} {G : Type*} [Group G]
  {U : ∀ k, G →* Matrix (Fin (D k)) (Fin (D k)) ℂ}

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

private theorem bondCast_mem {a b : ι} (h : a = b) :
    bondCast D h ∈ intertwiningMatrices (U a) (U b) := by
  subst h
  rw [bondCast_rfl]
  exact one_mem_intertwiningMatrices _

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

private theorem ringWord_mem {A} (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    (n : ℕ) (c : ι) (σ : ∀ k, X k) :
    ringWord A n c σ ∈ intertwiningMatrices (U c) (U (siteAfter s n c)) := by
  induction n generalizing c with
  | zero => exact one_mem_intertwiningMatrices (U c)
  | succ n ih => exact mul_mem_intertwiningMatrices (hA c _) (ih (s c))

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

private theorem lastTensor_mem {A} (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    (n : ℕ) (c : ι) (σ : ∀ k, X k) : lastTensor A n c σ ∈
      intertwiningMatrices (U (siteAfter s n c)) (U (siteAfter s (n + 1) c)) :=
  mul_mem_intertwiningMatrices (hA _ _) (bondCast_mem _)

variable [Finite G]

/-- Tensors whose products over a nonempty window span the intertwining matrices have a joint right
inverse at the first site of the window. -/
private theorem exists_rightInverse [∀ k, Fintype (X k)] {n : ℕ} (hn : 0 < n) {c : ι}
    (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    (h : Submodule.span ℂ (Set.range (ringWord A n c)) =
      intertwiningMatrices (U c) (U (siteAfter s n c)))
    (hone : ∀ a b, (1 : Matrix (Fin (D a)) (Fin (D a)) ℂ) ∈
      Submodule.span ℂ {K : Matrix (Fin (D a)) (Fin (D a)) ℂ |
        ∃ S ∈ intertwiningMatrices (U a) (U b),
          ∃ M : Matrix (Fin (D b)) (Fin (D a)) ℂ, K = S * M}) :
    ∃ C : X c → Matrix (Fin (D (s c))) (Fin (D c)) ℂ,
      (∀ x, C x ∈ intertwiningMatrices (U (s c)) (U c)) ∧ ∑ x, A c x * C x = 1 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let T : (X c → Matrix (Fin (D (s c))) (Fin (D c)) ℂ) →ₗ[ℂ]
      Matrix (Fin (D c)) (Fin (D c)) ℂ :=
    ∑ x, (mulLeftLinearMap _ ℂ (A c x)).comp (LinearMap.proj x)
  have hT (C) : T C = ∑ x, A c x * C x := by simp [T]
  suffices h1 : (1 : Matrix (Fin (D c)) (Fin (D c)) ℂ) ∈ LinearMap.range T by
    obtain ⟨C, hC⟩ := h1
    refine ⟨fun x ↦ twirl (U (s c)) (U c) (C x), fun x ↦ twirl_mem _ _ _, ?_⟩
    simp_rw [← twirl_mul (hA c _)]
    have hsum : ∑ x, twirl (U c) (U c) (A c x * C x) = twirl (U c) (U c) (∑ x, A c x * C x) := by
      simp only [twirl, Matrix.mul_sum, Matrix.sum_mul]
      rw [← Finset.smul_sum, Finset.sum_comm]
    rw [hsum, ← hT, hC, twirl_one]
  refine Submodule.span_le.mpr ?_ (hone c (siteAfter s (n + 1) c))
  rintro _ ⟨S, hS, M, rfl⟩
  have hle : Submodule.span ℂ (Set.range (ringWord A (n + 1) c)) ≤
      (LinearMap.range T).comap (mulRightLinearMap (Fin (D c)) ℂ M) := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    refine ⟨Pi.single (σ c) (ringWord A n (s c) σ * M), ?_⟩
    rw [hT, Finset.sum_eq_single (σ c) (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
      (by simp), Pi.single_eq_same, mulRightLinearMap_apply, ringWord_succ, Matrix.mul_assoc]
  exact hle (h ▸ hS)

/-- Products over longer windows also span the intertwining matrices. -/
private theorem span_ringWord_of_le [∀ k, Finite (X k)] {m n N : ℕ} (hm : 0 < m)
    (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    (h : ∀ c, Submodule.span ℂ (Set.range (ringWord A m c)) =
      intertwiningMatrices (U c) (U (siteAfter s m c)))
    (hone : ∀ a b, (1 : Matrix (Fin (D a)) (Fin (D a)) ℂ) ∈
      Submodule.span ℂ {K : Matrix (Fin (D a)) (Fin (D a)) ℂ |
        ∃ S ∈ intertwiningMatrices (U a) (U b),
          ∃ M : Matrix (Fin (D b)) (Fin (D a)) ℂ, K = S * M})
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N)) (hmn : m ≤ n) (hnN : n ≤ N)
    (c : ι) : Submodule.span ℂ (Set.range (ringWord A n c)) =
      intertwiningMatrices (U c) (U (siteAfter s n c)) := by
  classical
  have := fun k ↦ Fintype.ofFinite (X k)
  induction n, hmn using Nat.le_induction generalizing c with
  | base => exact h c
  | succ n _ ih =>
    obtain ⟨C, hCmem, hC⟩ := exists_rightInverse A hm hA (h c) hone
    refine le_antisymm (Submodule.span_le.mpr ?_) fun M hM ↦ ?_
    · rintro _ ⟨σ, rfl⟩
      exact ringWord_mem hA _ _ _
    rw [← Matrix.one_mul M, ← hC, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    rw [Matrix.mul_assoc]
    have hle : intertwiningMatrices (U (s c)) (U (siteAfter s n (s c))) ≤
        (Submodule.span ℂ (Set.range (ringWord A (n + 1) c))).comap
        (mulLeftLinearMap (Fin (D (siteAfter s n (s c)))) ℂ (A c x)) := by
      rw [← ih (by omega) (s c), Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      refine Submodule.subset_span ⟨Function.update σ c x, ?_⟩
      rw [ringWord_succ, Function.update_self]
      refine congrArg _ (ringWord_congr A fun u hu ↦ Function.update_of_ne (fun he ↦ ?_) _ _)
      exact absurd (hinj c (show u + 1 < N by omega) (show 0 < N by omega) he) u.succ_ne_zero
    exact hle (mul_mem_intertwiningMatrices (hCmem x) hM)

end Words

/-! ### Boundary matrices on windows -/

private theorem eq_of_trace_mul_ringWord [Finite G]
    {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ} {n : ℕ} {c : ι}
    (h : Submodule.span ℂ (Set.range (ringWord A n c)) =
      intertwiningMatrices (U c) (U (siteAfter s n c)))
    {M M' : Matrix (Fin (D (siteAfter s n c))) (Fin (D c)) ℂ}
    (hMmem : M ∈ intertwiningMatrices (U (siteAfter s n c)) (U c))
    (hMmem' : M' ∈ intertwiningMatrices (U (siteAfter s n c)) (U c))
    (hM : ∀ σ, (M * ringWord A n c σ).trace = (M' * ringWord A n c σ).trace) : M = M' :=
  eq_of_trace_mul_eq_of_mem_intertwiningMatrices hMmem hMmem' fun T hT ↦ by
    rw [← h] at hT
    exact LinearMap.eqOn_span (f := (Matrix.traceLinearMap _ ℂ ℂ).comp (mulLeftLinearMap _ ℂ M))
      (g := (Matrix.traceLinearMap _ ℂ ℂ).comp (mulLeftLinearMap _ ℂ M'))
      (Set.eqOn_range.mpr (funext hM)) hT

/-- The boundary matrices `Y σ` represent the coefficients of `ψ` on the window of `n` sites
starting at `c`, depend only on the letters outside the window, and are intertwining. -/
private structure IsBoundary (U : ∀ k, G →* Matrix (Fin (D k)) (Fin (D k)) ℂ)
    (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ) (n : ℕ) (c : ι)
    (ψ : (∀ k, X k) → ℂ)
    (Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s n c))) (Fin (D c)) ℂ) : Prop where
  congr : ∀ σ τ, (∀ k, (∀ u < n, siteAfter s u c ≠ k) → σ k = τ k) → Y σ = Y τ
  coeff : ∀ σ, ψ σ = (Y σ * ringWord A n c σ).trace
  mem : ∀ σ, Y σ ∈ intertwiningMatrices (U (siteAfter s n c)) (U c)

section Boundary

variable {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ} {ψ : (∀ k, X k) → ℂ}

/-- Averaging over the group makes boundary matrices intertwining. -/
private theorem IsBoundary.of_twirl [Fintype G] {n : ℕ} {c : ι}
    (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    {Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s n c))) (Fin (D c)) ℂ}
    (hcongr : ∀ σ τ, (∀ k, (∀ u < n, siteAfter s u c ≠ k) → σ k = τ k) → Y σ = Y τ)
    (hcoeff : ∀ σ, ψ σ = (Y σ * ringWord A n c σ).trace) :
    IsBoundary U A n c ψ fun σ ↦ twirl (U (siteAfter s n c)) (U c) (Y σ) :=
  ⟨fun σ τ h ↦ congrArg _ (hcongr σ τ h), fun σ ↦ by
    rw [hcoeff, trace_twirl_mul (ringWord_mem hA n c σ)], fun σ ↦ twirl_mem _ _ _⟩

/-- Comparison of the boundary matrices on two windows shifted by one site. -/
private theorem IsBoundary.mul_eq [Finite G] {m N : ℕ} {c : ι}
    (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    (hspan : Submodule.span ℂ (Set.range (ringWord A m (s c))) =
      intertwiningMatrices (U (s c)) (U (siteAfter s m (s c))))
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N)) (hm : m < N)
    {Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s (m + 1) c))) (Fin (D c)) ℂ}
    {Z : (∀ k, X k) → Matrix (Fin (D (siteAfter s (m + 1) (s c)))) (Fin (D (s c))) ℂ}
    (hY : IsBoundary U A (m + 1) c ψ Y) (hZ : IsBoundary U A (m + 1) (s c) ψ Z) (σ : ∀ k, X k) :
    Y σ * A c (σ c) = lastTensor A m (s c) σ * Z σ := by
  classical
  refine eq_of_trace_mul_ringWord hspan (mul_mem_intertwiningMatrices (hY.mem σ) (hA c _))
    (mul_mem_intertwiningMatrices (lastTensor_mem hA m (s c) σ) (hZ.mem σ)) fun τ ↦ ?_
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
private theorem IsBoundary.exists_succ [Finite G] [∀ k, Fintype (X k)] {m N : ℕ} {c : ι}
    (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    (hspan : Submodule.span ℂ (Set.range (ringWord A m (s c))) =
      intertwiningMatrices (U (s c)) (U (siteAfter s m (s c))))
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N)) (hm : m + 1 < N)
    (hC : ∃ C : X c → Matrix (Fin (D (s c))) (Fin (D c)) ℂ,
      (∀ x, C x ∈ intertwiningMatrices (U (s c)) (U c)) ∧ ∑ x, A c x * C x = 1)
    {Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s (m + 1) c))) (Fin (D c)) ℂ}
    {Z : (∀ k, X k) → Matrix (Fin (D (siteAfter s (m + 1) (s c)))) (Fin (D (s c))) ℂ}
    (hY : IsBoundary U A (m + 1) c ψ Y) (hZ : IsBoundary U A (m + 1) (s c) ψ Z) :
    ∃ W, IsBoundary U A (m + 2) c ψ W := by
  classical
  obtain ⟨C, hCmem, hC⟩ := hC
  let W (σ : ∀ k, X k) := ∑ x, Z (Function.update σ c x) * C x
  have hYW (σ) : Y σ = lastTensor A m (s c) σ * W σ := by
    rw [← Matrix.mul_one (Y σ), ← hC, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h := hY.mul_eq hA hspan hinj (by omega) hZ (Function.update σ c x)
    have hne : siteAfter s m (s c) ≠ c := fun he ↦
      absurd (hinj c (show m + 1 < N by omega) (show 0 < N by omega) he) m.succ_ne_zero
    rw [Function.update_self, hY.congr _ σ fun k hk ↦
      Function.update_of_ne (hk 0 m.succ_pos).symm _ _, lastTensor,
      Function.update_of_ne hne] at h
    rw [← Matrix.mul_assoc, h, ← Matrix.mul_assoc, lastTensor]
  refine ⟨W, fun σ τ h ↦ Finset.sum_congr rfl fun x _ ↦ ?_, fun σ ↦ ?_,
    fun σ ↦ Submodule.sum_mem _ fun x _ ↦ mul_mem_intertwiningMatrices (hZ.mem _) (hCmem x)⟩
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
    (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N)) (hn : n < N)
    {Y : (∀ k, X k) → Matrix (Fin (D (siteAfter s (n + 1) c))) (Fin (D c)) ℂ}
    (hY : IsBoundary U A (n + 1) c ψ Y) :
    IsBoundary U A n c ψ fun σ ↦ lastTensor A n c σ * Y σ := by
  refine ⟨fun σ τ h ↦ ?_, fun σ ↦ ?_,
    fun σ ↦ mul_mem_intertwiningMatrices (lastTensor_mem hA n c σ) (hY.mem σ)⟩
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

/-- The matrix product vector of the ring with the closure `T` inserted at the cut:
\(\sigma\mapsto\operatorname{tr}(TA^{[c]}_{\sigma_c}A^{[c+1]}_{\sigma_{c+1}}\cdots)\). Source:
arXiv:1001.3807, Definition 4.10, `Papers/1001.3807/paper_v3.tex`, lines 1165–1176. -/
noncomputable def ringClosure (A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ) (c : ι)
    (hc : siteAfter s N c = c) : Matrix (Fin (D c)) (Fin (D c)) ℂ →ₗ[ℂ] (∀ k, X k) → ℂ :=
  LinearMap.pi fun σ ↦ (Matrix.traceLinearMap _ ℂ ℂ).comp
    (mulRightLinearMap _ ℂ (ringWord A N c σ * bondCast D hc))

theorem ringClosure_apply (c : ι) (hc : siteAfter s N c = c)
    (T : Matrix (Fin (D c)) (Fin (D c)) ℂ) (σ : ∀ k, X k) :
    ringClosure A c hc T σ = (T * (ringWord A N c σ * bondCast D hc)).trace := rfl

theorem ringClosure_one (c : ι) (hc : siteAfter s N c = c) :
    ringClosure A c hc 1 = ringState A c hc := by
  funext σ
  rw [ringClosure_apply, Matrix.one_mul, ringState]

/-- Moving the cut by one site moves the closure `U_g` to the representation on the next bond. -/
private theorem ringClosure_succ (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k)))
    (hs : ∀ c, siteAfter s N c = c) (hN : 0 < N) (c : ι) (g : G) :
    ringClosure A (s c) (hs (s c)) (U (s c) g) = ringClosure A c (hs c) (U c g) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN.ne'
  funext σ
  have h := bondCast_mul_tensor A σ (hs c)
  rw [ringClosure_apply, ringWord_succ', lastTensor, ringClosure_apply, ringWord_succ,
    ← Matrix.mul_assoc (U c g), ← Matrix.mul_assoc (U c g), hA c _ g, Matrix.mul_assoc (A c _),
    Matrix.mul_assoc (A c _), Matrix.trace_mul_comm (A c _), Matrix.mul_assoc (_ * _), h]
  simp only [Matrix.mul_assoc, bondCast_mul_bondCast]

/-- Moving the cut by one site does not change the vector. -/
theorem ringState_succ (hs : ∀ c, siteAfter s N c = c) (hN : 0 < N) (c : ι) :
    ringState A (s c) (hs (s c)) = ringState A c (hs c) := by
  rw [← ringClosure_one, ← ringClosure_one]
  exact ringClosure_succ (U := fun k ↦ (1 : Unit →* Matrix (Fin (D k)) (Fin (D k)) ℂ))
    (fun k x _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm) hs hN c ()

/-- **The closure property.** Boundary matrices at every cut of the whole ring make the vector a
combination of the matrix product vectors with the closures `U_g`. -/
private theorem mem_span_ringClosure [Finite G]
    (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k))) (hs : ∀ c, siteAfter s N c = c)
    (hinj : ∀ c, Set.InjOn (siteAfter s · c) (Set.Iio N))
    (hsurj : ∀ c k, ∃ u < N, siteAfter s u c = k) (hN : 0 < N)
    (hspan : ∀ c, Submodule.span ℂ (Set.range (ringWord A (N - 1) c)) =
      intertwiningMatrices (U c) (U (siteAfter s (N - 1) c)))
    (hspan' : ∀ c, Submodule.span ℂ (Set.range (ringWord A N c)) =
      intertwiningMatrices (U c) (U (siteAfter s N c)))
    (h : ∀ c, ∃ Y, IsBoundary U A N c ψ Y) (c : ι) :
    ψ ∈ Submodule.span ℂ (Set.range fun g ↦ ringClosure A c (hs c) (U c g)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN.ne'
  by_cases hne : Nonempty (∀ k, X k)
  swap
  · rw [show ψ = 0 from funext fun σ ↦ (hne ⟨σ⟩).elim]
    exact zero_mem _
  obtain ⟨σ₀⟩ := hne
  choose Y hY using h
  have hconst (c σ) : Y c σ = Y c σ₀ := (hY c).congr _ _ fun k hk ↦ by
    obtain ⟨u, hu, he⟩ := hsurj c k
    exact absurd he (hk u hu)
  let T (c : ι) : Matrix (Fin (D c)) (Fin (D c)) ℂ := bondCast D (hs c).symm * Y c σ₀
  have hstep (c) (σ : ∀ k, X k) : T c * A c (σ c) = A c (σ c) * T (s c) := by
    have h := (hY c).mul_eq (m := m) hA (hspan (s c)) hinj m.lt_succ_self (hY (s c)) σ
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
  have hall (M) (hM : M ∈ intertwiningMatrices (U c) (U (siteAfter s (m + 1) c))) :
      T c * M = M * T (siteAfter s (m + 1) c) := by
    rw [← hspan' c] at hM
    exact LinearMap.eqOn_span (f := mulLeftLinearMap _ ℂ (T c))
      (g := mulRightLinearMap _ ℂ (T (siteAfter s (m + 1) c)))
      (Set.eqOn_range.mpr (funext (hword (m + 1) c))) hM
  have hcomm (M) (hM : M ∈ intertwiningMatrices (U c) (U c)) : T c * M = M * T c := by
    have h := congrArg (· * bondCast D (hs c)) (hall (M * bondCast D (hs c).symm)
      (mul_mem_intertwiningMatrices hM (bondCast_mem _)))
    simpa only [Matrix.mul_assoc, ← bondCast_mul T (hs c), bondCast_mul_bondCast,
      ← Matrix.mul_assoc (bondCast D _) (bondCast D _), bondCast_rfl, Matrix.mul_one,
      Matrix.one_mul] using h
  have hψ : ψ = ringClosure A c (hs c) (T c) := by
    funext σ
    have h : bondCast D (hs c) * T c = Y c σ₀ := by
      rw [← Matrix.mul_assoc, bondCast_mul_bondCast, bondCast_rfl, Matrix.one_mul]
    rw [(hY c).coeff, hconst, ← h, ringClosure_apply, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc]
  have hmem := Submodule.mem_map_of_mem (f := ringClosure A c (hs c))
    (mem_span_range_of_commute_intertwiningMatrices hcomm)
  rwa [← hψ, Submodule.map_span, ← Set.range_comp] at hmem

/-- The matrix product vectors with closures in the commutant are different for different
closures. -/
private theorem ringClosure_injOn [Finite G] {c : ι} (hc : siteAfter s N c = c)
    (hspan : Submodule.span ℂ (Set.range (ringWord A N c)) =
      intertwiningMatrices (U c) (U (siteAfter s N c))) :
    Set.InjOn (ringClosure A c hc)
      (intertwiningMatrices (U c) (U c) : Set (Matrix (Fin (D c)) (Fin (D c)) ℂ)) := by
  intro T hT T' hT' h
  have key := eq_of_trace_mul_ringWord hspan
    (mul_mem_intertwiningMatrices (bondCast_mem hc) hT)
    (mul_mem_intertwiningMatrices (bondCast_mem hc) hT') fun σ ↦ by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.trace_mul_comm (bondCast D hc), Matrix.mul_assoc]
      exact congrFun h σ
  have := congrArg (bondCast D hc.symm * ·) key
  simpa only [← Matrix.mul_assoc, bondCast_mul_bondCast, bondCast_rfl, Matrix.one_mul] using this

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

private theorem exists_isBoundary_iff [Finite G]
    {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (s k))) ℂ}
    {n : ℕ} {c : ι} {ψ : (∀ k, X k) → ℂ}
    (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (s k))) :
    (∃ Y, IsBoundary U A n c ψ Y) ↔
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
    have := Fintype.ofFinite G
    refine ⟨_, .of_twirl hA (Y := fun σ ↦ Y (e σ).2) (fun σ τ h ↦ congrArg Y (funext fun k ↦
      h k (forall_ne_iff_notMem_ringWindow.mpr k.property))) fun σ ↦ ?_⟩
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

section Symmetric

attribute [local instance] Representation.invertibleFintypeCardComplex

variable {G : Type*} [Group G] [Finite G] {U : ∀ k, G →* Matrix (Fin (D k)) (Fin (D k)) ℂ}
  {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (k + 1))) ℂ} {L₀ L : ℕ}

private theorem ker_hamiltonian_ringWindow_eq_span_of_one_mem [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (k + 1)))
    (hL₀ : 0 < L₀) (hspan₀ : ∀ c, Submodule.span ℂ (Set.range (ringWord (s := (· + 1)) A L₀ c)) =
      intertwiningMatrices (U c) (U (siteAfter (· + 1) L₀ c)))
    (hone : ∀ a b, (1 : Matrix (Fin (D a)) (Fin (D a)) ℂ) ∈
      Submodule.span ℂ {K : Matrix (Fin (D a)) (Fin (D a)) ℂ |
        ∃ S ∈ intertwiningMatrices (U a) (U b),
          ∃ M : Matrix (Fin (D b)) (Fin (D a)) ℂ, K = S * M})
    (hL : L₀ < L) (hLN : L ≤ N)
    (h : ∀ c, Matrix (ManyBody.RegionConfig X (ringWindow (· + 1) L c))
      (ManyBody.RegionConfig X (ringWindow (· + 1) L c)) ℂ)
    (hpos : ∀ c, (h c).PosSemidef)
    (hker : ∀ c, (h c).mulVecLin.ker = ringWindowGroundSpace (s := (· + 1)) A L c) :
    (ManyBody.Interaction.ofPlace (ringWindow (· + 1) L) h).hamiltonian.mulVecLin.ker =
        Submodule.span ℂ (Set.range fun g ↦
          ringClosure (s := (· + 1)) A 0 (siteAfter_ring 0) (U 0 g)) ∧
      Set.InjOn (ringClosure (s := (· + 1)) A 0 (siteAfter_ring 0))
        (intertwiningMatrices (U 0) (U 0) : Set (Matrix (Fin (D 0)) (Fin (D 0)) ℂ)) := by
  have hN : 0 < N := by omega
  have hspan {n : ℕ} (hn : L₀ ≤ n) (hnN : n ≤ N) :=
    span_ringWord_of_le (s := (· + 1)) A hL₀ hA hspan₀ hone injOn_siteAfter_ring hn hnN
  have hmem (ψ) : ψ ∈ (ManyBody.Interaction.ofPlace
      (ringWindow (· + 1) L) h).hamiltonian.mulVecLin.ker ↔
        ∀ c, ∃ Y, IsBoundary (s := (· + 1)) U A L c ψ Y := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
        fun c ↦ ManyBody.posSemidef_place (hpos c)]
    refine forall_congr' fun c ↦ ?_
    rw [exists_isBoundary_iff hA, ← hker, ManyBody.Interaction.ofPlace_term,
      place_mulVec_eq_zero_iff]
    rfl
  refine ⟨le_antisymm (fun ψ hψ ↦ ?_) ?_, ringClosure_injOn _ (hspan (by omega) le_rfl 0)⟩
  · have hall : ∀ n, L ≤ n → n ≤ N → ∀ c, ∃ Y, IsBoundary (s := (· + 1)) U A n c ψ Y := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ ↦ (hmem ψ).mp hψ
      | succ n hn ih =>
        intro hnN c
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨Y, hY⟩ := ih (by omega) c
        obtain ⟨Z, hZ⟩ := ih (by omega) (c + 1)
        exact hY.exists_succ hA (hspan (by omega) (by omega) _) injOn_siteAfter_ring (by omega)
          (exists_rightInverse A hL₀ hA (hspan₀ c) hone) hZ
    exact mem_span_ringClosure (s := (· + 1)) hA siteAfter_ring injOn_siteAfter_ring
      exists_siteAfter_ring hN (hspan (by omega) (by omega)) (hspan (by omega) le_rfl)
      (hall N hLN le_rfl) 0
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, hmem]
    intro c
    have hcut : ringClosure (s := (· + 1)) A 0 (siteAfter_ring 0) (U 0 g) =
        ringClosure (s := (· + 1)) A c (siteAfter_ring c) (U c g) := by
      obtain ⟨u, -, rfl⟩ := exists_siteAfter_ring 0 c
      generalize (0 : Fin N) = c₀
      induction u generalizing c₀ with
      | zero => rfl
      | succ u ih => exact (ringClosure_succ hA siteAfter_ring hN c₀ g).symm.trans (ih (c₀ + 1))
    have := Fintype.ofFinite G
    have hdown : ∀ j n, n + j = N → ∃ Y, IsBoundary (s := (· + 1)) U A n c
        (ringClosure (s := (· + 1)) A 0 (siteAfter_ring 0) (U 0 g)) Y := by
      intro j
      induction j with
      | zero =>
        rintro n rfl
        exact ⟨_, .of_twirl hA (Y := fun _ ↦ bondCast D (siteAfter_ring c) * U c g)
          (fun _ _ _ ↦ rfl) fun σ ↦ (congrFun hcut σ).trans <| by
            rw [ringClosure_apply, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]⟩
      | succ j ih =>
        intro n hn
        obtain ⟨Y, hY⟩ := ih (n + 1) (by omega)
        exact ⟨_, hY.pred hA injOn_siteAfter_ring (by omega)⟩
    exact hdown (N - L) L (by omega)

/-- **The ground space on a ring with a different representation on each bond.** Let a finite
group act on every bond by a representation `U k`, and let the same irreducible representations
occur on all bonds. Let the tensors be intertwining, and let the products over every window of
`L₀ > 0` sites span all intertwining matrices. For every range `L₀ < L ≤ N`, let each term of the
Hamiltonian be a positive operator on `L` consecutive sites whose kernel is the ground space of
that window. Then the kernel of the Hamiltonian is spanned by the matrix product vectors with the
closures `U_g`, and its dimension is the number of irreducible representations on a bond.

Source: arXiv:1001.3807, Theorems 4.11 and 4.12 (`Papers/1001.3807/paper_v3.tex`,
lines 1177--1238), with the remark in lines 919--921 that a different representation can be attached
to each bond; the source has `L₀ = 1` and `L = 2`. -/
theorem ker_hamiltonian_ringWindow_eq_span_ringClosure [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] (hA : ∀ k x, A k x ∈ intertwiningMatrices (U k) (U (k + 1)))
    (hU : ∀ a b, irreducibleCharacters (mulVecRepresentation (U a)) =
      irreducibleCharacters (mulVecRepresentation (U b)))
    (hL₀ : 0 < L₀) (hspan : ∀ c, Submodule.span ℂ (Set.range (ringWord (s := (· + 1)) A L₀ c)) =
      intertwiningMatrices (U c) (U (siteAfter (· + 1) L₀ c)))
    (hL : L₀ < L) (hLN : L ≤ N)
    (h : ∀ c, Matrix (ManyBody.RegionConfig X (ringWindow (· + 1) L c))
      (ManyBody.RegionConfig X (ringWindow (· + 1) L c)) ℂ)
    (hpos : ∀ c, (h c).PosSemidef)
    (hker : ∀ c, (h c).mulVecLin.ker = ringWindowGroundSpace (s := (· + 1)) A L c) :
    (ManyBody.Interaction.ofPlace (ringWindow (· + 1) L) h).hamiltonian.mulVecLin.ker =
        Submodule.span ℂ (Set.range fun g ↦
          ringClosure (s := (· + 1)) A 0 (siteAfter_ring 0) (U 0 g)) ∧
      Module.finrank ℂ
          (ManyBody.Interaction.ofPlace (ringWindow (· + 1) L) h).hamiltonian.mulVecLin.ker =
        (irreducibleCharacters (mulVecRepresentation (U 0))).ncard := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨hK, hinj⟩ := ker_hamiltonian_ringWindow_eq_span_of_one_mem hA hL₀ hspan
    (fun a b ↦ one_mem_span_intertwiningMatrices_mul (hU a b).subset) hL hLN h hpos hker
  refine ⟨hK, ?_⟩
  rw [hK]
  set Φ := ringClosure (s := (· + 1)) A 0 (siteAfter_ring 0)
  set ρ := mulVecRepresentation (U 0)
  have hρ (g : G) : LinearMap.toMatrix' (ρ g) = U 0 g := Matrix.toMatrix'_mulVecLin (U 0 g)
  let P (χ : irreducibleCharacterFinset ρ) := LinearMap.toMatrix' (charProjector ρ χ.val)
  have htwirl (M) : Φ (twirl (U 0) (U 0) M) = Φ M := funext fun σ ↦
    trace_twirl_mul (mul_mem_intertwiningMatrices (ringWord_mem hA N 0 σ) (bondCast_mem _)) M
  have hav (g : G) : twirl (U 0) (U 0) (U 0 g) =
      ∑ χ : irreducibleCharacterFinset ρ, (χ.val g / χ.val 1) • P χ := by
    have h := congrArg LinearMap.toMatrix' (averageMap_linHom_rep ρ g)
    rw [averageMap_linHom_apply, map_smul, map_sum, map_sum] at h
    rw [twirl, ← invOf_eq_inv]
    refine (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)).trans (h.trans ?_)
    · rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hρ, hρ, hρ, Matrix.mul_assoc]
    · simp only [map_smul]
      exact (Finset.sum_coe_sort _ fun χ : G → ℂ ↦
        (χ g / χ 1) • LinearMap.toMatrix' (charProjector ρ χ)).symm
  have hP (χ) : P χ ∈ intertwiningMatrices (U 0) (U 0) := fun g ↦ by
    have h := congrArg LinearMap.toMatrix' (rep_mul_charProjector ρ
      (apply_conj_of_mem_irreducibleCharacters ρ
        ((mem_irreducibleCharacterFinset ρ).mp χ.property)) g)
    rwa [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, hρ] at h
  have hspanP : Submodule.span ℂ (Set.range fun g ↦ Φ (U 0 g)) =
      Submodule.span ℂ (Set.range fun χ ↦ Φ (P χ)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨g, rfl⟩
      simp only [SetLike.mem_coe]
      rw [← htwirl, hav, map_sum]
      refine Submodule.sum_mem _ fun χ _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ, rfl⟩)
    · rintro _ ⟨χ, rfl⟩
      simp only [SetLike.mem_coe, P, charProjector, map_smul, map_sum]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨g, congrArg Φ (hρ g).symm⟩
  have hli : LinearIndependent ℂ fun χ ↦ Φ (P χ) := by
    have h0 : LinearIndependent ℂ P :=
      (linearIndependent_charProjector ρ).map' LinearMap.toMatrix'.toLinearMap (by simp)
    refine h0.map (Submodule.disjoint_def.mpr fun M hM h0 ↦ ?_)
    refine hinj (Submodule.span_le.mpr ?_ hM) (zero_mem _) (h0.trans (map_zero _).symm)
    rintro _ ⟨χ, rfl⟩
    exact hP χ
  rw [hspanP, finrank_span_eq_card hli, Fintype.card_coe, irreducibleCharacterFinset,
    ← Set.ncard_eq_toFinset_card _ (irreducibleCharacters_finite ρ)]

end Symmetric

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
  let U (k : Fin N) : Unit →* Matrix (Fin (D k)) (Fin (D k)) ℂ := 1
  have htop (a b : Fin N) : intertwiningMatrices (U a) (U b) = ⊤ :=
    eq_top_iff.mpr fun M _ _ ↦ (Matrix.one_mul M).trans (Matrix.mul_one M).symm
  have hone (a b : Fin N) : (1 : Matrix (Fin (D a)) (Fin (D a)) ℂ) ∈
      Submodule.span ℂ {K : Matrix (Fin (D a)) (Fin (D a)) ℂ |
        ∃ S ∈ intertwiningMatrices (U a) (U b),
          ∃ M : Matrix (Fin (D b)) (Fin (D a)) ℂ, K = S * M} := by
    rw [← Matrix.sum_single_one]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span
      ⟨Matrix.single i 0 1, htop a b ▸ Submodule.mem_top, Matrix.single 0 i 1, ?_⟩
    rw [Matrix.single_mul_single_same, mul_one]
  obtain ⟨hK, hinj⟩ := ker_hamiltonian_ringWindow_eq_span_of_one_mem (U := U)
    (fun k x ↦ htop _ _ ▸ Submodule.mem_top) hL₀ (fun c ↦ (hInj c).trans (htop _ _).symm) hone hL
    hLN h hpos hker
  rw [← ringClosure_one]
  refine ⟨?_, fun h0 ↦ one_ne_zero (hinj (one_mem_intertwiningMatrices (U 0)) (zero_mem _)
    (h0.trans (map_zero _).symm))⟩
  rw [hK, Set.range_unique]
  rfl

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
