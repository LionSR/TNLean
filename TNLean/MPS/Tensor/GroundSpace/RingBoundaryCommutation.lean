/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
public import TNLean.MPS.Tensor.GroundSpace.CyclicTranslation
public import TNLean.MPS.Tensor.GroundSpace.SuffixWindow
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
public import TNLean.MPS.Tensor.GroundSpace.RestrictTransport

/-!
# Boundary matrices around a ring

Local window constraints give membership in the open-chain ground space, at every cyclic cut of
the ring. This module compares the boundary matrices at different cuts. Moving the cut by one
site takes one letter through the boundary, \(X A^a = A^a Y\); after one circuit the boundary
matrix commutes with every word of the length of the ring, and block injectivity makes it scalar.

Source: arXiv:2011.12127, Section IV.C, lines 1976--2094, and arXiv:quant-ph/0608197,
Theorem 10 and proof, lines 1267--1291.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {D : ℕ}


/-- A positive block-injectivity length over nonzero virtual dimension forces the
physical alphabet to be nonempty. -/
private theorem nonempty_of_isNBlkInjective [NeZero D]
    {A : MPTensor α (Fin D)} {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) :
    Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hempty :
      Set.range (fun σ : Fin L₀ → α => Kraus.evalWord A (List.ofFn σ)) = ∅ := by
    ext M
    constructor
    · rintro ⟨σ, _⟩
      exact isEmptyElim (σ ⟨0, hL₀⟩)
    · intro hM
      cases hM
  rw [Kraus.IsNBlkInjective, Kraus.wordSpan, hempty, Submodule.span_empty] at hInj
  exact bot_ne_top hInj

/-- Open-chain intersection property for block-injective tensors.

If all contiguous windows of size \(L₀ + 1\) lie in the corresponding MPS ground
space, then the full open chain lies in `groundSpace A N`.  This is the
chain-level iteration of the inverting and growing-back argument in
arXiv:2011.12127, Section IV.C. -/
theorem contiguous_mem_groundSpace_of_isNBlkInjective [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hLN : L₀ + 1 ≤ N)
    {ψ : NSiteSpace α N}
    (hwindow : ∀ s : ℕ, s + (L₀ + 1) ≤ N → ∀ τ : Fin N → α,
      contiguousRestrictₗ s (L₀ + 1) τ ψ ∈ groundSpace A (L₀ + 1)) :
    ψ ∈ groundSpace A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Nonempty α := nonempty_of_isNBlkInjective hInj hL₀
  let τ₀ : Fin N → α := fun _ => Classical.arbitrary α
  have claim : ∀ K : ℕ, ∀ (s : ℕ) (hs : s + (K + L₀ + 1) ≤ N)
      (τ : Fin N → α),
      contiguousRestrictₗ s (K + L₀ + 1) τ ψ ∈ groundSpace A (K + L₀ + 1) := by
    intro K
    induction K with
    | zero =>
        intro s hs τ
        have hEq0 : L₀ + 1 = 0 + L₀ + 1 := by omega
        have hs₀ : s + (L₀ + 1) ≤ N := by omega
        rw [← contiguousRestrictₗ_reindex_window hEq0 hs τ ψ]
        exact reindexSites_mem_groundSpace hEq0 (hwindow s hs₀ τ)
    | succ K ih =>
        intro s hs τ
        apply groundSpace_extend_right_of_isNBlkInjective (A := A) (K := K + 1) hInj hL₀
        · intro j
          rw [contiguousRestrictₗ_restrictLast _ _ hs]
          have hEq : K + L₀ + 1 = (K + 1) + L₀ := by omega
          let τj := Function.update τ ⟨s + ((K + 1) + L₀), by omega⟩ j
          have hs₁ : s + (K + L₀ + 1) ≤ N := by omega
          have hs₂ : s + ((K + 1) + L₀) ≤ N := by omega
          rw [← contiguousRestrictₗ_reindex_window hEq hs₂ τj ψ]
          exact reindexSites_mem_groundSpace hEq (ih s hs₁ τj)
        · intro u
          change tailRestrictₗ u
              (contiguousRestrictₗ s ((K + 1) + (L₀ + 1)) τ ψ) ∈
            groundSpace A (L₀ + 1)
          rw [tailRestrictₗ_contiguousRestrictₗ (s := s) (K := K + 1)
            (L := L₀ + 1) u τ ψ]
          exact hwindow (s + (K + 1)) (by omega) _
  have hK : N - (L₀ + 1) + L₀ + 1 = N := by omega
  have hmemK := claim (N - (L₀ + 1)) 0 (by omega) τ₀
  have hmemN := reindexSites_mem_groundSpace hK hmemK
  have hfull :
      reindexSites hK
        (contiguousRestrictₗ 0 (N - (L₀ + 1) + L₀ + 1) τ₀ ψ) = ψ := by
    ext σ
    simp only [reindexSites_apply, contiguousRestrictₗ_apply]
    congr 1
    ext k
    simp only [contiguousCfg]
    rw [dite_eq_left (show 0 ≤ k.val ∧ k.val < 0 + (N - (L₀ + 1) + L₀ + 1) by omega)]
    congr 1
  rwa [hfull] at hmemN

/-- Cyclic reduced-window constraints imply open-chain ground-space membership for
block-injective tensors.

This combines cyclic window monotonicity (peeling longer cyclic windows down to
\(L₀ + 1\)), the non-wrapping cyclic/contiguous identification, and the open-chain
closure-property argument for block-injective tensors. It stops at open-chain
membership; the scalarity step at the periodic boundary remains separate. -/
theorem chainGroundSpace_le_groundSpace_of_isNBlkInjective [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ L N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (hL : L₀ < L) (hLN : L ≤ N) :
    chainGroundSpace A L N ≤ groundSpace A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  have hL₀N : L₀ + 1 ≤ N := by omega
  have hψred : ψ ∈ chainGroundSpace A (L₀ + 1) N :=
    chainGroundSpace_le_chainGroundSpace_of_le A (by omega : L₀ + 1 ≤ L) hLN hψ
  rw [chainGroundSpace, ite_eq_left hL₀N] at hψred
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψred
  apply contiguous_mem_groundSpace_of_isNBlkInjective hInj hL₀ hL₀N
  intro s hs τ
  rw [← cyclicRestrictₗ_eq_contiguousRestrictₗ
    (show (⟨s, by omega⟩ : Fin N).val + (L₀ + 1) ≤ N from hs)]
  exact hψred ⟨s, by omega⟩ τ

/-- A change of cut by \(K\) sites on a ring of length \(K+1\) relates the two open-boundary
matrices on the remaining \(K\) sites: if translating \(\Gamma_{K+1}(X)\) by \(K\) sites gives
\(\Gamma_{K+1}(Y)\), then \(\Gamma_K(XA^a)=\Gamma_K(A^aY)\) for every letter \(a\). No
injectivity is assumed.

This is the change-of-cut comparison of arXiv:quant-ph/0608197, lines 1276--1289, for one
letter. -/
theorem groundSpaceMap_mul_eq_of_cyclicTranslate_groundSpaceMap_eq
    {A : MPTensor α (Fin D)} {K : ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ)
    (hEq : cyclicTranslateState (⟨K, by omega⟩ : Fin (K + 1))
        (groundSpaceMap A (K + 1) X) = groundSpaceMap A (K + 1) Y) (a : α) :
    groundSpaceMap A K (X * A a) = groundSpaceMap A K (A a * Y) := by
  ext β
  simp only [groundSpaceMap_apply]
  let ω : Fin 1 → α := fun _ ↦ a
  have hcoeff := congrFun hEq (Fin.append β ω)
  change
    groundSpaceMap A (K + 1) X
        (cyclicTranslateCfg (⟨K, by omega⟩ : Fin (K + 1)) (Fin.append β ω)) =
      groundSpaceMap A (K + 1) Y (Fin.append β ω) at hcoeff
  rw [cyclicTranslateCfg_fin_append (K := K) (S := 1) (by omega) β ω]
    at hcoeff
  simp only [groundSpaceMap_apply] at hcoeff
  have hswap :
      List.ofFn ((Fin.append ω β) ∘ Fin.cast (Nat.add_comm K 1)) =
        List.ofFn ω ++ List.ofFn β := by
    rw [← List.ofFn_fin_append]
    exact (List.ofFn_congr (Nat.add_comm 1 K) (Fin.append ω β)).symm
  rw [hswap, List.ofFn_fin_append] at hcoeff
  simp_rw [Kraus.evalWord_append] at hcoeff
  calc
    Matrix.trace (Kraus.evalWord A (List.ofFn β) * (X * A a)) =
        Matrix.trace (A a * (Kraus.evalWord A (List.ofFn β) * X)) := by
      rw [← Matrix.mul_assoc]
      exact Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn β) * (A a * Y)) := by
      simpa [ω, Matrix.mul_assoc] using hcoeff

/-- Propagating adjacent boundary intertwiners around one full cycle gives
commutation with every matrix word of that length. -/
theorem boundary_commutes_evalWord_of_cyclic_intertwining
    {N : ℕ} [NeZero N] (A : MPTensor α (Fin D))
    (Y : Fin N → Matrix (Fin D) (Fin D) ℂ) (s : Fin N)
    (hStep : ∀ i a, Y i * A a = A a * Y (s + i))
    (ω : Fin N → α) (i : Fin N) :
    Y i * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * Y i := by
  have hpath : ∀ (w : List α) (i : Fin N),
      Y i * Kraus.evalWord A w = Kraus.evalWord A w * Y (w.length • s + i) := by
    intro w
    induction w with
    | nil => intro i; simp [Kraus.evalWord_nil]
    | cons a w ih =>
      intro i
      rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, hStep, Matrix.mul_assoc, ih, Matrix.mul_assoc,
        List.length_cons, succ_nsmul, add_assoc]
  have hcycle : N • s = 0 := by simpa using (card_nsmul_eq_zero (x := s))
  simpa [hcycle] using hpath (List.ofFn ω) i

/-- Long-word commutation is enough to place an open-chain boundary vector in
\(ℂ V^{(N)}(A)\).

If \(XA^\omega=A^\omega X\) for all words of one length \(m \ge L₀\), then \(X\) commutes
with the full matrix algebra. Hence \(X\) is scalar and
\(\Gamma_N(X)\in \mathbb C\,V^{(N)}(A)\). -/
theorem groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_long_word_commutes [Finite α]
    {A : MPTensor α (Fin D)} {L₀ m N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hm : L₀ ≤ m)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hComm : ∀ ω : Fin m → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X) :
    groundSpaceMap A N X ∈ mpvSubmodule A N := by
  have : Fintype α := Fintype.ofFinite α
  have hAll : ∀ M : Matrix (Fin D) (Fin D) ℂ, X * M = M * X :=
    LinearMap.congr_fun (LinearMap.ext_on_range (Kraus.isNBlkInjective_of_le hL₀ hInj hm)
      (f := LinearMap.mulLeft ℂ X) (g := LinearMap.mulRight ℂ X) hComm)
  have hCenter : X ∈ Set.center (Matrix (Fin D) (Fin D) ℂ) := by
    rw [Semigroup.mem_center_iff]
    intro M
    exact (hAll M).symm
  rw [Matrix.center_eq_range] at hCenter
  obtain ⟨c, hc⟩ := hCenter
  have hX_eq : X = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    rw [← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  rw [mpvSubmodule, Submodule.mem_span_singleton]
  refine ⟨c, ?_⟩
  ext σ
  simp only [groundSpaceMap_apply, Pi.smul_apply, smul_eq_mul, mpv, coeff]
  rw [hX_eq, Algebra.mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul]

end MPSTensor
