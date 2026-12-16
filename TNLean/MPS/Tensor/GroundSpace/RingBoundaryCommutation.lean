/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.GroundSpace.BoundaryClosing
import TNLean.MPS.Tensor.GroundSpace.BoundaryClosingStripping
import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
import TNLean.MPS.Tensor.GroundSpace.CyclicTranslation
import TNLean.MPS.Tensor.GroundSpace.SuffixWindow
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.GroundSpace.RestrictTransport

/-!
# Ring boundary commutation and periodic ground-space membership

Local window constraints give membership in the open-chain ground space, and closing the
ring turns the periodic boundary comparison into commutation of the boundary matrix with
the tensor. Commutation with sufficiently long words, or agreement of the wrapped and
mirrored boundary witnesses, places a ground-space vector in the span of the matrix
product vector. This module also includes the injective periodic ground-space
identification and the two boundary-window compatibility families used in the
block-injective closure argument. These are the first steps of the unique-ground-state
argument of arXiv:2011.12127, Section IV.C, lines 1976--2094, and
arXiv:quant-ph/0608197, Sections 5–6.
-/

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
    (hwindow : ∀ (s : ℕ) (hs : s + (L₀ + 1) ≤ N) (τ : Fin N → α),
      contiguousRestrictₗ s (L₀ + 1) hs τ ψ ∈ groundSpace A (L₀ + 1)) :
    ψ ∈ groundSpace A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Nonempty α := nonempty_of_isNBlkInjective hInj hL₀
  let τ₀ : Fin N → α := fun _ => Classical.arbitrary α
  have claim : ∀ K : ℕ, ∀ (s : ℕ) (hs : s + (K + L₀ + 1) ≤ N)
      (τ : Fin N → α),
      contiguousRestrictₗ s (K + L₀ + 1) hs τ ψ ∈ groundSpace A (K + L₀ + 1) := by
    intro K
    induction K with
    | zero =>
        intro s hs τ
        have hEq0 : L₀ + 1 = 0 + L₀ + 1 := by omega
        have hs₀ : s + (L₀ + 1) ≤ N := by omega
        rw [← contiguousRestrictₗ_reindex_window hEq0 hs₀ hs τ ψ]
        exact reindexSites_mem_groundSpace hEq0 (hwindow s hs₀ τ)
    | succ K ih =>
        intro s hs τ
        apply groundSpace_extend_right_of_isNBlkInjective (A := A) (K := K + 1) hInj hL₀
        · intro j
          rw [contiguousRestrictₗ_restrictLast]
          have hEq : K + L₀ + 1 = (K + 1) + L₀ := by omega
          let τj := Function.update τ ⟨s + ((K + 1) + L₀), by omega⟩ j
          have hs₁ : s + (K + L₀ + 1) ≤ N := by omega
          have hs₂ : s + ((K + 1) + L₀) ≤ N := by omega
          rw [← contiguousRestrictₗ_reindex_window hEq hs₁ hs₂ τj ψ]
          exact reindexSites_mem_groundSpace hEq (ih s hs₁ τj)
        · intro u
          have hsTail : s + ((K + 1) + (L₀ + 1)) ≤ N := by omega
          change tailRestrictₗ u
              (contiguousRestrictₗ s ((K + 1) + (L₀ + 1)) hsTail τ ψ) ∈
            groundSpace A (L₀ + 1)
          rw [tailRestrictₗ_contiguousRestrictₗ (s := s) (K := K + 1)
            (L := L₀ + 1) hsTail u τ ψ]
          exact hwindow (s + (K + 1)) (by omega) _
  have hK : N - (L₀ + 1) + L₀ + 1 = N := by omega
  have hmemK := claim (N - (L₀ + 1)) 0 (by omega) τ₀
  have hmemN := reindexSites_mem_groundSpace hK hmemK
  have hfull :
      reindexSites hK
        (contiguousRestrictₗ 0 (N - (L₀ + 1) + L₀ + 1) (by omega) τ₀ ψ) = ψ := by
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
    (hN : 0 < N) (hL : L₀ < L) (hLN : L ≤ N) :
    chainGroundSpace A L N ≤ groundSpace A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  have hL₀N : L₀ + 1 ≤ N := by omega
  have hψred : ψ ∈ chainGroundSpace A (L₀ + 1) N :=
    chainGroundSpace_le_chainGroundSpace_of_le (A := A) hN (by omega : L₀ + 1 ≤ L) hLN hψ
  rw [chainGroundSpace, dite_eq_left ⟨hN, hL₀N⟩] at hψred
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψred
  apply contiguous_mem_groundSpace_of_isNBlkInjective hInj hL₀ hL₀N
  intro s hs τ
  rw [← cyclicRestrictₗ_eq_contiguousRestrictₗ hN hL₀N
    (show (⟨s, by omega⟩ : Fin N).val + (L₀ + 1) ≤ N from hs)]
  exact hψred ⟨s, by omega⟩ τ

/-- A change of cut by \(L₀\) sites on a ring of length \(L₀+1\) relates the
two open-boundary matrices on the remaining \(L₀\) sites: if translating
\(\Gamma_{L₀+1}(X)\) by \(L₀\) sites gives \(\Gamma_{L₀+1}(Y)\), then
\(\Gamma_{L₀}(XA^a)=\Gamma_{L₀}(A^aY)\) for every letter \(a\). No injectivity
is assumed.

This is the change-of-cut comparison in arXiv:2011.12127, Section IV.C,
lines 2078--2079. -/
theorem groundSpaceMap_mul_eq_of_cyclicTranslate_groundSpaceMap_eq
    {A : MPTensor α (Fin D)} {L₀ : ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ)
    (hEq : cyclicTranslateState (⟨L₀, by omega⟩ : Fin (L₀ + 1))
        (groundSpaceMap A (L₀ + 1) X) = groundSpaceMap A (L₀ + 1) Y) (a : α) :
    groundSpaceMap A L₀ (X * A a) = groundSpaceMap A L₀ (A a * Y) := by
  ext β
  simp only [groundSpaceMap_apply]
  let ω : Fin 1 → α := fun _ ↦ a
  have hcoeff := congrFun hEq (Fin.append β ω)
  change
    groundSpaceMap A (L₀ + 1) X
        (cyclicTranslateCfg (⟨L₀, by omega⟩ : Fin (L₀ + 1)) (Fin.append β ω)) =
      groundSpaceMap A (L₀ + 1) Y (Fin.append β ω) at hcoeff
  rw [cyclicTranslateCfg_fin_append (K := L₀) (S := 1) (by omega) β ω]
    at hcoeff
  simp only [groundSpaceMap_apply] at hcoeff
  have hswap :
      List.ofFn ((Fin.append ω β) ∘ Fin.cast (Nat.add_comm L₀ 1)) =
        List.ofFn ω ++ List.ofFn β := by
    rw [← List.ofFn_fin_append]
    exact (List.ofFn_congr (Nat.add_comm 1 L₀) (Fin.append ω β)).symm
  rw [hswap, List.ofFn_fin_append] at hcoeff
  simp_rw [Kraus.evalWord_append] at hcoeff
  calc
    Matrix.trace (Kraus.evalWord A (List.ofFn β) * (X * A a)) =
        Matrix.trace (A a * (Kraus.evalWord A (List.ofFn β) * X)) := by
      rw [← Matrix.mul_assoc]
      exact Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn β) * (A a * Y)) := by
      simpa [ω, Matrix.mul_assoc] using hcoeff

/-- A change of cut by \(L₀\) sites on a ring of length \(L₀+1\)
intertwines the two open-boundary matrices with every one-site tensor matrix.

This is the full-ring closure-property comparison in arXiv:2011.12127,
Section IV.C, lines 2078--2079. -/
theorem full_ring_boundary_intertwines_of_cyclicTranslate_groundSpaceMap_eq [Finite α]
    {A : MPTensor α (Fin D)} {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀)
    (_hL₀ : 0 < L₀) (X Y : Matrix (Fin D) (Fin D) ℂ)
    (hEq : cyclicTranslateState (⟨L₀, by omega⟩ : Fin (L₀ + 1))
        (groundSpaceMap A (L₀ + 1) X) = groundSpaceMap A (L₀ + 1) Y) :
    ∀ a : α, X * A a = A a * Y := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact fun a ↦
    groundSpaceMap_injective_of_isNBlkInjective hInj
      (groundSpaceMap_mul_eq_of_cyclicTranslate_groundSpaceMap_eq X Y hEq a)

/-- On the full minimal ring, the open-boundary matrix of every
chain-ground-space vector commutes with every one-site tensor.

Choose an open-boundary matrix at every cyclic cut. Moving a cut by \(L₀\)
sites moves one letter through the boundary. Iterating this relation around all
\(L₀+1\) cuts shows that the initial matrix commutes with every full-ring
word. Block injectivity then forces commutation with every generator \(A^a\).
This implements the full-ring closure-property alternative in arXiv:2011.12127,
Section IV.C, lines 2078--2079. -/
theorem full_ring_boundary_intertwines_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {ψ : NSiteSpace α (L₀ + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (L₀ + 1))
    (hψX : ψ = groundSpaceMap A (L₀ + 1) X) :
    ∀ a : α, X * A a = A a * X := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let s : Fin (L₀ + 1) := ⟨L₀, by omega⟩
  have hTranslated : ∀ i : Fin (L₀ + 1),
      cyclicTranslateState i ψ ∈ chainGroundSpace A (L₀ + 1) (L₀ + 1) :=
    fun i ↦ cyclicTranslateState_mem_chainGroundSpace A (by omega) (le_refl _) i hψ
  have hTranslatedGS : ∀ i : Fin (L₀ + 1),
      cyclicTranslateState i ψ ∈ groundSpace A (L₀ + 1) := fun i ↦
    chainGroundSpace_le_groundSpace_of_isNBlkInjective
      hInj hL₀ (by omega) (by omega) (le_refl _) (hTranslated i)
  have hBoundary : ∀ i : Fin (L₀ + 1),
      ∃ Y : Matrix (Fin D) (Fin D) ℂ,
        cyclicTranslateState i ψ = groundSpaceMap A (L₀ + 1) Y := by
    intro i
    obtain ⟨Y, hY⟩ := hTranslatedGS i
    exact ⟨Y, hY.symm⟩
  choose Y hY using hBoundary
  have hStep : ∀ (i : Fin (L₀ + 1)) (a : α),
      Y i * A a = A a * Y (s + i) := by
    intro i a
    apply full_ring_boundary_intertwines_of_cyclicTranslate_groundSpaceMap_eq
      hInj hL₀
    rw [← hY i, ← hY (s + i), cyclicTranslateState_add]
  have hPath : ∀ (w : List α) (i : Fin (L₀ + 1)),
      Y i * Kraus.evalWord A w =
        Kraus.evalWord A w * Y (w.length • s + i) := by
    intro w
    induction w with
    | nil => intro i; simp [Kraus.evalWord_nil]
    | cons a w ih =>
        intro i
        calc
          Y i * Kraus.evalWord A (a :: w) = (Y i * A a) * Kraus.evalWord A w := by
            rw [Kraus.evalWord_cons, Matrix.mul_assoc]
          _ = (A a * Y (s + i)) * Kraus.evalWord A w := by rw [hStep i a]
          _ = A a * (Y (s + i) * Kraus.evalWord A w) := by rw [Matrix.mul_assoc]
          _ = A a * (Kraus.evalWord A w * Y (w.length • s + (s + i))) := by
            rw [ih]
          _ = Kraus.evalWord A (a :: w) * Y ((a :: w).length • s + i) := by
            rw [Kraus.evalWord_cons]
            have hindex : w.length • s + (s + i) = (a :: w).length • s + i := by
              rw [List.length_cons, add_nsmul, one_nsmul]
              abel
            rw [hindex, Matrix.mul_assoc]
  have hYzero : Y 0 = X := by
    apply groundSpaceMap_injective_of_isNBlkInjective
      (Kraus.isNBlkInjective_of_le hL₀ hInj (by omega : L₀ ≤ L₀ + 1))
    rw [← hY 0, ← hψX]
    ext σ
    change ψ (cyclicTranslateCfg 0 σ) = ψ σ
    congr 1
    funext k
    simp [cyclicTranslateCfg]
  have hCommFull : ∀ ω : Fin (L₀ + 1) → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X := by
    intro ω
    rw [← hYzero]
    let one : Fin (L₀ + 1) := ⟨1, by omega⟩
    have hsneg : s = -one := by
      apply Fin.ext
      simp only [s, one, Fin.neg_def]
      rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega : L₀ < L₀ + 1)]
    have honeval : ∀ k : ℕ, (k • one).val = k % (L₀ + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [succ_nsmul, Fin.val_add, ih]
          simp [one, Nat.add_mod]
    have honecycle : (L₀ + 1) • one = 0 := by
      apply Fin.ext
      rw [honeval, Nat.mod_self]
      rfl
    have hcycle : (L₀ + 1) • s = 0 := by
      rw [hsneg, neg_nsmul, honecycle, neg_zero]
    simpa [hcycle] using hPath (List.ofFn ω) 0
  intro a
  exact boundary_matrix_commutes_of_isNBlkInjective_of_long_word_commutes
    hInj hL₀ (by omega) hCommFull a

/-- Long-word commutation is enough to place an open-chain boundary vector in
\(ℂ V^{(N)}(A)\).

After the reduced cyclic-window compatibilities at the boundary have been converted into a
family of identities \(XA^\omega=A^\omega X\) for one word length \(m \ge L₀\),
the existing block-word cancellation theorem makes \(X\) commute with the full
matrix algebra. Hence \(X\) is scalar and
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
    commutes_all_of_commutes_long_words_of_isNBlkInjective
      (A := A) hInj hL₀ hm hComm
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

/-- The open-chain vector lies in \(\mathbb C\,V^{(N)}(A)\) when \(X\) commutes with words of
some positive length.

If \(X\) commutes with all words of any positive length \(m\), then grouping the
word into blocks of length \(m\) gives commutation at the multiple \(L₀m\), which
is at least \(L₀\). The long-word centrality theorem then makes \(X\) scalar. -/
theorem groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_positive_word_commutes [Finite α]
    {A : MPTensor α (Fin D)} {L₀ m N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hm : 0 < m)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hComm : ∀ ω : Fin m → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X) :
    groundSpaceMap A N X ∈ mpvSubmodule A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hCommMul : ∀ ω : Fin (L₀ * m) → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X :=
    commutes_words_mul_of_commutes_words (A := A) (m := m) (q := L₀) hComm
  exact groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_long_word_commutes
    (A := A) (L₀ := L₀) (m := L₀ * m) (N := N) hInj hL₀
    (Nat.le_mul_of_pos_right L₀ hm) hCommMul

/-- Two-sided compatibilities put the boundary vector in
\(\mathbb C\,V^{(N)}(A)\).

If
\[
  A^\mu A^j X = Y_\mu A^j,
  \qquad
  X A^j A^\mu = A^jY_\mu
\]
for the same matrix \(Y_\mu\), then positive-length commutation gives
\(\Gamma_N(X)\in \mathbb C\,V^{(N)}(A)\). -/
theorem groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_two_sided_middle_compatibility
    [Finite α]
    {A : MPTensor α (Fin D)} {L₀ m N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (Y : (Fin m → α) → Matrix (Fin D) (Fin D) ℂ)
    (hLeft : ∀ (j : α) (μ : Fin m → α),
      Kraus.evalWord A (List.ofFn μ) * A j * X = Y μ * A j)
    (hRight : ∀ (j : α) (μ : Fin m → α),
      X * A j * Kraus.evalWord A (List.ofFn μ) = A j * Y μ) :
    groundSpaceMap A N X ∈ mpvSubmodule A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hComm : ∀ ω : Fin (m + 2) → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X :=
    commutes_words_of_two_sided_middle_compatibility (A := A) (X := X) Y hLeft hRight
  exact groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_positive_word_commutes
    (A := A) (L₀ := L₀) (m := m + 2) (N := N) hInj hL₀ (by omega) hComm

/-- Reindexed periodic-boundary comparison puts the boundary vector in
\(\mathbb C\,V^{(N)}(A)\).

The inputs are \(A^\mu A^j X=Y^+_{\tau^+_\eta(\mu)}A^j\),
\(X A^j A^\mu=A^jY^-_{\tau^-_\eta(\mu)}\), and
\(Y^+_{\tau^+_\eta(\mu)}=Y^-_{\tau^-_\eta(\mu)}\) for the same word \(\mu\).
These equations put \(\Gamma_N(X)\) in \(\mathbb C\,V^{(N)}(A)\). -/
theorem groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_wrapped_witness_comparison [Finite α]
    {A : MPTensor α (Fin D)} {L₀ N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (η : α)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (Ywrap Ymirror : (Fin N → α) → Matrix (Fin D) (Fin D) ℂ)
    (hWrap : ∀ (j : α) (τ : Fin N → α),
      Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
        τ ⟨k.val + L₀, by omega⟩)) * A j * X = Ywrap τ * A j)
    (hMirror : ∀ (j : α) (τ : Fin N → α),
      X * A j * Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
        τ ⟨k.val + 1, by omega⟩)) = A j * Ymirror τ)
    (hCompare : ∀ μ : Fin (N - (L₀ + 1)) → α,
      Ywrap (wrappedMiddleBackground L₀ N η μ) =
        Ymirror (mirrorMiddleBackground L₀ N η μ)) :
    groundSpaceMap A N X ∈ mpvSubmodule A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨Y, hLeft, hRight⟩ :=
    two_sided_middle_compatibility_of_wrapped_witness_comparison
      (A := A) (L₀ := L₀) (N := N) η Ywrap Ymirror hWrap hMirror hCompare
  exact groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_two_sided_middle_compatibility
    (A := A) (L₀ := L₀) (m := N - (L₀ + 1)) (N := N) hInj hL₀ Y hLeft hRight

/-! ### Periodic-boundary reductions for injective and block-injective MPS -/

/-- On a periodic chain, the injective parent-Hamiltonian ground space
coincides with \(ℂ V^{(N)}(A)\) when the window size satisfies \(L ≥ 2\).

For injective tensors, the open-chain intersection argument requires only
a window of at least `2` sites. -/
theorem chainGroundSpace_eq_mpvSubmodule [Finite α] {A : MPTensor α (Fin D)} [NeZero D]
    (hA : Kraus.IsInjective A) {L N : ℕ} (hN : 2 ≤ N) (hL : 1 < L) (hLN : L ≤ N) :
    chainGroundSpace A L N = mpvSubmodule A N := by
  have : Fintype α := Fintype.ofFinite α
  have hN0 : 0 < N := by omega
  have : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hA' := hA
    rw [Kraus.IsInjective, Set.range_eq_empty A, Submodule.span_empty] at hA'
    exact bot_ne_top hA'
  apply le_antisymm
  · -- ⊆ direction: chainGroundSpace ≤ mpvSubmodule
    intro ψ hψ
    rw [chainGroundSpace, dite_eq_left ⟨hN0, hLN⟩] at hψ
    simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ
    -- Step 1: ψ ∈ groundSpace A N (via non-wrapping windows)
    have hψGS : ψ ∈ groundSpace A N := by
      apply contiguous_mem_groundSpace hA hL hLN
      intro s hs τ
      rw [← cyclicRestrictₗ_eq_contiguousRestrictₗ hN0 hLN
        (show (⟨s, by omega⟩ : Fin N).val + L ≤ N from hs)]
      exact hψ ⟨s, by omega⟩ τ
    -- Step 2: ψ = groundSpaceMap A N X for some X
    rw [groundSpace, LinearMap.mem_range] at hψGS
    obtain ⟨X, hX⟩ := hψGS
    -- Step 3: X commutes with all A j (periodic boundary condition)
    have hComm : ∀ j : α, X * A j = A j * X := by
      apply boundary_matrix_commutes hA hN hL hLN
      intro i τ
      rw [show groundSpaceMap A N X = ψ from hX]
      exact hψ i τ
    -- Step 4: X is scalar (center argument)
    have hCenter : X ∈ Set.center (Matrix (Fin D) (Fin D) ℂ) := by
      rw [Semigroup.mem_center_iff]
      intro M
      have hext : LinearMap.mulLeft ℂ X = LinearMap.mulRight ℂ X := by
        apply LinearMap.ext_on_range (v := A) (hv := hA.span_eq_top)
        intro j
        simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        exact hComm j
      have := LinearMap.congr_fun hext M
      simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at this
      exact this.symm
    rw [Matrix.center_eq_range] at hCenter
    obtain ⟨c, hc⟩ := hCenter
    have hX_eq : X = c • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      rw [← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    -- Step 5: ψ = c • mpv A
    rw [mpvSubmodule]
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    rw [← hX]
    ext σ
    simp only [groundSpaceMap_apply, Pi.smul_apply, smul_eq_mul, mpv, coeff]
    rw [hX_eq, Algebra.mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul]
  · -- ⊇ direction: mpvSubmodule ≤ chainGroundSpace
    intro ψ hψ
    rw [mpvSubmodule, Submodule.mem_span_singleton] at hψ
    obtain ⟨c, rfl⟩ := hψ
    exact Submodule.smul_mem _ c (mpv_mem_chainGroundSpace A L N hN0 hLN)

/-- Reduced cyclic constraints give the two cyclic-window compatibility families
at the boundary for an open-chain boundary matrix.

After the cyclic-to-open-chain step writes a periodic-chain vector as
\(\psi=\Gamma_N(X)\), the two reduced cyclic windows used in the
periodic-boundary closure-property step expose the boundary matrix \(X\) on the
two sides of the same length \(N-(L₀+1)\) complement word. This theorem gives
the local algebraic output needed for the remaining periodic-boundary coordinate comparison
(arXiv:2011.12127, Section IV.C, lines 2078--2079). -/
theorem chainGroundSpace_wrapped_boundary_compatibilities_of_isNBlkInjective [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ L N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (hN : 2 ≤ N) (hL : L₀ < L) (hLN : L ≤ N)
    {ψ : NSiteSpace α N} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A L N) (hψX : ψ = groundSpaceMap A N X) :
    ∃ Ywrap Ymirror : (Fin N → α) → Matrix (Fin D) (Fin D) ℂ,
      (∀ (j : α) (τ : Fin N → α),
        Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
          τ ⟨k.val + L₀, by omega⟩)) * A j * X = Ywrap τ * A j) ∧
      (∀ (j : α) (τ : Fin N → α),
        X * A j * Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
          τ ⟨k.val + 1, by omega⟩)) = A j * Ymirror τ) := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hN0 : 0 < M + 1 := by omega
  have hL₀N : L₀ + 1 ≤ M + 1 := by omega
  have hM : L₀ ≤ M := by omega
  have hψmap : groundSpaceMap A (M + 1) X ∈ chainGroundSpace A L (M + 1) := by
    simpa [hψX] using hψ
  have hψred : groundSpaceMap A (M + 1) X ∈ chainGroundSpace A (L₀ + 1) (M + 1) :=
    chainGroundSpace_le_chainGroundSpace_of_le (A := A) hN0
      (by omega : L₀ + 1 ≤ L) hLN hψmap
  rw [chainGroundSpace, dite_eq_left ⟨hN0, hL₀N⟩] at hψred
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψred
  have hGSAt : ∀ (i : Fin (M + 1)) (τ : Fin (M + 1) → α),
      ∃ Y : Matrix (Fin D) (Fin D) ℂ,
        ∀ σ_w : Fin (L₀ + 1) → α,
          Matrix.trace (Kraus.evalWord A (List.ofFn
            (cyclicCfg hN0 (L₀ + 1) i σ_w τ)) * X) =
          Matrix.trace (Kraus.evalWord A (List.ofFn σ_w) * Y) := by
    intro i τ
    have hmem := hψred i τ
    rw [groundSpace, LinearMap.mem_range] at hmem
    obtain ⟨Y, hY⟩ := hmem
    refine ⟨Y, fun σ_w => ?_⟩
    have : cyclicRestrictₗ hN0 (L₀ + 1) i τ
        (groundSpaceMap A (M + 1) X) σ_w = groundSpaceMap A (L₀ + 1) Y σ_w := by
      rw [← hY]
    simp only [cyclicRestrictₗ_apply, groundSpaceMap_apply] at this
    exact this
  choose YAt hYAt using hGSAt
  let wrapPos : Fin (M + 1) := ⟨M, by omega⟩
  let mirrorPos : Fin (M + 1) := ⟨M + 1 - L₀, by omega⟩
  have hWrap := wrapping_window_compatibility_of_isNBlkInjective
    (A := A) hInj hL₀ hM (YAt wrapPos) (fun τ σ_w => hYAt wrapPos τ σ_w)
  have hMirror := wrapping_window_mirror_compatibility_of_isNBlkInjective
    (A := A) hInj hL₀ hM (YAt mirrorPos) (fun τ σ_w => hYAt mirrorPos τ σ_w)
  exact ⟨YAt wrapPos, YAt mirrorPos, hWrap, hMirror⟩

/-- Closure-property step for periodic chains in arXiv:2011.12127,
Section IV.C, lines 2078--2079.

The cyclic-to-open-chain reduction produces a boundary matrix \(X\). The two
boundary-crossing local constraints give
\[
  A^\mu A^j X = Y^+_{\tau^+_\eta(\mu)}A^j,
  \qquad
  X A^j A^\mu = A^jY^-_{\tau^-_\eta(\mu)}.
\]
If the closure-property equality
\(Y^+_{\tau^+_\eta(\mu)}=Y^-_{\tau^-_\eta(\mu)}\) holds for each complementary
word \(\mu\), then the chain state lies in
\(\mathbb C\,V^{(N)}(A)\). -/
theorem chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_of_wrapped_witness_comparison [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ L N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (hN : 2 ≤ N) (hL : L₀ < L) (hLN : L ≤ N)
    (hCompare :
      ∀ {ψ : NSiteSpace α N} {X : Matrix (Fin D) (Fin D) ℂ} (η : α),
        (hψ : ψ ∈ chainGroundSpace A L N) →
        (hψX : ψ = groundSpaceMap A N X) →
        (Ywrap Ymirror : (Fin N → α) → Matrix (Fin D) (Fin D) ℂ) →
        (∀ (j : α) (τ : Fin N → α),
          Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
            τ ⟨k.val + L₀, by omega⟩)) * A j * X = Ywrap τ * A j) →
        (∀ (j : α) (τ : Fin N → α),
          X * A j * Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
            τ ⟨k.val + 1, by omega⟩)) = A j * Ymirror τ) →
        ∀ μ : Fin (N - (L₀ + 1)) → α,
          Ywrap (wrappedMiddleBackground L₀ N η μ) =
            Ymirror (mirrorMiddleBackground L₀ N η μ)) :
    chainGroundSpace A L N ≤ mpvSubmodule A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  have hψGS : ψ ∈ groundSpace A N :=
    chainGroundSpace_le_groundSpace_of_isNBlkInjective hInj hL₀ (by omega : 0 < N) hL hLN hψ
  rw [groundSpace, LinearMap.mem_range] at hψGS
  obtain ⟨X, hX⟩ := hψGS
  have : Nonempty α := nonempty_of_isNBlkInjective hInj hL₀
  let η : α := Classical.arbitrary α
  obtain ⟨Ywrap, Ymirror, hWrap, hMirror⟩ :=
    chainGroundSpace_wrapped_boundary_compatibilities_of_isNBlkInjective
      (A := A) hInj hL₀ hN hL hLN hψ hX.symm
  have hCompare' : ∀ μ : Fin (N - (L₀ + 1)) → α,
      Ywrap (wrappedMiddleBackground L₀ N η μ) =
        Ymirror (mirrorMiddleBackground L₀ N η μ) :=
    hCompare (ψ := ψ) (X := X) η hψ hX.symm Ywrap Ymirror hWrap hMirror
  rw [← hX]
  exact groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_wrapped_witness_comparison
    (A := A) (L₀ := L₀) (N := N) hInj hL₀ η Ywrap Ymirror hWrap hMirror hCompare'

end MPSTensor
