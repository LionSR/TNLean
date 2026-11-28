/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.GroundSpace.BoundaryClosingStripping
import TNLean.MPS.Tensor.GroundSpace.CyclicTranslation
import TNLean.MPS.Tensor.GroundSpace.SuffixWindow
import TNLean.MPS.Tensor.GroundSpace.Nonvanishing
import TNLean.MPS.Tensor.GroundSpace.PeriodicBoundaryReduction
import TNLean.MPS.Tensor.GroundSpace.RestrictTransport

/-!
# Unique ground state for injective MPS parent Hamiltonians

For an injective MPS tensor \(A\) on a periodic chain, the parent-Hamiltonian
ground space is expected to be spanned by the MPS vector
\(\sigma \mapsto \operatorname{tr}(A^{\sigma_0} \cdots A^{\sigma_{N-1}})\).

## Proof outline

The periodic-chain ground space is the intersection of cyclic-window local
constraints. The open-chain intersection property first gives
\(\psi(\sigma)=\operatorname{tr}(A^\sigma X)\) for some boundary matrix \(X\).
Closing the chain then imposes the periodic-boundary comparison
\[
  A^\mu A^j X=Y^+_{\tau^+_\eta(\mu)}A^j,\qquad
  X A^j A^\mu=A^jY^-_{\tau^-_\eta(\mu)}
\]
and hence
\[
  Y^+_{\tau^+_\eta(\mu)}=Y^-_{\tau^-_\eta(\mu)}
\]
for the same complementary-site word. If \(A\) is injective, the resulting
commutation relation forces \(X\) to be scalar. The normal case uses the
Wielandt span-growth theorem to reach the same fixed-length word-span
conclusion after blocking.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:2011.12127, Section IV.C,
  lines 1976--2094.
* [FNW92] Sections 3–4.
* [PGVWC07] arXiv:quant-ph/0608197, Sections 5–6.
-/

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
/-- Right-products with all one-site tensors determine the compared boundary
conditions.  If
\(Y^+_{\tau^+_\eta(\mu)}A^j=Y^-_{\tau^-_\eta(\mu)}A^j\) for every \(j\), then
block-injectivity gives
\(Y^+_{\tau^+_\eta(\mu)}=Y^-_{\tau^-_\eta(\mu)}\). -/
theorem wrapped_mirror_witness_agree_of_right_products [Finite α]
    {A : MPTensor α (Fin D)} {L₀ N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (Ywrap Ymirror : (Fin N → α) → Matrix (Fin D) (Fin D) ℂ)
    (η : α) (μ : Fin (N - (L₀ + 1)) → α)
    (hProd : ∀ j : α,
      Ywrap (wrappedMiddleBackground L₀ N η μ) * A j =
        Ymirror (mirrorMiddleBackground L₀ N η μ) * A j) :
    Ywrap (wrappedMiddleBackground L₀ N η μ) =
      Ymirror (mirrorMiddleBackground L₀ N η μ) := by
  have : Fintype α := Fintype.ofFinite α
  exact right_witness_unique_of_isNBlkInjective (A := A) hInj hL₀ hProd

omit [DecidableEq α] [Fintype α] in
/-- The full equality of the two boundary-crossing restrictions follows from
equality after fixing each first physical index:
\((\forall j,\ R_jB^+_{\eta,\mu}=R_jB^-_{\eta,\mu})
\Rightarrow B^+_{\eta,\mu}=B^-_{\eta,\mu}\).  This is a coordinate form of
the comparison described in arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_boundary_restriction_eq_of_fixed_boundary_letters
    {L₀ M : ℕ} (hL₀ : 0 < L₀) (hM : L₀ ≤ M)
    {ψ : NSiteSpace α (M + 1)}
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α)
    (hfixed : ∀ j : α,
      cyclicRestrictₗ (show 0 < M + 1 by omega) L₀
          (cyclicForwardSite (⟨M, by omega⟩ : Fin (M + 1)) 1)
          (fun k => if (k.val + (M + 1) - (⟨M, by omega⟩ : Fin (M + 1)).val) %
                (M + 1) = 0 then j else wrappedMiddleBackground L₀ (M + 1) η μ k) ψ =
        cyclicRestrictₗ (show 0 < M + 1 by omega) L₀
          (cyclicForwardSite (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1)) 1)
          (fun k => if (k.val + (M + 1) -
                (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1)).val) % (M + 1) = 0 then j
              else mirrorMiddleBackground L₀ (M + 1) η μ k) ψ) :
    cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1)
        ⟨M, by omega⟩
        (wrappedMiddleBackground L₀ (M + 1) η μ) ψ =
      cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1)
        ⟨M + 1 - L₀, by omega⟩
        (mirrorMiddleBackground L₀ (M + 1) η μ) ψ := by
  apply eq_of_forall_restrictFirst_eq
  intro j
  rw [cyclicRestrictₗ_restrictFirst
      (show 0 < M + 1 by omega) (show L₀ + 1 ≤ M + 1 by omega)
      (⟨M, by omega⟩ : Fin (M + 1))
      (wrappedMiddleBackground L₀ (M + 1) η μ) ψ j]
  rw [cyclicRestrictₗ_restrictFirst
      (show 0 < M + 1 by omega) (show L₀ + 1 ≤ M + 1 by omega)
      (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1))
      (mirrorMiddleBackground L₀ (M + 1) η μ) ψ j]
  exact hfixed j

omit [DecidableEq α] [Fintype α] in
/-- Product equality needed in the periodic-boundary closure-property step,
\(Y_M(\tau^+_\eta(\mu))A^jA^\sigma =
Y_{M+1-L_0}(\tau^-_\eta(\mu))A^jA^\sigma\).
This is the product form of the periodic-boundary comparison in
arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_boundary_closing_product_eq_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ < M)
    {ψ : NSiteSpace α (M + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (_hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1))
    (hψX : ψ = groundSpaceMap A (M + 1) X)
    (YAt : (i : Fin (M + 1)) → (Fin (M + 1) → α) →
      Matrix (Fin D) (Fin D) ℂ)
    (hYAt : ∀ (i : Fin (M + 1)) (τ : Fin (M + 1) → α),
      cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1) i τ ψ =
        groundSpaceMap A (L₀ + 1) (YAt i τ))
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α) :
    ∀ (j : α) (σ : Fin L₀ → α),
      YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ) * A j *
          Kraus.evalWord A (List.ofFn σ) =
        YAt ⟨M + 1 - L₀, by omega⟩
            (mirrorMiddleBackground L₀ (M + 1) η μ) * A j *
          Kraus.evalWord A (List.ofFn σ) := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨ρPlus, ρMinus, hρPlus, hρMinus, hProductEq⟩ :=
    closure_property_auxiliary_boundary_product_eq_of_groundSpaceMap
      (A := A) hInj hL₀ hM hψX YAt hYAt μ
  exact boundary_closing_product_eq_of_pointwise_compatible_boundary_assignments
    (A := A) hInj hL₀ (le_of_lt hM) YAt hYAt η μ ρPlus ρMinus hρPlus hρMinus
    hProductEq

omit [DecidableEq α] [Fintype α] in
/-- Matrix equality obtained from the product equality and block injectivity:
\(Y_M(\tau^+_\eta(\mu))A^j = Y_{M+1-L_0}(\tau^-_\eta(\mu))A^j\).
This is the first-letter product form of the periodic-boundary comparison in
arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_boundary_right_products_eq_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ < M)
    {ψ : NSiteSpace α (M + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1))
    (hψX : ψ = groundSpaceMap A (M + 1) X)
    (YAt : (i : Fin (M + 1)) → (Fin (M + 1) → α) →
      Matrix (Fin D) (Fin D) ℂ)
    (hYAt : ∀ (i : Fin (M + 1)) (τ : Fin (M + 1) → α),
      cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1) i τ ψ =
        groundSpaceMap A (L₀ + 1) (YAt i τ))
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α) :
    ∀ j : α,
      YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ) * A j =
        YAt ⟨M + 1 - L₀, by omega⟩
          (mirrorMiddleBackground L₀ (M + 1) η μ) * A j := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro j
  have hzero : ∀ σ : Fin L₀ → α,
      (YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ) * A j -
          YAt ⟨M + 1 - L₀, by omega⟩
            (mirrorMiddleBackground L₀ (M + 1) η μ) * A j) *
        Kraus.evalWord A (List.ofFn σ) = 0 :=
    fun σ => by
      have hprod := closure_property_boundary_closing_product_eq_of_chainGroundSpace
        (A := A) hInj hL₀ hM hψ hψX YAt hYAt η μ j σ
      simpa [sub_mul, sub_eq_zero] using hprod
  have hsub :
      YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ) * A j -
          YAt ⟨M + 1 - L₀, by omega⟩
            (mirrorMiddleBackground L₀ (M + 1) η μ) * A j = 0 :=
    eq_zero_of_mul_evalWord_eq_zero_of_isNBlkInjective_of_le_mul
      (A := A) (L₀ := L₀) (k := L₀) (q := 1) hInj (by omega) (by omega) hzero
  exact sub_eq_zero.mp hsub

omit [DecidableEq α] [Fintype α] in
/-- First-letter restriction equality \(R_jB^+_{\eta,\mu}=R_jB^-_{\eta,\mu}\),
obtained by restricting the displayed matrix equation at the first physical index.
This is the first-letter restriction form of the periodic-boundary comparison in
arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_fixed_boundary_letter_eq_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ < M)
    {ψ : NSiteSpace α (M + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1))
    (hψX : ψ = groundSpaceMap A (M + 1) X)
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α) (j : α) :
    cyclicRestrictₗ (show 0 < M + 1 by omega) L₀
        (cyclicForwardSite ⟨M, by omega⟩ 1)
        (fun k => if (k.val + (M + 1) - (⟨M, by omega⟩ : Fin (M + 1)).val) %
              (M + 1) = 0 then j else wrappedMiddleBackground L₀ (M + 1) η μ k) ψ =
      cyclicRestrictₗ (show 0 < M + 1 by omega) L₀
        (cyclicForwardSite ⟨M + 1 - L₀, by omega⟩ 1)
        (fun k => if (k.val + (M + 1) -
              (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1)).val) % (M + 1) = 0 then j
            else mirrorMiddleBackground L₀ (M + 1) η μ k) ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨YAt, hYAt⟩ :=
    chainGroundSpace_window_witnesses A (show 0 < M + 1 by omega)
      (show L₀ + 1 ≤ M + 1 by omega) hψ
  have hLeft := cyclicRestrictₗ_restrictFirst_groundSpaceMap
    (A := A) (show 0 < M + 1 by omega) (show L₀ + 1 ≤ M + 1 by omega)
    (⟨M, by omega⟩ : Fin (M + 1))
    (wrappedMiddleBackground L₀ (M + 1) η μ) ψ
    (hYAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ)) j
  have hRight := cyclicRestrictₗ_restrictFirst_groundSpaceMap
    (A := A) (show 0 < M + 1 by omega) (show L₀ + 1 ≤ M + 1 by omega)
    (⟨M + 1 - L₀, by omega⟩ : Fin (M + 1))
    (mirrorMiddleBackground L₀ (M + 1) η μ) ψ
    (hYAt ⟨M + 1 - L₀, by omega⟩ (mirrorMiddleBackground L₀ (M + 1) η μ)) j
  have hProd := closure_property_boundary_right_products_eq_of_chainGroundSpace
    (A := A) hInj hL₀ hM hψ hψX YAt hYAt η μ j
  exact hLeft.trans ((congrArg (fun Y => groundSpaceMap A L₀ Y) hProd).trans hRight.symm)

omit [DecidableEq α] [Fintype α] in
/-- Restriction equality \(B^+_{\eta,\mu}=B^-_{\eta,\mu}\) for the two
boundary-crossing restrictions, obtained from the first-letter family.
This is the restriction form of the periodic-boundary comparison in
arXiv:2011.12127, Section IV.C, lines 2078--2079. -/
theorem closure_property_boundary_restriction_eq_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ M : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) (hM : L₀ < M)
    {ψ : NSiteSpace α (M + 1)} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1))
    (hψX : ψ = groundSpaceMap A (M + 1) X)
    (η : α) (μ : Fin (M + 1 - (L₀ + 1)) → α) :
    cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1)
        ⟨M, by omega⟩
        (wrappedMiddleBackground L₀ (M + 1) η μ) ψ =
      cyclicRestrictₗ (show 0 < M + 1 by omega) (L₀ + 1)
        ⟨M + 1 - L₀, by omega⟩
        (mirrorMiddleBackground L₀ (M + 1) η μ) ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨YAt, hYAt⟩ :=
    chainGroundSpace_window_witnesses A (show 0 < M + 1 by omega)
      (show L₀ + 1 ≤ M + 1 by omega) hψ
  refine closure_property_boundary_restriction_eq_of_first_products
    (A := A) hL₀ (le_of_lt hM) η μ
    (YAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ))
    (YAt ⟨M + 1 - L₀, by omega⟩ (mirrorMiddleBackground L₀ (M + 1) η μ))
    (hYAt ⟨M, by omega⟩ (wrappedMiddleBackground L₀ (M + 1) η μ))
    (hYAt ⟨M + 1 - L₀, by omega⟩
      (mirrorMiddleBackground L₀ (M + 1) η μ)) ?_
  exact closure_property_boundary_right_products_eq_of_chainGroundSpace
    (A := A) hInj hL₀ hM hψ hψX YAt hYAt η μ

omit [DecidableEq α] [Fintype α] in
/-- Boundary matrices agree once their right-products with every \(A^j\) agree:
\(Y^+_{\tau^+_\eta(\mu)}A^j=Y^-_{\tau^-_\eta(\mu)}A^j\Rightarrow
Y^+_{\tau^+_\eta(\mu)}=Y^-_{\tau^-_\eta(\mu)}\).
The two witness families \(Y^+\), \(Y^-\), indexed by full ring
configurations and compared through the fixed background letter \(\eta\),
record the shifted-cut matrix \(Y\) of the periodic uniqueness proof of
[PGVWC07] arXiv:quant-ph/0608197, lines 1277--1291, at the two
boundary-crossing windows, and their equality is that proof's comparison of
the boundary matrices at two cuts, read at those windows.

The printed proof reaches its comparison by moving a length-\(L₀\) word
through the cut and using injectivity of the complementary word of length
\(N-L₀\); its hypothesis is \(N\ge 2L₀\), lines 1267--1268. The proof here moves a
single letter through the cut instead, transports the shifted-cut matrix
along adjacent windows of length \(L₀+1\), and cancels the right-products by
the length-\(L₀\) words inside one window. It uses no word of length
\(N-L₀\) and is uniform in \(N\). For \(N\ge 2L₀\) it is an alternative
derivation of the printed comparison on the printed range. For the short
rings \(L₀+1<N<2L₀\) the complementary word is shorter than \(L₀\), the
printed derivation does not apply, and the single-letter route is a TNLean
reconstruction, recorded in the provenance section of
`docs/paper-gaps/cpgsv21_normal_range_reduction.tex`.
**Scope restriction:** \(L₀+1<N\) excludes the minimal ring \(N=L₀+1\);
see `docs/paper-gaps/cpgsv21_normal_range_reduction.tex`. -/
theorem wrapped_mirror_witness_agree_of_chainGroundSpace [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ L N : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    (hN : 2 ≤ N) (hL : L₀ < L) (hLN : L ≤ N) (hNlarge : L₀ + 1 < N)
    {ψ : NSiteSpace α N} {X : Matrix (Fin D) (Fin D) ℂ}
    (hψ : ψ ∈ chainGroundSpace A L N) (hψX : ψ = groundSpaceMap A N X)
    (Ywrap Ymirror : (Fin N → α) → Matrix (Fin D) (Fin D) ℂ)
    (hWrap : ∀ (j : α) (τ : Fin N → α),
      Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
        τ ⟨k.val + L₀, by omega⟩)) * A j * X = Ywrap τ * A j)
    (hMirror : ∀ (j : α) (τ : Fin N → α),
      X * A j * Kraus.evalWord A (List.ofFn (fun k : Fin (N - (L₀ + 1)) =>
        τ ⟨k.val + 1, by omega⟩)) = A j * Ymirror τ)
    (η : α) (μ : Fin (N - (L₀ + 1)) → α) :
    Ywrap (wrappedMiddleBackground L₀ N η μ) =
      Ymirror (mirrorMiddleBackground L₀ N η μ) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine wrapped_mirror_witness_agree_of_right_products (A := A) hInj hL₀
    Ywrap Ymirror η μ ?_
  intro j
  have hψred : ψ ∈ chainGroundSpace A (L₀ + 1) (M + 1) :=
    chainGroundSpace_le_chainGroundSpace_of_le (A := A) (by omega) (by omega) hLN hψ
  obtain ⟨YAt, hYAt⟩ := chainGroundSpace_window_witnesses A (by omega) (by omega) hψred
  let wrapPos : Fin (M + 1) := ⟨M, by omega⟩
  let mirrorPos : Fin (M + 1) := ⟨M + 1 - L₀, by omega⟩
  let τp := wrappedMiddleBackground L₀ (M + 1) η μ
  let τm := mirrorMiddleBackground L₀ (M + 1) η μ
  obtain ⟨hWrapAt, hMirrorAt⟩ :=
    closure_property_wrapped_mirror_compatibilities_of_groundSpaceMap
      (A := A) hInj hL₀ (by omega : L₀ ≤ M) hψX YAt hYAt
  have hYwrap_eq : Ywrap τp = YAt wrapPos τp :=
    right_witness_unique_of_isNBlkInjective (A := A) hInj hL₀
      (fun a => (hWrap a τp).symm.trans (hWrapAt a τp))
  have hYmirror_eq : Ymirror τm = YAt mirrorPos τm :=
    left_witness_unique_of_isNBlkInjective (A := A) hInj hL₀
      (fun a => (hMirror a τm).symm.trans (hMirrorAt a τm))
  rw [hYwrap_eq, hYmirror_eq]
  exact closure_property_boundary_right_products_eq_of_chainGroundSpace
    (A := A) hInj hL₀ (by omega : L₀ < M) hψred hψX YAt hYAt η μ j

omit [DecidableEq α] [Fintype α] in
/-- At the source-minimal length \(N=L₀+1\), the full-ring cyclic
change-of-cut argument proves the containment of the chain ground space in
the MPS line; the reverse inclusion is `mpv_mem_chainGroundSpace`.

This is the minimal-ring endpoint of the range-\((L₀+1)\) uniqueness theorem
stated in arXiv:2011.12127, Section IV.C, lines 2087--2090. The source prints
no proof of this endpoint: its closure-property sentence, lines 2078--2079,
only says that once the iterated range reaches \(2L₀\) one may resort to the
range-\(2L₀\) theorem or apply a similar argument when closing the
boundaries. The full-ring cyclic change of cut is a TNLean reconstruction,
because the printed periodic argument, [PGVWC07] arXiv:quant-ph/0608197,
Theorem `uniqueGS`, lines 1267--1291, moves a length-\(L₀\) word through the
cut and needs an injective complementary word, hence \(N\ge 2L₀\). For
\(L₀=1\) the minimal ring \(N=2=2L₀\) lies inside that hypothesis and the
complementary word has the injectivity length, so the printed route covers
it; the reconstruction below is needed for \(L₀\ge 2\), where \(N=L₀+1<2L₀\).
At \(N=L₀+1\) the word moved through the cut is a single letter, one move gives
only the intertwining \(XA^a=A^aY\), and the commutation is recovered by
comparing the boundary matrices at all \(L₀+1\) cyclic cuts. The route is
recorded in the minimal-ring section of
`docs/paper-gaps/cpgsv21_normal_range_reduction.tex`. -/
theorem chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_full_ring [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D] {L₀ : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀) :
    chainGroundSpace A (L₀ + 1) (L₀ + 1) ≤ mpvSubmodule A (L₀ + 1) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  have hψGS : ψ ∈ groundSpace A (L₀ + 1) :=
    chainGroundSpace_le_groundSpace_of_isNBlkInjective
      hInj hL₀ (by omega) (by omega) (le_refl _) hψ
  obtain ⟨X, hX⟩ := hψGS
  have hLetters : ∀ a : α, X * A a = A a * X :=
    full_ring_boundary_intertwines_of_chainGroundSpace hInj hL₀ hψ hX.symm
  have hWords : ∀ ω : Fin L₀ → α,
      X * Kraus.evalWord A (List.ofFn ω) = Kraus.evalWord A (List.ofFn ω) * X := fun ω ↦
    Kraus.commutes_evalWord_of_commutes_letters X A hLetters (List.ofFn ω)
  rw [← hX]
  exact groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_long_word_commutes
    hInj hL₀ (le_refl _) hWords

omit [DecidableEq α] [Fintype α] in
/-- Closure-property containment
\(\mathcal G_{N,L}(A) \subseteq \mathbb C\,V^{(N)}(A)\) for \(L>L₀\) and
\(L₀+1\le N\), following arXiv:2011.12127, Section IV.C, lines 2078--2090.
The equality case uses the full-ring cyclic change-of-cut argument above. -/
theorem chainGroundSpace_le_mpvSubmodule_of_normal_range_reduction [Finite α]
    {A : MPTensor α (Fin D)} [NeZero D]
    (_hA : Kraus.IsNormal A) {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {L N : ℕ} (hN : 2 ≤ N) (hL : L₀ < L) (hLN : L ≤ N)
    (hNlarge : L₀ + 1 ≤ N) :
    chainGroundSpace A L N ≤ mpvSubmodule A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rcases hNlarge.eq_or_lt with rfl | hNstrict
  · have hLe : chainGroundSpace A L (L₀ + 1) ≤
        chainGroundSpace A (L₀ + 1) (L₀ + 1) :=
      chainGroundSpace_le_chainGroundSpace_of_le
        (A := A) (by omega) (by omega) hLN
    exact hLe.trans
      (chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_full_ring hInj hL₀)
  exact chainGroundSpace_le_mpvSubmodule_of_isNBlkInjective_of_wrapped_witness_comparison
    hInj hL₀ hN hL hLN fun η hψ hψX Ywrap Ymirror hWrap hMirror μ =>
      wrapped_mirror_witness_agree_of_chainGroundSpace (A := A) hInj hL₀ hN hL hLN
        hNstrict hψ hψX Ywrap Ymirror hWrap hMirror η μ

omit [DecidableEq α] [Fintype α] in
/-- On a periodic chain, \(\mathcal G_{N,L}(A)=\mathbb C\,V^{(N)}(A)\) for
\(L>L₀\) and \(L₀+1\le N\), by arXiv:2011.12127, Section IV.C,
lines 2078--2090. -/
theorem chainGroundSpace_eq_mpvSubmodule_normal [Finite α] {A : MPTensor α (Fin D)} [NeZero D]
    (hA : Kraus.IsNormal A) {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {L N : ℕ} (hN : 2 ≤ N) (hL : L₀ < L) (hLN : L ≤ N)
    (hNlarge : L₀ + 1 ≤ N) :
    chainGroundSpace A L N = mpvSubmodule A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  apply le_antisymm
  · exact chainGroundSpace_le_mpvSubmodule_of_normal_range_reduction
      hA hInj hL₀ hN hL hLN hNlarge
  · intro ψ hψ
    rw [mpvSubmodule, Submodule.mem_span_singleton] at hψ
    obtain ⟨c, rfl⟩ := hψ
    exact Submodule.smul_mem _ c (mpv_mem_chainGroundSpace A L N (by omega) hLN)

end MPSTensor
