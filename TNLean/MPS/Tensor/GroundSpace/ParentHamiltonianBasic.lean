/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.Tensor.Words.Basic
import QICLean.Analysis.Projection.CoordinateRangeProjector

/-!
# Basic parent-Hamiltonian properties

The parent interaction is the orthogonal projector onto \(G_L(A)^\perp\).
It therefore annihilates any vector in the ground space. The periodic MPS vector
`mpv A` lies in the ground space at every window, which gives
frustration-freeness.

The trace of the identity proves nonvanishing of the periodic MPS vector
from the positive injectivity length onwards, including that length.
-/

@[expose] public section

open MPTensor

open scoped BigOperators Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Parent interaction as a projector -/

omit [DecidableEq α] in
/-- The parent interaction is idempotent.

This is the algebraic form of the fact that it is the orthogonal projector onto
\(G_L(A)^\perp\). -/
theorem parentInteraction_idempotent (A : MPTensor α (Fin D)) (L : ℕ) :
    parentInteraction A L * parentInteraction A L = parentInteraction A L := by
  let e := WithLp.linearEquiv 2 ℂ (NSiteSpace α L)
  let P : EuclideanSpace ℂ (Fin L → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin L → α) :=
    ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)ᗮ.starProjection.toLinearMap
  have hP : P * P = P := by
    simpa [P] using
      (Submodule.isSymmetricProjection_starProjection (((groundSpace A L).map (WithLp.linearEquiv 2
          ℂ _).symm.toLinearMap)ᗮ)).isIdempotentElem.eq
  apply LinearMap.ext
  intro v
  change e (P (e.symm (e (P (e.symm v))))) = e (P (e.symm v))
  rw [LinearEquiv.symm_apply_apply]
  exact congr_arg e (LinearMap.congr_fun hP (e.symm v))

omit [DecidableEq α] in
/-- Two tensors with the same local MPS space at length \(L\) have the same
canonical parent interaction at that length.

The parent interaction is the orthogonal projector onto \(G_L(A)^\perp\), so it
is a function of \(G_L(A)\) alone. -/
theorem parentInteraction_eq_of_groundSpace_eq {D' : ℕ} {A : MPTensor α (Fin D)}
    {B : MPTensor α (Fin D')} {L : ℕ}
    (h : groundSpace A L = groundSpace B L) :
    parentInteraction A L = parentInteraction B L := by
  simp [parentInteraction, h]

/-- Equal parent interactions give equal parent interactions on the ring. -/
theorem parentRingInteraction_eq_of_parentInteraction_eq {D' : ℕ} {A : MPTensor α (Fin D)}
    {B : MPTensor α (Fin D')} {L : ℕ}
    (h : parentInteraction A L = parentInteraction B L) (N : ℕ) [NeZero N] :
    parentRingInteraction A L N = parentRingInteraction B L N := by
  simp only [parentRingInteraction, h]

/-- Two tensors with the same local MPS space at length \(L\) have the same
parent interaction on every ring, hence the same finite-chain parent Hamiltonian. -/
theorem parentRingInteraction_eq_of_groundSpace_eq {D' : ℕ} {A : MPTensor α (Fin D)}
    {B : MPTensor α (Fin D')} {L : ℕ}
    (h : groundSpace A L = groundSpace B L) (N : ℕ) [NeZero N] :
    parentRingInteraction A L N = parentRingInteraction B L N :=
  parentRingInteraction_eq_of_parentInteraction_eq (parentInteraction_eq_of_groundSpace_eq h) N

omit [DecidableEq α] in
/-- A virtual gauge change leaves the canonical parent interaction unchanged.

The parent interaction depends only on the local MPS space, and gauge-equivalent
tensors have the same local MPS space at every length. -/
theorem _root_.MPTensor.GaugeEquiv.parentInteraction_eq {A B : MPTensor α (Fin D)}
    (h : GaugeEquiv A B) (L : ℕ) :
    parentInteraction A L = parentInteraction B L :=
  parentInteraction_eq_of_groundSpace_eq (h.groundSpace_eq L)

/-- Every term of the parent interaction on the ring is idempotent.

This is the finite-chain form of the fact that the local parent interaction is an
orthogonal projector. -/
theorem parentRingInteraction_term_mul_self (A : MPTensor α (Fin D)) (L N : ℕ) [NeZero N]
    (i : Fin N) :
    (parentRingInteraction A L N).term i * (parentRingInteraction A L N).term i =
      (parentRingInteraction A L N).term i := by
  by_cases hLN : L ≤ N
  · refine Matrix.mulVecLin_injective (LinearMap.ext fun ψ ↦ ?_)
    ext σ
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
      parentRingInteraction_term_mulVec_apply_of_le A L N hLN i _ σ, Matrix.mulVecLin_apply,
      parentRingInteraction_term_mulVec_apply_of_le A L N hLN i ψ σ]
    let f : NSiteSpace α L := fun τ => ψ (replaceWindow L i σ τ)
    have hwindow :
        (fun τ => ((parentRingInteraction A L N).term i *ᵥ ψ) (replaceWindow L i σ τ)) =
          parentInteraction A L f := by
      funext τ
      rw [parentRingInteraction_term_mulVec_apply_of_le A L N hLN i ψ
        (replaceWindow L i σ τ)]
      simp [f, hLN]
    rw [hwindow]
    change parentInteraction A L (parentInteraction A L f) (extractWindow L i σ) =
      parentInteraction A L f (extractWindow L i σ)
    exact congr_fun (LinearMap.congr_fun (parentInteraction_idempotent A L) f)
      (extractWindow L i σ)
  · simp [ManyBody.Interaction.translationInvariant_term_of_not_le _ hLN]

/-! ### Parent interaction kills ground space elements -/

omit [DecidableEq α] in
/-- The parent interaction annihilates any vector in the ground space.
This is the core property: `parentInteraction A L` is the orthogonal projector
onto \(G_L(A)^\perp\), so it kills everything in `groundSpace A L`. -/
lemma parentInteraction_apply_mem_groundSpace (A : MPTensor α (Fin D)) (L : ℕ)
    (v : NSiteSpace α L) (hv : v ∈ groundSpace A L) :
    parentInteraction A L v = 0 := by
  have hmem : (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm v ∈ ((groundSpace A L).map
      (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
    simp only [Submodule.mem_map]
    exact ⟨v, hv, rfl⟩
  have hkill : ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)ᗮ.starProjection
      ((WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm v) = 0 := by
    rw [Submodule.starProjection_orthogonal']
    simp only [sub_apply, one_apply_eq_self]
    rw [sub_eq_zero]
    exact (Submodule.starProjection_eq_self_iff.mpr hmem).symm
  -- Unfold `parentInteraction` to expose the equiv ∘ projection ∘ equiv⁻¹ structure.
  -- This `change` is definitional; update it if `parentInteraction` is restated.
  change (WithLp.linearEquiv 2 ℂ (NSiteSpace α L))
    (((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)ᗮ.starProjection
      ((WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm v)) = 0
  rw [hkill, map_zero]

/-! ### Periodic MPS vector window membership -/

omit [Fintype α] [DecidableEq α] in
/-- A boundary matrix that commutes with every letter up to a scalar \(c\) moves
past a word of length \(n\) at the cost of \(c^n\). -/
theorem mul_evalWord_of_mul_eq_smul (A : MPTensor α (Fin D))
    (G : Matrix (Fin D) (Fin D) ℂ) (c : ℂ) (hG : ∀ i, G * A i = c • (A i * G)) :
    ∀ w : List α,
      G * Kraus.evalWord A w = c ^ w.length • (Kraus.evalWord A w * G)
  | w => by
      simpa using mul_evalWord_of_mul_eq_smul_letter A G (fun _ => c) hG w

omit [Fintype α] [DecidableEq α] in
/-- The configuration with a window replaced, rotated to start at the window, is
the window followed by the outside sites in cyclic order starting from \(i+L\). -/
theorem rotate_ofFn_replaceWindow (L N : ℕ) (hLN : L ≤ N) (i : Fin N)
    (σ : (Fin N → α)) (τ : Fin L → α) (hN : 0 < N) :
    (List.ofFn (replaceWindow L i σ τ)).rotate i.val =
      List.ofFn τ ++ List.ofFn fun (j : Fin (N - L)) =>
        σ ⟨(i.val + L + j.val) % N, Nat.mod_lt _ hN⟩ := by
  apply List.ext_getElem
  · simp only [List.length_rotate, List.length_append, List.length_ofFn]
    omega
  · intro k hk1 hk2
    have hkN : k < N := by simp only [List.length_rotate, List.length_ofFn] at hk1; exact hk1
    simp only [List.getElem_rotate, List.getElem_ofFn, List.length_ofFn]
    -- Unfold replaceWindow at position ⟨(k + i) % N, _⟩
    change (if h : ((k + i.val) % N + N - i.val) % N < L
      then τ ⟨((k + i.val) % N + N - i.val) % N, h⟩
      else σ ⟨(k + i.val) % N, Nat.mod_lt _ hN⟩) = _
    -- The offset always equals k (regardless of wrapping)
    have hoffset : ((k + i.val) % N + N - i.val) % N = k := by
      simpa [Nat.add_comm] using offset_mod_eq i.isLt hkN
    rw [hoffset]
    by_cases hkL : k < L
    · rw [dite_eq_left hkL, List.getElem_append_left (by simp only [List.length_ofFn]; exact hkL),
        List.getElem_ofFn]
    · rw [dite_eq_right hkL, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp only [List.length_ofFn]
      congr 1
      apply Fin.ext
      change (k + i.val) % N = (i.val + L + (k - L)) % N
      rw [show i.val + L + (k - L) = k + i.val by omega]

omit [Fintype α] [DecidableEq α] in
/-- Moving a boundary matrix through a prefix of length `i` is enough to put the
restriction to the window starting at `i` in the local ground space. The new
boundary matrix can depend on `i`, as for a cyclic sector projection. -/
theorem groundSpaceMap_window_mem_groundSpace_of_intertwining (A : MPTensor α (Fin D))
    (G H : Matrix (Fin D) (Fin D) ℂ)
    (L N : ℕ) (hLN : L ≤ N) (i : Fin N) (σ : Fin N → α)
    (hG : ∀ w : List α, w.length = i.val → G * Kraus.evalWord A w = Kraus.evalWord A w * H) :
    (fun τ ↦ groundSpaceMap A N G (replaceWindow L i σ τ)) ∈ groundSpace A L := by
  have hN := Fin.pos i
  refine ⟨Kraus.evalWord A (List.ofFn fun j : Fin (N - L) ↦
    σ ⟨(i.val + L + j.val) % N, Nat.mod_lt _ hN⟩) * H, ?_⟩
  funext τ
  simp only [groundSpaceMap_apply]
  set l := List.ofFn (replaceWindow L i σ τ)
  have hle : i.val ≤ l.length := by simp [l, List.length_ofFn]
  have hrot := rotate_ofFn_replaceWindow L N hLN i σ τ hN
  rw [List.rotate_eq_drop_append_take hle] at hrot
  have htake : (l.take i.val).length = i.val := by simp [l, List.length_take]
  rw [← Matrix.mul_assoc, ← Kraus.evalWord_append, ← hrot, Kraus.evalWord_append]
  conv_rhs => rw [← List.take_append_drop i.val l, Kraus.evalWord_append]
  rw [Matrix.mul_assoc (Kraus.evalWord A (l.take i.val)),
    Matrix.trace_mul_comm (Kraus.evalWord A (l.take i.val)), Matrix.mul_assoc,
    Matrix.mul_assoc, hG _ htake]

omit [Fintype α] [DecidableEq α] in
/-- If \(GA^i=c\,A^iG\) for every letter, the twisted periodic vector
\(\sigma\mapsto\operatorname{tr}(A^{\sigma_0}\cdots A^{\sigma_{N-1}}G)\) restricted
to any window of \(L\) sites lies in `groundSpace A L`.

The witness is \(c^i\) times the product of \(A\)-matrices on the sites outside the
window, cyclically ordered from \(i+L\), followed by \(G\). Trace cyclicity
rotates the full product so that the window comes first, and \(G\) is moved past
the \(i\) letters in front of the window. -/
theorem twistedMPV_window_mem_groundSpace (A : MPTensor α (Fin D))
    (G : Matrix (Fin D) (Fin D) ℂ) (c : ℂ) (hG : ∀ i, G * A i = c • (A i * G))
    (L N : ℕ) (hLN : L ≤ N) (i : Fin N) (σ : (Fin N → α)) :
    (fun τ => Matrix.trace (Kraus.evalWord A (List.ofFn (replaceWindow L i σ τ)) * G))
      ∈ groundSpace A L := by
  exact groundSpaceMap_window_mem_groundSpace_of_intertwining A G (c ^ i.val • G)
    L N hLN i σ fun w hw ↦ by rw [mul_evalWord_of_mul_eq_smul A G c hG, hw, Matrix.mul_smul]

omit [Fintype α] [DecidableEq α] in
/-- The periodic MPS vector restricted to any window of \(L\) sites lies in
`groundSpace A L`: the case \(G=1\), \(c=1\) of
`twistedMPV_window_mem_groundSpace`. -/
lemma mpv_window_mem_groundSpace (A : MPTensor α (Fin D)) (L N : ℕ) (hLN : L ≤ N)
    (i : Fin N) (σ : (Fin N → α)) :
    (fun τ => mpv A (replaceWindow L i σ τ)) ∈ groundSpace A L := by
  simpa [mpv, coeff] using
    twistedMPV_window_mem_groundSpace A 1 1 (fun _ => by simp) L N hLN i σ

/-- Each term of the parent interaction on the ring annihilates the periodic MPS vector
(for \(L > N\) the terms vanish). -/
lemma parentRingInteraction_term_mulVec_mpv (A : MPTensor α (Fin D)) (L N : ℕ) [NeZero N]
    (i : Fin N) : (parentRingInteraction A L N).term i *ᵥ mpv A = 0 := by
  by_cases hLN : L ≤ N
  · ext σ
    rw [parentRingInteraction_term_mulVec_apply_of_le A L N hLN i,
      parentInteraction_apply_mem_groundSpace A L _ (mpv_window_mem_groundSpace A L N hLN i σ)]
    rfl
  · rw [ManyBody.Interaction.translationInvariant_term_of_not_le _ hLN, Matrix.zero_mulVec]

/-- The parent Hamiltonian annihilates the periodic MPS vector:
\(H_N V^{(N)}(A) = 0\). -/
lemma hamiltonian_parentRingInteraction_mulVec_mpv (A : MPTensor α (Fin D)) (L N : ℕ) [NeZero N] :
    (parentRingInteraction A L N).hamiltonian *ᵥ mpv A = 0 := by
  rw [ManyBody.LocalInteraction.hamiltonian, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun i _ => parentRingInteraction_term_mulVec_mpv A L N i

/-- **The periodic MPS vector lies in the zero space of its parent interaction**: every term
of the parent interaction on the ring annihilates it, for every window length \(L\) (for
\(L > N\) the terms vanish). [PGVWC07] (quant-ph/0608197), `MPSarchive.tex`, lines 311--330;
arXiv:2011.12127, `TN-Review-main.tex`, line 2011. -/
lemma toLp_mpv_mem_zeroSpace_parentRingInteraction (A : MPTensor α (Fin D)) (L N : ℕ) [NeZero N] :
    WithLp.toLp 2 (mpv A : NSiteSpace α N) ∈ (parentRingInteraction A L N).zeroSpace := by
  rw [ManyBody.Interaction.mem_zeroSpace_iff]
  exact parentRingInteraction_term_mulVec_mpv A L N

/-! ### Nonvanishing of block-injective MPS vectors -/

/-- A single identity in the word span suffices for a nonzero trace state,
including lengths at which a periodic tensor cannot have full span. -/
theorem mpv_ne_zero_of_one_mem_wordSpan {α : Type*} {A : MPTensor α (Fin D)}
    [NeZero D] {N : ℕ} (hSpan : 1 ∈ Kraus.wordSpan A N) :
    (mpv A : (Fin N → α) → ℂ) ≠ 0 := by
  intro h
  have hle : Kraus.wordSpan A N ≤ LinearMap.ker (Matrix.traceLinearMap (Fin D) ℂ ℂ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, rfl⟩
    exact congrFun h σ
  have h1 := LinearMap.mem_ker.mp (hle hSpan)
  simp [Matrix.trace_one, NeZero.ne D] at h1

/-- If the length-`N` words span the whole matrix algebra, one of them has nonzero
trace. Otherwise the trace would vanish on the identity. -/
theorem mpv_ne_zero_of_wordSpan_eq_top {α : Type*} {A : MPTensor α (Fin D)}
    [NeZero D] {N : ℕ} (hSpan : Kraus.wordSpan A N = ⊤) :
    (mpv A : (Fin N → α) → ℂ) ≠ 0 :=
  mpv_ne_zero_of_one_mem_wordSpan (by rw [hSpan]; exact Submodule.mem_top)

/-- A positive block-injectivity length guarantees a nonzero periodic MPS vector
on every chain of at least that length. -/
theorem mpv_ne_zero_of_isNBlkInjective {α : Type*} [Finite α] {A : MPTensor α (Fin D)}
    [NeZero D] {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {N : ℕ} (hN : L₀ ≤ N) :
    (mpv A : (Fin N → α) → ℂ) ≠ 0 :=
  mpv_ne_zero_of_wordSpan_eq_top (Kraus.isNBlkInjective_of_le hL₀ hInj hN)

omit [DecidableEq α] [Fintype α] in
/-- The periodic MPS vector of a tensor of positive block-injectivity length \(L_0\) is
nonzero in the Euclidean space of the ring of \(N \ge L_0\) sites. -/
theorem mpvState_ne_zero_of_isNBlkInjective [Finite α] {A : MPTensor α (Fin D)} [NeZero D]
    {L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {N : ℕ} (hN : L₀ ≤ N) :
    mpvState A N ≠ 0 := by
  have : Fintype α := Fintype.ofFinite α
  intro h
  refine mpv_ne_zero_of_isNBlkInjective hInj hL₀ hN ?_
  ext σ
  simpa using congrArg (fun v : MPVSpace α N ↦ v σ) h

end MPSTensor
