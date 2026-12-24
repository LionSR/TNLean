/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian

/-!
# Local support maps for overlapping nearest-neighbor parent terms

This file records the three-site support maps needed for the nearest-neighbor
commuting parent-Hamiltonian condition in arXiv:1606.00608, Definition D.2.
The source uses a tripartite Hilbert space \(H_A \otimes H_X \otimes H_B\) and
two local projectors \(Q_{AX}\) and \(Q_{XB}\).  The definitions below express
the corresponding two embeddings of a two-site operator into the uniform
three-site coefficient space used by the parent-Hamiltonian development.

These declarations are only the support layer.  They do not prove the
product-of-entangled-pairs commutation relation for any tensor.
-/

@[expose] public section

open scoped BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### The two overlapping two-site faces of a three-site window -/

/-- The \(AX\) two-site face of a three-site configuration \((A,X,B)\). -/
def axPairCfg (σ : (Fin 3 → α)) : (Fin 2 → α) :=
  fun j => σ ⟨j.val, by
    have hj : j.val < 2 := j.isLt
    omega⟩

/-- The \(XB\) two-site face of a three-site configuration \((A,X,B)\). -/
def xbPairCfg (σ : (Fin 3 → α)) : (Fin 2 → α) :=
  fun j => σ ⟨j.val + 1, by
    have hj : j.val < 2 := j.isLt
    omega⟩

omit [DecidableEq α] [Fintype α] in
/-- The first pair of sites of \((s_0, s_1, s_2)\). -/
@[simp] theorem axPairCfg_vecCons (s₀ s₁ s₂ : α) :
    axPairCfg ![s₀, s₁, s₂] = ![s₀, s₁] := by
  funext k
  fin_cases k <;> rfl

omit [DecidableEq α] [Fintype α] in
/-- The second pair of sites of \((s_0, s_1, s_2)\). -/
@[simp] theorem xbPairCfg_vecCons (s₀ s₁ s₂ : α) :
    xbPairCfg ![s₀, s₁, s₂] = ![s₁, s₂] := by
  funext k
  fin_cases k <;> rfl

/-- Replace the \(AX\) face of a three-site configuration and leave \(B\) fixed. -/
def replaceAXCfg (σ : (Fin 3 → α)) (ω : (Fin 2 → α)) : (Fin 3 → α) :=
  fun k => if h : k.val < 2 then ω ⟨k.val, h⟩ else σ k

/-- Replace the \(XB\) face of a three-site configuration and leave \(A\) fixed. -/
def replaceXBCfg (σ : (Fin 3 → α)) (β : (Fin 2 → α)) : (Fin 3 → α) :=
  fun k => if h : 0 < k.val then β ⟨k.val - 1, by
    have hk : k.val < 3 := k.isLt
    omega⟩ else σ k

omit [DecidableEq α] [Fintype α] in
@[simp] theorem axPairCfg_replaceAXCfg (σ : (Fin 3 → α)) (ω : (Fin 2 → α)) :
    axPairCfg (replaceAXCfg σ ω) = ω := by
  funext j
  fin_cases j <;> rfl

omit [DecidableEq α] [Fintype α] in
@[simp] theorem xbPairCfg_replaceXBCfg (σ : (Fin 3 → α)) (β : (Fin 2 → α)) :
    xbPairCfg (replaceXBCfg σ β) = β := by
  funext j
  fin_cases j <;> rfl

omit [DecidableEq α] [Fintype α] in
@[simp] theorem replaceAXCfg_axPairCfg (σ : (Fin 3 → α)) :
    replaceAXCfg σ (axPairCfg σ) = σ := by
  funext k
  fin_cases k <;> rfl

omit [DecidableEq α] [Fintype α] in
@[simp] theorem replaceXBCfg_xbPairCfg (σ : (Fin 3 → α)) :
    replaceXBCfg σ (xbPairCfg σ) = σ := by
  funext k
  fin_cases k <;> rfl

/-! ### Lifting two-site operators to the overlapping three-site window -/

/-- Embed a two-site operator as acting on the \(AX\) face of \(A,X,B\). -/
def leftPairLift (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    NSiteSpace α 3 →ₗ[ℂ] NSiteSpace α 3 where
  toFun ψ σ := Q (fun ω => ψ (replaceAXCfg σ ω)) (axPairCfg σ)
  map_add' ψ φ := by
    funext σ
    change Q ((fun ω => ψ (replaceAXCfg σ ω)) +
        (fun ω => φ (replaceAXCfg σ ω))) (axPairCfg σ) =
      (Q (fun ω => ψ (replaceAXCfg σ ω)) +
        Q (fun ω => φ (replaceAXCfg σ ω))) (axPairCfg σ)
    exact congr_fun
      (Q.map_add (fun ω => ψ (replaceAXCfg σ ω)) (fun ω => φ (replaceAXCfg σ ω)))
      (axPairCfg σ)
  map_smul' c ψ := by
    funext σ
    change Q (c • (fun ω => ψ (replaceAXCfg σ ω))) (axPairCfg σ) =
      (c • Q (fun ω => ψ (replaceAXCfg σ ω))) (axPairCfg σ)
    exact congr_fun
      (Q.map_smul c (fun ω => ψ (replaceAXCfg σ ω)))
      (axPairCfg σ)

/-- Embed a two-site operator as acting on the \(XB\) face of \(A,X,B\). -/
def rightPairLift (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    NSiteSpace α 3 →ₗ[ℂ] NSiteSpace α 3 where
  toFun ψ σ := Q (fun β => ψ (replaceXBCfg σ β)) (xbPairCfg σ)
  map_add' ψ φ := by
    funext σ
    change Q ((fun β => ψ (replaceXBCfg σ β)) +
        (fun β => φ (replaceXBCfg σ β))) (xbPairCfg σ) =
      (Q (fun β => ψ (replaceXBCfg σ β)) +
        Q (fun β => φ (replaceXBCfg σ β))) (xbPairCfg σ)
    exact congr_fun
      (Q.map_add (fun β => ψ (replaceXBCfg σ β)) (fun β => φ (replaceXBCfg σ β)))
      (xbPairCfg σ)
  map_smul' c ψ := by
    funext σ
    change Q (c • (fun β => ψ (replaceXBCfg σ β))) (xbPairCfg σ) =
      (c • Q (fun β => ψ (replaceXBCfg σ β))) (xbPairCfg σ)
    exact congr_fun
      (Q.map_smul c (fun β => ψ (replaceXBCfg σ β)))
      (xbPairCfg σ)

omit [DecidableEq α] [Fintype α] in
@[simp] theorem leftPairLift_apply
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) (ψ : NSiteSpace α 3) (σ : (Fin 3 → α)) :
    leftPairLift Q ψ σ = Q (fun ω => ψ (replaceAXCfg σ ω)) (axPairCfg σ) :=
  rfl

omit [DecidableEq α] [Fintype α] in
@[simp] theorem rightPairLift_apply
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) (ψ : NSiteSpace α 3) (σ : (Fin 3 → α)) :
    rightPairLift Q ψ σ = Q (fun β => ψ (replaceXBCfg σ β)) (xbPairCfg σ) :=
  rfl

omit [DecidableEq α] [Fintype α] in
@[simp] theorem leftPairLift_one [Finite α] :
    leftPairLift (1 : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) = 1 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext ψ σ
  simp

omit [DecidableEq α] [Fintype α] in
@[simp] theorem rightPairLift_one [Finite α] :
    rightPairLift (1 : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) = 1 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext ψ σ
  simp

omit [DecidableEq α] [Fintype α] in
@[simp] theorem leftPairLift_sub [Finite α]
    (Q R : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    leftPairLift (Q - R) = leftPairLift Q - leftPairLift R := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext ψ σ
  simp

omit [DecidableEq α] [Fintype α] in
@[simp] theorem rightPairLift_sub [Finite α]
    (Q R : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    rightPairLift (Q - R) = rightPairLift Q - rightPairLift R := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext ψ σ
  simp

omit [DecidableEq α] [Fintype α] in
@[simp] theorem leftPairLift_one_sub [Finite α]
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    leftPairLift (1 - Q) = 1 - leftPairLift Q := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [leftPairLift_sub, leftPairLift_one]

omit [DecidableEq α] [Fintype α] in
@[simp] theorem rightPairLift_one_sub [Finite α]
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    rightPairLift (1 - Q) = 1 - rightPairLift Q := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [rightPairLift_sub, rightPairLift_one]

variable {D : ℕ}

/-- On a three-site window, the translated length-two parent interaction at
the first site is the \(AX\) lift of the two-site parent interaction. -/
theorem term_two_three_zero_eq_leftPairLift_parentInteraction
    (A : MPTensor α (Fin D)) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) =
      leftPairLift (parentInteraction A 2) := by
  ext ω σ
  have hExtract : extractWindow 2 (0 : Fin 3) σ = axPairCfg σ := by
    funext j
    fin_cases j <;> rfl
  have hPi :
      (fun τ : (Fin 2 → α) =>
          (Pi.single ω (1 : ℂ) : NSiteSpace α 3)
            (replaceWindow 2 (0 : Fin 3) σ τ)) =
        (fun γ : (Fin 2 → α) =>
          ((Pi.single ω (1 : ℂ) : NSiteSpace α 3) (replaceAXCfg σ γ))) := by
    funext τ
    have hWindow :
        replaceWindow 2 (0 : Fin 3) σ τ =
          replaceAXCfg σ τ := by
      funext k
      fin_cases k <;> rfl
    simp [hWindow]
  rw [LinearMap.comp_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    parentRingInteraction_term_mulVec_apply_of_le A 2 3 (by decide) (0 : Fin 3)]
  simp [leftPairLift, hExtract, hPi]

/-- On a three-site window, the translated length-two parent interaction at
the second site is the \(XB\) lift of the two-site parent interaction. -/
theorem term_two_three_one_eq_rightPairLift_parentInteraction
    (A : MPTensor α (Fin D)) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
      rightPairLift (parentInteraction A 2) := by
  ext ω σ
  have hExtract : extractWindow 2 (1 : Fin 3) σ = xbPairCfg σ := by
    funext j
    fin_cases j <;> rfl
  have hPi :
      (fun τ : (Fin 2 → α) =>
          (Pi.single ω (1 : ℂ) : NSiteSpace α 3)
            (replaceWindow 2 (1 : Fin 3) σ τ)) =
        (fun β : (Fin 2 → α) =>
          ((Pi.single ω (1 : ℂ) : NSiteSpace α 3) (replaceXBCfg σ β))) := by
    funext τ
    have hWindow :
        replaceWindow 2 (1 : Fin 3) σ τ =
          replaceXBCfg σ τ := by
      funext k
      fin_cases k <;> rfl
    simp [hWindow]
  rw [LinearMap.comp_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    parentRingInteraction_term_mulVec_apply_of_le A 2 3 (by decide) (1 : Fin 3)]
  simp [rightPairLift, hExtract, hPi]

/-- The algebraic part of the source nearest-neighbor parent-commuting condition
on one tripartite window.

In arXiv:1606.00608, Definition D.2, the projectors \(Q_{AX}\) and \(Q_{XB}\)
act on the two overlapping tensor factors \(AX\) and \(XB\).  Here the two
projectors are represented as two-site endomorphisms and then lifted to the
three-site coefficient space.  The full source condition, with self-adjoint terms
and the kernel-intersection equation, is `ManyBody.HasCommutingParentHamiltonian`. -/
structure HasOverlappingTwoSiteCommutation
    (QAX QXB : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) : Prop where
  left_idempotent : QAX * QAX = QAX
  right_idempotent : QXB * QXB = QXB
  commute_lifts :
    leftPairLift QAX * rightPairLift QXB =
      rightPairLift QXB * leftPairLift QAX

omit [DecidableEq α] [Fintype α] in
/-- The left complementary projector in arXiv:1606.00608, Appendix D.2, is
idempotent. -/
theorem HasOverlappingTwoSiteCommutation.left_complement_idempotent
    {QAX QXB : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2}
    (h : HasOverlappingTwoSiteCommutation QAX QXB) :
    (1 - QAX) * (1 - QAX) = 1 - QAX := by
  noncomm_ring [h.left_idempotent]

omit [DecidableEq α] [Fintype α] in
/-- The right complementary projector in arXiv:1606.00608, Appendix D.2, is
idempotent. -/
theorem HasOverlappingTwoSiteCommutation.right_complement_idempotent
    {QAX QXB : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2}
    (h : HasOverlappingTwoSiteCommutation QAX QXB) :
    (1 - QXB) * (1 - QXB) = 1 - QXB := by
  noncomm_ring [h.right_idempotent]

omit [DecidableEq α] [Fintype α] in
/-- Commutation of the Appendix D.2 projectors of arXiv:1606.00608 passes to
the complementary ground-space projectors.

In the source notation, after \(Q_{AX}\) and \(Q_{XB}\) commute, the
complements \(P_{AX}=1-Q_{AX}\) and \(P_{XB}=1-Q_{XB}\) commute as well. -/
theorem HasOverlappingTwoSiteCommutation.commute_complement_lifts [Finite α]
    {QAX QXB : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2}
    (h : HasOverlappingTwoSiteCommutation QAX QXB) :
    leftPairLift (1 - QAX) * rightPairLift (1 - QXB) =
      rightPairLift (1 - QXB) * leftPairLift (1 - QAX) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [leftPairLift_one_sub, rightPairLift_one_sub]
  noncomm_ring [h.commute_lifts]

omit [DecidableEq α] [Fintype α] in
/-- The complementary projectors \(P_{AX}=1-Q_{AX}\) and \(P_{XB}=1-Q_{XB}\)
of arXiv:1606.00608, Appendix D.2, satisfy the same
idempotent-and-commutation condition. -/
theorem HasOverlappingTwoSiteCommutation.complement [Finite α]
    {QAX QXB : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2}
    (h : HasOverlappingTwoSiteCommutation QAX QXB) :
    HasOverlappingTwoSiteCommutation (1 - QAX) (1 - QXB) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact ⟨h.left_complement_idempotent, h.right_complement_idempotent,
    h.commute_complement_lifts⟩

/-- If the canonical two-site parent interaction satisfies the overlapping
two-site commutation predicate on the \(AX\) and \(XB\) faces, then the first two
translated parent terms on the three-site chain commute.

The first two translated terms are the lifted \(AX\) and \(XB\) actions of the
canonical two-site parent interaction. -/
theorem term_two_three_zero_one_commute_of_overlapping_two_site_commutation
    (A : MPTensor α (Fin D))
    (h : HasOverlappingTwoSiteCommutation
      (parentInteraction A 2) (parentInteraction A 2)) :
    Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) *
        Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
      Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) *
          Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) := by
  rw [term_two_three_zero_eq_leftPairLift_parentInteraction,
    term_two_three_one_eq_rightPairLift_parentInteraction]
  exact h.commute_lifts

end MPSTensor
