/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.CyclicWindowIndex
public import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
public import TNLean.Algebra.InstanceShortcuts
public import TNLean.MPS.Tensor.GroundSpace.CyclicWindow
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Cyclic windows as open parent Hamiltonians

This file identifies a finite cyclic block of periodic parent-Hamiltonian terms
with the corresponding open-chain Hamiltonian on its active sites.  If the
periodic interaction range is \(R\) and the block contains \(m\) local terms, the
active interval has exactly \(W = m + R - 1\) sites.

The construction is the geometric input needed to apply the finite-range Knabe
inequality after the open-chain gap estimate.  It does not compare periodic and
open kernels.

## References

* Knabe, J. Stat. Phys. 52, 627 (1988).
* Pérez-García et al., arXiv:quant-ph/0608197, lines 1483--1489.
* Cirac--Perez-García--Schuch--Verstraete, arXiv:2011.12127, lines 2194--2197.
-/

@[expose] public section

open scoped BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Split a periodic configuration into a cyclic active block of length \(W\) and
its ordered complement. -/
def cyclicActiveBlockConfigEquiv {N : ℕ} (W : ℕ) (hWN : W ≤ N) (s : Fin N) :
    (Fin N → α) ≃ (Fin W → α) × (Fin (N - W) → α) :=
  ((Equiv.sumArrowEquivProdArrow (Fin W) (Fin (N - W)) α).symm.trans
    (Equiv.piCongrLeft (fun _ : Fin N ↦ α)
      (cyclicWindowIndexEquiv W N hWN s))).symm

/-- The Hilbert-space reindexing that exposes a cyclic active block and its
spectator sites. -/
noncomputable def cyclicActiveBlockConfigLinearIsometryEquiv {N : ℕ}
    (W : ℕ) (hWN : W ≤ N) (s : Fin N) :
    EuclideanSpace ℂ (Fin N → α) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin W → α) × (Fin (N - W) → α)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (cyclicActiveBlockConfigEquiv (α := α) W hWN s)

omit [DecidableEq α] [Fintype α] in
/-- Joining active and spectator configurations is the inverse cyclic-block split. -/
@[simp] theorem cyclicActiveBlockConfigEquiv_symm_apply_window {N W : ℕ}
    (hWN : W ≤ N) (s : Fin N) (σ : (Fin W → α)) (τ : (Fin (N - W) → α))
    (r : Fin W) :
    (cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm (σ, τ)
        (cyclicForwardSite s r.val) = σ r := by
  change Equiv.piCongrLeft (fun _ : Fin N ↦ α)
      (cyclicWindowIndexEquiv W N hWN s)
      ((Equiv.sumArrowEquivProdArrow (Fin W) (Fin (N - W)) α).symm
        (σ, τ))
      (cyclicWindowIndexEquiv W N hWN s (Sum.inl r)) = σ r
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

omit [DecidableEq α] in
/-- The cyclic active-block isometry evaluates by joining the active and
spectator configurations in cyclic order. -/
@[simp] theorem cyclicActiveBlockConfigLinearIsometryEquiv_apply_apply {N W : ℕ}
    (hWN : W ≤ N) (s : Fin N) (v : EuclideanSpace ℂ (Fin N → α))
    (p : (Fin W → α) × (Fin (N - W) → α)) :
    cyclicActiveBlockConfigLinearIsometryEquiv (α := α) W hWN s v p =
      v ((cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm p) := by
  rw [cyclicActiveBlockConfigLinearIsometryEquiv,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

omit [DecidableEq α] in
/-- The inverse cyclic active-block isometry evaluates through the block split. -/
@[simp] theorem cyclicActiveBlockConfigLinearIsometryEquiv_symm_apply_apply
    {N W : ℕ} (hWN : W ≤ N) (s : Fin N)
    (v : EuclideanSpace ℂ ((Fin W → α) × (Fin (N - W) → α))) (σ : (Fin N → α)) :
    (cyclicActiveBlockConfigLinearIsometryEquiv (α := α) W hWN s).symm v σ =
      v (cyclicActiveBlockConfigEquiv (α := α) W hWN s σ) := by
  rw [cyclicActiveBlockConfigLinearIsometryEquiv,
    LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

omit [DecidableEq α] [Fintype α] in
/-- The complementary coordinates of the cyclic block occur after all active
coordinates in cyclic order. -/
@[simp] theorem cyclicActiveBlockConfigEquiv_symm_apply_spectator {N W : ℕ}
    (hWN : W ≤ N) (s : Fin N) (σ : (Fin W → α)) (τ : (Fin (N - W) → α))
    (r : Fin (N - W)) :
    (cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm (σ, τ)
        (cyclicForwardSite s (W + r.val)) = τ r := by
  change Equiv.piCongrLeft (fun _ : Fin N ↦ α)
      (cyclicWindowIndexEquiv W N hWN s)
      ((Equiv.sumArrowEquivProdArrow (Fin W) (Fin (N - W)) α).symm
        (σ, τ))
      (cyclicWindowIndexEquiv W N hWN s (Sum.inr r)) = τ r
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

omit [DecidableEq α] [Fintype α] in
/-- Replacing coordinates inside a subwindow of the active block leaves the spectator
configuration unchanged. This is the finite-interval geometry in Nachtergaele,
arXiv:cond-mat/9410110, equation (3.12). -/
theorem replaceWindow_join_cyclicActiveBlock [Finite α] {N W R : ℕ}
    (hWN : W ≤ N) (s : Fin N) (q : Fin W)
    (hqR : q.val + R ≤ W) (ω : (Fin R → α)) (σ : (Fin W → α))
    (τ : (Fin (N - W) → α)) :
    replaceWindow R (cyclicForwardSite s q.val)
        ((cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm (σ, τ)) ω =
      (cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm
        (replaceWindow R q σ ω, τ) := by
  classical
  have := Fintype.ofFinite α
  have hq (r : Fin R) : q.val + r.val < W := by omega
  -- On the window both sides are `ω`; off the window both are the joined configuration.
  funext k
  by_cases hk : k ∈ cyclicWindowSupport N R (cyclicForwardSite s q.val)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    lift t to Fin R using Finset.mem_range.mp ht with r
    have hr : cyclicForwardSite q r.val = ⟨q.val + r.val, hq r⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (hq r))
    rw [replaceWindow_cyclicForwardSite (by omega), cyclicForwardSite_forwardSite,
      cyclicActiveBlockConfigEquiv_symm_apply_window hWN s _ τ ⟨_, hq r⟩, ← hr,
      replaceWindow_cyclicForwardSite (by omega)]
  · rw [replaceWindow_apply_of_notMem (by omega) _ _ _ hk]
    obtain ⟨r | r, rfl⟩ := (cyclicWindowIndexEquiv W N hWN s).surjective k
    · rw [show cyclicWindowIndexEquiv W N hWN s (Sum.inl r) = cyclicForwardSite s r.val from rfl,
        cyclicActiveBlockConfigEquiv_symm_apply_window,
        cyclicActiveBlockConfigEquiv_symm_apply_window,
        replaceWindow_apply_of_notMem (by omega) _ _ _ fun h ↦ hk ?_]
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨t, ht, ?_⟩
      rw [cyclicForwardSite_forwardSite]
      exact congrArg _ (Nat.mod_eq_of_lt (hq ⟨t, Finset.mem_range.mp ht⟩)).symm
    · have h : cyclicWindowIndexEquiv W N hWN s (Sum.inr r) = cyclicForwardSite s (W + r.val) :=
        Fin.ext (by simp [cyclicForwardSite, Nat.add_assoc])
      rw [h, cyclicActiveBlockConfigEquiv_symm_apply_spectator,
        cyclicActiveBlockConfigEquiv_symm_apply_spectator]

omit [DecidableEq α] [Fintype α] in
/-- Restricting a joined active-block configuration to a subwindow agrees with
restriction inside the active block. Source: Nachtergaele,
arXiv:cond-mat/9410110, equation (3.12). -/
theorem extractWindow_join_cyclicActiveBlock [Finite α] {N W R : ℕ}
    (hWN : W ≤ N) (s : Fin N) (q : Fin W) (hqR : q.val + R ≤ W)
    (σ : (Fin W → α)) (τ : (Fin (N - W) → α)) :
    extractWindow R (cyclicForwardSite s q.val)
        ((cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm (σ, τ)) =
      extractWindow R q σ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  funext r
  have hqrW : q.val + r.val < W := by omega
  have hsite :
      cyclicForwardSite (cyclicForwardSite s q.val) r.val =
        cyclicForwardSite s (q.val + r.val) :=
    cyclicForwardSite_forwardSite s q.val r.val
  change (cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm (σ, τ)
      (cyclicForwardSite (cyclicForwardSite s q.val) r.val) =
    σ ⟨(q.val + r.val) % W, Nat.mod_lt _ (Fin.pos q)⟩
  rw [hsite, cyclicActiveBlockConfigEquiv_symm_apply_window hWN s σ τ
    ⟨q.val + r.val, hqrW⟩]
  congr 1
  apply Fin.ext
  simp [Nat.mod_eq_of_lt hqrW]

/-! ### Blocks of consecutive terms on the ring

For a local matrix `h` on `R` sites, the terms of its translates on the ring
(`ManyBody.Interaction.translationInvariant`) with windows inside one window of `W` consecutive
sites add up to the translate of the open-chain Hamiltonian of `h` on `W` sites
(`ManyBody.Interaction.chainTranslates`); in the cyclic active-block coordinates of its window, a
term acts on the active block only. -/

section RingTerms

open Fin.CommRing

variable {R N : ℕ}

/-- A term of the translates of `h` on the ring acts at a configuration \(σ\) as `h` on the
cyclic restriction to its window, read at the window of \(σ\). -/
theorem toEuclideanLin_translationInvariant_term_apply (hRN : R ≤ N)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (i : Fin N) (v : EuclideanSpace ℂ (Fin N → α))
    (σ : (Fin N → α)) :
    haveI : NeZero N := NeZero.of_pos i.pos;
    Matrix.toEuclideanLin ((ManyBody.Interaction.translationInvariant N h).term i) v σ =
      Matrix.toEuclideanLin h (LinearMap.withLpMap 2 (cyclicRestrictₗ R i σ)
          v) (extractWindow R i σ) := by
  have : NeZero N := NeZero.of_pos i.pos
  rw [ManyBody.Interaction.translationInvariant_term_of_le _ hRN i, Matrix.toLpLin_apply,
    Matrix.toLpLin_apply]
  change Matrix.mulVec (ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.ringWindow hRN i) h)
    (WithLp.ofLp v) σ = Matrix.mulVec h _ _
  rw [ManyBody.placeAlong_mulVec_apply_of _ _ _ σ (replaceWindow R i σ)
    (replaceWindow_ringWindow hRN i σ)
    (fun τ _ hv ↦ replaceWindow_of_forall_ringWindow_ne hRN i σ τ hv)]
  rfl

/-- A term of the translates of `h` on the ring is the cyclic average of the conjugates of `h`
by the restrictions to its window. -/
theorem toEuclideanLin_translationInvariant_term_eq_inv_smul_sum (hRN : R ≤ N)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (i : Fin N) :
    haveI : NeZero N := NeZero.of_pos i.pos;
    Matrix.toEuclideanLin ((ManyBody.Interaction.translationInvariant N h).term i) =
      (((Fintype.card α ^ R : ℕ) : ℂ)⁻¹) • ∑ τ : (Fin N → α),
        (LinearMap.withLpMap 2 (cyclicRestrictₗ R i
            τ)).adjoint ∘ₗ Matrix.toEuclideanLin h ∘ₗ
          LinearMap.withLpMap 2 (cyclicRestrictₗ R i τ) := by
  have : NeZero N := NeZero.of_pos i.pos
  ext v σ
  rw [toEuclideanLin_translationInvariant_term_apply hRN,
    inv_smul_sum_adjoint_comp_withLpMap_cyclicRestrictₗ_apply hRN]

/-- A term of the translates of `h` on the ring whose window lies inside a cyclic active block
of `W` sites becomes, in the coordinates of that block, the corresponding term of the
translates of `h` on the ring of `W` sites, acting independently on every spectator
configuration. -/
theorem toEuclideanLin_translationInvariant_term_conj_cyclicActiveBlock
    {W : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hWN : W ≤ N) (s : Fin N)
    (q : Fin W) (hqR : q.val + R ≤ W) :
    haveI : NeZero N := NeZero.of_pos s.pos;
    haveI : NeZero W := NeZero.of_pos q.pos;
    (cyclicActiveBlockConfigLinearIsometryEquiv (α := α) W hWN s).toLinearEquiv.toLinearMap.comp
        ((Matrix.toEuclideanLin
          ((ManyBody.Interaction.translationInvariant N h).term (cyclicForwardSite s q.val))).comp
          ((cyclicActiveBlockConfigLinearIsometryEquiv (α := α) W hWN s).symm
            |>.toLinearEquiv.toLinearMap)) =
      (ContinuousLinearMap.rightFiberwiseMap (S := (Fin (N - W) → α))
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((ManyBody.Interaction.translationInvariant W h).term q)))).toLinearMap := by
  have : NeZero N := NeZero.of_pos s.pos
  have : NeZero W := NeZero.of_pos q.pos
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨σ, τ⟩
  simp only [LinearMap.comp_apply]
  change Matrix.toEuclideanLin
      ((ManyBody.Interaction.translationInvariant N h).term (cyclicForwardSite s q.val))
      ((cyclicActiveBlockConfigLinearIsometryEquiv (α := α) W hWN s).symm x)
        ((cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm (σ, τ)) =
    Matrix.toEuclideanLin ((ManyBody.Interaction.translationInvariant W h).term q)
      (ContinuousLinearMap.rightFiber x τ) σ
  rw [toEuclideanLin_translationInvariant_term_apply (by omega : R ≤ N),
    toEuclideanLin_translationInvariant_term_apply (by omega : R ≤ W)]
  have hrestrict :
      LinearMap.withLpMap 2 (cyclicRestrictₗ R
          (cyclicForwardSite s q.val) ((cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm (σ, τ)))
          ((cyclicActiveBlockConfigLinearIsometryEquiv (α := α) W hWN s).symm x) =
        LinearMap.withLpMap 2 (cyclicRestrictₗ R q σ)
          (ContinuousLinearMap.rightFiber x τ) := by
    apply PiLp.ext
    intro ω
    change (cyclicActiveBlockConfigLinearIsometryEquiv (α := α) W hWN s).symm x
        (replaceWindow R
          (cyclicForwardSite s q.val) ((cyclicActiveBlockConfigEquiv (α := α) W hWN s).symm (σ, τ))
          ω) =
      x (replaceWindow R q σ ω, τ)
    rw [cyclicActiveBlockConfigLinearIsometryEquiv_symm_apply_apply,
      replaceWindow_join_cyclicActiveBlock hWN s q hqR]
    simp
  rw [hrestrict,
    extractWindow_join_cyclicActiveBlock hWN s q hqR σ τ]

/-- In the cyclic active-block coordinates of its window, a term of the translates of `h` on the
ring is `h` on the active block, acting independently on every spectator configuration. Source:
PGVWC07, arXiv:quant-ph/0608197, Theorem 11 proof, lines 1418–1422. -/
theorem cyclicActiveBlock_toEuclideanLin_translationInvariant_term_apply
    (hRN : R ≤ N) (h : Matrix (Fin R → α) (Fin R → α) ℂ) (i : Fin N)
    (ψ : EuclideanSpace ℂ (Fin N → α)) :
    haveI : NeZero N := NeZero.of_pos i.pos;
    cyclicActiveBlockConfigLinearIsometryEquiv (α := α) R hRN i
        (Matrix.toEuclideanLin ((ManyBody.Interaction.translationInvariant N h).term i) ψ) =
      ContinuousLinearMap.rightFiberwiseMap (S := (Fin (N - R) → α))
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin h))
        (cyclicActiveBlockConfigLinearIsometryEquiv (α := α) R hRN i ψ) := by
  have : NeZero N := NeZero.of_pos i.pos
  let U := cyclicActiveBlockConfigLinearIsometryEquiv (α := α) R hRN i
  let e := cyclicActiveBlockConfigEquiv (α := α) R hRN i
  apply U.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext σ
  rw [toEuclideanLin_translationInvariant_term_apply hRN,
    cyclicActiveBlockConfigLinearIsometryEquiv_symm_apply_apply]
  change Matrix.toEuclideanLin h _ (extractWindow R i σ) =
    Matrix.toEuclideanLin h (ContinuousLinearMap.rightFiber (U ψ) (e σ).2) (extractWindow R i σ)
  apply congrArg
    (fun w : EuclideanSpace ℂ (Fin R → α) => Matrix.toEuclideanLin h w (extractWindow R i σ))
  ext ω
  change ψ (replaceWindow R i σ ω) = ψ (e.symm (ω, (e σ).2))
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have hω : ω = (e σ).1 := Subsingleton.elim _ _
    rw [hω, Prod.mk.eta, Equiv.symm_apply_apply]
    exact congrArg ψ (funext fun k ↦ by simp [replaceWindow])
  · have hfull (ξ : (Fin R → α)) : replaceWindow R (⟨0, hR⟩ : Fin R) ξ ω = ω := by
      funext j
      simp [replaceWindow, Nat.mod_eq_of_lt j.isLt]
    have hj := replaceWindow_join_cyclicActiveBlock hRN i (⟨0, hR⟩ : Fin R)
      (by simp) ω (e σ).1 (e σ).2
    simp only [cyclicForwardSite_zero, hfull, Prod.mk.eta] at hj
    rw [Equiv.symm_apply_apply] at hj
    exact congrArg ψ hj

end RingTerms

end MPSTensor
