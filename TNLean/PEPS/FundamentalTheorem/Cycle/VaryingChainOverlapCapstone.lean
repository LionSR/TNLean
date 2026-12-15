/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.MatrixAlgebra.ScalarCommutant
import QICLean.Algebra.MatrixAlgebra.SkolemNoether
import TNLean.PEPS.FundamentalTheorem.Cycle.VaryingChainOverlapWindow
import TNLean.PEPS.Injectivity.Region.CycleMPSChainArc

/-!
# Varying-dimension window transport, bond-dimension equality, and gauge capstone at `n ≥ 2L + 1`

Completes the varying-dimension site-dependent overlapping-window route of arXiv:1804.04964,
Section `normal_alt` (Lemma 5 and Theorem `thm:1d_normal_alt`, lines 1915--2295 of
`Papers/1804.04964/paper_normal.tex`).

## Main results

* `VaryingChainTensor.exists_arcTransport`: rectangular linear arc transport between
  same-state chains with a priori different bond dimensions `D_A`, `D_B`.
* `VaryingChainTensor.exists_insertionAlgEquiv`: unital `ℂ`-algebra isomorphism
  `Matrix (Fin (D_A k)) (Fin (D_A k)) ℂ ≃ₐ[ℂ] Matrix (Fin (D_B k)) (Fin (D_B k)) ℂ` at every
  bond `k : Fin n`, intertwining all full-cycle trace pairings.
* `VaryingChainTensor.bondDim_eq_of_sameState`: unconditional bond-dimension equality
  `D_A k = D_B k` at every bond `k : Fin n`.
* `TNLean.PEPS.fundamentalTheorem_varyingNormalMPSChain_of_overlap`: varying-dimension
  site-dependent normal MPS Fundamental Theorem at `n ≥ 2L + 1`.
* `TNLean.PEPS.fundamentalTheorem_normalMPSChain_of_overlap`: recovery of
  `MPSChainTensor.GaugeEquiv` for uniform-dimension site-dependent chains.
-/

open scoped Matrix BigOperators Fin.NatCast

namespace VaryingChainTensor

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem arcWord_val_congr' {d : Fin n → ℕ} {s : Fin n} {m : ℕ}
    (w : ArcWord d s m) {j₁ j₂ : Fin m} (h : j₁.val = j₂.val) : (w j₁).val = (w j₂).val :=
  congrArg (fun j => (w j).val) (Fin.ext h)

private abbrev glMat {m : ℕ} (g : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ := g
private abbrev glInv {m : ℕ} (g : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ := (g⁻¹ : GL (Fin m) ℂ)

private theorem glMat_mul_glInv {m : ℕ} (g : GL (Fin m) ℂ) : glMat g * glInv g = 1 := by
  rw [glMat, glInv, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem glInv_mul_glMat {m : ℕ} (g : GL (Fin m) ℂ) : glInv g * glMat g = 1 := by
  rw [glMat, glInv, ← Units.val_mul, inv_mul_cancel, Units.val_one]

private theorem matReindex_one_eq {p q : ℕ} (h : p = q) :
    matReindex h h (1 : Matrix (Fin p) (Fin p) ℂ) = 1 := by subst h; simp [matReindex]

private theorem cycleEval_of_append {d D : Fin n → ℕ} (T : VaryingChainTensor d D)
    {s : Fin n} {k q : ℕ} (hkq : k + q = n) (τ : ArcWord d s k)
    (ρ : ArcWord d (shiftSite s k) q) :
    arcEval T s k τ *
      matReindex rfl (congrArg D (by rw [← shiftSite_add, hkq, shiftSite_n]))
        (arcEval T (shiftSite s k) q ρ) =
      cycleEval T s (arcWordCast hkq (arcWordAppend τ ρ)) := by
  rw [cycleEval, arcEval_cast, matReindex_trans, matReindex_mul_right,
    ← arcEval_append T s τ ρ, matReindex_trans]

private theorem cycleEval_of_split {d D : Fin n → ℕ} (T : VaryingChainTensor d D)
    {s : Fin n} {k q : ℕ} (hkq : k + q = n) (w : ArcWord d s n) :
    let w' : ArcWord d s (k + q) := arcWordCast hkq.symm w
    let hs : shiftSite (shiftSite s k) q = s := by rw [← shiftSite_add, hkq, shiftSite_n]
    arcEval T s k (arcWordTake w') *
      matReindex rfl (congrArg D hs) (arcEval T (shiftSite s k) q (arcWordDrop w')) =
      cycleEval T s w := by
  intro w' hs
  rw [cycleEval_of_append T hkq]
  congr 1; rw [arcWordAppend_take_drop]; funext j; simp [w', arcWordCast]

/-! ### Rectangular arc transport and sandwich trace preservation -/

/-- **Rectangular arc transport between same-state chains** (arXiv:1804.04964, Section
`normal_alt`, Lemma 5, lines 2045--2255 of `Papers/1804.04964/paper_normal.tex`). -/
theorem exists_arcTransport {d D_A D_B : Fin n → ℕ}
    {A : VaryingChainTensor d D_A} {B : VaryingChainTensor d D_B}
    {s : Fin n} {k q : ℕ} (hkq : k + q = n)
    (hBq : Submodule.span ℂ (Set.range (arcEval B (shiftSite s k) q)) = ⊤)
    (hAB : ∀ σ, coeff A σ = coeff B σ) :
    ∃ Λ : Matrix (Fin (D_A s)) (Fin (D_A (shiftSite s k))) ℂ →ₗ[ℂ]
        Matrix (Fin (D_B s)) (Fin (D_B (shiftSite s k))) ℂ,
      ∀ τ : ArcWord d s k, Λ (arcEval A s k τ) = arcEval B s k τ := by
  classical
  have hs : shiftSite (shiftSite s k) q = s := by rw [← shiftSite_add, hkq, shiftSite_n]
  let mkΨ : ∀ {D : Fin n → ℕ}, VaryingChainTensor d D →
      Matrix (Fin (D s)) (Fin (D (shiftSite s k))) ℂ →ₗ[ℂ] (ArcWord d (shiftSite s k) q → ℂ) :=
    fun T =>
      { toFun := fun M ρ =>
          Matrix.trace (M * matReindex rfl (congrArg _ hs) (arcEval T (shiftSite s k) q ρ))
        map_add' := fun M₁ M₂ => funext fun ρ => by rw [Matrix.add_mul, Matrix.trace_add]; rfl
        map_smul' := fun c M => funext fun ρ => by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }
  have hkerB : LinearMap.ker (mkΨ B) = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro M hM
    refine eq_of_trace_pairing_span_rect
      ((matReindex_span_top rfl (congrArg D_B hs) _).mpr hBq) (N := 0) fun ρ => ?_
    rw [Matrix.zero_mul, Matrix.trace_zero]; exact congrArg (· ρ) hM
  obtain ⟨g, hg⟩ := (mkΨ B).exists_leftInverse_of_injective hkerB
  refine ⟨g ∘ₗ mkΨ A, fun τ => ?_⟩
  have hpair : mkΨ A (arcEval A s k τ) = mkΨ B (arcEval B s k τ) := funext fun ρ => by
    change Matrix.trace (arcEval A s k τ * matReindex rfl _ _) =
      Matrix.trace (arcEval B s k τ * matReindex rfl _ _)
    rw [cycleEval_of_append A hkq, cycleEval_of_append B hkq]
    exact trace_cycleEval_eq_of_coeff_eq hAB s _
  rw [LinearMap.comp_apply, hpair]
  exact congrArg (· (arcEval B s k τ)) hg

private theorem trace_transport_sandwich {d D_A D_B : Fin n → ℕ}
    {A : VaryingChainTensor d D_A} {B : VaryingChainTensor d D_B}
    {L : ℕ} (hA : IsWindowInjective A L) (hAB : ∀ σ, coeff A σ = coeff B σ)
    {r : Fin n} {j q : ℕ} (hq : L + j + q = n)
    {Λ : Matrix (Fin (D_A (shiftSite r j))) (Fin (D_A (shiftSite r (L + j)))) ℂ →ₗ[ℂ]
      Matrix (Fin (D_B (shiftSite r j))) (Fin (D_B (shiftSite r (L + j)))) ℂ}
    (hΛ : ∀ τ : ArcWord d (shiftSite r j) L,
      Λ (matReindex rfl (congrArg D_A (by rw [← shiftSite_add, Nat.add_comm]))
          (arcEval A (shiftSite r j) L τ)) =
        matReindex rfl (congrArg D_B (by rw [← shiftSite_add, Nat.add_comm]))
          (arcEval B (shiftSite r j) L τ))
    (M : Matrix (Fin (D_A (shiftSite r j))) (Fin (D_A (shiftSite r (L + j)))) ℂ)
    (pre : ArcWord d r j) (post : ArcWord d (shiftSite r (L + j)) q) :
    Matrix.trace (arcEval B r j pre * Λ M *
        matReindex rfl (congrArg D_B (by rw [← shiftSite_add, hq, shiftSite_n]))
          (arcEval B (shiftSite r (L + j)) q post)) =
      Matrix.trace (arcEval A r j pre * M *
        matReindex rfl (congrArg D_A (by rw [← shiftSite_add, hq, shiftSite_n]))
          (arcEval A (shiftSite r (L + j)) q post)) := by
  classical
  have hcm : shiftSite (shiftSite r j) L = shiftSite r (L + j) := by
    rw [← shiftSite_add, Nat.add_comm]
  have hsr : shiftSite (shiftSite r (L + j)) q = r := by rw [← shiftSite_add, hq, shiftSite_n]
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := ℂ)).mp
    (((matReindex_span_top rfl (congrArg D_A hcm) _).mpr (hA (shiftSite r j))) ▸ Submodule.mem_top :
      M ∈ _)
  have hΛM : Λ M = c.sum fun τ a => a • matReindex rfl (congrArg D_B hcm)
      (arcEval B (shiftSite r j) L τ) := by
    rw [← hc, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [map_smul, hΛ τ]
  have decomp : ∀ {D : Fin n → ℕ} (T : VaryingChainTensor d D)
      (N : Matrix (Fin (D (shiftSite r j))) (Fin (D (shiftSite r (L + j)))) ℂ),
      N = (c.sum fun τ a => a • matReindex rfl (congrArg D hcm) (arcEval T (shiftSite r j) L τ)) →
      Matrix.trace (arcEval T r j pre * N *
          matReindex rfl (congrArg D hsr) (arcEval T (shiftSite r (L + j)) q post)) =
        c.sum fun τ a => a * Matrix.trace (cycleEval T r (arcWordCast (show j + L + q = n by omega)
          (arcWordAppend (arcWordAppend pre τ) (arcWordRebase (by rw [Nat.add_comm]) post)))) := by
    intro D T N hN
    rw [hN, Finsupp.sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
    have hs1 : shiftSite r (L + j) = shiftSite r (j + L) := by rw [Nat.add_comm]
    have hsq : shiftSite (shiftSite r (j + L)) q = r := by
      rw [← shiftSite_add, show j + L + q = n by omega, shiftSite_n]
    have hpreτ : arcEval T r j pre * matReindex rfl (congrArg D hcm) (arcEval T (shiftSite r j) L τ)
        = matReindex rfl (congrArg D hs1.symm) (arcEval T r (j + L) (arcWordAppend pre τ)) := by
      rw [matReindex_mul_right, ← arcEval_append T r pre τ, matReindex_trans]
    have hpost : matReindex rfl (congrArg D hsr) (arcEval T (shiftSite r (L + j)) q post) =
        matReindex (congrArg D hs1.symm) (congrArg D hsq)
          (arcEval T (shiftSite r (j + L)) q (arcWordRebase hs1 post)) := by
      rw [arcEval_rebase T hs1 q post, matReindex_trans]
    rw [hpreτ, hpost, matReindex_mul_mid, matReindex_trans,
      cycleEval_of_append T (show j + L + q = n by omega)]
  rw [decomp B (Λ M) hΛM, decomp A M hc.symm]
  exact Finset.sum_congr rfl fun τ _ => by dsimp only; rw [trace_cycleEval_eq_of_coeff_eq hAB r]

/-! ### Virtual insertions and bond-insertion algebra isomorphism -/

private def insertedArc {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (r : Fin n)
    {L j : ℕ} (hj : j ≤ L)
    (X : Matrix (Fin (D (shiftSite r L))) (Fin (D (shiftSite r L))) ℂ)
    (w : ArcWord d (shiftSite r j) L) :
    Matrix (Fin (D (shiftSite r j))) (Fin (D (shiftSite r (L + j)))) ℂ :=
  let w' : ArcWord d (shiftSite r j) ((L - j) + j) := arcWordCast (by omega) w
  matReindex rfl (congrArg D (by rw [← shiftSite_add]; congr 1; omega))
      (arcEval A (shiftSite r j) (L - j) (arcWordTake w')) * X *
    matReindex (congrArg D (by rw [← shiftSite_add]; congr 1; omega))
      (congrArg D (by rw [← shiftSite_add, ← shiftSite_add]; congr 1; omega))
      (arcEval A (shiftSite (shiftSite r j) (L - j)) j (arcWordDrop w'))

omit [NeZero n] in
private theorem insertedArc_zero {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (r : Fin n)
    (L : ℕ) (X : Matrix (Fin (D (shiftSite r L))) (Fin (D (shiftSite r L))) ℂ)
    (a : ArcWord d r L) : insertedArc A r (Nat.zero_le L) X a = arcEval A r L a * X := by
  unfold insertedArc; dsimp only
  have htake : arcWordTake (m₁ := L - 0) (m₂ := 0) (arcWordCast (by omega) a) = a :=
    funext fun j => Fin.ext (arcWord_val_congr' a rfl)
  rw [htake, arcEval_zero, matReindex_one_eq, Matrix.mul_one, matReindex_refl]; rfl

omit [NeZero n] in
private theorem insertedArc_self {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (r : Fin n)
    (L : ℕ) (X : Matrix (Fin (D (shiftSite r L))) (Fin (D (shiftSite r L))) ℂ)
    (b : ArcWord d (shiftSite r L) L) :
    insertedArc A r le_rfl X b =
      X * matReindex rfl (congrArg D (shiftSite_add r L L).symm)
        (arcEval A (shiftSite r L) L b) := by
  unfold insertedArc; dsimp only
  have hdrop : arcWordDrop (m₁ := L - L) (m₂ := L) (arcWordCast (by omega) b) =
      arcWordRebase (by rw [Nat.sub_self, shiftSite_zero]) b := funext fun j => Fin.ext (by
    simp only [arcWordDrop, arcWordRebase, arcWordCast, Fin.val_cast]
    exact arcWord_val_congr' b (by simp))
  have h0 : L - L = 0 := Nat.sub_self L
  let w0 := arcWordTake (m₁ := L - L) (m₂ := L) (arcWordCast (by omega) b)
  have hL0 : matReindex rfl (congrArg D (by rw [← shiftSite_add]; congr 1; omega))
      (arcEval A (shiftSite r L) (L - L) w0) =
      (1 : Matrix (Fin (D (shiftSite r L))) (Fin (D (shiftSite r L))) ℂ) := by
    have hcast : arcEval A (shiftSite r L) (L - L) w0 =
        matReindex rfl (congrArg (fun m => D (shiftSite (shiftSite r L) m)) h0.symm)
          (arcEval A (shiftSite r L) 0 (arcWordCast h0 w0)) := by
      rw [← arcEval_cast A (shiftSite r L) h0.symm]; congr 1
    rw [hcast, arcEval_zero, matReindex_trans, matReindex_refl]
  rw [hL0, Matrix.one_mul, hdrop, arcEval_rebase, matReindex_trans]

omit [NeZero n] in
private theorem insertedArc_step {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (r : Fin n)
    {L j : ℕ} (hj : j < L)
    (X : Matrix (Fin (D (shiftSite r L))) (Fin (D (shiftSite r L))) ℂ)
    (u : ArcWord d (shiftSite r j) (L + 1)) :
    insertedArc A r (Nat.le_of_lt hj) X (arcWordInit u) *
        A (shiftSite r (L + j)) (Fin.cast (congrArg d (by
          rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L))) =
      A (shiftSite r j) (u 0) * insertedArc A r hj X (arcWordTail u) := by
  let u' : ArcWord d (shiftSite r j) ((L - j) + (j + 1)) := arcWordCast (by omega) u
  have hs_mid : shiftSite (shiftSite r j) (L - j) = shiftSite r L := by
    rw [← shiftSite_add]; congr 1; omega
  have hs_end : shiftSite (shiftSite (shiftSite r j) (L - j)) (j + 1) =
      shiftSite r (L + (j + 1)) := by rw [← shiftSite_add, ← shiftSite_add]; congr 1; omega
  let tgt := matReindex rfl (congrArg D hs_mid) (arcEval A (shiftSite r j) (L - j) (arcWordTake u'))
    * X * matReindex (congrArg D hs_mid) (congrArg D hs_end)
      (arcEval A (shiftSite (shiftSite r j) (L - j)) (j + 1) (arcWordDrop u'))
  have hLHS : insertedArc A r (Nat.le_of_lt hj) X (arcWordInit u) *
      A (shiftSite r (L + j)) (Fin.cast (congrArg d (by
        rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L))) = tgt := by
    unfold insertedArc tgt; dsimp only; rw [Matrix.mul_assoc]
    have htake : arcWordTake (m₁ := L - j) (m₂ := j) (arcWordCast (by omega) (arcWordInit u)) =
        arcWordTake u' := funext fun i => Fin.ext (arcWord_val_congr' u rfl)
    rw [htake]; congr 1
    have hsj : shiftSite (shiftSite (shiftSite r j) (L - j)) j = shiftSite r (L + j) := by
      rw [← shiftSite_add, ← shiftSite_add]; congr 1; omega
    have hdrop_init : arcWordInit (arcWordDrop u') =
        arcWordDrop (m₁ := L - j) (m₂ := j) (arcWordCast (by omega) (arcWordInit u)) :=
      funext fun i => Fin.ext (by
        simp only [arcWordInit, arcWordDrop, u', arcWordCast, Fin.val_cast]
        exact arcWord_val_congr' u rfl)
    have hdrop_last : Fin.cast (congrArg d hsj.symm)
        (Fin.cast (congrArg d (by rw [Fin.val_last, ← shiftSite_add, Nat.add_comm]))
          (u (Fin.last L))) = (arcWordDrop u') (Fin.last j) := by
      apply Fin.ext; simp only [arcWordDrop, u', arcWordCast, Fin.val_cast]
      exact arcWord_val_congr' u (by simp; omega)
    have hA_last : A (shiftSite r (L + j)) (Fin.cast (congrArg d (by
        rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L))) =
        matReindex (congrArg D hsj) (congrArg D hs_end)
          (A (shiftSite (shiftSite (shiftSite r j) (L - j)) j)
            ((arcWordDrop u') (Fin.last j))) := by
      rw [← hdrop_last]
      have : ∀ {s₁ s₂ : Fin n} (hs : s₁ = s₂) (i : Fin (d s₂)),
          A s₂ i = matReindex (congrArg D hs)
            (congrArg (fun t => D (finRotate n t)) hs)
            (A s₁ (Fin.cast (congrArg d hs.symm) i)) := by rintro s₁ _ rfl i; simp [matReindex]
      exact this hsj _
    rw [hA_last, matReindex_mul, ← hdrop_init, ← arcEval_succ']
  have hRHS : A (shiftSite r j) (u 0) * insertedArc A r hj X (arcWordTail u) = tgt := by
    unfold insertedArc tgt; dsimp only; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hsub : L - j = (L - (j + 1)) + 1 := by omega
    let u0 : Fin (d (shiftSite r j)) := u 0
    let wtail := arcWordTake (m₁ := L - (j + 1)) (m₂ := j + 1)
      (arcWordCast (by omega) (arcWordTail u))
    have htake_u : arcEval A (shiftSite r j) (L - j) (arcWordTake u') =
        matReindex rfl (congrArg D (by rw [← shiftSite_add, ← shiftSite_add]; congr 1; omega))
          (A (shiftSite r j) u0 * arcEval A (shiftSite r (j + 1)) (L - (j + 1)) wtail) := by
      have hcast : arcWordTake u' = arcWordCast hsub.symm (arcWordCons u0 wtail) := by
        funext ⟨k, hk⟩; cases k with
        | zero =>
            apply Fin.ext; simp only [arcWordTake, u', arcWordCast, arcWordCons, u0]
            exact arcWord_val_congr' u rfl
        | succ k =>
            apply Fin.ext
            simp only [arcWordTake, u', arcWordCast, arcWordCons, wtail, arcWordTail, Fin.val_cast]
            exact arcWord_val_congr' u rfl
      rw [hcast, arcEval_cast, ← arcEval_cons A (shiftSite r j) u0 wtail, matReindex_trans]
    have hdrop_u : matReindex (congrArg D (by rw [← shiftSite_add]; congr 1; omega))
        (congrArg D (by rw [← shiftSite_add, ← shiftSite_add]; congr 1; omega))
        (arcEval A (shiftSite (shiftSite r (j + 1)) (L - (j + 1))) (j + 1)
          (arcWordDrop (m₁ := L - (j + 1)) (m₂ := j + 1)
            (arcWordCast (by omega) (arcWordTail u)))) =
        matReindex (congrArg D hs_mid) (congrArg D hs_end)
          (arcEval A (shiftSite (shiftSite r j) (L - j)) (j + 1) (arcWordDrop u')) := by
      have hs_eq : shiftSite (shiftSite r j) (L - j) =
          shiftSite (shiftSite r (j + 1)) (L - (j + 1)) := by
        rw [← shiftSite_add, ← shiftSite_add]; congr 1; omega
      have hdw : arcWordDrop (m₁ := L - (j + 1)) (m₂ := j + 1)
          (arcWordCast (by omega) (arcWordTail u)) = arcWordRebase hs_eq (arcWordDrop u') :=
        funext fun i => Fin.ext (by
          simp only [arcWordDrop, arcWordRebase, arcWordTail, u', arcWordCast, Fin.val_cast]
          exact arcWord_val_congr' u (by simp; omega))
      rw [hdw, arcEval_rebase, matReindex_trans]
    rw [htake_u, matReindex_trans, ← matReindex_mul_right, hdrop_u]
  rw [hLHS, hRHS]

private theorem exists_insertion_image {d D_A D_B : Fin n → ℕ}
    {A : VaryingChainTensor d D_A} {B : VaryingChainTensor d D_B}
    {L : ℕ} (hL : 0 < L) (hn : 2 * L + 1 ≤ n)
    (hDB : ∀ k, 0 < D_B k) (hA : IsWindowInjective A L) (hB : IsWindowInjective B L)
    (hAB : ∀ σ, coeff A σ = coeff B σ) (r : Fin n)
    {Λ : (j : ℕ) → Matrix (Fin (D_A (shiftSite r j))) (Fin (D_A (shiftSite r (L + j)))) ℂ →ₗ[ℂ]
      Matrix (Fin (D_B (shiftSite r j))) (Fin (D_B (shiftSite r (L + j)))) ℂ}
    (hΛ : ∀ (j : ℕ) (τ : ArcWord d (shiftSite r j) L),
      Λ j (matReindex rfl (congrArg D_A (by rw [← shiftSite_add, Nat.add_comm]))
          (arcEval A (shiftSite r j) L τ)) =
        matReindex rfl (congrArg D_B (by rw [← shiftSite_add, Nat.add_comm]))
          (arcEval B (shiftSite r j) L τ))
    (X : Matrix (Fin (D_A (shiftSite r L))) (Fin (D_A (shiftSite r L))) ℂ) :
    ∃ Y : Matrix (Fin (D_B (shiftSite r L))) (Fin (D_B (shiftSite r L))) ℂ,
      (∀ a : ArcWord d r L, Λ 0 (arcEval A r L a * X) = arcEval B r L a * Y) ∧
        (∀ b : ArcWord d (shiftSite r L) L,
          Λ L (X * matReindex rfl (congrArg D_A (shiftSite_add r L L).symm)
              (arcEval A (shiftSite r L) L b)) =
            Y * matReindex rfl (congrArg D_B (shiftSite_add r L L).symm)
              (arcEval B (shiftSite r L) L b)) := by
  let C : (k : ℕ) → ArcWord d (shiftSite r k) L →
      Matrix (Fin (D_B (shiftSite r k))) (Fin (D_B (shiftSite r (L + k)))) ℂ :=
    fun k w => if hk : k ≤ L then Λ k (insertedArc A r hk X w) else 0
  have hstate : ∀ j, j < L → ∀ {q : ℕ} (hq : L + (j + 1) + q = n),
      ∀ (pre : ArcWord d r j) (u : ArcWord d (shiftSite r j) (L + 1))
        (post : ArcWord d (shiftSite r (L + (j + 1))) q),
      Matrix.trace (arcEval B r j pre *
          (C j (arcWordInit u) * B (shiftSite r (L + j)) (Fin.cast (congrArg d (by
            rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L)))) *
          matReindex rfl (congrArg D_B (by rw [← shiftSite_add, hq, shiftSite_n]))
            (arcEval B (shiftSite r (L + (j + 1))) q post)) =
        Matrix.trace (arcEval B r j pre * (B (shiftSite r j) (u 0) * C (j + 1) (arcWordTail u)) *
          matReindex rfl (congrArg D_B (by rw [← shiftSite_add, hq, shiftSite_n]))
            (arcEval B (shiftSite r (L + (j + 1))) q post)) := by
    intro j hj q hq pre u post
    let uL : Fin (d (shiftSite r (L + j))) :=
      Fin.cast (congrArg d (by rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L))
    let post' : ArcWord d (shiftSite r (L + j)) (q + 1) := arcWordCons uL post
    have hs1 : shiftSite (shiftSite r (L + (j + 1))) q = r := by
      rw [← shiftSite_add, hq, shiftSite_n]
    have hs2 : shiftSite (shiftSite r (L + j)) (q + 1) = r := by
      rw [← shiftSite_add, show L + j + (q + 1) = n by omega, shiftSite_n]
    let pM : ∀ {D : Fin n → ℕ}, VaryingChainTensor d D →
        Matrix (Fin (D (shiftSite r (L + (j + 1))))) (Fin (D r)) ℂ := fun T =>
      matReindex rfl (congrArg _ hs1) (arcEval T (shiftSite r (L + (j + 1))) q post)
    have hassoc : ∀ {D : Fin n → ℕ} (T : VaryingChainTensor d D)
        (M : Matrix (Fin (D (shiftSite r j))) (Fin (D (shiftSite r (L + j)))) ℂ),
        arcEval T r j pre * (M * T (shiftSite r (L + j)) uL) * pM T = arcEval T r j pre * M *
          matReindex rfl (congrArg D hs2) (arcEval T (shiftSite r (L + j)) (q + 1) post') :=
      fun {D} T M => by
        have hcp : T (shiftSite r (L + j)) uL * pM T =
            matReindex rfl (congrArg D hs2) (arcEval T (shiftSite r (L + j)) (q + 1) post') := by
          change T (shiftSite r (L + j)) uL * matReindex rfl _
            (arcEval T (finRotate n (shiftSite r (L + j))) q post) = _
          rw [matReindex_mul_right, ← arcEval_cons T (shiftSite r (L + j)) uL post,
            matReindex_trans]
        rw [← hcp]; simp only [Matrix.mul_assoc]
    have hleft : Matrix.trace (arcEval B r j pre *
          (C j (arcWordInit u) * B (shiftSite r (L + j)) uL) * pM B) =
        Matrix.trace (arcEval A r j pre *
          (insertedArc A r (Nat.le_of_lt hj) X (arcWordInit u) * A (shiftSite r (L + j)) uL) *
          pM A) := by
      rw [show C j (arcWordInit u) = Λ j (insertedArc A r (Nat.le_of_lt hj) X (arcWordInit u))
        from dite_eq_left (Nat.le_of_lt hj), hassoc B, hassoc A]
      exact trace_transport_sandwich hA hAB (show L + j + (q + 1) = n by omega) (hΛ j) _ pre post'
    have hright : Matrix.trace (arcEval B r j pre *
          (B (shiftSite r j) (u 0) * C (j + 1) (arcWordTail u)) * pM B) =
        Matrix.trace (arcEval A r j pre *
          (A (shiftSite r j) (u 0) * insertedArc A r hj X (arcWordTail u)) * pM A) := by
      rw [show C (j + 1) (arcWordTail u) = Λ (j + 1) (insertedArc A r hj X (arcWordTail u))
        from dite_eq_left hj, ← Matrix.mul_assoc (arcEval B r j pre), ← arcEval_snoc B r pre (u 0),
        trace_transport_sandwich hA hAB hq (hΛ (j + 1)) _ (arcWordSnoc pre (u 0)) post,
        arcEval_snoc A r pre (u 0), Matrix.mul_assoc (arcEval A r j pre)]
    exact hleft.trans ((congrArg (fun M => Matrix.trace (arcEval A r j pre * M * pM A))
      (insertedArc_step A r hj X u)).trans hright.symm)
  obtain ⟨Y, hY0, hYL⟩ := overlapWindow_exists_bondOperator hL hn hDB hB r C hstate
  refine ⟨Y, fun a => ?_, fun b => ?_⟩
  · simpa only [C, dite_eq_left (Nat.zero_le L), insertedArc_zero] using hY0 a
  · simpa only [C, dite_eq_left (le_refl L), insertedArc_self] using hYL b

private theorem exists_insertionAlgHom {d D_A D_B : Fin n → ℕ} {L : ℕ}
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n)
    (hDB : ∀ k, 0 < D_B k) (A : VaryingChainTensor d D_A) (B : VaryingChainTensor d D_B)
    (hA : IsWindowInjective A L) (hB : IsWindowInjective B L)
    (hAB : ∀ σ, coeff A σ = coeff B σ) (r : Fin n) :
    ∃ Φ : Matrix (Fin (D_A (shiftSite r L))) (Fin (D_A (shiftSite r L))) ℂ →ₐ[ℂ]
        Matrix (Fin (D_B (shiftSite r L))) (Fin (D_B (shiftSite r L))) ℂ,
      ∀ (X : Matrix (Fin (D_A (shiftSite r L))) (Fin (D_A (shiftSite r L))) ℂ)
        (w : ArcWord d (shiftSite r L) n),
        Matrix.trace (X * cycleEval A (shiftSite r L) w) =
          Matrix.trace (Φ X * cycleEval B (shiftSite r L) w) := by
  classical
  have hch : ∀ j : ℕ, ∃ Λj :
      Matrix (Fin (D_A (shiftSite r j))) (Fin (D_A (shiftSite r (L + j)))) ℂ →ₗ[ℂ]
        Matrix (Fin (D_B (shiftSite r j))) (Fin (D_B (shiftSite r (L + j)))) ℂ,
      ∀ τ : ArcWord d (shiftSite r j) L,
        Λj (matReindex rfl (congrArg D_A (by rw [← shiftSite_add, Nat.add_comm]))
            (arcEval A (shiftSite r j) L τ)) =
          matReindex rfl (congrArg D_B (by rw [← shiftSite_add, Nat.add_comm]))
            (arcEval B (shiftSite r j) L τ) := fun j => by
    obtain ⟨Λ₀, hΛ₀⟩ := exists_arcTransport (A := A) (B := B) (s := shiftSite r j)
      (k := L) (q := n - L) (by omega) (hB.arc_span hL hDB (by omega) _) hAB
    have hs : shiftSite (shiftSite r j) L = shiftSite r (L + j) := by
      rw [← shiftSite_add, Nat.add_comm]
    refine ⟨(matReindex rfl (congrArg D_B hs)).toLinearMap ∘ₗ Λ₀ ∘ₗ
      (matReindex rfl (congrArg D_A hs)).symm.toLinearMap, fun τ => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, hΛ₀]⟩
  choose Λ hΛ using hch
  have hΛ0 : ∀ a : ArcWord d r L, Λ 0 (arcEval A r L a) = arcEval B r L a := fun a => by
    simpa [matReindex] using hΛ 0 a
  choose φ hφ1 _ using exists_insertion_image hL hn hDB hA hB hAB r hΛ
  have hΛr : ∀ (X : Matrix (Fin (D_A (shiftSite r L))) (Fin (D_A (shiftSite r L))) ℂ)
      (M : Matrix (Fin (D_A r)) (Fin (D_A (shiftSite r L))) ℂ), Λ 0 (M * X) = Λ 0 M * φ X := by
    intro X M
    let f : Matrix (Fin (D_A r)) (Fin (D_A (shiftSite r L))) ℂ →ₗ[ℂ]
        Matrix (Fin (D_B r)) (Fin (D_B (shiftSite r L))) ℂ :=
      { toFun := fun N => Λ 0 (N * X), map_add' := fun N₁ N₂ => by rw [Matrix.add_mul, map_add],
        map_smul' := fun c N => by rw [Matrix.smul_mul, map_smul]; rfl }
    let g : Matrix (Fin (D_A r)) (Fin (D_A (shiftSite r L))) ℂ →ₗ[ℂ]
        Matrix (Fin (D_B r)) (Fin (D_B (shiftSite r L))) ℂ :=
      { toFun := fun N => Λ 0 N * φ X, map_add' := fun N₁ N₂ => by rw [map_add, Matrix.add_mul],
        map_smul' := fun c N => by rw [map_smul, Matrix.smul_mul]; rfl }
    have hfg : f = g := LinearMap.ext_on_range (v := arcEval A r L) (hA r) fun a => by
      change Λ 0 (arcEval A r L a * X) = Λ 0 (arcEval A r L a) * φ X; rw [hφ1 X a, hΛ0 a]
    exact congrArg (· M) hfg
  have hφ_add : ∀ X Y, φ (X + Y) = φ X + φ Y := fun X Y =>
    eq_of_span_mul_left_rect (hDB r) (hB r) fun a => by
      rw [Matrix.mul_add, ← hφ1 X a, ← hφ1 Y a, ← map_add, ← Matrix.mul_add, ← hφ1 (X + Y) a]
  have hφ_smul : ∀ (c : ℂ) X, φ (c • X) = c • φ X := fun c X =>
    eq_of_span_mul_left_rect (hDB r) (hB r) fun a => by
      rw [Matrix.mul_smul, ← hφ1 X a, ← map_smul, ← Matrix.mul_smul, ← hφ1 (c • X) a]
  have hφ_one : φ 1 = 1 := eq_of_span_mul_left_rect (hDB r) (hB r) fun a => by
    rw [Matrix.mul_one, ← hφ1 1 a, Matrix.mul_one, hΛ0 a]
  let Φ : Matrix (Fin (D_A (shiftSite r L))) (Fin (D_A (shiftSite r L))) ℂ →ₐ[ℂ]
      Matrix (Fin (D_B (shiftSite r L))) (Fin (D_B (shiftSite r L))) ℂ :=
    { toFun := φ, map_one' := hφ_one,
      map_mul' := fun X Y => eq_of_span_mul_left_rect (hDB r) (hB r) fun a =>
        (by rw [← hφ1 (X * Y) a, ← Matrix.mul_assoc, hΛr Y _, hφ1 X a, Matrix.mul_assoc]),
      map_zero' := (by simpa using hφ_smul 0 0), map_add' := hφ_add,
      commutes' := fun c => (by simp [Algebra.algebraMap_eq_smul_one, hφ_smul, hφ_one]) }
  refine ⟨Φ, fun X w => ?_⟩
  let w' : ArcWord d (shiftSite r L) ((n - L) + L) := arcWordCast (by omega) w
  have hs_nL : shiftSite (shiftSite r L) (n - L) = r := by
    rw [← shiftSite_add, show L + (n - L) = n by omega, shiftSite_n]
  let a : ArcWord d r L := arcWordRebase hs_nL (arcWordDrop w')
  have hsand := trace_transport_sandwich hA hAB (r := r) (j := 0) (q := n - L) (by omega)
    (hΛ 0) (arcEval A r L a * X) (fun j => Fin.elim0 j) (arcWordTake w')
  rw [arcEval_zero, arcEval_zero, Matrix.one_mul, Matrix.one_mul, hφ1 X a] at hsand
  have hcycle : ∀ {D : Fin n → ℕ} (T : VaryingChainTensor d D)
      (Y : Matrix (Fin (D (shiftSite r L))) (Fin (D (shiftSite r L))) ℂ),
      Matrix.trace (Y * cycleEval T (shiftSite r L) w) =
        Matrix.trace (arcEval T r L a * Y * matReindex rfl (congrArg D hs_nL)
          (arcEval T (shiftSite r L) (n - L) (arcWordTake w'))) := fun {D} T Y => by
    rw [Matrix.trace_mul_comm (arcEval T r L a * Y), ← Matrix.mul_assoc _ (arcEval T r L a),
      Matrix.trace_mul_comm _ Y, ← cycleEval_of_split T (show n - L + L = n by omega) w,
      arcEval_rebase T hs_nL L, matReindex_mul, matReindex_mul_right]
  rw [hcycle A X, hcycle B]; exact hsand.symm

/-- **Bond-insertion algebra isomorphism at every bond `k : Fin n`** (arXiv:1804.04964,
Section `normal_alt`, Lemma 5, lines 2045--2255 of `Papers/1804.04964/paper_normal.tex`). -/
theorem exists_insertionAlgEquiv {d D_A D_B : Fin n → ℕ} {L : ℕ}
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n)
    (hDA : ∀ k, 0 < D_A k) (hDB : ∀ k, 0 < D_B k)
    {A : VaryingChainTensor d D_A} {B : VaryingChainTensor d D_B}
    (hA : IsWindowInjective A L) (hB : IsWindowInjective B L)
    (hAB : ∀ σ, coeff A σ = coeff B σ) (k : Fin n) :
    ∃ φ : Matrix (Fin (D_A k)) (Fin (D_A k)) ℂ ≃ₐ[ℂ] Matrix (Fin (D_B k)) (Fin (D_B k)) ℂ,
      ∀ (X : Matrix (Fin (D_A k)) (Fin (D_A k)) ℂ) (w : ArcWord d k n),
        Matrix.trace (X * cycleEval A k w) = Matrix.trace (φ X * cycleEval B k w) := by
  let r : Fin n := shiftSite k (n - L)
  have hrk : shiftSite r L = k := by
    rw [← shiftSite_add, show n - L + L = n by omega, shiftSite_n]
  obtain ⟨Φ₀, hΦ₀⟩ := exists_insertionAlgHom hL hn hDB A B hA hB hAB r
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_insertionAlgHom hL hn hDA B A hB hA (fun σ => (hAB σ).symm) r
  let eA := Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congrArg D_A hrk))
  let eB := Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congrArg D_B hrk))
  let Φ := (eB.toAlgHom.comp Φ₀).comp eA.symm.toAlgHom
  let Ψ := (eA.toAlgHom.comp Ψ₀).comp eB.symm.toAlgHom
  have htr_re : ∀ {D : Fin n → ℕ} (T : VaryingChainTensor d D)
      (X : Matrix (Fin (D k)) (Fin (D k)) ℂ) (w : ArcWord d k n),
      Matrix.trace (X * cycleEval T k w) =
        Matrix.trace ((Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congrArg D hrk))).symm X *
          cycleEval T (shiftSite r L) (arcWordRebase hrk.symm w)) := fun {D} T X w => by
    have hce : cycleEval T (shiftSite r L) (arcWordRebase hrk.symm w) =
        (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congrArg D hrk))).symm (cycleEval T k w) := by
      have : ∀ {p q : ℕ} (h : p = q) (M : Matrix (Fin q) (Fin q) ℂ),
          matReindex h.symm h.symm M = (Matrix.reindexAlgEquiv ℂ ℂ (finCongr h)).symm M := by
        rintro p _ rfl M; rfl
      rw [cycleEval, cycleEval, arcEval_rebase T hrk.symm n w, ← this (congrArg D hrk),
        matReindex_trans, matReindex_trans]
    rw [hce, ← map_mul]
    exact (Matrix.trace_reindex (finCongr (congrArg D hrk)).symm _).symm
  have hΦ : ∀ X (w : ArcWord d k n),
      Matrix.trace (X * cycleEval A k w) = Matrix.trace (Φ X * cycleEval B k w) := fun X w => by
    rw [htr_re A X w, htr_re B (Φ X) w]
    exact (hΦ₀ (eA.symm X) _).trans (by
      change Matrix.trace (Φ₀ (eA.symm X) * _) = Matrix.trace (eB.symm (eB (Φ₀ (eA.symm X))) * _)
      rw [AlgEquiv.symm_apply_apply])
  have hΨ : ∀ Y (w : ArcWord d k n),
      Matrix.trace (Y * cycleEval B k w) = Matrix.trace (Ψ Y * cycleEval A k w) := fun Y w => by
    rw [htr_re B Y w, htr_re A (Ψ Y) w]
    exact (hΨ₀ (eB.symm Y) _).trans (by
      change Matrix.trace (Ψ₀ (eB.symm Y) * _) = Matrix.trace (eA.symm (eA (Ψ₀ (eB.symm Y))) * _)
      rw [AlgEquiv.symm_apply_apply])
  refine ⟨AlgEquiv.ofAlgHom Φ Ψ (AlgHom.ext fun Y =>
      eq_of_trace_pairing_span_rect (hB.cycleEval_span hL (by omega) hDB k) fun w => by
        rw [AlgHom.comp_apply, AlgHom.id_apply, ← hΦ (Ψ Y) w, ← hΨ Y w])
    (AlgHom.ext fun X =>
      eq_of_trace_pairing_span_rect (hA.cycleEval_span hL (by omega) hDA k) fun w => by
        rw [AlgHom.comp_apply, AlgHom.id_apply, ← hΨ (Φ X) w, ← hΦ X w]), hΦ⟩

/-- **Uniqueness of the bond-insertion homomorphism** (arXiv:1804.04964, Lemma 5,
lines 1940--1960 and 2211--2255): the full-cycle trace identity determines `Φ` uniquely. -/
theorem insertionHom_unique {d D_A D_B : Fin n → ℕ} {L : ℕ}
    (hL : 0 < L) (hn : L ≤ n) (hDB : ∀ k, 0 < D_B k)
    {A : VaryingChainTensor d D_A} {B : VaryingChainTensor d D_B}
    (hB : IsWindowInjective B L) (k : Fin n)
    {Φ₁ Φ₂ : Matrix (Fin (D_A k)) (Fin (D_A k)) ℂ →ₐ[ℂ] Matrix (Fin (D_B k)) (Fin (D_B k)) ℂ}
    (h₁ : ∀ X (w : ArcWord d k n),
      Matrix.trace (X * cycleEval A k w) = Matrix.trace (Φ₁ X * cycleEval B k w))
    (h₂ : ∀ X (w : ArcWord d k n),
      Matrix.trace (X * cycleEval A k w) = Matrix.trace (Φ₂ X * cycleEval B k w)) :
    Φ₁ = Φ₂ :=
  AlgHom.ext fun X =>
    eq_of_trace_pairing_span_rect (hB.cycleEval_span hL hn hDB k) fun w =>
      (h₁ X w).symm.trans (h₂ X w)

/-- **Unconditional automatic bond-dimension equality at `n ≥ 2L + 1`** (arXiv:1804.04964,
Section `normal_alt`, Lemma 5 and Section 3, lines 582--584). -/
theorem bondDim_eq_of_sameState {d D_A D_B : Fin n → ℕ} {L : ℕ}
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n)
    (hDA : ∀ k, 0 < D_A k) (hDB : ∀ k, 0 < D_B k)
    {A : VaryingChainTensor d D_A} {B : VaryingChainTensor d D_B}
    (hA : IsWindowInjective A L) (hB : IsWindowInjective B L)
    (hAB : ∀ σ, coeff A σ = coeff B σ) (k : Fin n) : D_A k = D_B k := by
  obtain ⟨φ, _⟩ := exists_insertionAlgEquiv hL hn hDA hDB hA hB hAB k
  exact Matrix.matrixAlgEquiv_fin_eq φ

/-! ### Reindexing, per-bond conjugation, window covariance, and scalar absorption -/

/-- Reindex a varying-dimension chain along a bond-dimension equality `hD : ∀ k, D₁ k = D₂ k`. -/
def reindexBondDim {d D₁ D₂ : Fin n → ℕ} (hD : ∀ k, D₁ k = D₂ k)
    (B : VaryingChainTensor d D₂) : VaryingChainTensor d D₁ :=
  fun k i => matReindex (hD k).symm (hD (finRotate n k)).symm (B k i)

omit [NeZero n] in
theorem arcEval_reindexBondDim {d D₁ D₂ : Fin n → ℕ} (hD : ∀ k, D₁ k = D₂ k)
    (B : VaryingChainTensor d D₂) (s : Fin n) (m : ℕ) (w : ArcWord d s m) :
    arcEval (reindexBondDim hD B) s m w =
      matReindex (hD s).symm (hD (shiftSite s m)).symm (arcEval B s m w) := by
  induction m with
  | zero => rw [arcEval_zero, arcEval_zero, matReindex_one_eq]
  | succ m ih => rw [arcEval_succ', arcEval_succ', ih, reindexBondDim, matReindex_mul]

omit [NeZero n] in
private theorem isWindowInjective_reindexBondDim {d D₁ D₂ : Fin n → ℕ} (hD : ∀ k, D₁ k = D₂ k)
    {B : VaryingChainTensor d D₂} {L : ℕ} (hB : IsWindowInjective B L) :
    IsWindowInjective (reindexBondDim hD B) L := fun s => by
  have hr : Set.range (arcEval (reindexBondDim hD B) s L) =
      Set.range fun w => matReindex (hD s).symm (hD (shiftSite s L)).symm (arcEval B s L w) := by
    congr 1; funext w; exact arcEval_reindexBondDim hD B s L w
  rw [hr]; exact (matReindex_span_top (hD s).symm (hD (shiftSite s L)).symm _).mpr (hB s)

private theorem coeff_reindexBondDim {d D₁ D₂ : Fin n → ℕ} (hD : ∀ k, D₁ k = D₂ k)
    (B : VaryingChainTensor d D₂) (σ : (k : Fin n) → Fin (d k)) :
    coeff (reindexBondDim hD B) σ = coeff B σ := by
  rw [coeff, coeff, cycleEval, cycleEval, arcEval_reindexBondDim, matReindex_trans]
  have htr := trace_matReindex (hD 0).symm (cycleEval B 0 (arcWordOfConfig σ))
  rw [cycleEval, matReindex_trans] at htr; exact htr

private theorem exists_conjugation_of_sameBondDim {d D : Fin n → ℕ} {L : ℕ}
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n) (hD : ∀ k, 0 < D k)
    {A B : VaryingChainTensor d D} (hA : IsWindowInjective A L) (hB : IsWindowInjective B L)
    (hAB : ∀ σ, coeff A σ = coeff B σ) (k : Fin n) :
    ∃ Z : GL (Fin (D k)) ℂ, ∀ w : ArcWord d k n,
      cycleEval B k w = glMat Z * cycleEval A k w * glInv Z := by
  obtain ⟨φ, hpair⟩ := exists_insertionAlgEquiv hL hn hD hD hA hB hAB k
  obtain ⟨P, hP⟩ := Matrix.skolemNoether_matrix φ
  refine ⟨P, fun w => ?_⟩
  have hAw : cycleEval A k w = glInv P * cycleEval B k w * glMat P := by
    apply sub_eq_zero.mp; apply eq_zero_of_forall_trace_mul_right_rect; intro X
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm (cycleEval A k w) X, hpair X w,
      hP X, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.trace_mul_comm X, sub_self]
  rw [hAw]; simp only [← Matrix.mul_assoc, glMat_mul_glInv, Matrix.one_mul]
  rw [Matrix.mul_assoc, glMat_mul_glInv, Matrix.mul_one]

private theorem isUnit_of_mul_span_rect {ι : Type*} {a b : ℕ} (hb : 0 < b)
    {X : Matrix (Fin a) (Fin a) ℂ} {G : ι → Matrix (Fin a) (Fin b) ℂ}
    (hspan : Submodule.span ℂ (Set.range fun v => X * G v) = ⊤) : IsUnit X := by
  let L : Matrix (Fin a) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin a) (Fin b) ℂ :=
    { toFun := fun M => X * M, map_add' := Matrix.mul_add X, map_smul' := Matrix.mul_smul X }
  have hle : Submodule.span ℂ (Set.range fun v => X * G v) ≤ LinearMap.range L := by
    rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact ⟨G v, rfl⟩
  let k₀ : Fin b := ⟨0, hb⟩
  choose M hM using fun j : Fin a =>
    (hle (hspan ▸ Submodule.mem_top : Matrix.single j k₀ (1 : ℂ) ∈ _))
  let Y : Matrix (Fin a) (Fin a) ℂ := Matrix.of fun r j => M j r k₀
  refine IsUnit.of_mul_eq_one Y ?_; ext i j
  have hij := congrArg (fun N : Matrix (Fin a) (Fin b) ℂ => N i k₀) (hM j)
  simpa [L, Y, Matrix.mul_apply, Matrix.single, Matrix.one_apply, eq_comm] using hij

private theorem exists_window_covariance {d D : Fin n → ℕ} {A B : VaryingChainTensor d D}
    {L : ℕ} (hL : 0 < L) (hD : ∀ k, 0 < D k)
    (hA : IsWindowInjective A L) (hB : IsWindowInjective B L)
    {Z : (k : Fin n) → GL (Fin (D k)) ℂ}
    (hZ : ∀ (k : Fin n) (w : ArcWord d k n),
      cycleEval B k w = glMat (Z k) * cycleEval A k w * glInv (Z k))
    {m : ℕ} (hm : L ≤ m) (hmn : m + L ≤ n) (p : Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u : ArcWord d p m,
      arcEval B p m u = c • (glMat (Z p) * arcEval A p m u * glInv (Z (shiftSite p m))) := by
  classical
  let q := n - m; have hmq : m + q = n := by omega
  let p' := shiftSite p m
  have hs_end : shiftSite p' q = p := by rw [← shiftSite_add, hmq, shiftSite_n]
  have hinter : ∀ (u : ArcWord d p m) (v : ArcWord d p' q),
      (glInv (Z p) * arcEval B p m u) *
        (matReindex rfl (congrArg D hs_end) (arcEval B p' q v) * glMat (Z p)) =
      arcEval A p m u * matReindex rfl (congrArg D hs_end) (arcEval A p' q v) := fun u v => by
    have hword := hZ p (arcWordCast hmq (arcWordAppend u v))
    rw [← cycleEval_of_append A hmq, ← cycleEval_of_append B hmq] at hword
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (arcEval B p m u), ← Matrix.mul_assoc, hword]
    simp only [← Matrix.mul_assoc, glInv_mul_glMat, Matrix.one_mul]
    rw [Matrix.mul_assoc, glInv_mul_glMat, Matrix.mul_one]
  have hW₂ : Submodule.span ℂ (Set.range fun v : ArcWord d p' q =>
      matReindex rfl (congrArg D hs_end) (arcEval B p' q v) * glMat (Z p)) = ⊤ := by
    let e : Matrix (Fin (D p')) (Fin (D p)) ℂ ≃ₗ[ℂ] Matrix (Fin (D p')) (Fin (D p)) ℂ :=
      { toFun := fun M => M * glMat (Z p), invFun := fun M => M * glInv (Z p),
        map_add' := fun M₁ M₂ => Matrix.add_mul M₁ M₂ _,
        map_smul' := fun c M => Matrix.smul_mul c M _,
        left_inv := fun M => by
          dsimp only; rw [Matrix.mul_assoc, glMat_mul_glInv, Matrix.mul_one],
        right_inv := fun M => by
          dsimp only; rw [Matrix.mul_assoc, glInv_mul_glMat, Matrix.mul_one] }
    have hmap : (Submodule.span ℂ (Set.range fun v : ArcWord d p' q =>
        matReindex rfl (congrArg D hs_end) (arcEval B p' q v))).map e.toLinearMap =
        Submodule.span ℂ (Set.range fun v : ArcWord d p' q =>
          matReindex rfl (congrArg D hs_end) (arcEval B p' q v) * glMat (Z p)) := by
      rw [Submodule.map_span]; congr 1; ext M; simp [e]
    rw [← hmap]
    exact (Submodule.map_eq_top_iff (e := e)).2
      ((matReindex_span_top rfl (congrArg D hs_end) _).mpr (hB.arc_span hL hD (by omega) p'))
  obtain ⟨X, hX1, hX2⟩ := exists_bondOperator_of_intertwine_span_rect (hD p) (hD p)
    (hA.arc_span hL hD hm p) hW₂ _ _ hinter
  obtain ⟨Xu, rfl⟩ : IsUnit X := by
    refine isUnit_of_mul_span_rect (hD p) (G := fun v : ArcWord d p' q =>
      matReindex rfl (congrArg D hs_end) (arcEval B p' q v) * glMat (Z p)) ?_
    rw [show (fun v : ArcWord d p' q =>
        X * (matReindex rfl (congrArg D hs_end) (arcEval B p' q v) * glMat (Z p))) =
        fun v => matReindex rfl (congrArg D hs_end) (arcEval A p' q v) from
        funext fun v => (hX2 v).symm]
    exact (matReindex_span_top rfl (congrArg D hs_end) _).mpr (hA.arc_span hL hD (by omega) p')
  have hBu : ∀ u, arcEval B p m u = glMat (Z p) * (arcEval A p m u * glMat Xu) := fun u => by
    rw [← hX1 u, ← Matrix.mul_assoc, glMat_mul_glInv, Matrix.one_mul]
  have hBv : ∀ v, matReindex rfl (congrArg D hs_end) (arcEval B p' q v) =
      glInv Xu * matReindex rfl (congrArg D hs_end) (arcEval A p' q v) * glInv (Z p) := fun v => by
    rw [hX2 v]; simp only [← Matrix.mul_assoc, glInv_mul_glMat, Matrix.one_mul]
    rw [Matrix.mul_assoc, glMat_mul_glInv, Matrix.mul_one]
  have hconj_fam : ∀ w : ArcWord d p' n,
      glInv Xu * cycleEval A p' w * glMat Xu =
        glMat (Z p') * cycleEval A p' w * glInv (Z p') := fun w => by
    let w' : ArcWord d p' (q + m) := arcWordCast (by omega) w
    have hfold' : ∀ T : VaryingChainTensor d D,
        matReindex rfl (congrArg D hs_end) (arcEval T p' q (arcWordTake w')) *
          arcEval T p m (arcWordRebase hs_end (arcWordDrop w')) = cycleEval T p' w := fun T => by
      rw [← cycleEval_of_split T (show q + m = n by omega) w, arcEval_rebase T hs_end m,
        matReindex_mul, matReindex_mul_right]
    rw [← hZ p' w, ← hfold' B, ← hfold' A, hBv, hBu]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (glInv (Z p)), glInv_mul_glMat, Matrix.one_mul]
  have hcomm : ∀ M ∈ Set.range (cycleEval A p'),
      (glMat Xu * glMat (Z p')) * M = M * (glMat Xu * glMat (Z p')) := by
    rintro _ ⟨w, rfl⟩
    have h1 := congrArg (fun M => glMat Xu * M * glMat (Z p')) (hconj_fam w)
    have hL : glMat Xu * (glInv Xu * cycleEval A p' w * glMat Xu) * glMat (Z p') =
        cycleEval A p' w * (glMat Xu * glMat (Z p')) := by
      simp only [← Matrix.mul_assoc, glMat_mul_glInv, Matrix.one_mul]
    have hR : glMat Xu * (glMat (Z p') * cycleEval A p' w * glInv (Z p')) * glMat (Z p') =
        (glMat Xu * glMat (Z p')) * cycleEval A p' w := by
      simp only [Matrix.mul_assoc, glInv_mul_glMat, Matrix.mul_one]
    exact (hL.symm.trans (h1.trans hR)).symm
  obtain ⟨c, hc⟩ := Matrix.isScalar_of_commute_span_eq_top
    (glMat Xu * glMat (Z p')) (hA.cycleEval_span hL (by omega) hD p') hcomm
  have hXZ : glMat Xu * glMat (Z p') = c • 1 := by
    rw [hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hc0 : c ≠ 0 := by
    intro h0; have : Nonempty (Fin (D p')) := ⟨⟨0, hD p'⟩⟩
    apply (one_ne_zero : (1 : Matrix (Fin (D p')) (Fin (D p')) ℂ) ≠ 0)
    have hmul : glInv Xu * (glMat Xu * glMat (Z p')) * glInv (Z p') = 1 := by
      simp only [← Matrix.mul_assoc, glInv_mul_glMat, Matrix.one_mul, glMat_mul_glInv]
    rw [← hmul, hXZ, h0, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
  have hXval : glMat Xu = c • glInv (Z p') := by
    rw [← Matrix.mul_one (glMat Xu), ← glMat_mul_glInv (Z p'), ← Matrix.mul_assoc, hXZ,
      Matrix.smul_mul, Matrix.one_mul]
  exact ⟨c, hc0, fun u => by
    rw [hBu u, hXval, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc]⟩

omit [NeZero n] in
private theorem arcEval_eq_smul_conj_of_letter {d D : Fin n → ℕ}
    {A B : VaryingChainTensor d D} {Z : (k : Fin n) → GL (Fin (D k)) ℂ} {μ : Fin n → ℂ}
    (hrel : ∀ (k : Fin n) (i : Fin (d k)),
      B k i = μ k • (glMat (Z k) * A k i * glInv (Z (finRotate n k))))
    (s : Fin n) (m : ℕ) (w : ArcWord d s m) :
    arcEval B s m w = (∏ j ∈ Finset.range m, μ (shiftSite s j)) •
      (glMat (Z s) * arcEval A s m w * glInv (Z (shiftSite s m))) := by
  induction m with
  | zero =>
      rw [arcEval_zero, arcEval_zero, Finset.range_zero, Finset.prod_empty, one_smul,
        Matrix.mul_one, glMat_mul_glInv]
  | succ m ih =>
      rw [arcEval_succ', arcEval_succ', ih (arcWordInit w), hrel (shiftSite s m) (w (Fin.last m)),
        Finset.prod_range_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (glInv (Z (shiftSite s m))), glInv_mul_glMat, Matrix.one_mul]

private theorem exists_gaugeEquiv_of_sameBondDim {d D : Fin n → ℕ} {L : ℕ}
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n) (hD : ∀ k, 0 < D k)
    (A B : VaryingChainTensor d D)
    (hA : IsWindowInjective A L) (hB : IsWindowInjective B L)
    (hAB : ∀ σ, coeff A σ = coeff B σ) :
    ∃ Z : (k : Fin n) → GL (Fin (D k)) ℂ,
      ∀ (k : Fin n) (i : Fin (d k)),
        B k i = glMat (Z k) * A k i * glInv (Z (finRotate n k)) := by
  classical
  choose Z hZ using fun k => exists_conjugation_of_sameBondDim hL hn hD hA hB hAB k
  choose c₁ hc₁0 hc₁ using fun k =>
    exists_window_covariance hL hD hA hB hZ (m := L + 1) (by omega) (by omega) k
  choose c₂ hc₂0 hc₂ using fun k =>
    exists_window_covariance hL hD hA hB hZ (m := L) le_rfl (by omega) k
  let μ : Fin n → ℂ := fun k => c₁ k / c₂ (finRotate n k)
  have hμ0 : ∀ k, μ k ≠ 0 := fun k => div_ne_zero (hc₁0 k) (hc₂0 _)
  have hZcast : ∀ {s₁ s₂ : Fin n} (hs : s₁ = s₂),
      matReindex (congrArg D hs) (congrArg D hs) (glInv (Z s₁)) = glInv (Z s₂) := by
    rintro s₁ _ rfl; simp [matReindex]
  have hrel : ∀ (k : Fin n) (i : Fin (d k)),
      B k i = μ k • (glMat (Z k) * A k i * glInv (Z (finRotate n k))) := by
    intro k i
    let k' := finRotate n k
    have hstrip : c₂ k' • (B k i * glMat (Z k')) = c₁ k • (glMat (Z k) * A k i) := by
      apply eq_of_mul_span_right_rect (hD (shiftSite k' L)) (hA k')
      intro w
      have h1 := congrArg (matReindex rfl (congrArg D (shiftSite_succ' k L).symm))
        (hc₁ k (arcWordCons i w))
      rw [arcEval_cons, map_smul, hc₂ k' w] at h1
      have hZ_eq : matReindex rfl (congrArg D (shiftSite_succ' k L).symm)
          (glMat (Z k) * arcEval A k (L + 1) (arcWordCons i w) * glInv (Z (shiftSite k (L + 1)))) =
          glMat (Z k) * (A k i * arcEval A k' L w) * glInv (Z (shiftSite k' L)) := by
        rw [Matrix.mul_assoc, ← matReindex_mul_right,
          ← matReindex_mul rfl (congrArg D (shiftSite_succ' k L).symm)
            (congrArg D (shiftSite_succ' k L).symm),
          hZcast (shiftSite_succ' k L).symm, arcEval_cons, ← Matrix.mul_assoc]
      rw [hZ_eq] at h1
      have h2 := congrArg (fun M => M * glMat (Z (shiftSite k' L))) h1
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc, glInv_mul_glMat, Matrix.mul_one] at h2
      rw [Matrix.mul_assoc (glMat (Z k) * (A k i * arcEval A k' L w)), glInv_mul_glMat,
        Matrix.mul_one] at h2
      simpa only [Matrix.smul_mul, Matrix.mul_assoc] using h2
    have h4 : B k i * glMat (Z k') = μ k • (glMat (Z k) * A k i) := by
      have h5 := congrArg (fun M => (c₂ k')⁻¹ • M) hstrip
      rw [smul_smul, smul_smul, inv_mul_cancel₀ (hc₂0 k'), one_smul] at h5
      simpa [μ, k', div_eq_mul_inv, mul_comm] using h5
    rw [← Matrix.mul_one (B k i), ← glMat_mul_glInv (Z k'), ← Matrix.mul_assoc, h4, Matrix.smul_mul]
  have hne0 : ∃ w₀ : ArcWord d 0 n, cycleEval A 0 w₀ ≠ 0 := by
    by_contra hall; push Not at hall; have : Nonempty (Fin (D 0)) := ⟨⟨0, hD 0⟩⟩
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := ℂ)).mp
      ((hA.cycleEval_span hL (by omega) hD 0) ▸ Submodule.mem_top : (1 : Matrix _ _ ℂ) ∈ _)
    apply (one_ne_zero : (1 : Matrix (Fin (D 0)) (Fin (D 0)) ℂ) ≠ 0)
    rw [← hc, Finsupp.sum]; exact Finset.sum_eq_zero fun w _ => by rw [hall w, smul_zero]
  obtain ⟨w₀, hw₀⟩ := hne0
  have hprod1 : (∏ j ∈ Finset.range n, μ (shiftSite (0 : Fin n) j)) = 1 := by
    have hiter := congrArg (matReindex rfl (congrArg D (shiftSite_n 0)))
      (arcEval_eq_smul_conj_of_letter hrel 0 n w₀)
    rw [map_smul] at hiter
    have hre : matReindex rfl (congrArg D (shiftSite_n 0))
        (glMat (Z 0) * arcEval A 0 n w₀ * glInv (Z (shiftSite 0 n))) =
        glMat (Z 0) * cycleEval A 0 w₀ * glInv (Z 0) := by
      rw [cycleEval, Matrix.mul_assoc, ← matReindex_mul_right,
        ← matReindex_mul rfl (congrArg D (shiftSite_n 0)) (congrArg D (shiftSite_n 0)),
        hZcast (shiftSite_n 0), Matrix.mul_assoc]
    change cycleEval B 0 w₀ = _ at hiter
    rw [hre, hZ 0 w₀] at hiter
    have hV : glMat (Z 0) * cycleEval A 0 w₀ * glInv (Z 0) ≠ 0 := by
      intro h0; apply hw₀
      have := congrArg (fun M => glInv (Z 0) * M * glMat (Z 0)) h0
      simp only [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc, glInv_mul_glMat,
        Matrix.one_mul] at this
      rwa [Matrix.mul_assoc, glInv_mul_glMat, Matrix.mul_one] at this
    have hsub : ((∏ j ∈ Finset.range n, μ (shiftSite (0 : Fin n) j)) - 1) •
        (glMat (Z 0) * cycleEval A 0 w₀ * glInv (Z 0)) = 0 := by
      rw [sub_smul, one_smul, ← hiter, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hV)
  have hν0 : ∀ m : ℕ, (∏ j ∈ Finset.range m, μ (shiftSite (0 : Fin n) j)) ≠ 0 := fun m =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hμ0 _
  refine ⟨fun k => Units.mk
      ((∏ j ∈ Finset.range k.val, μ (shiftSite (0 : Fin n) j))⁻¹ • glMat (Z k))
      ((∏ j ∈ Finset.range k.val, μ (shiftSite (0 : Fin n) j)) • glInv (Z k))
      (by rw [smul_mul_smul_comm, inv_mul_cancel₀ (hν0 k.val), glMat_mul_glInv, one_smul])
      (by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hν0 k.val), glInv_mul_glMat, one_smul]),
    fun k i => ?_⟩
  change B k i =
    ((∏ j ∈ Finset.range k.val, μ (shiftSite (0 : Fin n) j))⁻¹ • glMat (Z k)) * A k i *
    ((∏ j ∈ Finset.range (finRotate n k).val, μ (shiftSite (0 : Fin n) j)) •
      glInv (Z (finRotate n k)))
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hscal : (∏ j ∈ Finset.range k.val, μ (shiftSite (0 : Fin n) j))⁻¹ *
      (∏ j ∈ Finset.range (finRotate n k).val, μ (shiftSite (0 : Fin n) j)) =
      μ k := by
    obtain ⟨m', hm'⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
    rw [show (finRotate n k).val = (k.val + 1) % n by
      subst hm'; exact MPSChainTensor.cyclicSucc_val k]
    by_cases hwrap : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap, Finset.prod_range_succ, inv_mul_cancel_left₀ (hν0 k.val),
        shiftSite_zero_val]
    · have hk : k.val + 1 = n := by have := k.isLt; omega
      rw [hk, Nat.mod_self, Finset.prod_range_zero, mul_one,
        eq_inv_of_mul_eq_one_left (a := ∏ j ∈ Finset.range k.val, μ (shiftSite (0 : Fin n) j))
          (b := μ k) (by
            rw [show μ k = μ (shiftSite (0 : Fin n) k.val) from
              congrArg μ (shiftSite_zero_val k).symm, ← Finset.prod_range_succ, hk]; exact hprod1),
        inv_inv]
  rw [hscal]; exact hrel k i

/-! ### Specialization to uniform-dimension site-dependent chains -/

/-- On a uniform-dimension `MPSChainTensor`, varying-dimension arc evaluation agrees with
`MPSChainTensor.arcEval`. -/
theorem arcEval_eq_mpsChainArcEval {d D : ℕ} (A : MPSChainTensor (Fin d) (Fin D) n)
    (s : Fin n) (m : ℕ) (w : ArcWord (fun _ : Fin n => d) s m) :
    arcEval (d := fun _ => d) (D := fun _ => D) A s m w =
      MPSChainTensor.arcEval A s.val (List.ofFn w) := by
  induction m with
  | zero => simp [arcEval_zero]
  | succ m ih =>
      rw [arcEval_succ', ih (arcWordInit w)]
      have hsnoc : List.ofFn w = List.ofFn (arcWordInit w) ++ [w (Fin.last m)] := by
        rw [List.ofFn_succ' w, List.concat_eq_append]; rfl
      rw [hsnoc, MPSChainTensor.arcEval_append, List.length_ofFn, MPSChainTensor.arcEval_cons,
        MPSChainTensor.arcEval_nil, Matrix.mul_one]
      congr 1; rw [shiftSite_eq_add, Nat.cast_add, Fin.cast_val_eq_self]

/-- On a constant chain, varying-dimension arc evaluation agrees with `Kraus.evalWord`. -/
theorem arcEval_const {d D : ℕ} (B : MPSTensor d D) (s : Fin n) (m : ℕ)
    (w : ArcWord (fun _ : Fin n => d) s m) :
    arcEval (d := fun _ => d) (D := fun _ => D) (fun _ : Fin n => B) s m w =
      Kraus.evalWord B (List.ofFn w) := by
  rw [arcEval_eq_mpsChainArcEval, MPSChainTensor.arcEval_const]

theorem coeff_eq_mpsChainCoeff {d D : ℕ} (A : MPSChainTensor (Fin d) (Fin D) n)
    (σ : Fin n → Fin d) :
    coeff (d := fun _ => d) (D := fun _ => D) A σ = MPSChainTensor.coeff A σ := by
  rw [coeff, cycleEval, matReindex_refl, arcEval_eq_mpsChainArcEval,
    MPSChainTensor.coeff_eq_trace_arcEval]; rfl

theorem isWindowInjective_of_mpsChain {d D L : ℕ} {A : MPSChainTensor (Fin d) (Fin D) n}
    (hA : MPSChainTensor.IsWindowInjective A L) :
    IsWindowInjective (d := fun _ => d) (D := fun _ => D) A L := fun s => by
  rw [show arcEval (d := fun _ => d) (D := fun _ => D) A s L =
    fun w : Fin L → Fin d => MPSChainTensor.arcEval A s.val (List.ofFn w) from
    funext (arcEval_eq_mpsChainArcEval A s L)]
  exact hA s.val

end VaryingChainTensor

namespace TNLean
namespace PEPS

open VaryingChainTensor

/-- **Fundamental Theorem for varying-dimension site-dependent normal closed MPS chains at
`n ≥ 2L + 1`** (arXiv:1804.04964, Section `normal_alt`, Lemma 5 and Theorem `thm:1d_normal_alt`,
lines 1915--2295 of `Papers/1804.04964/paper_normal.tex`).

Two window-injective site-dependent periodic chains `A`, `B` on `n ≥ 2L + 1` sites with
arbitrary local physical dimensions `d : Fin n → ℕ` and positive bond dimensions
`D_A, D_B : Fin n → ℕ` generating the same closed-chain state unconditionally satisfy
`D_A k = D_B k` at every bond and are related by invertible bond gauges `Z_k ∈ GL(D_A k, ℂ)`
with `B_k^i = Z_k A_k^i Z_{k+1}⁻¹` (after identifying `Fin (D_A k)` with `Fin (D_B k)`). -/
theorem fundamentalTheorem_varyingNormalMPSChain_of_overlap {n L : ℕ} [NeZero n]
    {d D_A D_B : Fin n → ℕ}
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n) (hDA : ∀ k, 0 < D_A k) (hDB : ∀ k, 0 < D_B k)
    (A : VaryingChainTensor d D_A) (B : VaryingChainTensor d D_B)
    (hA : VaryingChainTensor.IsWindowInjective A L)
    (hB : VaryingChainTensor.IsWindowInjective B L)
    (hAB : ∀ σ, VaryingChainTensor.coeff A σ = VaryingChainTensor.coeff B σ) :
    ∃ (hD : ∀ k : Fin n, D_A k = D_B k) (Z : (k : Fin n) → GL (Fin (D_A k)) ℂ),
      ∀ (k : Fin n) (i : Fin (d k)),
        B k i = VaryingChainTensor.matReindex (hD k) (hD (finRotate n k))
          ((Z k : Matrix (Fin (D_A k)) (Fin (D_A k)) ℂ) * A k i *
            (((Z (finRotate n k))⁻¹ :
              GL (Fin (D_A (finRotate n k))) ℂ) :
              Matrix (Fin (D_A (finRotate n k)))
                (Fin (D_A (finRotate n k))) ℂ)) := by
  have hD : ∀ k : Fin n, D_A k = D_B k := bondDim_eq_of_sameState hL hn hDA hDB hA hB hAB
  let B' : VaryingChainTensor d D_A := reindexBondDim hD B
  obtain ⟨Z, hZ⟩ := exists_gaugeEquiv_of_sameBondDim hL hn hDA A B' hA
    (isWindowInjective_reindexBondDim hD hB) (fun σ => by rw [coeff_reindexBondDim]; exact hAB σ)
  refine ⟨hD, Z, fun k i => ?_⟩
  have hki := congrArg (matReindex (hD k) (hD (finRotate n k))) (hZ k i)
  simpa [B', reindexBondDim, matReindex_trans] using hki

/-- **Fundamental Theorem for site-dependent normal closed chains at `n ≥ 2L + 1`**
(specialization of `TNLean.PEPS.fundamentalTheorem_varyingNormalMPSChain_of_overlap` to
uniform physical dimension `d` and uniform bond dimension `D`). -/
theorem fundamentalTheorem_normalMPSChain_of_overlap {n L d D : ℕ} [NeZero n]
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n) (hD : 0 < D)
    (A B : MPSChainTensor (Fin d) (Fin D) n)
    (hA : MPSChainTensor.IsWindowInjective A L) (hB : MPSChainTensor.IsWindowInjective B L)
    (hAB : MPSChainTensor.SameState A B) : MPSChainTensor.GaugeEquiv A B := by
  obtain ⟨_, Z, hZ⟩ := fundamentalTheorem_varyingNormalMPSChain_of_overlap
    (d := fun _ => d) (D_A := fun _ => D) (D_B := fun _ => D)
    hL hn (fun _ => hD) (fun _ => hD) A B
    (isWindowInjective_of_mpsChain hA) (isWindowInjective_of_mpsChain hB)
    (fun σ => by rw [coeff_eq_mpsChainCoeff, coeff_eq_mpsChainCoeff]; exact hAB σ)
  exact ⟨Z, fun k i => by simpa [matReindex] using hZ k i⟩

end PEPS
end TNLean
