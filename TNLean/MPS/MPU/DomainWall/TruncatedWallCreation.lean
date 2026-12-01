/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWallString
import TNLean.MPS.MPU.DomainWall.DetectorCentralWindow

/-!
# Effective domain-wall creation and central-window advancement for arbitrary truncations

This module develops the local contraction theorems for arbitrary one-site-endpoint string
operators `stringOperator (F.tensor g) EL ER` acting on a periodic matrix product state:

* `MPTensor.IsReduction.mul_evalWord_append_of_right_buffer` and
  `MPTensor.IsReduction.evalWord_append_mul_of_left_buffer`: one-sided buffer absorption for
  a reduction residual bound;
* `MPOTensor.GroupFamily.BlockActionData.centralActIter_bufferedWindow_peel`: peeling outer
  `A_{g^r • y}` / `A_{g^r • z}` buffers through `r` iterated layers of `centralAct g`;
* `MPOTensor.GroupFamily.BlockActionData.effectiveLeftWall` and `effectiveRightWall`: the
  `(K + 1)`-site effective domain walls created by arbitrary endpoints `(EL, ER)` once the
  interior buffer exceeds the reduction residual nilpotency bound `K`;
* `MPOTensor.GroupFamily.BlockActionData.stringOperator_mulVec_trace_homog`: action of an
  arbitrary string operator on a homogeneous `A y` segment (used for both the initial creation
  step and every undo step in `detectG`);
* `MPOTensor.GroupFamily.BlockActionData.stringOperator_mulVec_trace_central`: action of an
  arbitrary string operator crossing a fixed central window carrying `centralActIter ... r`,
  advancing the window to `r + 1` and creating the exact same effective walls on the exterior.

No endpoint-calibration, separating-left-inverse, or domain-wall-family hypothesis is used.

## References

* arXiv:2405.00439, Section V, `Papers/2405.00439/MPU-DW.tex`, lines 2108--2118.
* arXiv:1706.07329v2, Lemma `lem:B_expand` and Proposition 21.
-/

open Matrix
open scoped Matrix Kronecker BigOperators

/-! ### Left and right reduction buffer absorption -/

section ReductionBuffers

namespace MPTensor.IsReduction

variable {α : Type*} {D_B D_A : ℕ}
  {B : MPTensor α (Fin D_B)} {A : MPTensor α (Fin D_A)}
  {V : Matrix (Fin D_A) (Fin D_B) ℂ} {W : Matrix (Fin D_B) (Fin D_A) ℂ}

private theorem eq_reductionResidual_add (i : α) :
    B i = reductionResidual B A V W i + W * A i * V := by
  simp [reductionResidual]

private theorem mul_evalWord_mul_res_mul_evalWord_eq_zero
    (h : IsReduction B A V W) {N : ℕ}
    (hBound : IsReductionResidualNilpotencyBound B A V W N)
    (p u q : List α) (hu : u ≠ []) (hlen : N ≤ u.length + q.length) :
    V * Kraus.evalWord B p * Kraus.evalWord (reductionResidual B A V W) u *
      Kraus.evalWord B q = 0 := by
  induction q generalizing u with
  | nil =>
      have hzero :=
        evalWord_reductionResidual_eq_zero_of_bound_le_length hBound u (by simpa using hlen)
      rw [Kraus.evalWord_nil, Matrix.mul_one, hzero]
      simp
  | cons i q ih =>
      rw [Kraus.evalWord_cons,
        eq_reductionResidual_add (B := B) (A := A) (V := V) (W := W) i,
        Matrix.add_mul, Matrix.mul_add]
      have hres : V * Kraus.evalWord B p * Kraus.evalWord (reductionResidual B A V W) u *
          (reductionResidual B A V W i * Kraus.evalWord B q) = 0 := by
        have hz := ih (u ++ [i]) (by simp [hu]) (by simp at hlen ⊢; omega)
        rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at hz
        simpa only [Matrix.mul_assoc] using hz
      have hsw := h.evalWord_mul_reductionResidual_mul_evalWord_eq_zero p u [] hu
      have hcorr : V * Kraus.evalWord B p * Kraus.evalWord (reductionResidual B A V W) u *
          (W * A i * V * Kraus.evalWord B q) = 0 := by
        have hsw' : V * Kraus.evalWord B p *
            Kraus.evalWord (reductionResidual B A V W) u * W = 0 := by
          simpa only [Kraus.evalWord_nil, Matrix.one_mul, Matrix.mul_assoc] using hsw
        have := congrArg (fun X ↦ X * A i * V * Kraus.evalWord B q) hsw'
        simpa only [Matrix.mul_assoc, Matrix.zero_mul] using this
      rw [hres, hcorr, add_zero]

private theorem evalWord_mul_res_mul_evalWord_mul_eq_zero
    (h : IsReduction B A V W) {N : ℕ}
    (hBound : IsReductionResidualNilpotencyBound B A V W N)
    (p u q : List α) (hu : u ≠ []) (hlen : N ≤ p.length + u.length) :
    Kraus.evalWord B p * Kraus.evalWord (reductionResidual B A V W) u *
      Kraus.evalWord B q * W = 0 := by
  induction p using List.reverseRecOn generalizing u with
  | nil =>
      have hzero :=
        evalWord_reductionResidual_eq_zero_of_bound_le_length hBound u (by simpa using hlen)
      rw [Kraus.evalWord_nil, Matrix.one_mul, hzero]
      simp
  | append_singleton p i ih =>
      rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
        eq_reductionResidual_add (B := B) (A := A) (V := V) (W := W) i,
        Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
      have hres : Kraus.evalWord B p * reductionResidual B A V W i *
          Kraus.evalWord (reductionResidual B A V W) u * Kraus.evalWord B q * W = 0 := by
        have hz := ih (i :: u) (List.cons_ne_nil _ _) (by simp at hlen ⊢; omega)
        rw [Kraus.evalWord_cons] at hz
        simpa only [Matrix.mul_assoc] using hz
      have hsw := h.evalWord_mul_reductionResidual_mul_evalWord_eq_zero [] u q hu
      have hcorr : Kraus.evalWord B p * (W * A i * V) *
          Kraus.evalWord (reductionResidual B A V W) u * Kraus.evalWord B q * W = 0 := by
        have hsw' : V * Kraus.evalWord (reductionResidual B A V W) u *
            Kraus.evalWord B q * W = 0 := by
          simpa only [Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_assoc] using hsw
        have := congrArg (fun X ↦ Kraus.evalWord B p * W * A i * X) hsw'
        simpa only [Matrix.mul_assoc, Matrix.mul_zero] using this
      rw [hres, hcorr, add_zero]

/-- Right-buffer absorption: once the trailing word `q` reaches the nilpotency bound, any
leading word `c` passes through `V` as `Kraus.evalWord A c`. -/
theorem mul_evalWord_append_of_right_buffer
    (h : IsReduction B A V W) {N : ℕ}
    (hBound : IsReductionResidualNilpotencyBound B A V W N)
    (c q : List α) (hq : N ≤ q.length + 1) :
    V * Kraus.evalWord B (c ++ q) = Kraus.evalWord A c * V * Kraus.evalWord B q := by
  induction c with
  | nil => simp
  | cons i c ih =>
      simp only [List.cons_append, Kraus.evalWord_cons]
      rw [eq_reductionResidual_add (B := B) (A := A) (V := V) (W := W) i,
        Matrix.add_mul, Matrix.mul_add]
      have hres := h.mul_evalWord_mul_res_mul_evalWord_eq_zero hBound [] [i] (c ++ q)
        (by simp) (by simp at hq ⊢; omega)
      have hres' : V * (reductionResidual B A V W i * Kraus.evalWord B (c ++ q)) = 0 := by
        simpa only [Kraus.evalWord_nil, Kraus.evalWord_cons, Matrix.one_mul,
          Matrix.mul_one, Matrix.mul_assoc] using hres
      have hcomp := congrArg (fun X ↦ X * A i * (V * Kraus.evalWord B (c ++ q))) h.mul_eq_one
      have hcomp' : V * (W * A i * V * Kraus.evalWord B (c ++ q)) =
          A i * (V * Kraus.evalWord B (c ++ q)) := by
        simpa only [Matrix.mul_assoc, Matrix.one_mul] using hcomp
      rw [hres', hcomp', ih, zero_add]
      simp only [Matrix.mul_assoc]

/-- Left-buffer absorption: once the leading word `p` reaches the nilpotency bound, any
trailing word `c` passes through `W` as `Kraus.evalWord A c`. -/
theorem evalWord_append_mul_of_left_buffer
    (h : IsReduction B A V W) {N : ℕ}
    (hBound : IsReductionResidualNilpotencyBound B A V W N)
    (p c : List α) (hp : N ≤ p.length + 1) :
    Kraus.evalWord B (p ++ c) * W = Kraus.evalWord B p * W * Kraus.evalWord A c := by
  induction c using List.reverseRecOn with
  | nil => simp
  | append_singleton c i ih =>
      rw [← List.append_assoc, Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil,
        Matrix.mul_one]
      have hA : Kraus.evalWord A (c ++ [i]) = Kraus.evalWord A c * A i := by
        rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one]
      rw [hA, eq_reductionResidual_add (B := B) (A := A) (V := V) (W := W) i,
        Matrix.mul_add, Matrix.add_mul]
      have hres := h.evalWord_mul_res_mul_evalWord_mul_eq_zero hBound (p ++ c) [i] []
        (by simp) (by simp at hp ⊢; omega)
      have hres' : Kraus.evalWord B (p ++ c) * reductionResidual B A V W i * W = 0 := by
        simpa only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
          Matrix.mul_assoc] using hres
      have hcomp := congrArg (fun X ↦ (Kraus.evalWord B (p ++ c) * W) * A i * X) h.mul_eq_one
      have hcomp' : Kraus.evalWord B (p ++ c) * (W * A i * V) * W =
          (Kraus.evalWord B (p ++ c) * W) * A i := by
        simpa only [Matrix.mul_assoc, Matrix.mul_one] using hcomp
      rw [hres', hcomp', ih, zero_add]
      simp only [Matrix.mul_assoc]

end MPTensor.IsReduction

end ReductionBuffers

/-! ### Iterated buffer peeling through `centralActIter` -/

namespace MPOTensor.GroupFamily.BlockActionData

variable {d : ℕ} {G : Type} {X : Type*} [Group G] {F : GroupFamily G (Fin d)}
  [MulAction G X] {D : X → ℕ} {A : (x : X) → MPSTensor d (D x)}
  (ad : BlockActionData F A)

section WindowPeeling

/-- Nesting `bufferedWindow` matches a single `bufferedWindow` with summed left and right
buffer widths, up to the arithmetic reindexing `finCongr`. -/
theorem bufferedWindow_bufferedWindow_eq_comp_finCongr (y z : X)
    {aL bL L bR aR : ℕ} (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (h : aL + bL + L + (bR + aR) = aL + (bL + L + bR) + aR)
    (τ : Fin (aL + (bL + L + bR) + aR) → Fin d) :
    bufferedWindow A y z (bufferedWindow A y z P) τ =
      bufferedWindow A y z P (τ ∘ finCongr h) := by
  simp only [bufferedWindow, Matrix.mul_assoc]
  have hL :
      Kraus.evalWord (A y)
          (List.ofFn fun i : Fin aL ↦ τ (Fin.castAdd aR (Fin.castAdd (bL + L + bR) i))) *
        Kraus.evalWord (A y)
          (List.ofFn fun i : Fin bL ↦
            τ (Fin.castAdd aR (Fin.natAdd aL (Fin.castAdd bR (Fin.castAdd L i))))) =
      Kraus.evalWord (A y)
        (List.ofFn fun i : Fin (aL + bL) ↦
          τ (finCongr h (Fin.castAdd (bR + aR) (Fin.castAdd L i)))) := by
    rw [← Kraus.evalWord_append]
    congr 1
    refine List.ext_getElem (by simp) fun idx hidx _ ↦ ?_
    simp only [List.length_append, List.length_ofFn] at hidx
    by_cases hlt : idx < aL
    · rw [List.getElem_append_left (by simp [hlt])]
      simp [Fin.castAdd]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      congr 1
      ext
      simp only [finCongr, Equiv.coe_fn_mk, Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]
      omega
  have hM : (fun i : Fin L ↦
      τ (Fin.castAdd aR (Fin.natAdd aL (Fin.castAdd bR (Fin.natAdd bL i))))) =
      (fun i : Fin L ↦ τ (finCongr h (Fin.castAdd (bR + aR) (Fin.natAdd (aL + bL) i)))) := by
    funext i
    congr 1
    ext
    simp only [finCongr, Equiv.coe_fn_mk, Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]
    omega
  have hR :
      Kraus.evalWord (A z)
          (List.ofFn fun i : Fin bR ↦
            τ (Fin.castAdd aR (Fin.natAdd aL (Fin.natAdd (bL + L) i)))) *
        Kraus.evalWord (A z) (List.ofFn fun i : Fin aR ↦ τ (Fin.natAdd (aL + (bL + L + bR)) i)) =
      Kraus.evalWord (A z)
        (List.ofFn fun i : Fin (bR + aR) ↦
          τ (finCongr h (Fin.natAdd (aL + bL + L) i))) := by
    rw [← Kraus.evalWord_append]
    congr 1
    refine List.ext_getElem (by simp) fun idx hidx _ ↦ ?_
    simp only [List.length_append, List.length_ofFn] at hidx
    by_cases hlt : idx < bR
    · rw [List.getElem_append_left (by simp [hlt])]
      simp only [List.getElem_ofFn]
      congr 1
      ext
      simp only [finCongr, Equiv.coe_fn_mk, Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      congr 1
      ext
      simp only [finCongr, Equiv.coe_fn_mk, Fin.val_natAdd, Fin.val_cast]
      omega
  calc _ = (Kraus.evalWord (A y)
              (List.ofFn fun i : Fin aL ↦ τ (Fin.castAdd aR (Fin.castAdd (bL + L + bR) i))) *
            Kraus.evalWord (A y)
              (List.ofFn fun i : Fin bL ↦
                τ (Fin.castAdd aR (Fin.natAdd aL (Fin.castAdd bR (Fin.castAdd L i)))))) *
          P (fun i : Fin L ↦
              τ (Fin.castAdd aR (Fin.natAdd aL (Fin.castAdd bR (Fin.natAdd bL i))))) *
          (Kraus.evalWord (A z)
              (List.ofFn fun i : Fin bR ↦
                τ (Fin.castAdd aR (Fin.natAdd aL (Fin.natAdd (bL + L) i)))) *
            Kraus.evalWord (A z)
              (List.ofFn fun i : Fin aR ↦ τ (Fin.natAdd (aL + (bL + L + bR)) i))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hL, hM, hR]; simp only [Function.comp_apply, Matrix.mul_assoc]

/-- One-step buffer peeling through `centralAct`: if `R₀` is already wrapped in buffers of
widths `pL` and `pR` meeting the nilpotency bounds, then any further outer buffers `(u, v)`
pass directly out of `centralAct g`. -/
theorem centralAct_bufferedWindow_peel
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (g : G) (y z : X) {aL pL M pR aR : ℕ}
    (hpL : F.bondDim g * D y ≤ pL + 1) (hpR : F.bondDim g * D z ≤ pR + 1)
    (R₀ : (Fin M → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (u : Fin aL → Fin d) (w : Fin (pL + M + pR) → Fin d) (v : Fin aR → Fin d) :
    ad.centralAct g y z (bufferedWindow A y z (bufferedWindow A y z R₀))
        (Fin.append (Fin.append u w) v) =
      Kraus.evalWord (A (g • y)) (List.ofFn u) *
        ad.centralAct g y z (bufferedWindow A y z R₀) w *
        Kraus.evalWord (A (g • z)) (List.ofFn v) := by
  have hBy : MPTensor.IsReductionResidualNilpotencyBound
      (actTensor (F.tensor g) (A y)) (A (g • y)) (ad.V g y) (ad.W g y) (F.bondDim g * D y) :=
    (ad.isReduction g y).bondDim_isReductionResidualNilpotencyBound
      ((hperm g y).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _))
  have hBz : MPTensor.IsReductionResidualNilpotencyBound
      (actTensor (F.tensor g) (A z)) (A (g • z)) (ad.V g z) (ad.W g z) (F.bondDim g * D z) :=
    (ad.isReduction g z).bondDim_isReductionResidualNilpotencyBound
      ((hperm g z).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _))
  let wL : Fin pL → Fin d := fun i ↦ w (Fin.castAdd pR (Fin.castAdd M i))
  let wM : Fin M → Fin d := fun i ↦ w (Fin.castAdd pR (Fin.natAdd pL i))
  let wR : Fin pR → Fin d := fun i ↦ w (Fin.natAdd (pL + M) i)
  have hpeelL :
      ad.V g y * (Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn u) *
          Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn wL)) =
        Kraus.evalWord (A (g • y)) (List.ofFn u) * ad.V g y *
          Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn wL) := by
    rw [← Kraus.evalWord_append]
    exact (ad.isReduction g y).mul_evalWord_append_of_right_buffer hBy (List.ofFn u)
      (List.ofFn wL) (by simpa [wL] using hpL)
  have hpeelR :
      (Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn wR) *
          Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn v)) * ad.W g z =
        Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn wR) * ad.W g z *
          Kraus.evalWord (A (g • z)) (List.ofFn v) := by
    rw [← Kraus.evalWord_append]
    exact (ad.isReduction g z).evalWord_append_mul_of_left_buffer hBz (List.ofFn wR)
      (List.ofFn v) (by simpa [wR] using hpR)
  simp only [centralAct, physAct_bufferedWindow, Fin.append_left, Fin.append_right]
  calc _ = (ad.V g y * (Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn u) *
              Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn wL))) *
            physAct (F.tensor g) R₀ wM *
            ((Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn wR) *
              Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn v)) * ad.W g z) := by
        simp only [wL, wM, wR, Matrix.mul_assoc]
    _ = _ := by
        rw [hpeelL, hpeelR]
        simp only [wL, wM, wR, Matrix.mul_assoc]

private theorem centralAct_bufferedWindow_peel_of_inner
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (g : G) (y z : X) {aL M M₀ pL pR aR : ℕ} (hM : M = pL + M₀ + pR)
    (hpL : F.bondDim g * D y ≤ pL + 1) (hpR : F.bondDim g * D z ≤ pR + 1)
    (R : (Fin M → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (R₀ : (Fin M₀ → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (hR : ∀ σ, R σ = bufferedWindow A y z R₀ (σ ∘ finCongr hM.symm))
    (u : Fin aL → Fin d) (w : Fin M → Fin d) (v : Fin aR → Fin d) :
    ad.centralAct g y z (bufferedWindow A y z R) (Fin.append (Fin.append u w) v) =
      Kraus.evalWord (A (g • y)) (List.ofFn u) *
        ad.centralAct g y z R w *
        Kraus.evalWord (A (g • z)) (List.ofFn v) := by
  subst hM
  have hR' : R = bufferedWindow A y z R₀ := funext hR
  subst hR'
  exact ad.centralAct_bufferedWindow_peel hperm g y z hpL hpR R₀ u w v

/-- Iterated buffer peeling: if `P` is wrapped in buffers of width `bL ≥ r * K` and `bR ≥ r * K`
where `K` bounds `F.bondDim g * D (g ^ k • y)` and `F.bondDim g * D (g ^ k • z)` for every
`k < r`, then outer buffers `(u, v)` pass through `r` iterations of `centralAct g` untouched. -/
theorem centralActIter_bufferedWindow_peel
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (g : G) (y z : X) {K : ℕ} (r : ℕ)
    (hKy : ∀ k < r, F.bondDim g * D (g ^ k • y) ≤ K)
    (hKz : ∀ k < r, F.bondDim g * D (g ^ k • z) ≤ K)
    {aL bL L bR aR : ℕ} (hbL : r * K ≤ bL) (hbR : r * K ≤ bR)
    (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (u : Fin aL → Fin d) (w : Fin (bL + L + bR) → Fin d) (v : Fin aR → Fin d) :
    ad.centralActIter g y z
        (bufferedWindow A y z (bL := aL) (bR := aR)
          (bufferedWindow A y z (bL := bL) (bR := bR) P)) r
        (Fin.append (Fin.append u w) v) =
      Kraus.evalWord (A (g ^ r • y)) (List.ofFn u) *
        ad.centralActIter g y z (bufferedWindow A y z (bL := bL) (bR := bR) P) r w *
        Kraus.evalWord (A (g ^ r • z)) (List.ofFn v) := by
  induction r generalizing aL bL bR aR with
  | zero =>
      simp only [centralActIter, bufferedWindow_append]
      have hL := castIndex_evalWord (A := A) (pow_zero_smul_eq g y).symm (List.ofFn u)
      have hR := castIndex_evalWord (A := A) (pow_zero_smul_eq g z).symm (List.ofFn v)
      calc _ = (castIndex D (pow_zero_smul_eq g y).symm * Kraus.evalWord (A y) (List.ofFn u) *
                castIndex D (pow_zero_smul_eq g y)) *
              (castIndex D (pow_zero_smul_eq g y).symm * bufferedWindow A y z P w *
                castIndex D (pow_zero_smul_eq g z)) *
              (castIndex D (pow_zero_smul_eq g z).symm * Kraus.evalWord (A z) (List.ofFn v) *
                castIndex D (pow_zero_smul_eq g z)) := by
            simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc, castIndex_rfl,
              Matrix.one_mul]
        _ = _ := by rw [hL, hR]
  | succ r ih =>
      have hbL' : K ≤ bL := (Nat.le_mul_of_pos_left K (Nat.succ_pos r)).trans hbL
      have hbR' : K ≤ bR := (Nat.le_mul_of_pos_left K (Nat.succ_pos r)).trans hbR
      obtain ⟨bL0, rfl⟩ : ∃ bL0, bL = K + bL0 := ⟨bL - K, by omega⟩
      obtain ⟨bR0, rfl⟩ : ∃ bR0, bR = bR0 + K := ⟨bR - K, by omega⟩
      have hbL0 : r * K ≤ bL0 := by nlinarith
      have hbR0 : r * K ≤ bR0 := by nlinarith
      have hKy' : ∀ k < r, F.bondDim g * D (g ^ k • y) ≤ K :=
        fun k hk ↦ hKy k (Nat.lt_succ_of_lt hk)
      have hKz' : ∀ k < r, F.bondDim g * D (g ^ k • z) ≤ K :=
        fun k hk ↦ hKz k (Nat.lt_succ_of_lt hk)
      have hinner_eq : K + bL0 + L + (bR0 + K) = K + (bL0 + L + bR0) + K := by omega
      have hbuf_inner :
          bufferedWindow A y z (bL := K) (bR := K)
              (bufferedWindow A y z (bL := bL0) (bR := bR0) P) =
            (fun σ : Fin (K + (bL0 + L + bR0) + K) → Fin d ↦
              bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P
                (σ ∘ finCongr hinner_eq)) :=
        funext fun σ ↦ bufferedWindow_bufferedWindow_eq_comp_finCongr (A := A) y z P hinner_eq σ
      have hfun_inner : ∀ σ : Fin (K + bL0 + L + (bR0 + K)) → Fin d,
          ad.centralActIter g y z (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r σ =
            bufferedWindow A (g ^ r • y) (g ^ r • z) (bL := K) (bR := K)
              (ad.centralActIter g y z (bufferedWindow A y z (bL := bL0) (bR := bR0) P) r)
              (σ ∘ finCongr hinner_eq.symm) := fun σ ↦ by
        let τ : Fin (K + (bL0 + L + bR0) + K) → Fin d := σ ∘ finCongr hinner_eq.symm
        let u' : Fin K → Fin d := fun i ↦ τ (Fin.castAdd K (Fin.castAdd (bL0 + L + bR0) i))
        let w' : Fin (bL0 + L + bR0) → Fin d := fun i ↦ τ (Fin.castAdd K (Fin.natAdd K i))
        let v' : Fin K → Fin d := fun i ↦ τ (Fin.natAdd (K + (bL0 + L + bR0)) i)
        have hτ : τ = Fin.append (Fin.append u' w') v' := eq_append_append_window τ
        change _ = bufferedWindow A (g ^ r • y) (g ^ r • z) (bL := K) (bR := K)
          (ad.centralActIter g y z (bufferedWindow A y z (bL := bL0) (bR := bR0) P) r) τ
        rw [hτ, bufferedWindow_append]
        have hstep := ih hKy' hKz' hbL0 hbR0 u' w' v'
        rw [← hτ] at hstep
        have hrew := ad.centralActIter_comp_finCongr g y z hinner_eq
          (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r τ
        rw [← hbuf_inner] at hrew
        have hcomp : τ ∘ finCongr hinner_eq = σ := by funext i; simp [τ]
        rw [← hstep, hrew, hcomp]
      have hfun_outer :
          ad.centralActIter g y z
              (bufferedWindow A y z (bL := aL) (bR := aR)
                (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P)) r =
            bufferedWindow A (g ^ r • y) (g ^ r • z) (bL := aL) (bR := aR)
              (ad.centralActIter g y z
                (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r) := by
        funext σ
        let u' : Fin aL → Fin d :=
          fun i ↦ σ (Fin.castAdd aR (Fin.castAdd (K + bL0 + L + (bR0 + K)) i))
        let w' : Fin (K + bL0 + L + (bR0 + K)) → Fin d :=
          fun i ↦ σ (Fin.castAdd aR (Fin.natAdd aL i))
        let v' : Fin aR → Fin d :=
          fun i ↦ σ (Fin.natAdd (aL + (K + bL0 + L + (bR0 + K))) i)
        have hσ : σ = Fin.append (Fin.append u' w') v' := eq_append_append_window σ
        rw [hσ, bufferedWindow_append]
        exact ih hKy' hKz' (hbL0.trans (by omega)) (hbR0.trans (by omega)) u' w' v'
      have hact_peel := ad.centralAct_bufferedWindow_peel_of_inner hperm g (g ^ r • y) (g ^ r • z)
        hinner_eq ((hKy r (Nat.lt_succ_self r)).trans (Nat.le_succ K))
        ((hKz r (Nat.lt_succ_self r)).trans (Nat.le_succ K))
        (ad.centralActIter g y z (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r)
        (ad.centralActIter g y z (bufferedWindow A y z (bL := bL0) (bR := bR0) P) r)
        hfun_inner u w v
      simp only [centralActIter]
      rw [hfun_outer, hact_peel]
      have hL := castIndex_evalWord (A := A) (pow_succ'_smul_eq g r y) (List.ofFn u)
      have hR := castIndex_evalWord (A := A) (pow_succ'_smul_eq g r z) (List.ofFn v)
      calc _ = (castIndex D (pow_succ'_smul_eq g r y) *
                Kraus.evalWord (A (g • g ^ r • y)) (List.ofFn u) *
                castIndex D (pow_succ'_smul_eq g r y).symm) *
              (castIndex D (pow_succ'_smul_eq g r y) *
                ad.centralAct g (g ^ r • y) (g ^ r • z)
                  (ad.centralActIter g y z
                    (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r) w *
                castIndex D (pow_succ'_smul_eq g r z).symm) *
              (castIndex D (pow_succ'_smul_eq g r z) *
                Kraus.evalWord (A (g • g ^ r • z)) (List.ofFn v) *
                castIndex D (pow_succ'_smul_eq g r z).symm) := by
            simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc, castIndex_rfl,
              Matrix.one_mul]
        _ = _ := by rw [hL, hR]

end WindowPeeling

/-! ### Effective `(K + 1)`-site walls and string-operator action theorems -/

section EffectiveWalls

/-- The effective `(K + 1)`-site left domain wall created by applying `stringOperator (F.tensor g)
EL ER` to a background region `A y` when the interior buffer exceeds `K`. -/
noncomputable def effectiveLeftWall (g : G) (y : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ) (K : ℕ)
    (σ : Fin (K + 1) → Fin d) : Matrix (Fin (D y)) (Fin (D (g • y))) ℂ :=
  leftAct EL (A y) (σ 0) *
    Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn fun i : Fin K ↦ σ i.succ) *
    ad.W g y

/-- The effective `(K + 1)`-site right domain wall created by applying `stringOperator (F.tensor g)
EL ER` to a background region `A y` when the interior buffer exceeds `K`. -/
noncomputable def effectiveRightWall (g : G) (y : X)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ) (K : ℕ)
    (σ : Fin (K + 1) → Fin d) : Matrix (Fin (D (g • y))) (Fin (D y)) ℂ :=
  ad.V g y *
    Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn fun i : Fin K ↦ σ i.castSucc) *
    rightAct ER (A y) (σ (Fin.last K))

@[simp] theorem effectiveLeftWall_cons (g : G) (y : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ) (K : ℕ)
    (a : Fin d) (μ : Fin K → Fin d) :
    ad.effectiveLeftWall g y EL K (Fin.cons a μ) =
      leftAct EL (A y) a *
        Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μ) * ad.W g y := by
  simp [effectiveLeftWall]

@[simp] theorem effectiveRightWall_snoc (g : G) (y : X)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ) (K : ℕ)
    (μ : Fin K → Fin d) (b : Fin d) :
    ad.effectiveRightWall g y ER K (Fin.snoc μ b) =
      ad.V g y *
        Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μ) * rightAct ER (A y) b := by
  simp [effectiveRightWall]

/-- **Homogeneous interval creation with arbitrary endpoints.** Acting by
`stringOperator (F.tensor g) EL ER` on a pure `A y` interval of interior length `K + c + K`
(with `0 < c` and `F.bondDim g * D y ≤ K + 1`) creates `effectiveLeftWall g y EL K` on the
left `(K + 1)` sites, pure `A (g • y)` on the interior `c` sites, and
`effectiveRightWall g y ER K` on the right `(K + 1)` sites, leaving arbitrary exterior chains
`X` and `Y` untouched. -/
theorem stringOperator_mulVec_trace_homog
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (g : G) (y : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {r k K c n L : ℕ} (h : k + 1 + (K + c + K) + 1 + n = L)
    (hc : 0 < c) (hK : F.bondDim g * D y ≤ K + 1)
    (X : (Fin k → Fin d) → Matrix (Fin r) (Fin (D y)) ℂ)
    (Y : (Fin n → Fin d) → Matrix (Fin (D y)) (Fin r) ℂ)
    (ψ : (Fin L → Fin d) → ℂ)
    (hψ : ∀ p a μ b q, ψ (wallConfig h (p, a, μ, b, q)) =
      (X p * A y a * Kraus.evalWord (A y) (List.ofFn μ) * A y b * Y q).trace)
    (p : Fin k → Fin d) (a : Fin d) (μL : Fin K → Fin d) (μM : Fin c → Fin d)
    (μR : Fin K → Fin d) (b : Fin d) (q : Fin n → Fin d) :
    (stringOperator (F.tensor g) EL ER k (K + c + K) n h *ᵥ ψ)
        (wallConfig h (p, a, Fin.append (Fin.append μL μM) μR, b, q)) =
      (X p * ad.effectiveLeftWall g y EL K (Fin.cons a μL) *
        Kraus.evalWord (A (g • y)) (List.ofFn μM) *
        ad.effectiveRightWall g y ER K (Fin.snoc μR b) * Y q).trace := by
  rw [stringOperator_mulVec_trace (F.tensor g) EL ER h X (A y)
    (fun μ ↦ Kraus.evalWord (A y) (List.ofFn μ)) (A y) Y ψ hψ]
  rw [physAct_evalWord, List.ofFn_fin_append, List.ofFn_fin_append]
  have hBound : MPTensor.IsReductionResidualNilpotencyBound
      (actTensor (F.tensor g) (A y)) (A (g • y)) (ad.V g y) (ad.W g y) (F.bondDim g * D y) :=
    (ad.isReduction g y).bondDim_isReductionResidualNilpotencyBound
      ((hperm g y).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _))
  have hcne : List.ofFn μM ≠ [] := by
    intro he
    have := congrArg List.length he
    simp at this
    omega
  have hext := (ad.isReduction g y).evalWord_mul_reduced_exterior_eq_evalWord_append hBound
    (List.ofFn μL) (List.ofFn μM) (List.ofFn μR) hcne (by simpa using hK) (by simpa using hK)
  rw [← hext]
  simp only [effectiveLeftWall_cons, effectiveRightWall_snoc, Matrix.mul_assoc]

private theorem physAct_central_step_of_inner
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (g : G) (y z : X) {K cL M M₀ cR : ℕ} (hM : M = K + M₀ + K)
    (hcL : 0 < cL) (hcR : 0 < cR)
    (hKy : F.bondDim g * D y ≤ K + 1) (hKz : F.bondDim g * D z ≤ K + 1)
    (R : (Fin M → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (R₀ : (Fin M₀ → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (hR : ∀ σ, R σ = bufferedWindow A y z R₀ (σ ∘ finCongr hM.symm))
    (μL : Fin K → Fin d) (μCL : Fin cL → Fin d) (μW : Fin M → Fin d)
    (μCR : Fin cR → Fin d) (μR : Fin K → Fin d) :
    physAct (F.tensor g) (bufferedWindow A y z (bL := K + cL) (bR := cR + K) R)
        (Fin.append (Fin.append (Fin.append μL μCL) μW) (Fin.append μCR μR)) =
      Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μL) * ad.W g y *
        Kraus.evalWord (A (g • y)) (List.ofFn μCL) *
        ad.centralAct g y z R μW *
        Kraus.evalWord (A (g • z)) (List.ofFn μCR) *
        ad.V g z * Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn μR) := by
  subst hM
  have hR' : R = bufferedWindow A y z R₀ := funext hR
  subst hR'
  have hBy : MPTensor.IsReductionResidualNilpotencyBound
      (actTensor (F.tensor g) (A y)) (A (g • y)) (ad.V g y) (ad.W g y) (F.bondDim g * D y) :=
    (ad.isReduction g y).bondDim_isReductionResidualNilpotencyBound
      ((hperm g y).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _))
  have hBz : MPTensor.IsReductionResidualNilpotencyBound
      (actTensor (F.tensor g) (A z)) (A (g • z)) (ad.V g z) (ad.W g z) (F.bondDim g * D z) :=
    (ad.isReduction g z).bondDim_isReductionResidualNilpotencyBound
      ((hperm g z).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _))
  let sL : Fin K → Fin d := fun i ↦ μW (Fin.castAdd K (Fin.castAdd M₀ i))
  let wM : Fin M₀ → Fin d := fun i ↦ μW (Fin.castAdd K (Fin.natAdd K i))
  let sR : Fin K → Fin d := fun i ↦ μW (Fin.natAdd (K + M₀) i)
  have hcLne : List.ofFn μCL ≠ [] := by
    intro he; have := congrArg List.length he; simp at this; omega
  have hcRne : List.ofFn μCR ≠ [] := by
    intro he; have := congrArg List.length he; simp at this; omega
  have hextL :
      Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μL ++ List.ofFn μCL) *
          Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn sL) =
        Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μL) * ad.W g y *
          Kraus.evalWord (A (g • y)) (List.ofFn μCL) * ad.V g y *
          Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn sL) := by
    rw [← Kraus.evalWord_append]
    exact ((ad.isReduction g y).evalWord_mul_reduced_exterior_eq_evalWord_append hBy
      (List.ofFn μL) (List.ofFn μCL) (List.ofFn sL) hcLne
      (by simpa using hKy) (by simpa [sL] using hKy)).symm
  have hextR :
      Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn sR) *
          Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn μCR ++ List.ofFn μR) =
        Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn sR) * ad.W g z *
          Kraus.evalWord (A (g • z)) (List.ofFn μCR) * ad.V g z *
          Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn μR) := by
    rw [← Kraus.evalWord_append, ← List.append_assoc]
    exact ((ad.isReduction g z).evalWord_mul_reduced_exterior_eq_evalWord_append hBz
      (List.ofFn sR) (List.ofFn μCR) (List.ofFn μR) hcRne
      (by simpa [sR] using hKz) (by simpa using hKz)).symm
  simp only [centralAct, physAct_bufferedWindow, Fin.append_left, Fin.append_right,
    List.ofFn_fin_append]
  calc _ = (Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn μL ++ List.ofFn μCL) *
              Kraus.evalWord (actTensor (F.tensor g) (A y)) (List.ofFn sL)) *
            physAct (F.tensor g) R₀ wM *
            (Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn sR) *
              Kraus.evalWord (actTensor (F.tensor g) (A z)) (List.ofFn μCR ++ List.ofFn μR)) := by
        simp only [sL, wM, sR, Matrix.mul_assoc]
    _ = _ := by
        rw [hextL, hextR]
        simp only [sL, wM, sR, Matrix.mul_assoc]

/-- **Central-window advancement with arbitrary endpoints.** Acting by
`stringOperator (F.tensor g) EL ER` on an interval containing a fixed central window carrying
`centralActIter g y z (bufferedWindow A y z P) r` (surrounded by pure `A (g ^ r • y)` on the
left and pure `A (g ^ r • z)` on the right) advances the central window to `r + 1` and creates
`effectiveLeftWall` and `effectiveRightWall` on the outer `(K + 1)` sites, leaving arbitrary
exterior chains `X` and `Y` untouched. -/
theorem stringOperator_mulVec_trace_central
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (g : G) (y z : X)
    (EL : Fin d → Fin d → Matrix (Fin 1) (Fin (F.bondDim g)) ℂ)
    (ER : Fin d → Fin d → Matrix (Fin (F.bondDim g)) (Fin 1) ℂ)
    {s k K cL bL M bR cR n L : ℕ} (r : ℕ)
    (h : k + 1 + (K + cL + (bL + M + bR) + (cR + K)) + 1 + n = L)
    (hcL : 0 < cL) (hcR : 0 < cR)
    (hKy : ∀ t ≤ r, F.bondDim g * D (g ^ t • y) ≤ K)
    (hKz : ∀ t ≤ r, F.bondDim g * D (g ^ t • z) ≤ K)
    (hbL : (r + 1) * K ≤ bL) (hbR : (r + 1) * K ≤ bR)
    (P : (Fin M → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (X : (Fin k → Fin d) → Matrix (Fin s) (Fin (D (g ^ r • y))) ℂ)
    (Y : (Fin n → Fin d) → Matrix (Fin (D (g ^ r • z))) (Fin s) ℂ)
    (ψ : (Fin L → Fin d) → ℂ)
    (hψ : ∀ p a μ b q, ψ (wallConfig h (p, a, μ, b, q)) =
      (X p * A (g ^ r • y) a *
        bufferedWindow A (g ^ r • y) (g ^ r • z) (bL := K + cL) (bR := cR + K)
          (ad.centralActIter g y z (bufferedWindow A y z (bL := bL) (bR := bR) P) r) μ *
        A (g ^ r • z) b * Y q).trace)
    (p : Fin k → Fin d) (a : Fin d) (μL : Fin K → Fin d) (μCL : Fin cL → Fin d)
    (μW : Fin (bL + M + bR) → Fin d) (μCR : Fin cR → Fin d) (μR : Fin K → Fin d)
    (b : Fin d) (q : Fin n → Fin d) :
    (stringOperator (F.tensor g) EL ER k (K + cL + (bL + M + bR) + (cR + K)) n h *ᵥ ψ)
        (wallConfig h (p, a,
          Fin.append (Fin.append (Fin.append μL μCL) μW) (Fin.append μCR μR), b, q)) =
      (X p *
        (ad.effectiveLeftWall g (g ^ r • y) EL K (Fin.cons a μL) *
          castIndex D (pow_succ'_smul_eq g r y).symm) *
        Kraus.evalWord (A (g ^ (r + 1) • y)) (List.ofFn μCL) *
        ad.centralActIter g y z (bufferedWindow A y z (bL := bL) (bR := bR) P) (r + 1) μW *
        Kraus.evalWord (A (g ^ (r + 1) • z)) (List.ofFn μCR) *
        (castIndex D (pow_succ'_smul_eq g r z) *
          ad.effectiveRightWall g (g ^ r • z) ER K (Fin.snoc μR b)) *
        Y q).trace := by
  have hbL' : K ≤ bL := (Nat.le_mul_of_pos_left K (Nat.succ_pos r)).trans hbL
  have hbR' : K ≤ bR := (Nat.le_mul_of_pos_left K (Nat.succ_pos r)).trans hbR
  obtain ⟨bL0, rfl⟩ : ∃ bL0, bL = K + bL0 := ⟨bL - K, by omega⟩
  obtain ⟨bR0, rfl⟩ : ∃ bR0, bR = bR0 + K := ⟨bR - K, by omega⟩
  have hbL0 : r * K ≤ bL0 := by nlinarith
  have hbR0 : r * K ≤ bR0 := by nlinarith
  have hKy' : ∀ t < r, F.bondDim g * D (g ^ t • y) ≤ K :=
    fun t ht ↦ hKy t (Nat.le_of_lt ht)
  have hKz' : ∀ t < r, F.bondDim g * D (g ^ t • z) ≤ K :=
    fun t ht ↦ hKz t (Nat.le_of_lt ht)
  have hinner_eq : K + bL0 + M + (bR0 + K) = K + (bL0 + M + bR0) + K := by omega
  have hbuf_inner :
      bufferedWindow A y z (bL := K) (bR := K)
          (bufferedWindow A y z (bL := bL0) (bR := bR0) P) =
        (fun σ : Fin (K + (bL0 + M + bR0) + K) → Fin d ↦
          bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P
            (σ ∘ finCongr hinner_eq)) :=
    funext fun σ ↦ bufferedWindow_bufferedWindow_eq_comp_finCongr (A := A) y z P hinner_eq σ
  have hfun_inner : ∀ σ : Fin (K + bL0 + M + (bR0 + K)) → Fin d,
      ad.centralActIter g y z (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r σ =
        bufferedWindow A (g ^ r • y) (g ^ r • z) (bL := K) (bR := K)
          (ad.centralActIter g y z (bufferedWindow A y z (bL := bL0) (bR := bR0) P) r)
          (σ ∘ finCongr hinner_eq.symm) := fun σ ↦ by
    let τ : Fin (K + (bL0 + M + bR0) + K) → Fin d := σ ∘ finCongr hinner_eq.symm
    let u' : Fin K → Fin d := fun i ↦ τ (Fin.castAdd K (Fin.castAdd (bL0 + M + bR0) i))
    let w' : Fin (bL0 + M + bR0) → Fin d := fun i ↦ τ (Fin.castAdd K (Fin.natAdd K i))
    let v' : Fin K → Fin d := fun i ↦ τ (Fin.natAdd (K + (bL0 + M + bR0)) i)
    have hτ : τ = Fin.append (Fin.append u' w') v' := eq_append_append_window τ
    change _ = bufferedWindow A (g ^ r • y) (g ^ r • z) (bL := K) (bR := K)
      (ad.centralActIter g y z (bufferedWindow A y z (bL := bL0) (bR := bR0) P) r) τ
    rw [hτ, bufferedWindow_append]
    have hstep := ad.centralActIter_bufferedWindow_peel hperm g y z r hKy' hKz' hbL0 hbR0 P u' w' v'
    rw [← hτ] at hstep
    have hrew := ad.centralActIter_comp_finCongr g y z hinner_eq
      (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r τ
    rw [← hbuf_inner] at hrew
    have hcomp : τ ∘ finCongr hinner_eq = σ := by funext i; simp [τ]
    rw [← hstep, hrew, hcomp]
  rw [stringOperator_mulVec_trace (F.tensor g) EL ER h X (A (g ^ r • y))
    (bufferedWindow A (g ^ r • y) (g ^ r • z) (bL := K + cL) (bR := cR + K)
      (ad.centralActIter g y z (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r))
    (A (g ^ r • z)) Y ψ hψ]
  rw [ad.physAct_central_step_of_inner hperm g (g ^ r • y) (g ^ r • z) hinner_eq hcL hcR
    ((hKy r le_rfl).trans (Nat.le_succ K)) ((hKz r le_rfl).trans (Nat.le_succ K))
    (ad.centralActIter g y z (bufferedWindow A y z (bL := K + bL0) (bR := bR0 + K) P) r)
    (ad.centralActIter g y z (bufferedWindow A y z (bL := bL0) (bR := bR0) P) r)
    hfun_inner μL μCL μW μCR μR]
  congr 1
  have hL := castIndex_evalWord (A := A) (pow_succ'_smul_eq g r y).symm (List.ofFn μCL)
  have hR := castIndex_evalWord (A := A) (pow_succ'_smul_eq g r z).symm (List.ofFn μCR)
  simp only [centralActIter, effectiveLeftWall_cons, effectiveRightWall_snoc]
  rw [← hL, ← hR]
  simp only [Matrix.mul_assoc]

end EffectiveWalls

end MPOTensor.GroupFamily.BlockActionData
