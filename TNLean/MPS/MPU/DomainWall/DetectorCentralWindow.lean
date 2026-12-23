/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Cohomology.LSymbolDomainWall
import TNLean.MPS.FundamentalTheorem.OperatorGroup.DomainWall
import TNLean.MPS.Operator.Product.BlockOp
import TNLean.MPS.Tensor.Reduction.ReductionUniqueness

/-!
# Central-window cyclic fusion for the finite-group anomaly detector

This module isolates the local algebraic mechanism behind the corrected finite-group anomaly
detector of arXiv:2405.00439, Section V (`Papers/2405.00439/MPU-DW.tex`, line 2108 prose
ordering): when an arbitrary matrix family `P(τ)` placed between sufficiently long `A_{gx}` and
`A_x` buffers is acted on `m` times by `T_g` (where `g ^ m = 1`) through the action tensors
`(V_{g, •}, W_{g, •})`, the `m` stacked layers fuse step-by-step via the two-sided `L`-symbol
proportionality relations and collapse to `(cyclicInvariant ω g m)⁻¹ • P(τ)`, completely
independently of `P`.

In particular:
* `MPOTensor.GroupFamily.IsNormalRepresentation.bondDim_one_eq_one` and
  `tensor_one_apply_eq_ite` deduce that the identity element of a normal representation with
  `mpo (F.tensor 1) N = 1` has bond dimension `1` and Kronecker-delta letters;
* `MPOTensor.GroupFamily.BlockActionData.exists_centralAct_comp_bufferedWindow` fuses two
  stacked layers of `centralAct` on a buffered window with exact ratio `L^y_{g,h} / L^z_{g,h}`;
* `MPOTensor.GroupFamily.BlockActionData.exists_centralAct_one_bufferedWindow` shows that
  `centralAct 1` acts by a single nonzero gauge scalar independent of `P`;
* `MPOTensor.GroupFamily.BlockActionData.exists_centralActIter_eq_inv_cyclicInvariant` proves
  the `m`-fold collapse with zero endpoint-calibration or domain-wall assumptions on `P`.

## References

* arXiv:2405.00439, Section V, `Papers/2405.00439/MPU-DW.tex`, lines 2108--2118.
* arXiv:1706.07329v2, Theorem 22 (two-sided uniqueness of reductions).
-/

open Matrix PermutationCochains
open scoped Matrix Kronecker BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor.GroupFamily

/-! ### Identity element of a normal MPO representation -/

section IdentityTensor

variable {d : ℕ} {G : Type} [Group G] {F : GroupFamily G (Fin d)}

/-- The identity element of a normal MPO representation with `mpo (F.tensor 1) N = 1` has
bond dimension `1` (assuming `0 < d`). -/
theorem IsNormalRepresentation.bondDim_one_eq_one
    (hF : F.IsNormalRepresentation) (hd : 0 < d)
    (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1) : F.bondDim 1 = 1 := by
  obtain ⟨p, hp, hinj⟩ := hF.isNormal 1
  have hle : F.bondDim 1 ≤ 1 := by
    let e : (Fin p → Fin d) ≃ Fin (d ^ p) := Fintype.equivFinOfCardEq (by simp)
    let M : MPOTensor (d ^ p) (F.bondDim 1) :=
      fun ab ↦ (F.tensor 1).blockOp p (e.symm ab.1, e.symm ab.2)
    have hrange : Set.range M = Set.range ((F.tensor 1).blockOp p) :=
      (Equiv.prodCongr e.symm e.symm).surjective.range_comp ((F.tensor 1).blockOp p)
    have hinj' : Kraus.IsInjective M := by
      simpa only [Kraus.IsInjective, hrange] using
        (MPTensor.isInjective_blockOp_iff (F.tensor 1) p).2 hinj
    have hmpo : ∀ k, 0 < k → mpo M k = 1 := fun k hk ↦ by
      ext σ τ
      have hblk := mpo_blockOp (F.tensor 1) p k
      have h1 := congrFun (congrFun hblk (fun i ↦ e.symm (σ i))) (fun i ↦ e.symm (τ i))
      have heq : mpo M k σ τ =
          mpo ((F.tensor 1).blockOp p) k (fun i ↦ e.symm (σ i)) (fun i ↦ e.symm (τ i)) := by
        simp only [M, mpo_apply, mpoMatrixEntry, evalWord_ofFn]
      rw [heq, h1, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        hone (k * p) (Nat.mul_pos hk hp), Matrix.one_apply, Matrix.one_apply]
      have hiff : Kraus.blockConfigEquiv (Fin d) k p (fun i ↦ e.symm (σ i)) =
          Kraus.blockConfigEquiv (Fin d) k p (fun i ↦ e.symm (τ i)) ↔ σ = τ := by
        rw [Equiv.apply_eq_iff_eq]
        exact ⟨fun h ↦ funext fun i ↦ e.symm.injective (congrFun h i), fun h ↦ by rw [h]⟩
      simp [hiff]
    by_contra hD
    push Not at hD
    have htr_mul : ∀ X Y : Matrix (Fin (F.bondDim 1)) (Fin (F.bondDim 1)) ℂ,
        (X * Y).trace = X.trace * Y.trace := by
      have hlet : ∀ a b, (M a * M b).trace = (M a).trace * (M b).trace := fun a b ↦ by
        have e1 : ∀ i j, (M (i, j)).trace = if i = j then 1 else 0 := fun i j ↦ by
          have := congrFun (congrFun (hmpo 1 Nat.zero_lt_one) (fun _ ↦ i)) (fun _ ↦ j)
          simpa [mpoMatrixEntry, Matrix.one_apply, funext_iff] using this
        have e2 := congrFun (congrFun (hmpo 2 (by omega)) ![a.1, b.1]) ![a.2, b.2]
        simp only [mpo_apply, mpoMatrixEntry, List.ofFn_succ, List.ofFn_zero, evalWord_cons,
          evalWord_nil, Matrix.mul_one, Matrix.one_apply, funext_iff, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one] at e2
        change (M (a.1, a.2) * M (b.1, b.2)).trace = (M (a.1, a.2)).trace * (M (b.1, b.2)).trace
        rw [e2, e1, e1]
        by_cases hA : a.1 = a.2 <;> by_cases hB : b.1 = b.2 <;> simp [hA, hB]
      have hspan : ∀ Z : Matrix (Fin (F.bondDim 1)) (Fin (F.bondDim 1)) ℂ,
          Z ∈ Submodule.span ℂ (Set.range M) := fun Z ↦ by
        rw [hinj'.span_eq_top]; exact Submodule.mem_top
      intro X Y
      induction hspan Y using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨b, rfl⟩ := hy
          induction hspan X using Submodule.span_induction with
          | mem x hx =>
              obtain ⟨a, rfl⟩ := hx
              exact hlet a b
          | zero => simp
          | add x x' _ _ hx hx' =>
              rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, hx, hx', add_mul]
          | smul c x _ hx =>
              rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, hx, smul_eq_mul,
                smul_eq_mul, mul_assoc]
      | zero => simp
      | add y y' _ _ hy hy' =>
          rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, hy, hy', mul_add]
      | smul c y _ hy =>
          rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hy, smul_eq_mul,
            smul_eq_mul, mul_left_comm]
    have h := htr_mul (Matrix.single ⟨0, by omega⟩ ⟨1, hD⟩ 1)
      (Matrix.single ⟨1, hD⟩ ⟨0, by omega⟩ 1)
    rw [Matrix.single_mul_single_same, Matrix.trace_single_eq_same,
      Matrix.trace_single_eq_of_ne _ _ _ (by simp)] at h
    simp at h
  have hpos : 0 < F.bondDim 1 := by
    by_contra h0
    have hz : F.bondDim 1 = 0 := by omega
    have h1 := congrFun (congrFun (hone 1 Nat.zero_lt_one) (fun _ ↦ ⟨0, hd⟩)) (fun _ ↦ ⟨0, hd⟩)
    simp only [mpo_apply, mpoMatrixEntry, List.ofFn_succ, List.ofFn_zero, evalWord_cons,
      evalWord_nil, Matrix.mul_one, Matrix.one_apply, ↓reduceIte] at h1
    have htr0 : (F.tensor 1 (⟨0, hd⟩, ⟨0, hd⟩)).trace = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (Fin.cast hz i).elim0
    rw [htr0] at h1
    exact zero_ne_one h1
  omega

/-- The identity element of a normal MPO representation with `mpo (F.tensor 1) N = 1` has
letters `F.tensor 1 (i, j) = δ_{ij} · 1` (assuming `0 < d`). -/
theorem IsNormalRepresentation.tensor_one_apply_eq_ite
    (hF : F.IsNormalRepresentation) (hd : 0 < d)
    (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1) (i j : Fin d) :
    F.tensor 1 (i, j) = if i = j then 1 else 0 := by
  have hsub : Subsingleton (Fin (F.bondDim 1)) :=
    Fin.subsingleton_iff_le_one.2 (hF.bondDim_one_eq_one hd hone).le
  have e1 := congrFun (congrFun (hone 1 Nat.zero_lt_one) (fun _ ↦ i)) (fun _ ↦ j)
  simp only [mpo_apply, mpoMatrixEntry, List.ofFn_succ, List.ofFn_zero, evalWord_cons,
    evalWord_nil, Matrix.mul_one, Matrix.one_apply, funext_iff] at e1
  ext a b
  obtain rfl := Subsingleton.elim a b
  rw [Matrix.trace, Fintype.sum_subsingleton _ a] at e1
  simp only [Matrix.diag_apply] at e1
  rw [e1]
  split_ifs <;> simp_all

end IdentityTensor

/-! ### Central-window action and cyclic phase extraction -/

section CentralWindow

variable {d : ℕ} {G : Type} {X : Type*} [Group G] {F : GroupFamily G (Fin d)}
  [MulAction G X] {D : X → ℕ} {A : (x : X) → MPSTensor d (D x)}

namespace BlockActionData

theorem castIndex_mul_castIndex {a b c : X} (e₁ : a = b) (e₂ : b = c) :
    castIndex D e₂ * castIndex D e₁ = castIndex D (e₁.trans e₂) := by
  subst e₁ e₂
  simp

theorem castIndex_evalWord {a b : X} (e : a = b) (w : List (Fin d)) :
    castIndex D e * Kraus.evalWord (A a) w * castIndex D e.symm = Kraus.evalWord (A b) w := by
  subst e
  simp

theorem pow_zero_smul_eq (g : G) (x : X) : g ^ 0 • x = x := by
  rw [pow_zero, one_smul]

theorem pow_succ'_smul_eq (g : G) (r : ℕ) (x : X) : g • (g ^ r • x) = g ^ (r + 1) • x := by
  rw [pow_succ', mul_smul]

theorem pow_m_smul_eq {g : G} {m : ℕ} (hg : g ^ m = 1) (x : X) : g ^ m • x = x := by
  rw [hg, one_smul]

private theorem pow_one_smul_eq (g : G) (r : ℕ) (x : X) : g ^ r • ((1 : G) • x) = g ^ r • x := by
  rw [one_smul]

private theorem pow_m_one_smul_eq {g : G} {m : ℕ} (hg : g ^ m = 1) (x : X) :
    g ^ m • ((1 : G) • x) = x := by
  rw [hg, one_smul, one_smul]

variable (fd : FusionData F) (ad : BlockActionData F A)

/-- Single-step central-window action of `F.tensor g` dressed by `(ad.V g y, ad.W g z)`. -/
noncomputable def centralAct (g : G) (y z : X) {L : ℕ}
    (R : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (σ : Fin L → Fin d) : Matrix (Fin (D (g • y))) (Fin (D (g • z))) ℂ :=
  ad.V g y * physAct (F.tensor g) R σ * ad.W g z

private theorem centralAct_eq_of_eq {g₁ g₂ : G} (hg : g₁ = g₂) (y z : X) {L : ℕ}
    (R : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ) (σ : Fin L → Fin d) :
    ad.centralAct g₁ y z R σ =
      castIndex D (congrArg (· • y) hg.symm) *
        ad.centralAct g₂ y z R σ *
        castIndex D (congrArg (· • z) hg) := by
  subst hg
  simp

/-- A matrix family `P` placed between a left buffer of `A y` (`bL` sites) and a right buffer
of `A z` (`bR` sites). -/
noncomputable def bufferedWindow (A : (x : X) → MPSTensor d (D x)) (y z : X)
    {bL L bR : ℕ} (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (τ : Fin (bL + L + bR) → Fin d) : Matrix (Fin (D y)) (Fin (D z)) ℂ :=
  Kraus.evalWord (A y) (List.ofFn fun i : Fin bL ↦ τ (Fin.castAdd bR (Fin.castAdd L i))) *
    P (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))) *
    Kraus.evalWord (A z) (List.ofFn fun i : Fin bR ↦ τ (Fin.natAdd (bL + L) i))

theorem bufferedWindow_append (y z : X) {bL L bR : ℕ}
    (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (u : Fin bL → Fin d) (w : Fin L → Fin d) (v : Fin bR → Fin d) :
    bufferedWindow A y z P (Fin.append (Fin.append u w) v) =
      Kraus.evalWord (A y) (List.ofFn u) * P w * Kraus.evalWord (A z) (List.ofFn v) := by
  simp only [bufferedWindow, Fin.append_left, Fin.append_right]

theorem eq_append_append_window {bL L bR : ℕ} (τ : Fin (bL + L + bR) → Fin d) :
    τ = Fin.append (Fin.append (fun i : Fin bL ↦ τ (Fin.castAdd bR (Fin.castAdd L i)))
      (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))))
      (fun i : Fin bR ↦ τ (Fin.natAdd (bL + L) i)) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := τ)]
  congr 1
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := fun i : Fin (bL + L) ↦ τ (Fin.castAdd bR i))]

theorem physAct_bufferedWindow {D₁ : ℕ} (T : MPOTensor d D₁)
    (y z : X) {bL L bR : ℕ} (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
    (τ : Fin (bL + L + bR) → Fin d) :
    physAct T (bufferedWindow A y z P) τ =
      Kraus.evalWord (actTensor T (A y))
          (List.ofFn fun i : Fin bL ↦ τ (Fin.castAdd bR (Fin.castAdd L i))) *
        physAct T P (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))) *
        Kraus.evalWord (actTensor T (A z))
          (List.ofFn fun i : Fin bR ↦ τ (Fin.natAdd (bL + L) i)) := by
  let u : Fin bL → Fin d := fun i ↦ τ (Fin.castAdd bR (Fin.castAdd L i))
  let w : Fin L → Fin d := fun i ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))
  let v : Fin bR → Fin d := fun i ↦ τ (Fin.natAdd (bL + L) i)
  have hτ : τ = Fin.append (Fin.append u w) v := eq_append_append_window τ
  conv_lhs => rw [hτ]
  have h1 := physAct_append T
    (fun ρ : Fin (bL + L) → Fin d ↦
      Kraus.evalWord (A y) (List.ofFn fun i : Fin bL ↦ ρ (Fin.castAdd L i)) *
        P (fun i : Fin L ↦ ρ (Fin.natAdd bL i)))
    (fun ρ : Fin bR → Fin d ↦ Kraus.evalWord (A z) (List.ofFn ρ))
    (Fin.append u w) v
  have h2 := physAct_append T
    (fun ρ : Fin bL → Fin d ↦ Kraus.evalWord (A y) (List.ofFn ρ)) P u w
  rw [physAct_evalWord] at h2
  rw [physAct_evalWord, h2] at h1
  exact h1

/-- Reindexing along `finCongr` commutes with `physAct`. -/
theorem physAct_comp_finCongr {D₁ D₂ D₃ M M' : ℕ} (T : MPOTensor d D₁) (h : M = M')
    (R : (Fin M → Fin d) → Matrix (Fin D₂) (Fin D₃) ℂ) (τ : Fin M' → Fin d) :
    physAct T (fun σ : Fin M' → Fin d ↦ R (σ ∘ finCongr h)) τ =
      physAct T R (τ ∘ finCongr h) := by
  subst h
  rfl

/-- One-step fusion of `centralAct g ∘ centralAct h` on a buffered window: once both buffers
are sufficiently long (independent of `L`, `P`, and `τ`), the two stacked MPO layers fuse into
`centralAct (g * h)` with exact scalar ratio `L^y_{g,h} / L^z_{g,h}`. -/
theorem exists_centralAct_comp_bufferedWindow
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (g h : G) (y z : X) :
    ∃ N : ℕ, ∀ {bL L bR : ℕ}, N ≤ bL → N ≤ bR →
      ∀ (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
        (τ : Fin (bL + L + bR) → Fin d),
        ad.centralAct g (h • y) (h • z) (ad.centralAct h y z (bufferedWindow A y z P)) τ =
          (((twoCochainEquiv.symm (ad.lSymbol fd) y g h /
            twoCochainEquiv.symm (ad.lSymbol fd) z g h : ℂˣ) : ℂ)) •
            (castIndex D (mul_smul g h y) *
              ad.centralAct (g * h) y z (bufferedWindow A y z P) τ *
              castIndex D (mul_smul g h z).symm) := by
  obtain ⟨N₁, hN₁⟩ := isDressedProportional_lSymbol (fd := fd) (ad := ad) hA hperm y g h
  obtain ⟨N₂, hN₂⟩ := exists_evalWord_mul_actW_eq (fd := fd) (ad := ad) hA hperm g h z (hD _)
  refine ⟨max N₁ N₂, fun {bL L bR} hbL hbR P τ ↦ ?_⟩
  let u : List (Fin d) := List.ofFn fun i : Fin bL ↦ τ (Fin.castAdd bR (Fin.castAdd L i))
  let v : List (Fin d) := List.ofFn fun i : Fin bR ↦ τ (Fin.natAdd (bL + L) i)
  have hLy := hN₁ u (by simpa [u] using (le_max_left N₁ N₂).trans hbL)
  have hLz := hN₂ v (by simpa [v] using (le_max_right N₁ N₂).trans hbR)
  have hstep1 : ad.centralAct g (h • y) (h • z)
      (ad.centralAct h y z (bufferedWindow A y z P)) τ =
      ad.actV g h y * physAct (mulTensor (F.tensor g) (F.tensor h))
        (bufferedWindow A y z P) τ * ad.actW g h z := by
    have hpa : physAct (F.tensor g) (ad.centralAct h y z (bufferedWindow A y z P)) τ =
        idKron (F.bondDim g) (ad.V h y) *
          (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (D y) *
            physAct (mulTensor (F.tensor g) (F.tensor h)) (bufferedWindow A y z P) τ *
            mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (D z)) *
          idKron (F.bondDim g) (ad.W h z) := by
      change physAct (F.tensor g)
        (fun σ ↦ ad.V h y * physAct (F.tensor h) (bufferedWindow A y z P) σ * ad.W h z) τ = _
      rw [physAct_mul_mul, ← physAct_mulTensor]
    calc ad.centralAct g (h • y) (h • z) (ad.centralAct h y z (bufferedWindow A y z P)) τ
        = ad.V g (h • y) *
            (idKron (F.bondDim g) (ad.V h y) *
              (mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (D y) *
                physAct (mulTensor (F.tensor g) (F.tensor h)) (bufferedWindow A y z P) τ *
                mulTensorAssocMatrix (F.bondDim g) (F.bondDim h) (D z)) *
              idKron (F.bondDim g) (ad.W h z)) *
            ad.W g (h • z) := by rw [centralAct, hpa]
      _ = _ := by simp only [actV, actW, Matrix.mul_assoc]
  rw [hstep1, physAct_bufferedWindow]
  have hassoc :
      ad.actV g h y *
          (Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A y)) u *
            physAct (mulTensor (F.tensor g) (F.tensor h)) P
              (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))) *
            Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A z)) v) *
          ad.actW g h z =
      (ad.actV g h y *
          Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A y)) u) *
        physAct (mulTensor (F.tensor g) (F.tensor h)) P
          (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))) *
        (Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A z)) v *
          ad.actW g h z) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hLy, hLz]
  simp only [Units.smul_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcoef : (((twoCochainEquiv.symm (ad.lSymbol fd) z g h)⁻¹ : ℂˣ) : ℂ) *
        ((twoCochainEquiv.symm (ad.lSymbol fd) y g h : ℂˣ) : ℂ) =
      (((twoCochainEquiv.symm (ad.lSymbol fd) y g h /
        twoCochainEquiv.symm (ad.lSymbol fd) z g h : ℂˣ) : ℂ)) := by
    rw [mul_comm, ← Units.val_mul, div_eq_mul_inv]
  rw [hcoef]
  congr 1
  have hreas :
      (ad.fuseV fd g h y *
          Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A y)) u) *
        physAct (mulTensor (F.tensor g) (F.tensor h)) P
          (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))) *
        (Kraus.evalWord (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A z)) v *
          ad.fuseW fd g h z) =
      castIndex D (mul_smul g h y) * ad.V (g * h) y *
        (kronId (fd.V g h) (D y) *
          physAct (mulTensor (F.tensor g) (F.tensor h)) (bufferedWindow A y z P) τ *
          kronId (fd.W g h) (D z)) *
        ad.W (g * h) z * castIndex D (mul_smul g h z).symm := by
    rw [physAct_bufferedWindow]
    simp only [u, v, fuseV, fuseW, Matrix.mul_assoc]
  rw [hreas, physAct_kronId (fd.isReduction g h)]
  simp only [centralAct, Matrix.mul_assoc]

/-- Action of the identity element `1` on a buffered window: for every `y`, `z` there is a
nonzero scalar `μ_y / μ_z` (independent of `L`, `P`, and `τ`) such that `centralAct 1` acts as
that scalar times conjugation by `castIndex D (one_smul G _)`. -/
theorem exists_centralAct_one_bufferedWindow
    (hF : F.IsNormalRepresentation) (hd : 0 < d)
    (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hA : ∀ x, Kraus.IsNormal (A x))
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (y z : X) :
    ∃ c : ℂˣ, ∀ {bL L bR : ℕ},
      2 * (F.bondDim 1 * D y) < bL → 2 * (F.bondDim 1 * D z) < bR →
      ∀ (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
        (τ : Fin (bL + L + bR) → Fin d),
        ad.centralAct 1 y z (bufferedWindow A y z P) τ =
          (c : ℂ) • (castIndex D (one_smul G y).symm *
            bufferedWindow A y z P τ * castIndex D (one_smul G z)) := by
  have h1 : F.bondDim 1 = 1 := hF.bondDim_one_eq_one hd hone
  have htensor : ∀ i j, F.tensor 1 (i, j) = if i = j then 1 else 0 :=
    hF.tensor_one_apply_eq_ite hd hone
  let idE (x : X) : Fin (F.bondDim 1 * D x) ≃ Fin (D x) :=
    finCongr (by rw [h1, one_mul])
  let idL (x : X) : Matrix (Fin (D x)) (Fin (F.bondDim 1 * D x)) ℂ :=
    (idE x).symm.toPEquiv.toMatrix
  let idR (x : X) : Matrix (Fin (F.bondDim 1 * D x)) (Fin (D x)) ℂ :=
    (idE x).toPEquiv.toMatrix
  let idV (x : X) : Matrix (Fin (D ((1 : G) • x))) (Fin (F.bondDim 1 * D x)) ℂ :=
    castIndex D (one_smul G x).symm * idL x
  let idW (x : X) : Matrix (Fin (F.bondDim 1 * D x)) (Fin (D ((1 : G) • x))) ℂ :=
    idR x * castIndex D (one_smul G x)
  have hsub : Subsingleton (Fin (F.bondDim 1)) := Fin.subsingleton_iff_le_one.2 h1.le
  have hfst : ∀ (x : X) (t : Fin (F.bondDim 1 * D x)),
      (finProdFinEquiv.symm t).1 = ⟨0, by omega⟩ :=
    fun _ _ ↦ Subsingleton.elim _ _
  have hsnd : ∀ (x : X) (t : Fin (F.bondDim 1 * D x)),
      (finProdFinEquiv.symm t).2 = idE x t := fun x t ↦ by
    ext
    have ht : t.val < D x := by simpa [h1] using t.isLt
    simp [idE, Fin.modNat, Nat.mod_eq_of_lt ht]
  have hact_eq : ∀ (x : X) (i : Fin d) (a b : Fin (F.bondDim 1 * D x)),
      actTensor (F.tensor 1) (A x) i a b = A x i (idE x a) (idE x b) := by
    intro x i a b
    simp only [actTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, htensor, hfst, hsnd]
    rw [Finset.sum_eq_single i (fun b' _ hb' ↦ by simp [Ne.symm hb']) (by simp)]
    simp
  have hidRed : ∀ x : X, MPTensor.IsReduction (actTensor (F.tensor 1) (A x)) (A ((1 : G) • x))
      (idV x) (idW x) := fun x ↦ by
    have hbase : MPTensor.IsReduction (actTensor (F.tensor 1) (A x)) (A x) (idL x) (idR x) := by
      have hB : ∀ i, actTensor (F.tensor 1) (A x) i =
          (A x i).submatrix (idE x) (idE x) :=
        fun i ↦ Matrix.ext fun a b ↦ hact_eq x i a b
      refine MPTensor.IsReduction.of_local_compression ?_ (fun i ↦ ?_) (fun i j ↦ ?_)
      · dsimp only [idL, idR]
        rw [PEquiv.toMatrix_toPEquiv_mul]
        ext a b; simp [PEquiv.toMatrix_apply, Matrix.one_apply]
      · dsimp only [idL, idR]
        rw [hB, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
        ext a b; simp
      · dsimp only [idL, idR]
        rw [hB, hB, Matrix.mul_assoc (Matrix.submatrix _ _ _), PEquiv.toMatrix_toPEquiv_mul]
        have hWV : (idE x).symm.toPEquiv.toMatrix.submatrix (idE x) id =
            (1 : Matrix (Fin (F.bondDim 1 * D x)) (Fin (F.bondDim 1 * D x)) ℂ) := by
          ext a b; simp [PEquiv.toMatrix_apply, Matrix.one_apply]
        rw [hWV, Matrix.mul_one]
    exact isReduction_castIndex hbase (one_smul G x).symm
  have hprop : ∀ x : X, ∃ μ : ℂˣ, ∀ w : List (Fin d), 2 * (F.bondDim 1 * D x) < w.length →
      ad.V 1 x * Kraus.evalWord (actTensor (F.tensor 1) (A x)) w =
        (μ : ℂ) • (idV x * Kraus.evalWord (actTensor (F.tensor 1) (A x)) w) ∧
      Kraus.evalWord (actTensor (F.tensor 1) (A x)) w * ad.W 1 x =
        (μ⁻¹ : ℂ) • (Kraus.evalWord (actTensor (F.tensor 1) (A x)) w * idW x) := fun x ↦ by
    have hSame : MPTensor.SameMPV₂Pos (actTensor (F.tensor 1) (A x)) (A ((1 : G) • x)) :=
      (hperm 1 x).sameMPV₂Pos_actTensor (MPTensor.SameMPV₂Pos.refl _)
    obtain ⟨μ, hμ0, hμ⟩ := (ad.isReduction 1 x).exists_boundary_dressed_proportional (hidRed x)
      (hA _) ((ad.isReduction 1 x).bondDim_isReductionResidualNilpotencyBound hSame)
      ((hidRed x).bondDim_isReductionResidualNilpotencyBound hSame)
    exact ⟨Units.mk0 μ hμ0, fun w hw ↦ by
      simpa only [Units.val_mk0, Units.val_inv_eq_inv_val] using hμ w hw⟩
  obtain ⟨μy, hμy⟩ := hprop y
  obtain ⟨μz, hμz⟩ := hprop z
  refine ⟨μy / μz, fun {bL L bR} hbL hbR P τ ↦ ?_⟩
  let u : List (Fin d) := List.ofFn fun i : Fin bL ↦ τ (Fin.castAdd bR (Fin.castAdd L i))
  let v : List (Fin d) := List.ofFn fun i : Fin bR ↦ τ (Fin.natAdd (bL + L) i)
  have hu : 2 * (F.bondDim 1 * D y) < u.length := by simpa [u] using hbL
  have hv : 2 * (F.bondDim 1 * D z) < v.length := by simpa [v] using hbR
  have hphys_id : ∀ {M : ℕ} (R : (Fin M → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
      (σ : Fin M → Fin d), idL y * physAct (F.tensor 1) R σ * idR z = R σ := by
    intro M R σ
    have hew : ∀ τ' : Fin M → Fin d,
        evalWord (F.tensor 1) (List.ofFn σ) (List.ofFn τ') = if σ = τ' then 1 else 0 := fun τ' ↦ by
      rw [evalWord_ofFn]
      by_cases hστ : σ = τ'
      · subst hστ
        rw [ite_eq_left rfl, List.prod_eq_one]
        intro X hX
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hX
        simp [htensor]
      · rw [ite_eq_right hστ]
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hστ
        exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨k, by simp [htensor, hk]⟩)
    dsimp only [idL, idR]
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext a b
    simp only [physAct, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, hew]
    rw [Finset.sum_eq_single σ]
    · simp only [↓reduceIte, id_eq]
      rw [hfst y, hfst z, hsnd y, hsnd z]
      simp
    · intro τ' _ hτ'
      rw [ite_eq_right (Ne.symm hτ'), Matrix.zero_apply, zero_mul]
    · simp
  rw [centralAct, physAct_bufferedWindow]
  have hassoc :
      ad.V 1 y *
          (Kraus.evalWord (actTensor (F.tensor 1) (A y)) u *
            physAct (F.tensor 1) P (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))) *
            Kraus.evalWord (actTensor (F.tensor 1) (A z)) v) *
          ad.W 1 z =
      (ad.V 1 y * Kraus.evalWord (actTensor (F.tensor 1) (A y)) u) *
        physAct (F.tensor 1) P (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))) *
        (Kraus.evalWord (actTensor (F.tensor 1) (A z)) v * ad.W 1 z) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, (hμy u hu).1, (hμz v hv).2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul (μy : ℂ) (μz⁻¹ : ℂ)]
  have hcoef : ((μy : ℂ) * (μz⁻¹ : ℂ)) = ((μy / μz : ℂˣ) : ℂ) := by
    simp [div_eq_mul_inv]
  rw [hcoef]
  congr 1
  have hreas :
      (idV y * Kraus.evalWord (actTensor (F.tensor 1) (A y)) u) *
        physAct (F.tensor 1) P (fun i : Fin L ↦ τ (Fin.castAdd bR (Fin.natAdd bL i))) *
        (Kraus.evalWord (actTensor (F.tensor 1) (A z)) v * idW z) =
      castIndex D (one_smul G y).symm *
        (idL y * physAct (F.tensor 1) (bufferedWindow A y z P) τ * idR z) *
        castIndex D (one_smul G z) := by
    rw [physAct_bufferedWindow]
    simp only [u, v, idV, idW, Matrix.mul_assoc]
  rw [hreas, hphys_id]

/-- Iterated `r`-fold application of `centralAct g` starting at `(y, z)`. -/
noncomputable def centralActIter (g : G) (y z : X) {L : ℕ}
    (R : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ) :
    ∀ r : ℕ, (Fin L → Fin d) → Matrix (Fin (D (g ^ r • y))) (Fin (D (g ^ r • z))) ℂ
  | 0, σ =>
      castIndex D (pow_zero_smul_eq g y).symm * R σ * castIndex D (pow_zero_smul_eq g z)
  | r + 1, σ =>
      castIndex D (pow_succ'_smul_eq g r y) *
        ad.centralAct g (g ^ r • y) (g ^ r • z) (centralActIter g y z R r) σ *
        castIndex D (pow_succ'_smul_eq g r z).symm

/-- Reindexing along `finCongr` commutes with `centralActIter`. -/
theorem centralActIter_comp_finCongr (g : G) (y z : X) {M M' : ℕ} (h : M = M')
    (R : (Fin M → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ) (r : ℕ) (τ : Fin M' → Fin d) :
    ad.centralActIter g y z (fun σ : Fin M' → Fin d ↦ R (σ ∘ finCongr h)) r τ =
      ad.centralActIter g y z R r (τ ∘ finCongr h) := by
  subst h
  rfl

private theorem V_mul_idKron_castIndex (g : G) {a b : X} (e : a = b) :
    ad.V g b * idKron (F.bondDim g) (castIndex D e) =
      castIndex D (congrArg (g • ·) e) * ad.V g a := by
  subst e
  simp [idKron_one]

private theorem idKron_castIndex_mul_W (g : G) {a b : X} (e : a = b) :
    idKron (F.bondDim g) (castIndex D e) * ad.W g a =
      ad.W g b * castIndex D (congrArg (g • ·) e) := by
  subst e
  simp [idKron_one]

private theorem exists_centralActIter_eq_centralAct_pow
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (g : G) (y z : X) (r : ℕ) :
    ∃ B : ℕ, ∀ {bL L bR : ℕ}, B ≤ bL → B ≤ bR →
      ∀ (P : (Fin L → Fin d) → Matrix (Fin (D y)) (Fin (D z)) ℂ)
        (τ : Fin (bL + L + bR) → Fin d),
        ad.centralActIter g ((1 : G) • y) ((1 : G) • z)
            (ad.centralAct 1 y z (bufferedWindow A y z P)) r τ =
          ((∏ k ∈ Finset.range r,
            twoCochainEquiv.symm (ad.lSymbol fd) y g (g ^ k) /
              twoCochainEquiv.symm (ad.lSymbol fd) z g (g ^ k) : ℂˣ) : ℂ) •
            (castIndex D (pow_one_smul_eq g r y).symm *
              ad.centralAct (g ^ r) y z (bufferedWindow A y z P) τ *
              castIndex D (pow_one_smul_eq g r z)) := by
  induction r with
  | zero =>
      refine ⟨0, fun {bL L bR} _ _ P τ ↦ ?_⟩
      simp only [centralActIter, Finset.range_zero, Finset.prod_empty, Units.val_one, one_smul]
      rw [ad.centralAct_eq_of_eq (pow_zero g) y z]
      simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc]
      rw [castIndex_mul_castIndex]
  | succ r ih =>
      obtain ⟨B₁, hB₁⟩ := ih
      obtain ⟨B₂, hB₂⟩ := ad.exists_centralAct_comp_bufferedWindow fd hA hD hperm g (g ^ r) y z
      refine ⟨max B₁ B₂, fun {bL L bR} hbL hbR P τ ↦ ?_⟩
      have hbL1 : B₁ ≤ bL := (le_max_left _ _).trans hbL
      have hbR1 : B₁ ≤ bR := (le_max_left _ _).trans hbR
      have hbL2 : B₂ ≤ bL := (le_max_right _ _).trans hbL
      have hbR2 : B₂ ≤ bR := (le_max_right _ _).trans hbR
      have hfun : ad.centralActIter g ((1 : G) • y) ((1 : G) • z)
          (ad.centralAct 1 y z (bufferedWindow A y z P)) r =
          fun σ ↦ ((∏ k ∈ Finset.range r,
            twoCochainEquiv.symm (ad.lSymbol fd) y g (g ^ k) /
              twoCochainEquiv.symm (ad.lSymbol fd) z g (g ^ k) : ℂˣ) : ℂ) •
            (castIndex D (pow_one_smul_eq g r y).symm *
              ad.centralAct (g ^ r) y z (bufferedWindow A y z P) σ *
              castIndex D (pow_one_smul_eq g r z)) :=
        funext fun σ ↦ hB₁ hbL1 hbR1 P σ
      rw [centralActIter, hfun]
      conv_lhs => rw [centralAct]
      rw [physAct_smul, physAct_mul_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      have hshift :
          ad.V g (g ^ r • ((1 : G) • y)) *
            (idKron (F.bondDim g) (castIndex D (pow_one_smul_eq g r y).symm) *
              physAct (F.tensor g) (ad.centralAct (g ^ r) y z (bufferedWindow A y z P)) τ *
              idKron (F.bondDim g) (castIndex D (pow_one_smul_eq g r z))) *
            ad.W g (g ^ r • ((1 : G) • z)) =
          castIndex D (congrArg (g • ·) (pow_one_smul_eq g r y).symm) *
            ad.centralAct g (g ^ r • y) (g ^ r • z)
              (ad.centralAct (g ^ r) y z (bufferedWindow A y z P)) τ *
            castIndex D (congrArg (g • ·) (pow_one_smul_eq g r z)) := by
        calc _ = (ad.V g (g ^ r • ((1 : G) • y)) *
                  idKron (F.bondDim g) (castIndex D (pow_one_smul_eq g r y).symm)) *
                physAct (F.tensor g) (ad.centralAct (g ^ r) y z (bufferedWindow A y z P)) τ *
                (idKron (F.bondDim g) (castIndex D (pow_one_smul_eq g r z)) *
                  ad.W g (g ^ r • ((1 : G) • z))) := by simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [ad.V_mul_idKron_castIndex g (pow_one_smul_eq g r y).symm,
                ad.idKron_castIndex_mul_W g (pow_one_smul_eq g r z)]
              simp only [centralAct, Matrix.mul_assoc]
      rw [hshift, hB₂ hbL2 hbR2 P τ]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [smul_smul
        ((∏ k ∈ Finset.range r,
          twoCochainEquiv.symm (ad.lSymbol fd) y g (g ^ k) /
            twoCochainEquiv.symm (ad.lSymbol fd) z g (g ^ k) : ℂˣ) : ℂ)
        ((twoCochainEquiv.symm (ad.lSymbol fd) y g (g ^ r) /
          twoCochainEquiv.symm (ad.lSymbol fd) z g (g ^ r) : ℂˣ) : ℂ)]
      have hprod :
          ((∏ k ∈ Finset.range r,
            twoCochainEquiv.symm (ad.lSymbol fd) y g (g ^ k) /
              twoCochainEquiv.symm (ad.lSymbol fd) z g (g ^ k) : ℂˣ) : ℂ) *
          ((twoCochainEquiv.symm (ad.lSymbol fd) y g (g ^ r) /
            twoCochainEquiv.symm (ad.lSymbol fd) z g (g ^ r) : ℂˣ) : ℂ) =
          ((∏ k ∈ Finset.range (r + 1),
            twoCochainEquiv.symm (ad.lSymbol fd) y g (g ^ k) /
              twoCochainEquiv.symm (ad.lSymbol fd) z g (g ^ k) : ℂˣ) : ℂ) := by
        rw [Finset.prod_range_succ, Units.val_mul]
      rw [hprod]
      congr 1
      rw [ad.centralAct_eq_of_eq (pow_succ' g r).symm y z]
      simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc]
      rw [castIndex_mul_castIndex]

/-- **Central-window `m`-fold cyclic phase extraction (endpoint-independent).**
For a normal MPO representation `F` with `mpo (F.tensor 1) N = 1`, `g ^ m = 1`, and any
matrix family `P` placed between `A_{gx}` and `A_x` buffers exceeding an explicit buffer `B₀`
(independent of `L` and `P`), iterating `centralAct g` `m` times yields
`(cyclicInvariant fd.omega g m)⁻¹` times `bufferedWindow A (g • x) x P`, with zero calibration
or domain-wall assumptions on `P`. -/
theorem exists_centralActIter_eq_inv_cyclicInvariant
    (hF : F.IsNormalRepresentation) (hd : 0 < d)
    (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    {g : G} {m : ℕ} (hg : g ^ m = 1) (x : X) :
    ∃ B₀ : ℕ, ∀ {bL L bR : ℕ}, B₀ ≤ bL → B₀ ≤ bR →
      ∀ (P : (Fin L → Fin d) → Matrix (Fin (D (g • x))) (Fin (D x)) ℂ)
        (τ : Fin (bL + L + bR) → Fin d),
        ad.centralActIter g (g • x) x (bufferedWindow A (g • x) x P) m τ =
          (((ScalarCohomology.cyclicInvariant fd.omega g m)⁻¹ : ℂˣ) : ℂ) •
            (castIndex D (pow_m_smul_eq hg (g • x)).symm *
              bufferedWindow A (g • x) x P τ *
              castIndex D (pow_m_smul_eq hg x)) := by
  obtain ⟨B₁, hB₁⟩ :=
    ad.exists_centralActIter_eq_centralAct_pow fd hA hD hperm g (g • x) x m
  obtain ⟨c₁, hc₁⟩ :=
    ad.exists_centralAct_one_bufferedWindow hF hd hone hA hperm (g • x) x
  let B₀ := max B₁ (max (2 * (F.bondDim 1 * D (g • x)) + 1) (2 * (F.bondDim 1 * D x) + 1))
  refine ⟨B₀, fun {bL L bR} hbL hbR P τ ↦ ?_⟩
  have hbL1 : 2 * (F.bondDim 1 * D (g • x)) < bL := by dsimp [B₀] at hbL; omega
  have hbR1 : 2 * (F.bondDim 1 * D x) < bR := by dsimp [B₀] at hbR; omega
  have hbLB1 : B₁ ≤ bL := (le_max_left _ _).trans hbL
  have hbRB1 : B₁ ≤ bR := (le_max_left _ _).trans hbR
  have hRHS := hB₁ hbLB1 hbRB1 P τ
  have hgm : castIndex D (pow_one_smul_eq g m (g • x)).symm *
      ad.centralAct (g ^ m) (g • x) x (bufferedWindow A (g • x) x P) τ *
      castIndex D (pow_one_smul_eq g m x) =
      (c₁ : ℂ) • (castIndex D (pow_m_one_smul_eq hg (g • x)).symm *
        bufferedWindow A (g • x) x P τ *
        castIndex D (pow_m_one_smul_eq hg x)) := by
    rw [ad.centralAct_eq_of_eq hg (g • x) x, hc₁ hbL1 hbR1 P τ]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc]
    rw [castIndex_mul_castIndex]
  have hLHS : ad.centralActIter g ((1 : G) • (g • x)) ((1 : G) • x)
        (ad.centralAct 1 (g • x) x (bufferedWindow A (g • x) x P)) m τ =
      (c₁ : ℂ) • (castIndex D (pow_one_smul_eq g m (g • x)).symm *
        ad.centralActIter g (g • x) x (bufferedWindow A (g • x) x P) m τ *
        castIndex D (pow_one_smul_eq g m x)) := by
    have hfun : ad.centralAct 1 (g • x) x (bufferedWindow A (g • x) x P) =
        fun σ ↦ (c₁ : ℂ) • (castIndex D (one_smul G (g • x)).symm *
          bufferedWindow A (g • x) x P σ * castIndex D (one_smul G x)) :=
      funext fun σ ↦ hc₁ hbL1 hbR1 P σ
    rw [hfun]
    have hpull : ∀ (r : ℕ) (σ : Fin (bL + L + bR) → Fin d),
        ad.centralActIter g ((1 : G) • (g • x)) ((1 : G) • x)
          (fun σ ↦ (c₁ : ℂ) • (castIndex D (one_smul G (g • x)).symm *
            bufferedWindow A (g • x) x P σ * castIndex D (one_smul G x))) r σ =
        (c₁ : ℂ) • (castIndex D (pow_one_smul_eq g r (g • x)).symm *
          ad.centralActIter g (g • x) x (bufferedWindow A (g • x) x P) r σ *
          castIndex D (pow_one_smul_eq g r x)) := by
      intro r
      induction r with
      | zero =>
          intro σ
          simp only [centralActIter, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          simp only [Matrix.mul_assoc, castIndex_mul_castIndex_assoc]
          rw [castIndex_mul_castIndex, castIndex_mul_castIndex]
      | succ r ihr =>
          intro σ
          have hfun' : ad.centralActIter g ((1 : G) • (g • x)) ((1 : G) • x)
              (fun σ ↦ (c₁ : ℂ) • (castIndex D (one_smul G (g • x)).symm *
                bufferedWindow A (g • x) x P σ * castIndex D (one_smul G x))) r =
              fun σ ↦ (c₁ : ℂ) • (castIndex D (pow_one_smul_eq g r (g • x)).symm *
                ad.centralActIter g (g • x) x (bufferedWindow A (g • x) x P) r σ *
                castIndex D (pow_one_smul_eq g r x)) := funext ihr
          rw [centralActIter, hfun']
          conv_lhs => rw [centralAct]
          rw [physAct_smul, physAct_mul_mul]
          simp only [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          calc _ = castIndex D (pow_succ'_smul_eq g r ((1 : G) • (g • x))) *
                  ((ad.V g (g ^ r • ((1 : G) • (g • x))) *
                      idKron (F.bondDim g) (castIndex D (pow_one_smul_eq g r (g • x)).symm)) *
                    physAct (F.tensor g)
                      (ad.centralActIter g (g • x) x (bufferedWindow A (g • x) x P) r) σ *
                    (idKron (F.bondDim g) (castIndex D (pow_one_smul_eq g r x)) *
                      ad.W g (g ^ r • ((1 : G) • x)))) *
                  castIndex D (pow_succ'_smul_eq g r ((1 : G) • x)).symm := by
                simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [ad.V_mul_idKron_castIndex g (pow_one_smul_eq g r (g • x)).symm,
                  ad.idKron_castIndex_mul_W g (pow_one_smul_eq g r x)]
                simp only [centralActIter, centralAct, Matrix.mul_assoc,
                  castIndex_mul_castIndex_assoc]
                rw [castIndex_mul_castIndex, castIndex_mul_castIndex]
    exact hpull m τ
  rw [hLHS, hgm] at hRHS
  rw [smul_comm
    ((∏ k ∈ Finset.range m,
      twoCochainEquiv.symm (ad.lSymbol fd) (g • x) g (g ^ k) /
        twoCochainEquiv.symm (ad.lSymbol fd) x g (g ^ k) : ℂˣ) : ℂ)
    (c₁ : ℂ)] at hRHS
  have hcancel :
      castIndex D (pow_one_smul_eq g m (g • x)).symm *
          ad.centralActIter g (g • x) x (bufferedWindow A (g • x) x P) m τ *
          castIndex D (pow_one_smul_eq g m x) =
        ((∏ k ∈ Finset.range m,
          twoCochainEquiv.symm (ad.lSymbol fd) (g • x) g (g ^ k) /
            twoCochainEquiv.symm (ad.lSymbol fd) x g (g ^ k) : ℂˣ) : ℂ) •
          (castIndex D (pow_m_one_smul_eq hg (g • x)).symm *
            bufferedWindow A (g • x) x P τ *
            castIndex D (pow_m_one_smul_eq hg x)) :=
    smul_right_injective _ c₁.ne_zero hRHS
  have hcyc : ∏ k ∈ Finset.range m,
      twoCochainEquiv.symm (ad.lSymbol fd) (g • x) g (g ^ k) /
        twoCochainEquiv.symm (ad.lSymbol fd) x g (g ^ k) =
      (ScalarCohomology.cyclicInvariant fd.omega g m)⁻¹ :=
    PermutationCochains.prod_div_eq_inv_cyclicInvariant (ad.d₂₃_lSymbol hF hA hD hperm) x hg
  rw [hcyc] at hcancel
  have hstrip := congrArg
    (fun M ↦ castIndex D (pow_one_smul_eq g m (g • x)) * M *
      castIndex D (pow_one_smul_eq g m x).symm) hcancel
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    castIndex_mul_castIndex_assoc] at hstrip
  rw [castIndex_mul_castIndex, castIndex_mul_castIndex] at hstrip
  simpa only [castIndex_rfl, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc] using hstrip

end BlockActionData

end CentralWindow

end MPOTensor.GroupFamily
