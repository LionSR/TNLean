/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.ControlledZ.ControlledZCombinedLSymbol
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolPathInvariance

/-!
# Fixed-bond continuous symmetric MPS path obstructions for the controlled-Z phase

Combining `ControlledZCombinedLSymbol.combinedRelativeLSymbol_H2π_eq_cluster` with
`MPOTensor.GroupFamily.ActionData.relative_lSymbol_endpoints_H2π_eq`, this module proves that no
fixed-bond continuous path of normal symmetric MPS tensors with continuous left action caps
connects the controlled-Z / cluster MPS representative `ControlledZGauging.stateTensor` to a
trivial-relative-class endpoint under `ControlledZGauging.combinedFamily`:

1. On the single-qubit physical space `Fin 2` at bond dimension `3`, any continuous path of normal
   `combinedFamily`-invariant bond-3 tensors with continuous left action caps starting at
   `stateTensor` keeps relative action L-symbol class `[clusterOmega] ≠ 0` against `zeroState`.
2. On the spectator-stabilized two-qubit physical space `Fin 4` (identified with `Fin 2 × Fin 2`,
   with `combinedFamily` acting on the first qubit and the identity on the spectator qubit), both
   `stabilizedStateTensor` (`|ψ(A)⟩ ⊗ |0⋯0⟩`) and `stabilizedZeroTensor` (`|0⋯0⟩ ⊗ |ψ(A)⟩`) are
   normal symmetric `MPSTensor 4 3` tensors of the **exact same bond dimension `3`**, yet no
   continuous bond-3 path of normal symmetric tensors with continuous left action caps connects
   them.

**Scope restriction (fixed bond and continuous action caps):** these theorems rule out fixed-bond
continuous tensor paths equipped with continuous left action caps; arbitrary varying-bond gapped
Hamiltonian paths remain open as documented in
`docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.

## Main definitions

* `ControlledZGauging.combinedFamilyWithSpectator`: `combinedFamily` extended trivially to a
  spectator qubit on `Fin 4 ≃ Fin 2 × Fin 2`.
* `ControlledZGauging.stabilizedStateTensor`, `ControlledZGauging.stabilizedZeroTensor`:
  common-bond-dimension-3 normal invariant `MPSTensor 4 3` tensors representing `|ψ(A)⟩ ⊗ |0⋯0⟩`
  and `|0⋯0⟩ ⊗ |ψ(A)⟩`.

## Main results

* `ControlledZGauging.controlledZ_fixedBond_continuousPath_relativeClass_eq_cluster`,
  `ControlledZGauging.not_fixedBond_continuousPath_stateTensor_to_trivialRelativeClass`:
  bond-3 continuous-cap path obstructions on `Fin 2`.
* `ControlledZGauging.combinedFamilyWithSpectator_isNormalRepresentation`,
  `ControlledZGauging.stabilizedStateTensor_isNormal`,
  `ControlledZGauging.stabilizedZeroTensor_isNormal`,
  `ControlledZGauging.fixesMPV_combinedFamilyWithSpectator_stabilizedStateTensor`,
  `ControlledZGauging.fixesMPV_combinedFamilyWithSpectator_stabilizedZeroTensor`:
  normality and invariance of the spectator-stabilized tensors.
* `ControlledZGauging.not_fixedBond_continuousPath_stabilized_stateTensor_to_zeroState`:
  common-bond-dimension-3 continuous-cap path obstruction on `Fin 4`.
-/

noncomputable section

open scoped Matrix BigOperators Kronecker ScalarCohomology
open Matrix MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor ScalarCohomology

namespace ControlledZGauging

/-! ### Helper for transporting endpoints of relative L-symbol classes -/

private theorem relative_lSymbol_H2π_congr_left {α : Type*} [Fintype α] {G : Type} [Group G]
    {D E : ℕ} {F : GroupFamily G α} (hF : F.IsNormalRepresentation)
    {T₁ T₂ : MPTensor α (Fin D)} {B : MPTensor α (Fin E)}
    (hT : T₁ = T₂) (h1 : Kraus.IsNormal T₁) (hB : Kraus.IsNormal B) (hD : 0 < D) (hE : 0 < E)
    (hinv1 : ∀ g, FixesMPV (F.tensor g) T₁) (hinvB : ∀ g, FixesMPV (F.tensor g) B)
    (fd : FusionData F) (ad1 : ActionData F T₁) (bd : ActionData F B) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ hF h1 hB hD hE hinv1 hinvB fd ad1 bd)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ hF (hT ▸ h1) hB hD hE (hT ▸ hinv1) hinvB fd
          (hT ▸ ad1) bd)) := by
  subst hT; rfl

/-! ### Bond-3 continuous-cap path obstructions on `Fin 2` -/

/-- Along any continuous path of normal `combinedFamily`-invariant bond-3 MPS tensors with
continuous left action caps starting at `stateTensor`, the relative action L-symbol class of the
terminal tensor against `zeroState` remains equal to the nontrivial cluster class `[clusterOmega]`.
Source: `arXiv:2502.20257`, line 3970; `arXiv:2203.12563`, Section 4. -/
theorem controlledZ_fixedBond_continuousPath_relativeClass_eq_cluster
    (fd : FusionData combinedFamily) (bd : ActionData combinedFamily zeroState)
    (A : unitInterval → MPSTensor 2 3) (ad : ∀ t, ActionData combinedFamily (A t))
    (hcA : Continuous A) (hV : ∀ g, Continuous fun t ↦ (ad t).V g)
    (hA : ∀ t, Kraus.IsNormal (A t))
    (hinv : ∀ t g, FixesMPV (combinedFamily.tensor g) (A t))
    (h0 : A 0 = stateTensor) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ combinedFamily_isNormalRepresentation
          (hA 1) zeroState_isNormal (by decide) one_pos (hinv 1)
          fixesMPV_combinedFamily_zeroState fd (ad 1) bd)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ clusterOmega_isCocycle) := by
  have hend := ActionData.relative_lSymbol_endpoints_H2π_eq
    combinedFamily_isNormalRepresentation fd A (fun _ ↦ zeroState) ad (fun _ ↦ bd)
    hcA continuous_const hV (fun _ ↦ continuous_const) hA (fun _ ↦ zeroState_isNormal)
    (by decide) one_pos hinv (fun _ ↦ fixesMPV_combinedFamily_zeroState)
  rw [hend, relative_lSymbol_H2π_congr_left combinedFamily_isNormalRepresentation h0 (hA 0)
    zeroState_isNormal (by decide) one_pos (hinv 0) fixesMPV_combinedFamily_zeroState fd (ad 0) bd]
  exact combinedRelativeLSymbol_H2π_eq_cluster fd (h0 ▸ ad 0) bd

/-- No continuous path of normal `combinedFamily`-invariant bond-3 MPS tensors with continuous
left action caps connects `stateTensor` to any endpoint whose relative action L-symbol class
against `zeroState` vanishes in `H²(ℤ₂ × ℤ₂, ℂˣ)`.
Source: `arXiv:2502.20257`, line 3970; `arXiv:2203.12563`, Section 4. -/
theorem not_fixedBond_continuousPath_stateTensor_to_trivialRelativeClass
    (fd : FusionData combinedFamily) (bd : ActionData combinedFamily zeroState)
    (A : unitInterval → MPSTensor 2 3) (ad : ∀ t, ActionData combinedFamily (A t))
    (hcA : Continuous A) (hV : ∀ g, Continuous fun t ↦ (ad t).V g)
    (hA : ∀ t, Kraus.IsNormal (A t))
    (hinv : ∀ t g, FixesMPV (combinedFamily.tensor g) (A t))
    (h0 : A 0 = stateTensor)
    (h1 : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ combinedFamily_isNormalRepresentation
          (hA 1) zeroState_isNormal (by decide) one_pos (hinv 1)
          fixesMPV_combinedFamily_zeroState fd (ad 1) bd)) = 0) :
    False := by
  rw [controlledZ_fixedBond_continuousPath_relativeClass_eq_cluster fd bd A ad hcA hV hA hinv h0]
    at h1
  exact cluster_isNontrivialSPT h1

/-! ### Spectator-stabilized common-bond-3 obstruction on `Fin 4 ≃ Fin 2 × Fin 2` -/

private def fin4Equiv : Fin 4 ≃ Fin 2 × Fin 2 :=
  (finCongr (by decide : 4 = 2 * 2)).trans finProdFinEquiv.symm

/-- The combined `ℤ₂ × ℤ₂` MPO symmetry extended trivially to a spectator qubit on `Fin 4`
(identified with `Fin 2 × Fin 2`): it acts as `combinedFamily` on the first qubit and as the
identity on the spectator qubit. -/
def combinedFamilyWithSpectator :
    GroupFamily (Multiplicative (ZMod 2 × ZMod 2)) (Fin 4) where
  bondDim g := combinedFamily.bondDim g
  bondDim_pos g := combinedFamily.bondDim_pos g
  tensor g p :=
    if (fin4Equiv p.1).2 = (fin4Equiv p.2).2 then
      combinedFamily.tensor g ((fin4Equiv p.1).1, (fin4Equiv p.2).1)
    else 0

/-- The bond-3 two-qubit tensor `|ψ(A)⟩ ⊗ |0⋯0⟩` on `Fin 4`. -/
def stabilizedStateTensor : MPSTensor 4 3 :=
  fun x ↦ if (fin4Equiv x).2 = 0 then stateTensor (fin4Equiv x).1 else 0

/-- The bond-3 two-qubit tensor `|0⋯0⟩ ⊗ |ψ(A)⟩` on `Fin 4` (trivial on the symmetric qubit,
carrying the bond-3 state on the spectator qubit so both endpoints share bond dimension `3`). -/
def stabilizedZeroTensor : MPSTensor 4 3 :=
  fun x ↦ if (fin4Equiv x).1 = 0 then stateTensor (fin4Equiv x).2 else 0

private lemma ite_zero_apply {α β : Type*} (p : Prop) [Decidable p]
    (M : Matrix α β ℂ) (r : α) (c : β) :
    (if p then M else 0) r c = if p then M r c else 0 := by
  split_ifs <;> rfl

private lemma sum_spectator_filter (b₁ b₂ : Fin 2) (f g : Fin 2 → ℂ) :
    (∑ k : Fin 4, (if b₁ = (fin4Equiv k).2 then f (fin4Equiv k).1 else 0) *
      (if (fin4Equiv k).2 = b₂ then g (fin4Equiv k).1 else 0)) =
      if b₁ = b₂ then ∑ a : Fin 2, f a * g a else 0 := by
  rw [Fintype.sum_equiv fin4Equiv _ (fun k ↦ (if b₁ = k.2 then f k.1 else 0) *
    (if k.2 = b₂ then g k.1 else 0)) (fun _ ↦ rfl)]
  split_ifs with hp
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single b₁]
    · simp only [hp, ↓reduceIte]
    · intro b _ hb; simp only [hb.symm, ↓reduceIte, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) hp
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

private lemma evalWord_map_of_forall {α β : Type*} {D : ℕ}
    {T : MPTensor α (Fin D)} {S : MPTensor β (Fin D)} (φ : α → β) {w : List α}
    (h : ∀ x ∈ w, T x = S (φ x)) :
    Kraus.evalWord T w = Kraus.evalWord S (w.map φ) := by
  induction w with
  | nil => simp
  | cons x t ih =>
    rw [Kraus.evalWord_cons, List.map_cons, Kraus.evalWord_cons,
      h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

private theorem isNormal_of_subalphabet {α β : Type*} {D : ℕ}
    {A : MPTensor α (Fin D)} {B : MPTensor β (Fin D)}
    (f : α → β) (hf : ∀ a, B (f a) = A a) (hA : Kraus.IsNormal A) :
    Kraus.IsNormal B := by
  obtain ⟨L, hLpos, hLinj⟩ := hA
  refine ⟨L, hLpos, eq_top_iff.mpr fun X _ ↦ Submodule.span_mono ?_ (hLinj ▸ Submodule.mem_top)⟩
  rintro M ⟨σ, rfl⟩
  refine ⟨f ∘ σ, ?_⟩
  dsimp only
  rw [← List.map_ofFn]
  generalize List.ofFn σ = w
  induction w with
  | nil => simp
  | cons a t ih => simp [Kraus.evalWord_cons, hf a, ih]

private lemma evalWord_eq_zero_of_mem {α : Type*} {D : ℕ}
    {T : MPTensor α (Fin D)} {w : List α} {a : α} (ha : a ∈ w) (h0 : T a = 0) :
    Kraus.evalWord T w = 0 := by
  induction w with
  | nil => cases ha
  | cons x t ih =>
    rw [Kraus.evalWord_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · rw [h0, Matrix.zero_mul]
    · rw [ih ht, Matrix.mul_zero]

theorem stabilizedStateTensor_isNormal : Kraus.IsNormal stabilizedStateTensor :=
  isNormal_of_subalphabet (fun a : Fin 2 ↦ fin4Equiv.symm (a, 0))
    (fun _ ↦ by simp [stabilizedStateTensor]) stateTensor_isNormal

theorem stabilizedZeroTensor_isNormal : Kraus.IsNormal stabilizedZeroTensor :=
  isNormal_of_subalphabet (fun a : Fin 2 ↦ fin4Equiv.symm (0, a))
    (fun _ ↦ by simp [stabilizedZeroTensor]) stateTensor_isNormal

set_option backward.isDefEq.respectTransparency false in
private theorem mpo_combinedFamilyWithSpectator {N : ℕ} [NeZero N]
    (g : Multiplicative (ZMod 2 × ZMod 2)) (s t : Fin N → Fin 4) :
    mpo (combinedFamilyWithSpectator.tensor g) N s t =
      if (fun k ↦ (fin4Equiv (s k)).2) = (fun k ↦ (fin4Equiv (t k)).2) then
        mpo (combinedFamily.tensor g) N
          (fun k ↦ (fin4Equiv (s k)).1) (fun k ↦ (fin4Equiv (t k)).1)
      else 0 := by
  simp only [mpo_apply, mpoMatrixEntry, MPOTensor.evalWord_ofFn]
  split_ifs with h2
  · congr 1; congr 1
    refine List.ext_getElem (by simp) fun n h1 _ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hEq : (fin4Equiv (s ⟨n, by simpa only [List.length_ofFn] using h1⟩)).2 =
        (fin4Equiv (t ⟨n, by simpa only [List.length_ofFn] using h1⟩)).2 :=
      congrFun h2 ⟨n, by simpa only [List.length_ofFn] using h1⟩
    simp only [combinedFamilyWithSpectator, hEq, ↓reduceIte]
  · obtain ⟨k, hk⟩ : ∃ k : Fin N, (fin4Equiv (s k)).2 ≠ (fin4Equiv (t k)).2 := by
      by_contra hall; push Not at hall; exact h2 (funext hall)
    have hmem : (0 : Matrix (Fin (combinedFamilyWithSpectator.bondDim g))
        (Fin (combinedFamilyWithSpectator.bondDim g)) ℂ) ∈
        List.ofFn fun i : Fin N ↦ combinedFamilyWithSpectator.tensor g (s i, t i) :=
      List.mem_ofFn.mpr ⟨k, by simp only [combinedFamilyWithSpectator, hk, ↓reduceIte]⟩
    rw [List.prod_eq_zero hmem, Matrix.trace_zero]

/-- `combinedFamilyWithSpectator` is an exact normal MPO representation of `ℤ₂ × ℤ₂`. -/
theorem combinedFamilyWithSpectator_isNormalRepresentation :
    combinedFamilyWithSpectator.IsNormalRepresentation where
  isNormal g :=
    isNormal_of_subalphabet (fun p : Fin 2 × Fin 2 ↦ (fin4Equiv.symm (p.1, 0),
        fin4Equiv.symm (p.2, 0)))
      (fun _ ↦ by simp [combinedFamilyWithSpectator])
      (combinedFamily_isNormalRepresentation.isNormal g)
  operator_mul g h N hN := by
    have : NeZero N := ⟨by omega⟩
    ext s t
    rw [Matrix.mul_apply, mpo_combinedFamilyWithSpectator]
    split_ifs with h2
    · have hmul := congrFun (congrFun (combinedFamily_isNormalRepresentation.operator_mul g h N hN)
        (fun k ↦ (fin4Equiv (s k)).1)) (fun k ↦ (fin4Equiv (t k)).1)
      rw [Matrix.mul_apply] at hmul; rw [← hmul]
      let emb : (Fin N → Fin 2) → (Fin N → Fin 4) :=
        fun u k ↦ fin4Equiv.symm (u k, (fin4Equiv (s k)).2)
      have hemb_inj : Function.Injective emb := fun u v huv ↦ funext fun k ↦ by
        have hk := congrArg fin4Equiv (congrFun huv k)
        simpa [emb] using congrArg Prod.fst hk
      let F : (Fin N → Fin 4) → ℂ := fun r ↦
        mpo (combinedFamilyWithSpectator.tensor g) N s r *
          mpo (combinedFamilyWithSpectator.tensor h) N r t
      have hsub : ∑ r : Fin N → Fin 4, F r = ∑ r ∈ Finset.univ.image emb, F r := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
        have hne : (fun k ↦ (fin4Equiv (s k)).2) ≠ (fun k ↦ (fin4Equiv (r k)).2) := by
          intro heq; apply hr
          refine Finset.mem_image.mpr ⟨fun k ↦ (fin4Equiv (r k)).1, Finset.mem_univ _,
            funext fun k ↦ fin4Equiv.injective ?_⟩
          simp only [emb, Equiv.apply_symm_apply]
          exact Prod.ext rfl (congrFun heq k)
        dsimp only [F]; rw [mpo_combinedFamilyWithSpectator]; simp only [hne, ↓reduceIte, zero_mul]
      rw [hsub, Finset.sum_image (fun _ _ _ _ he ↦ hemb_inj he)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [F]
      rw [mpo_combinedFamilyWithSpectator, mpo_combinedFamilyWithSpectator]
      have h2l : (fun k ↦ (fin4Equiv (s k)).2) = (fun k ↦ (fin4Equiv (emb u k)).2) :=
        funext fun k ↦ by simp [emb]
      have h2r : (fun k ↦ (fin4Equiv (emb u k)).2) = (fun k ↦ (fin4Equiv (t k)).2) :=
        h2l.symm.trans h2
      have hu : (fun k ↦ (fin4Equiv (emb u k)).1) = u := funext fun k ↦ by simp [emb]
      simp only [h2l, h2r, hu, ↓reduceIte]
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [mpo_combinedFamilyWithSpectator, mpo_combinedFamilyWithSpectator]
      split_ifs with ha hb
      · exact absurd (ha.trans hb) h2
      all_goals simp

private theorem mpv_stabilizedStateTensor {N : ℕ} (σ : Fin N → Fin 4) :
    mpv stabilizedStateTensor σ =
      if (fun k ↦ (fin4Equiv (σ k)).2) = 0 then
        mpv stateTensor (fun k ↦ (fin4Equiv (σ k)).1)
      else 0 := by
  simp only [mpv_eq, coeff_eq, MPSTensor.evalWord_ofFn_eq_prod]
  split_ifs with h0
  · congr 1; congr 1
    refine List.ext_getElem (by simp) fun n h1 _ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have he : (fin4Equiv (σ ⟨n, by simpa only [List.length_ofFn] using h1⟩)).2 = 0 :=
      congrFun h0 ⟨n, by simpa only [List.length_ofFn] using h1⟩
    simp only [stabilizedStateTensor, he, ↓reduceIte]
  · obtain ⟨k, hk⟩ : ∃ k : Fin N, (fin4Equiv (σ k)).2 ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (funext hall)
    rw [List.prod_eq_zero (List.mem_ofFn.mpr
      ⟨k, by simp only [stabilizedStateTensor, hk, ↓reduceIte]⟩), Matrix.trace_zero]

private theorem mpv_stabilizedZeroTensor {N : ℕ} (σ : Fin N → Fin 4) :
    mpv stabilizedZeroTensor σ =
      if (fun k ↦ (fin4Equiv (σ k)).1) = 0 then
        mpv stateTensor (fun k ↦ (fin4Equiv (σ k)).2)
      else 0 := by
  simp only [mpv_eq, coeff_eq, MPSTensor.evalWord_ofFn_eq_prod]
  split_ifs with h0
  · congr 1; congr 1
    refine List.ext_getElem (by simp) fun n h1 _ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have he : (fin4Equiv (σ ⟨n, by simpa only [List.length_ofFn] using h1⟩)).1 = 0 :=
      congrFun h0 ⟨n, by simpa only [List.length_ofFn] using h1⟩
    simp only [stabilizedZeroTensor, he, ↓reduceIte]
  · obtain ⟨k, hk⟩ : ∃ k : Fin N, (fin4Equiv (σ k)).1 ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (funext hall)
    rw [List.prod_eq_zero (List.mem_ofFn.mpr
      ⟨k, by simp only [stabilizedZeroTensor, hk, ↓reduceIte]⟩), Matrix.trace_zero]

theorem fixesMPV_combinedFamilyWithSpectator_stabilizedStateTensor :
    ∀ g, FixesMPV (combinedFamilyWithSpectator.tensor g) stabilizedStateTensor := by
  intro g N hN
  have : NeZero N := ⟨by omega⟩
  ext σ
  rw [Matrix.mulVec, dotProduct, mpv_stabilizedStateTensor]
  have hfix := congrFun (fixesMPV_combinedFamily_stateTensor g N hN)
    (fun k ↦ (fin4Equiv (σ k)).1)
  rw [mpo_combinedFamily, Matrix.mulVec_diagonal] at hfix
  split_ifs with h0
  · rw [Finset.sum_eq_single σ]
    · simp only [mpo_combinedFamilyWithSpectator, ↓reduceIte, mpo_combinedFamily,
        Matrix.diagonal_apply_eq, mpv_stabilizedStateTensor, h0]
      exact hfix
    · intro τ _ hτ
      rw [mpo_combinedFamilyWithSpectator]
      split_ifs with h2
      · have h1ne : (fun k ↦ (fin4Equiv (σ k)).1) ≠ (fun k ↦ (fin4Equiv (τ k)).1) := fun h1 ↦
          hτ (funext fun k ↦ fin4Equiv.injective
            (Prod.ext (congrFun h1 k) (congrFun h2 k))).symm
        rw [mpo_combinedFamily, Matrix.diagonal_apply_ne _ h1ne, zero_mul]
      · exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ σ) h
  · refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [mpo_combinedFamilyWithSpectator, mpv_stabilizedStateTensor]
    split_ifs with h2 hτ0
    · exact absurd (h2.trans hτ0) h0
    all_goals simp

theorem fixesMPV_combinedFamilyWithSpectator_stabilizedZeroTensor :
    ∀ g, FixesMPV (combinedFamilyWithSpectator.tensor g) stabilizedZeroTensor := by
  intro g N hN
  have : NeZero N := ⟨by omega⟩
  ext σ
  rw [Matrix.mulVec, dotProduct, mpv_stabilizedZeroTensor]
  split_ifs with h0
  · rw [Finset.sum_eq_single σ]
    · simp only [mpo_combinedFamilyWithSpectator, ↓reduceIte, mpo_combinedFamily,
        Matrix.diagonal_apply_eq, mpv_stabilizedZeroTensor, h0]
      have hone : (∏ k : Fin N, splitLegPhase g ((0 : Fin N → Fin 2) k)
          ((0 : Fin N → Fin 2) (k + 1))) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by simp [splitLegPhase, zSign, czSign]
      rw [hone, one_mul]
    · intro τ _ hτ
      rw [mpo_combinedFamilyWithSpectator]
      split_ifs with h2
      · have h1ne : (fun k ↦ (fin4Equiv (σ k)).1) ≠ (fun k ↦ (fin4Equiv (τ k)).1) := fun h1 ↦
          hτ (funext fun k ↦ fin4Equiv.injective
            (Prod.ext (congrFun h1 k) (congrFun h2 k))).symm
        rw [mpo_combinedFamily, Matrix.diagonal_apply_ne _ h1ne, zero_mul]
      · exact zero_mul _
    · intro h; exact absurd (Finset.mem_univ σ) h
  · refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [mpo_combinedFamilyWithSpectator, mpv_stabilizedZeroTensor]
    split_ifs with h2 hτ0
    · have h1ne : (fun k ↦ (fin4Equiv (σ k)).1) ≠ (fun k ↦ (fin4Equiv (τ k)).1) := by rwa [hτ0]
      rw [mpo_combinedFamily, Matrix.diagonal_apply_ne _ h1ne, zero_mul]
    all_goals simp

set_option backward.isDefEq.respectTransparency false in
private theorem mulTensor_combinedFamilyWithSpectator (g h : Multiplicative (ZMod 2 × ZMod 2))
    (p : Fin 4 × Fin 4) :
    mulTensor (combinedFamilyWithSpectator.tensor g)
        (combinedFamilyWithSpectator.tensor h) p =
      if (fin4Equiv p.1).2 = (fin4Equiv p.2).2 then
        mulTensor (combinedFamily.tensor g) (combinedFamily.tensor h)
          ((fin4Equiv p.1).1, (fin4Equiv p.2).1)
      else 0 := by
  rcases p with ⟨p1, p2⟩
  refine Matrix.ext fun (i j : Fin (combinedFamily.bondDim g * combinedFamily.bondDim h)) ↦ ?_
  simp only [mulTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    combinedFamilyWithSpectator, ite_zero_apply]
  exact (sum_spectator_filter (fin4Equiv p1).2 (fin4Equiv p2).2
    (fun a ↦ combinedFamily.tensor g ((fin4Equiv p1).1, a)
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
    (fun a ↦ combinedFamily.tensor h (a, (fin4Equiv p2).1)
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)).trans (by split_ifs <;> rfl)

set_option backward.isDefEq.respectTransparency false in
private def combinedSpectatorFusionData : FusionData combinedFamilyWithSpectator where
  V := combinedFusionData.V
  W := combinedFusionData.W
  isReduction g h := by
    refine ⟨(combinedFusionData.isReduction g h).mul_eq_one, fun w ↦ ?_⟩
    by_cases hall : ∀ p ∈ w, (fin4Equiv p.1).2 = (fin4Equiv p.2).2
    · have hB := evalWord_map_of_forall
        (T := mulTensor (combinedFamilyWithSpectator.tensor g)
          (combinedFamilyWithSpectator.tensor h))
        (S := mulTensor (combinedFamily.tensor g) (combinedFamily.tensor h))
        (fun p : Fin 4 × Fin 4 ↦ ((fin4Equiv p.1).1, (fin4Equiv p.2).1)) (w := w)
        fun p hp ↦ by rw [mulTensor_combinedFamilyWithSpectator]; simp only [hall p hp, ↓reduceIte]
      have hA := evalWord_map_of_forall
        (T := combinedFamilyWithSpectator.tensor (g * h))
        (S := combinedFamily.tensor (g * h))
        (fun p : Fin 4 × Fin 4 ↦ ((fin4Equiv p.1).1, (fin4Equiv p.2).1)) (w := w)
        fun p hp ↦ by simp only [combinedFamilyWithSpectator, hall p hp, ↓reduceIte]
      rw [hB, hA]; exact (combinedFusionData.isReduction g h).evalWord _
    · push Not at hall; obtain ⟨p, hpw, hp⟩ := hall
      have hB : Kraus.evalWord (mulTensor (combinedFamilyWithSpectator.tensor g)
          (combinedFamilyWithSpectator.tensor h)) w = 0 :=
        evalWord_eq_zero_of_mem hpw (by
          rw [mulTensor_combinedFamilyWithSpectator]; simp only [hp, ↓reduceIte])
      have hA : Kraus.evalWord (combinedFamilyWithSpectator.tensor (g * h)) w = 0 :=
        evalWord_eq_zero_of_mem hpw (by simp only [combinedFamilyWithSpectator, hp, ↓reduceIte])
      rw [hB, hA, Matrix.mul_zero, Matrix.zero_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem actTensor_stabilizedStateTensor (g : Multiplicative (ZMod 2 × ZMod 2))
    (x : Fin 4) :
    actTensor (combinedFamilyWithSpectator.tensor g) stabilizedStateTensor x =
      if (fin4Equiv x).2 = 0 then
        actTensor (combinedFamily.tensor g) stateTensor (fin4Equiv x).1
      else 0 := by
  refine Matrix.ext fun (i j : Fin (combinedFamily.bondDim g * 3)) ↦ ?_
  simp only [actTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    combinedFamilyWithSpectator, stabilizedStateTensor, ite_zero_apply]
  exact (sum_spectator_filter (fin4Equiv x).2 0
    (fun a ↦ combinedFamily.tensor g ((fin4Equiv x).1, a)
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
    (fun a ↦ stateTensor a (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)).trans
    (by split_ifs <;> rfl)

set_option backward.isDefEq.respectTransparency false in
private def stabilizedStateActionData :
    ActionData combinedFamilyWithSpectator stabilizedStateTensor where
  V := combinedStateActionData.V
  W := combinedStateActionData.W
  isReduction g := by
    refine ⟨(combinedStateActionData.isReduction g).mul_eq_one, fun w ↦ ?_⟩
    by_cases hall : ∀ x ∈ w, (fin4Equiv x).2 = 0
    · have hB := evalWord_map_of_forall
        (T := actTensor (combinedFamilyWithSpectator.tensor g) stabilizedStateTensor)
        (S := actTensor (combinedFamily.tensor g) stateTensor)
        (fun x : Fin 4 ↦ (fin4Equiv x).1) (w := w)
        fun x hx ↦ by rw [actTensor_stabilizedStateTensor]; simp only [hall x hx, ↓reduceIte]
      have hA := evalWord_map_of_forall
        (T := stabilizedStateTensor) (S := stateTensor)
        (fun x : Fin 4 ↦ (fin4Equiv x).1) (w := w)
        fun x hx ↦ by simp only [stabilizedStateTensor, hall x hx, ↓reduceIte]
      rw [hB, hA]; exact (combinedStateActionData.isReduction g).evalWord _
    · push Not at hall; obtain ⟨x, hxw, hx⟩ := hall
      have hB : Kraus.evalWord (actTensor (combinedFamilyWithSpectator.tensor g)
          stabilizedStateTensor) w = 0 :=
        evalWord_eq_zero_of_mem hxw (by
          rw [actTensor_stabilizedStateTensor]; simp only [hx, ↓reduceIte])
      have hA : Kraus.evalWord stabilizedStateTensor w = 0 :=
        evalWord_eq_zero_of_mem hxw (by simp only [stabilizedStateTensor, hx, ↓reduceIte])
      rw [hB, hA, Matrix.mul_zero, Matrix.zero_mul]

private def specZeroV (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Matrix (Fin 3) (Fin (combinedFamilyWithSpectator.bondDim g * 3)) ℂ :=
  Matrix.of fun r p ↦
    if (finProdFinEquiv.symm p).1.val = 0 ∧ (finProdFinEquiv.symm p).2 = r then 1 else 0

private def specZeroW (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Matrix (Fin (combinedFamilyWithSpectator.bondDim g * 3)) (Fin 3) ℂ :=
  Matrix.of fun p r ↦ if (finProdFinEquiv.symm p).2 = r then 1 else 0

private def tensor00 (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Matrix (Fin (combinedFamilyWithSpectator.bondDim g))
      (Fin (combinedFamilyWithSpectator.bondDim g)) ℂ :=
  combinedFamily.tensor g (0, 0)

private lemma combinedLabelRational_10 (p q : Fin 2) :
    combinedLabelRational p q 1 0 = 0 := by
  fin_cases p <;> fin_cases q <;> ext l r <;> fin_cases l <;> fin_cases r <;>
    simp [combinedLabelRational]

private lemma combinedLabelRational_00 (p q : Fin 2) (l r : Fin (czBondDim q)) :
    combinedLabelRational p q 0 0 l r = if r.val = 0 then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> fin_cases l <;> fin_cases r <;>
    simp [combinedLabelRational]

private lemma combinedFusionV_row0 (q1 q2 : Fin 2) (hpos : 0 < czBondDim (q1 + q2))
    (x : Fin (czBondDim q1 * czBondDim q2)) :
    combinedFusionV q1 q2 ⟨0, hpos⟩ x =
      if (finProdFinEquiv.symm x).1.val = 0 ∧ (finProdFinEquiv.symm x).2.val = 0 then 1
      else 0 := by
  fin_cases q1 <;> fin_cases q2 <;> fin_cases x <;>
    dsimp [combinedFusionV, czBondDim, finProdFinEquiv_symm_apply] <;> decide

set_option backward.isDefEq.respectTransparency false in
private theorem combinedFamily_tensor_zero_col (g : Multiplicative (ZMod 2 × ZMod 2)) (i : Fin 2) :
    combinedFamily.tensor g (i, 0) = if i = 0 then combinedFamily.tensor g (0, 0) else 0 := by
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    rw [← complexOfRing_combinedRationalTensor, combinedRationalTensor, combinedLabelRational_10]
    ext l r; simp [Matrix.complexOfRing]

set_option backward.isDefEq.respectTransparency false in
private theorem tensor00_pow_row0_sum (g : Multiplicative (ZMod 2 × ZMod 2)) (n : ℕ) :
    (∑ b : Fin (combinedFamilyWithSpectator.bondDim g),
      ((tensor00 g) ^ n) ⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩ b) = 1 := by
  have h1 : ∀ l r, tensor00 g l r = if r.val = 0 then 1 else 0 := by
    intro l r; dsimp only [tensor00]
    rw [← complexOfRing_combinedRationalTensor, combinedRationalTensor,
      Matrix.complexOfRing_apply, combinedLabelRational_00]
    split_ifs <;> simp
  cases n with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single ⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩]
    · simp
    · intro b _ hb; exact Matrix.one_apply_ne hb.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n =>
    have hpow : ∀ m : ℕ, (tensor00 g) ^ (m + 1) = tensor00 g := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih]; ext l r
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩]
        · rw [h1, h1, h1]; simp
        · intro b _ hb
          have hb0 : b.val ≠ 0 := fun hv ↦ hb (Fin.ext hv)
          rw [h1 l b]; simp [hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpow n, Finset.sum_eq_single ⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩]
    · rw [h1]; simp
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun hv ↦ hb (Fin.ext hv)
      rw [h1]; simp [hb0]
    · intro h; exact absurd (Finset.mem_univ _) h

set_option backward.isDefEq.respectTransparency false in
private theorem actTensor_stabilizedZeroTensor (g : Multiplicative (ZMod 2 × ZMod 2)) (x : Fin 4) :
    actTensor (combinedFamilyWithSpectator.tensor g) stabilizedZeroTensor x =
      if (fin4Equiv x).1 = 0 then
        (tensor00 g ⊗ₖ stateTensor (fin4Equiv x).2).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm
      else 0 := by
  ext i j
  simp only [actTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    combinedFamilyWithSpectator, stabilizedZeroTensor, ite_zero_apply, tensor00]
  rw [Finset.sum_eq_single (fin4Equiv.symm (0, (fin4Equiv x).2))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rw [combinedFamily_tensor_zero_col]; split_ifs <;> simp
  · intro k _ hk
    by_cases h1 : (fin4Equiv k).1 = 0
    · have h2 : (fin4Equiv x).2 ≠ (fin4Equiv k).2 := fun he ↦ hk (fin4Equiv.injective (by
        simp only [Equiv.apply_symm_apply]; exact Prod.ext h1 he.symm))
      simp only [h2, ↓reduceIte, zero_mul]
    · simp only [h1, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem specZeroV_mul_apply {g : Multiplicative (ZMod 2 × ZMod 2)} {n : Type*}
    (M : Matrix (Fin (combinedFamilyWithSpectator.bondDim g * 3)) n ℂ) (r : Fin 3) (k : n) :
    (specZeroV g * M) r k =
      M (finProdFinEquiv (⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩, r)) k := by
  rw [Matrix.mul_apply]
  let p0 : Fin (combinedFamilyWithSpectator.bondDim g * 3) :=
    finProdFinEquiv (⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩, r)
  rw [Finset.sum_eq_single p0]
  · simp [specZeroV, p0]
  · intro q _ hq
    simp only [specZeroV, Matrix.of_apply]
    split_ifs with h1
    · exfalso; apply hq
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext (Fin.ext h1.1) h1.2
    · exact zero_mul _
  · intro h; exact absurd (Finset.mem_univ _) h

private def stabilizedZeroActionData :
    ActionData combinedFamilyWithSpectator stabilizedZeroTensor where
  V := specZeroV
  W := specZeroW
  isReduction g := by
    have hVW : specZeroV g * specZeroW g = 1 := by
      ext r₁ r₂; rw [specZeroV_mul_apply, Matrix.one_apply]; simp [specZeroW]
    refine ⟨hVW, fun w ↦ ?_⟩
    by_cases hall : ∀ x ∈ w, (fin4Equiv x).1 = 0
    · have hB : Kraus.evalWord (actTensor (combinedFamilyWithSpectator.tensor g)
          stabilizedZeroTensor) w =
          (((tensor00 g) ^ w.length) ⊗ₖ
            Kraus.evalWord stateTensor (w.map fun x ↦ (fin4Equiv x).2)).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
        induction w with
        | nil =>
          ext i j
          rw [Kraus.evalWord_nil, List.map_nil, Kraus.evalWord_nil, List.length_nil, pow_zero,
            Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply,
            Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ↓reduceIte]
            by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
            · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 ↦
                hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
              simp only [h1, h2, ↓reduceIte, mul_zero]
            · simp only [h1, ↓reduceIte, zero_mul]
        | cons x t ih =>
          rw [Kraus.evalWord_cons, List.map_cons, Kraus.evalWord_cons, List.length_cons,
            pow_succ', actTensor_stabilizedZeroTensor,
            ih fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)]
          simp only [hall x List.mem_cons_self, ↓reduceIte]
          ext i j
          rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
          simp_rw [Matrix.submatrix_apply]
          have heq := Fintype.sum_equiv finProdFinEquiv.symm
            (fun k ↦ (tensor00 g ⊗ₖ stateTensor (fin4Equiv x).2)
                (finProdFinEquiv.symm i) (finProdFinEquiv.symm k) *
              (((tensor00 g) ^ t.length) ⊗ₖ
                Kraus.evalWord stateTensor (t.map fun y ↦ (fin4Equiv y).2))
                (finProdFinEquiv.symm k) (finProdFinEquiv.symm j))
            (fun k ↦ (tensor00 g ⊗ₖ stateTensor (fin4Equiv x).2) (finProdFinEquiv.symm i) k *
              (((tensor00 g) ^ t.length) ⊗ₖ
                Kraus.evalWord stateTensor (t.map fun y ↦ (fin4Equiv y).2)) k
                (finProdFinEquiv.symm j))
            (fun _ ↦ rfl)
          rw [heq, Fintype.sum_prod_type]
          simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have hA := evalWord_map_of_forall
        (T := stabilizedZeroTensor) (S := stateTensor)
        (fun x : Fin 4 ↦ (fin4Equiv x).2) (w := w)
        fun x hx ↦ by simp only [stabilizedZeroTensor, hall x hx, ↓reduceIte]
      rw [hB, hA]
      ext r₁ r₂
      rw [Matrix.mul_apply]
      have hrow : ∀ k : Fin (combinedFamilyWithSpectator.bondDim g * 3),
          (specZeroV g * (((tensor00 g) ^ w.length) ⊗ₖ
            Kraus.evalWord stateTensor (w.map fun x ↦ (fin4Equiv x).2)).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm) r₁ k =
          ((tensor00 g) ^ w.length) ⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩
              (finProdFinEquiv.symm k).1 *
            Kraus.evalWord stateTensor (w.map fun x ↦ (fin4Equiv x).2) r₁
              (finProdFinEquiv.symm k).2 := fun k ↦ by
        rw [specZeroV_mul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.kroneckerMap_apply]
      simp_rw [hrow]
      have heq := Fintype.sum_equiv finProdFinEquiv.symm
        (fun k ↦ ((tensor00 g) ^ w.length) ⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩
            (finProdFinEquiv.symm k).1 *
            Kraus.evalWord stateTensor (w.map fun x ↦ (fin4Equiv x).2) r₁
              (finProdFinEquiv.symm k).2 * specZeroW g k r₂)
        (fun k ↦ ((tensor00 g) ^ w.length) ⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩ k.1 *
            Kraus.evalWord stateTensor (w.map fun x ↦ (fin4Equiv x).2) r₁ k.2 *
            if k.2 = r₂ then 1 else 0)
        (fun _ ↦ rfl)
      rw [heq, Fintype.sum_prod_type]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_mul, tensor00_pow_row0_sum, one_mul]
    · push Not at hall; obtain ⟨x, hxw, hx⟩ := hall
      have hB : Kraus.evalWord (actTensor (combinedFamilyWithSpectator.tensor g)
          stabilizedZeroTensor) w = 0 :=
        evalWord_eq_zero_of_mem hxw (by
          rw [actTensor_stabilizedZeroTensor]; simp only [hx, ↓reduceIte])
      have hA : Kraus.evalWord stabilizedZeroTensor w = 0 :=
        evalWord_eq_zero_of_mem hxw (by simp only [stabilizedZeroTensor, hx, ↓reduceIte])
      rw [hB, hA, Matrix.mul_zero, Matrix.zero_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem stabilizedStateActionData_lSymbol (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    ((PermutationCochains.twoCochainEquiv.symm
      (stabilizedStateActionData.lSymbol combinedSpectatorFusionData) () g h : ℂˣ) : ℂ) =
      (combinedStateLValue g h : ℂ) := by
  symm
  apply ActionData.eq_lSymbol_of_isDressedProportional combinedSpectatorFusionData
    stabilizedStateActionData stabilizedStateTensor_isNormal (by decide)
    fixesMPV_combinedFamilyWithSpectator_stabilizedStateTensor g h
  have hact_eq (x : Fin 4) :
      actTensor (mulTensor (combinedFamilyWithSpectator.tensor g)
        (combinedFamilyWithSpectator.tensor h)) stabilizedStateTensor x =
        if (fin4Equiv x).2 = 0 then
          actTensor (mulTensor (combinedFamily.tensor g) (combinedFamily.tensor h))
            stateTensor (fin4Equiv x).1
        else 0 := by
    refine Matrix.ext fun (i j : Fin (combinedFamily.bondDim g * combinedFamily.bondDim h * 3)) ↦ ?_
    simp only [actTensor_apply, mulTensor_combinedFamilyWithSpectator, Matrix.submatrix_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, stabilizedStateTensor, ite_zero_apply]
    exact (sum_spectator_filter (fin4Equiv x).2 0
      (fun a ↦ mulTensor (combinedFamily.tensor g) (combinedFamily.tensor h)
        ((fin4Equiv x).1, a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
      (fun a ↦ stateTensor a (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)).trans
      (by split_ifs <;> rfl)
  obtain ⟨N0, hN0⟩ := combinedStateActionData.isDressedProportional_lSymbol
    (fd := combinedFusionData) stateTensor_isNormal fixesMPV_combinedFamily_stateTensor () g h
  refine ⟨N0, fun w hw ↦ ?_⟩
  by_cases hall : ∀ x ∈ w, (fin4Equiv x).2 = 0
  · have hW := evalWord_map_of_forall
      (T := actTensor (mulTensor (combinedFamilyWithSpectator.tensor g)
        (combinedFamilyWithSpectator.tensor h)) stabilizedStateTensor)
      (S := actTensor (mulTensor (combinedFamily.tensor g) (combinedFamily.tensor h)) stateTensor)
      (fun x : Fin 4 ↦ (fin4Equiv x).1) (w := w)
      fun x hx ↦ by rw [hact_eq]; simp only [hall x hx, ↓reduceIte]
    rw [hW]
    have hres := hN0 (w.map fun x ↦ (fin4Equiv x).1) (by simpa using hw)
    rwa [combinedStateActionData_lSymbol] at hres
  · push Not at hall; obtain ⟨x, hxw, hx⟩ := hall
    have hW : Kraus.evalWord (actTensor (mulTensor (combinedFamilyWithSpectator.tensor g)
        (combinedFamilyWithSpectator.tensor h)) stabilizedStateTensor) w = 0 :=
      evalWord_eq_zero_of_mem hxw (by rw [hact_eq]; simp only [hx, ↓reduceIte])
    rw [hW, Matrix.mul_zero, Matrix.mul_zero, smul_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem stabilizedZeroActionData_actV_eq_fuseV (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    stabilizedZeroActionData.actV g h =
      stabilizedZeroActionData.fuseV combinedSpectatorFusionData g h := by
  ext r c
  have hlhs : stabilizedZeroActionData.actV g h r c =
      if (finProdFinEquiv.symm (finProdFinEquiv.symm c).1).1.val = 0 ∧
         (finProdFinEquiv.symm (finProdFinEquiv.symm c).1).2.val = 0 ∧
         (finProdFinEquiv.symm c).2 = r then 1 else 0 := by
    rw [ActionData.actV, Matrix.mul_apply]
    simp only [stabilizedZeroActionData, idKron,
      mulTensorAssocInvMatrix_eq_finCongr, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    let c' : Fin (combinedFamilyWithSpectator.bondDim g *
        (combinedFamilyWithSpectator.bondDim h * 3)) :=
      (finCongr (mul_assoc _ _ _).symm).symm c
    have hc' : finCongr (mul_assoc _ _ _).symm c' = c := Equiv.apply_symm_apply _ c
    rw [Finset.sum_eq_single c']
    · simp only [hc', Option.mem_some_iff, ↓reduceIte, mul_one]
      rw [specZeroV_mul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, specZeroV, Matrix.of_apply]
      have hval : c'.val = c.val := rfl
      have h1 : (finProdFinEquiv.symm c').1.val =
          (finProdFinEquiv.symm (finProdFinEquiv.symm c).1).1.val := by
        change c'.val / (combinedFamilyWithSpectator.bondDim h * 3) =
          (c.val / 3) / combinedFamilyWithSpectator.bondDim h
        rw [hval, Nat.div_div_eq_div_mul, mul_comm 3]
      have h2 : (finProdFinEquiv.symm (finProdFinEquiv.symm c').2).1.val =
          (finProdFinEquiv.symm (finProdFinEquiv.symm c).1).2.val := by
        change (c'.val % (combinedFamilyWithSpectator.bondDim h * 3)) / 3 =
          (c.val / 3) % combinedFamilyWithSpectator.bondDim h
        rw [hval, mul_comm (combinedFamilyWithSpectator.bondDim h) 3, Nat.mod_mul_right_div_self]
      have h3 : (finProdFinEquiv.symm (finProdFinEquiv.symm c').2).2 =
          (finProdFinEquiv.symm c).2 := by
        apply Fin.ext
        change (c'.val % (combinedFamilyWithSpectator.bondDim h * 3)) % 3 = c.val % 3
        rw [hval, Nat.mod_mul_left_mod]
      rw [← h1, ← h2, ← h3]
      by_cases ha : (finProdFinEquiv.symm c').1.val = 0
      · have ha' : (⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩ :
            Fin (combinedFamilyWithSpectator.bondDim g)) = (finProdFinEquiv.symm c').1 :=
          Fin.ext ha.symm
        simp only [ha, ha', ↓reduceIte, one_mul, true_and]
      · have ha' : (⟨0, combinedFamilyWithSpectator.bondDim_pos g⟩ :
            Fin (combinedFamilyWithSpectator.bondDim g)) ≠ (finProdFinEquiv.symm c').1 :=
          fun he ↦ ha (congrArg Fin.val he).symm
        simp only [ha, ha', ↓reduceIte, zero_mul, false_and]
    · intro k _ hk
      have hne : finCongr (mul_assoc _ _ _).symm k ≠ c := fun he ↦
        hk ((finCongr (mul_assoc _ _ _).symm).injective
          (he.trans (Equiv.apply_symm_apply _ _).symm))
      simp only [Option.mem_some_iff, hne, ↓reduceIte, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hrhs : stabilizedZeroActionData.fuseV combinedSpectatorFusionData g h r c =
      if (finProdFinEquiv.symm (finProdFinEquiv.symm c).1).1.val = 0 ∧
         (finProdFinEquiv.symm (finProdFinEquiv.symm c).1).2.val = 0 ∧
         (finProdFinEquiv.symm c).2 = r then 1 else 0 := by
    change (specZeroV (g * h) * kronId (combinedSpectatorFusionData.V g h) 3) r c = _
    rw [specZeroV_mul_apply]
    simp only [kronId, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    have hF0 (x : Fin (combinedFamilyWithSpectator.bondDim g *
        combinedFamilyWithSpectator.bondDim h)) :
        combinedSpectatorFusionData.V g h ⟨0, combinedFamilyWithSpectator.bondDim_pos (g * h)⟩ x =
          if (finProdFinEquiv.symm x).1.val = 0 ∧ (finProdFinEquiv.symm x).2.val = 0 then 1
          else 0 := by
      change (Rat.castHom ℂ) (combinedFusionV g.toAdd.2 h.toAdd.2
          ⟨0, combinedFamily.bondDim_pos (g * h)⟩ x) = _
      rw [combinedFusionV_row0, apply_ite (Rat.castHom ℂ), map_one, map_zero]
      rfl
    rw [hF0]
    by_cases h1 : (finProdFinEquiv.symm (finProdFinEquiv.symm c).1).1.val = 0 ∧
        (finProdFinEquiv.symm (finProdFinEquiv.symm c).1).2.val = 0
    · by_cases h2 : (finProdFinEquiv.symm c).2 = r
      · simp only [h1.1, h1.2, h2, and_true, ↓reduceIte, mul_one]
      · simp only [h1.1, h1.2, h2, Ne.symm h2, true_and, and_false, ↓reduceIte, mul_zero]
    · by_cases h2 : (finProdFinEquiv.symm c).2 = r
      · simp only [h1, h2, and_true, ↓reduceIte, zero_mul]
      · simp only [h1, h2, Ne.symm h2, and_false, ↓reduceIte, zero_mul]
  rw [hlhs, hrhs]

private theorem stabilizedZeroActionData_lSymbol (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    ((PermutationCochains.twoCochainEquiv.symm
      (stabilizedZeroActionData.lSymbol combinedSpectatorFusionData) () g h : ℂˣ) : ℂ) = 1 := by
  symm
  apply ActionData.eq_lSymbol_of_isDressedProportional combinedSpectatorFusionData
    stabilizedZeroActionData stabilizedZeroTensor_isNormal (by decide)
    fixesMPV_combinedFamilyWithSpectator_stabilizedZeroTensor g h
  exact MPTensor.IsDressedProportional.of_forall_mul fun _ ↦ by
    rw [stabilizedZeroActionData_actV_eq_fuseV, one_smul]

/-- **Common-bond-3 fixed-bond continuous symmetric MPS path obstruction.**
On the spectator-stabilized two-qubit physical space `Fin 4` under `combinedFamilyWithSpectator`,
both `stabilizedStateTensor` (`|ψ(A)⟩ ⊗ |0⋯0⟩`) and `stabilizedZeroTensor` (`|0⋯0⟩ ⊗ |ψ(A)⟩`)
are normal invariant `MPSTensor 4 3` tensors of the **exact same bond dimension `D = 3`**, yet no
continuous bond-3 path of normal `combinedFamilyWithSpectator`-invariant tensors with continuous
left action caps connects `stabilizedStateTensor` to `stabilizedZeroTensor`.
Source: `arXiv:2502.20257`, line 3970; `arXiv:2203.12563`, Section 4. -/
theorem not_fixedBond_continuousPath_stabilized_stateTensor_to_zeroState
    (A : unitInterval → MPSTensor 4 3)
    (ad : ∀ t, ActionData combinedFamilyWithSpectator (A t))
    (hcA : Continuous A) (hV : ∀ g, Continuous fun t ↦ (ad t).V g)
    (hA : ∀ t, Kraus.IsNormal (A t))
    (hinv : ∀ t g, FixesMPV (combinedFamilyWithSpectator.tensor g) (A t))
    (h0 : A 0 = stabilizedStateTensor) (h1 : A 1 = stabilizedZeroTensor) :
    False := by
  let hF := combinedFamilyWithSpectator_isNormalRepresentation
  let hZ := stabilizedZeroTensor_isNormal
  let hinvZ := fixesMPV_combinedFamilyWithSpectator_stabilizedZeroTensor
  let fd := combinedSpectatorFusionData
  let zd := stabilizedZeroActionData
  have hend := ActionData.relative_lSymbol_endpoints_H2π_eq hF fd A (fun _ ↦ stabilizedZeroTensor)
    ad (fun _ ↦ zd) hcA continuous_const hV (fun _ ↦ continuous_const) hA (fun _ ↦ hZ)
    (by decide) (by decide) hinv (fun _ ↦ hinvZ)
  have h1_zero : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ActionData.relative_lSymbol_isMulCocycle₂ hF (hA 1) hZ (by decide) (by decide)
        (hinv 1) hinvZ fd (ad 1) zd)) = 0 := by
    rw [relative_lSymbol_H2π_congr_left hF h1 (hA 1) hZ (by decide) (by decide)
      (hinv 1) hinvZ fd (ad 1) zd, H2π_eq_zero_iff_isMulCoboundary₂]
    have hgauge := ActionData.relative_lSymbol_isMulCoboundary₂_div hF hZ hZ (by decide) (by decide)
      hinvZ hinvZ fd fd zd (h1 ▸ ad 1) zd zd
    have hself : (fun p : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) ↦
        PermutationCochains.twoCochainEquiv.symm (zd.lSymbol fd) () p.1 p.2 /
        PermutationCochains.twoCochainEquiv.symm (zd.lSymbol fd) () p.1 p.2) = 1 :=
      funext fun _ ↦ div_self' _
    rwa [hself, div_one] at hgauge
  have h0_ne : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ActionData.relative_lSymbol_isMulCocycle₂ hF (hA 0) hZ (by decide) (by decide)
        (hinv 0) hinvZ fd (ad 0) zd)) ≠ 0 := by
    rw [relative_lSymbol_H2π_congr_left hF h0 (hA 0) hZ (by decide) (by decide)
      (hinv 0) hinvZ fd (ad 0) zd]
    have hcoc_eq : (fun p : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) ↦
        PermutationCochains.twoCochainEquiv.symm
          (stabilizedStateActionData.lSymbol fd) () p.1 p.2 /
        PermutationCochains.twoCochainEquiv.symm (zd.lSymbol fd) () p.1 p.2) =
        combinedRelativeCocycle := by
      funext ⟨g, h⟩; apply Units.ext
      rw [Units.val_div_eq_div_val, stabilizedStateActionData_lSymbol,
        stabilizedZeroActionData_lSymbol, div_one]
      simp [combinedRelativeCocycle, combinedStateLValue]
    have hgauge := ActionData.relative_lSymbol_isMulCoboundary₂_div hF
      stabilizedStateTensor_isNormal hZ (by decide) (by decide)
      fixesMPV_combinedFamilyWithSpectator_stabilizedStateTensor
      hinvZ fd fd stabilizedStateActionData (h0 ▸ ad 0) zd zd
    rw [hcoc_eq] at hgauge
    have h0_H2 : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ hF (h0 ▸ hA 0) hZ (by decide) (by decide)
          (h0 ▸ hinv 0) hinvZ fd (h0 ▸ ad 0) zd)) =
        groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          combinedRelativeCocycle_isCocycle) :=
      (H2π_eq_iff_isMulCoboundary₂_div _ combinedRelativeCocycle_isCocycle).mpr hgauge
    rw [h0_H2]
    exact combinedRelativeCocycle_H2π_ne_zero
  exact h0_ne (hend.symm.trans h1_zero)

end ControlledZGauging
