/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion

/-!
# Normal form and gauge symmetries for `(m, 1)`-compressed subspaces in `M_{m+2}(ℂ)`

Develops the general-dimension (`m ≥ 1`, `d = m + 2 ≥ 3`) block normal form `CodimTwoStd` and its
gauge symmetries for irreducible `(m, 1)`-compressed subspaces of `M_{m+2}(ℂ)`, feeding the
Theorem 4.1 development for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
Theorem 4.1, lines 715--818:

1. `Matrix.CodimTwoStd`: standard `(m, 1)`-compressed block normal form on `M_{m+2}(ℂ)` with
   `v(S) = ℂᵐ`, `f ≢ 0`, and trivial common left and right kernels.
2. `Matrix.exists_conj_codimTwoStd_of_compressed`: every irreducible `(m, 1)`-compressed subspace
   `S ≤ M_{m+2}(ℂ)` (`m ≥ 1`) is conjugate to an irreducible subspace satisfying `CodimTwoStd`.
3. `Matrix.c2ShearConj_codimTwoStd` and `Matrix.c2BlockDiagConj_codimTwoStd`: shear and
   `GL_m(ℂ) ⊕ I_2` gauge transformations preserving `CodimTwoStd`, their coordinate formulas, and
   invariance of `finrank ℂ (S.map (c2ahatLM m))`.

**Scope restriction (codimension-2 `(m, 1)`-compressed normal form):**
Supplies the shared general-`m` normal form and gauge layer for codimension-2 compressed
subspaces; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (mem_map mem_map_of_mem)
open LinearMap (ker mem_ker)
open scoped Matrix BigOperators

namespace Matrix

/-! ## Section 1: Block indices, coordinate linear maps, and `CodimTwoStd` -/

/-- Index `m` (the `W`-coordinate) in `Fin (m + 2)`. -/
abbrev idxW (m : ℕ) : Fin (m + 2) := ⟨m, by omega⟩

/-- Index `m + 1` (the complement coordinate) in `Fin (m + 2)`. -/
abbrev idxE (m : ℕ) : Fin (m + 2) := ⟨m + 1, by omega⟩

/-- Embedding of the first `m` coordinates `Fin m` into `Fin (m + 2)`. -/
abbrev castM {m : ℕ} (j : Fin m) : Fin (m + 2) := ⟨j.1, by omega⟩

/-- Splitting a sum over `Fin (m + 2)` into the first `m` terms plus `idxW m` and `idxE m`. -/
lemma sum_fin_add_two {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin (m + 2) → α) :
    ∑ k : Fin (m + 2), f k = (∑ j : Fin m, f (castM j)) + f (idxW m) + f (idxE m) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

/-- Column-`m` upper `m`-vector `M ↦ (M j m)_{j < m}` on `M_{m+2}(ℂ)`. -/
def c2aLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
  ⟨⟨fun M i => M (castM i) (idxW m), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Column-`(m+1)` upper `m`-vector `M ↦ (M j (m+1))_{j < m}` on `M_{m+2}(ℂ)`. -/
def c2bLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
  ⟨⟨fun M i => M (castM i) (idxE m), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Row-`m` left `m`-vector `M ↦ (M m j)_{j < m}` on `M_{m+2}(ℂ)`. -/
def c2vLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
  ⟨⟨fun M j => M (idxW m) (castM j), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Entry `(m, m)` functional on `M_{m+2}(ℂ)`. -/
def c2cLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ :=
  ⟨⟨fun M => M (idxW m) (idxW m), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Entry `(m, m+1)` functional on `M_{m+2}(ℂ)`. -/
def c2dLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ :=
  ⟨⟨fun M => M (idxW m) (idxE m), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Entry `(m+1, m)` functional on `M_{m+2}(ℂ)`. -/
def c2fLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ :=
  ⟨⟨fun M => M (idxE m) (idxW m), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Entry `(m+1, m+1)` functional on `M_{m+2}(ℂ)`. -/
def c2gLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ :=
  ⟨⟨fun M => M (idxE m) (idxE m), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Full column-`m` coordinate map `M ↦ M · m` on `M_{m+2}(ℂ)`. -/
def c2qLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] (Fin (m + 2) → ℂ) :=
  ⟨⟨fun M i => M i (idxW m), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Full column-`(m+1)` coordinate map `M ↦ M · (m+1)` on `M_{m+2}(ℂ)`. -/
def c2pLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] (Fin (m + 2) → ℂ) :=
  ⟨⟨fun M i => M i (idxE m), fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- Augmented column-`m` map `M ↦ (a(M), f(M)) ∈ ℂ^{m+1}` on `M_{m+2}(ℂ)`. -/
def c2ahatLM (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
  ⟨⟨fun M i => if h : (i : ℕ) < m then M ⟨i.1, by omega⟩ (idxW m) else M (idxE m) (idxW m),
    fun A B => funext fun i => by by_cases h : (i : ℕ) < m <;> simp [h]⟩,
   fun r A => funext fun i => by by_cases h : (i : ℕ) < m <;> simp [h]⟩

/-- Left `(m+2) × m` block projection `Z ↦ (Z i j)_{j < m}` on `M_{m+2}(ℂ)`. -/
def c2piL (m : ℕ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] Matrix (Fin (m + 2)) (Fin m) ℂ :=
  ⟨⟨fun Z => Matrix.of fun i j => Z i (castM j), fun _ _ => Matrix.ext fun _ _ => rfl⟩,
   fun _ _ => Matrix.ext fun _ _ => rfl⟩

@[simp] lemma c2aLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i : Fin m) :
    c2aLM m M i = M (castM i) (idxW m) := rfl
@[simp] lemma c2bLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i : Fin m) :
    c2bLM m M i = M (castM i) (idxE m) := rfl
@[simp] lemma c2vLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (j : Fin m) :
    c2vLM m M j = M (idxW m) (castM j) := rfl
@[simp] lemma c2cLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    c2cLM m M = M (idxW m) (idxW m) := rfl
@[simp] lemma c2dLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    c2dLM m M = M (idxW m) (idxE m) := rfl
@[simp] lemma c2fLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    c2fLM m M = M (idxE m) (idxW m) := rfl
@[simp] lemma c2gLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    c2gLM m M = M (idxE m) (idxE m) := rfl
@[simp] lemma c2qLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i : Fin (m + 2)) :
    c2qLM m M i = M i (idxW m) := rfl
@[simp] lemma c2pLM_apply (m : ℕ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i : Fin (m + 2)) :
    c2pLM m M i = M i (idxE m) := rfl
@[simp] lemma c2piL_apply (m : ℕ) (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i : Fin (m + 2))
    (j : Fin m) : c2piL m Z i j = Z i (castM j) := rfl

lemma c2ahatLM_apply_cast {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i : Fin m) :
    c2ahatLM m M ⟨i.1, by omega⟩ = M (castM i) (idxW m) := by simp [c2ahatLM, i.2]

lemma c2ahatLM_apply_last {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    c2ahatLM m M ⟨m, by omega⟩ = M (idxE m) (idxW m) := by simp [c2ahatLM]

/-- Standard `(m, 1)`-compressed normal form on `M_{m+2}(ℂ)`: every `M ∈ S` maps
`span(e_0,...,e_{m-1})` into `ℂ e_m`, `v(S) = ℂᵐ`, `f ≢ 0`, and `S` has trivial common right and
left kernels. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
structure CodimTwoStd {m : ℕ} (S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)) : Prop where
  /-- Top-left `m × m` block vanishes on `S`. -/
  zero_topLeft : ∀ M ∈ S, ∀ i j : Fin m, M (castM i) (castM j) = 0
  /-- Bottom-left `1 × m` block vanishes on `S`. -/
  zero_botLeft : ∀ M ∈ S, ∀ j : Fin m, M (idxE m) (castM j) = 0
  /-- Row-`m` left block `v` is surjective onto `ℂᵐ`. -/
  v_surj : ∀ w : Fin m → ℂ, ∃ M ∈ S, c2vLM m M = w
  /-- Entry `(m+1, m)` does not vanish identically on `S`. -/
  f_ne_zero : ∃ M ∈ S, c2fLM m M = 1
  /-- Trivial common right kernel. -/
  no_right_ker : ∀ x : Fin (m + 2) → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0
  /-- Trivial common left kernel. -/
  no_left_ker : ∀ y : Fin (m + 2) → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0

lemma CodimTwoStd.zero_left_ne_W {m : ℕ} {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (h : CodimTwoStd S) {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hM : M ∈ S)
    {i : Fin (m + 2)} (hi : i ≠ idxW m) (j : Fin m) : M i (castM j) = 0 := by
  rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with h1 | h2 | h3
  · exact (show i = castM ⟨i.1, h1⟩ from Fin.ext rfl) ▸ h.zero_topLeft M hM ⟨i.1, h1⟩ j
  · exact absurd (Fin.ext h2) hi
  · exact (show i = idxE m from Fin.ext h3) ▸ h.zero_botLeft M hM j

lemma CodimTwoStd.c2piL_mul {m : ℕ} {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (h : CodimTwoStd S) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    {N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hN : N ∈ S) :
    c2piL m (M * N) = Matrix.of (fun i j => c2qLM m M i * c2vLM m N j) := by
  ext i j; simp only [c2piL_apply, Matrix.mul_apply, sum_fin_add_two, Matrix.of_apply,
    c2qLM_apply, c2vLM_apply, h.zero_topLeft N hN _ j, h.zero_botLeft N hN j, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero]

lemma CodimTwoStd.ab_no_ann {m : ℕ} {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
    (h : CodimTwoStd S) (w : Fin m → ℂ)
    (hw : ∀ M ∈ S, w ⬝ᵥ c2aLM m M = 0 ∧ w ⬝ᵥ c2bLM m M = 0) : w = 0 := by
  let y : Fin (m + 2) → ℂ := fun i => if hi : (i : ℕ) < m then w ⟨i.1, hi⟩ else 0
  have hy0 : y = 0 := h.no_left_ker y fun M hM => funext fun j => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sum_fin_add_two, Pi.zero_apply]
    have hW : y (idxW m) = 0 := by simp [y]
    have hE : y (idxE m) = 0 := by simp [y]
    rw [hW, hE, mul_zero, mul_zero, add_zero, add_zero]
    rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with hj | hj | hj
    · exact Finset.sum_eq_zero fun k _ => by
        rw [show j = castM ⟨j.1, hj⟩ from Fin.ext rfl, h.zero_topLeft M hM k ⟨j.1, hj⟩, zero_mul]
    · rw [show j = idxW m from Fin.ext hj]; simpa [y, dotProduct, mul_comm] using (hw M hM).1
    · rw [show j = idxE m from Fin.ext hj]; simpa [y, dotProduct, mul_comm] using (hw M hM).2
  exact funext fun i => by simpa [y, i.2] using congrFun hy0 (castM i)

/-! ## Section 2: Reduction of irreducible `(m, 1)`-compressed subspaces to `CodimTwoStd` -/

/-- Every irreducible `(m, 1)`-compressed subspace `S ≤ M_{m+2}(ℂ)` (`m ≥ 1`) is conjugate to an
irreducible subspace satisfying `CodimTwoStd`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_conj_codimTwoStd_of_compressed {m : ℕ} (hm : 1 ≤ m)
    (S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ))
    (hIrred : ∀ U : Submodule ℂ (Fin (m + 2) → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    {V W : Submodule ℂ (Fin (m + 2) → ℂ)} (hV : finrank ℂ V = m) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    ∃ (P Pinv : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (h1 : P * Pinv = 1) (h2 : Pinv * P = 1),
      let S' := S.map (conjByMat P Pinv h1 h2).toAlgHom.toLinearMap
      (∀ U : Submodule ℂ (Fin (m + 2) → ℂ),
        (∀ M ∈ S', ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤) ∧ CodimTwoStd S' := by
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun hb => by
    rw [hb, finrank_bot] at hW; omega
  have hWsp : Submodule.span ℂ {w} = W := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW))
    (by rw [finrank_span_singleton hw0, hW])
  have hwNotV : w ∉ V := fun hwV => by
    have hWleV : W ≤ V := by rw [← hWsp, Submodule.span_le, Set.singleton_subset_iff]; exact hwV
    rcases hIrred V (fun M hM v hv => hWleV (hComp M hM v hv)) with hbot | htop
    · rw [hbot, finrank_bot] at hV; omega
    · rw [htop, finrank_top, Module.finrank_fin_fun] at hV; omega
  have hVWdim : finrank ℂ (V ⊔ W : Submodule ℂ (Fin (m + 2) → ℂ)) = m + 1 := by
    have hInf : V ⊓ W = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hxV, hxW⟩ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hWsp.symm ▸ hxW)
      by_cases hc : c = 0; · simp [hc]
      · exact absurd (by simpa [hc] using V.smul_mem c⁻¹ hxV) hwNotV
    have hs := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hInf, finrank_bot, add_zero, hV, hW] at hs; exact hs
  obtain ⟨u, huNot⟩ : ∃ u : Fin (m + 2) → ℂ, u ∉ (V ⊔ W : Submodule ℂ (Fin (m + 2) → ℂ)) := by
    by_contra h; push Not at h
    have htop : (V ⊔ W : Submodule ℂ (Fin (m + 2) → ℂ)) = ⊤ := eq_top_iff.mpr fun x _ => h x
    rw [htop, finrank_top, Module.finrank_fin_fun] at hVWdim; omega
  let bV := Module.finBasisOfFinrankEq ℂ V hV
  let cols : Fin (m + 2) → (Fin (m + 2) → ℂ) := fun j =>
    if hj : (j : ℕ) < m then (bV ⟨j.1, hj⟩ : Fin (m + 2) → ℂ)
    else if (j : ℕ) = m then w else u
  have hColsLI : LinearIndependent ℂ cols := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : (∑ j : Fin m, c (castM j) • (bV j : Fin (m + 2) → ℂ)) +
        c (idxW m) • w + c (idxE m) • u = 0 := by
      have h1 : ∑ k : Fin (m + 2), c k • cols k =
          (∑ j : Fin m, c (castM j) • (bV j : Fin (m + 2) → ℂ)) +
          c (idxW m) • w + c (idxE m) • u := by
        rw [sum_fin_add_two, show ∑ j : Fin m, c (castM j) • cols (castM j) =
          ∑ j : Fin m, c (castM j) • (bV j : Fin (m + 2) → ℂ) from
          Finset.sum_congr rfl fun j _ => by simp [cols, j.2]]
        simp [cols]
      exact h1.symm.trans hc
    have hVmem : ∑ j : Fin m, c (castM j) • (bV j : Fin (m + 2) → ℂ) ∈ V :=
      Submodule.sum_mem V fun j _ => V.smul_mem _ (bV j).2
    have hce : c (idxE m) = 0 := by_contra fun hne => huNot <| by
      rw [show u = (-(c (idxE m))⁻¹) •
          ((∑ j : Fin m, c (castM j) • (bV j : Fin (m + 2) → ℂ)) + c (idxW m) • w) from
        funext fun i => by
          have hi := congrFun hsum i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          exact mul_left_cancel₀ hne (by
            rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne]; linear_combination hi)]
      exact (V ⊔ W).smul_mem _ (Submodule.add_mem_sup hVmem (W.smul_mem _ hwW))
    rw [hce, zero_smul, add_zero] at hsum
    have hcw : c (idxW m) = 0 := by_contra fun hne => hwNotV <| by
      rw [show w = (-(c (idxW m))⁻¹) •
          (∑ j : Fin m, c (castM j) • (bV j : Fin (m + 2) → ℂ)) from
        funext fun i => by
          have hi := congrFun hsum i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          exact mul_left_cancel₀ hne (by
            rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne]; linear_combination hi)]
      exact V.smul_mem _ hVmem
    rw [hcw, zero_smul, add_zero] at hsum
    have hcm : ∀ j : Fin m, c (castM j) = 0 := Fintype.linearIndependent_iff.mp
      (bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)) (fun j => c (castM j)) hsum
    intro k; rcases (by omega : (k : ℕ) < m ∨ (k : ℕ) = m ∨ (k : ℕ) = m + 1) with hk | hk | hk
    · exact (show k = castM ⟨k.1, hk⟩ from Fin.ext rfl) ▸ hcm ⟨k.1, hk⟩
    · exact (show k = idxW m from Fin.ext hk) ▸ hcw
    · exact (show k = idxE m from Fin.ext hk) ▸ hce
  let P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := Matrix.of fun i j => cols j i
  obtain ⟨⟨P', Pinv, h1, h2⟩, hPeq⟩ := Matrix.linearIndependent_col_iff_isUnit.mp hColsLI
  have hP' : P' = P := hPeq; subst hP'
  refine ⟨P, Pinv, h1, h2, ?_⟩
  let S' := S.map (conjByMat P Pinv h1 h2).toAlgHom.toLinearMap
  have hIrred' := isIrreducible_map_conjByMat hIrred P Pinv h1 h2
  have hNoR' := no_right_ker_of_irreducible (by omega) hIrred'
  have hNoL' := no_left_ker_of_irreducible (by omega) hIrred'
  have hPcol (j : Fin (m + 2)) : P *ᵥ Pi.single j 1 = cols j := funext fun i => by simp [P]
  have hPinvw : Pinv *ᵥ w = Pi.single (idxW m) 1 := by
    have hPw : P *ᵥ Pi.single (idxW m) 1 = w := by simpa [cols] using hPcol (idxW m)
    rw [← hPw, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hZeroL : ∀ M' ∈ S', ∀ (i : Fin (m + 2)) (j : Fin m), i ≠ idxW m → M' i (castM j) = 0 := by
    rintro _ ⟨M, hMS, rfl⟩ i j hi
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hWsp.symm ▸ hComp M hMS _ (bV j).2)
    have hcol : (Pinv * M * P) *ᵥ Pi.single (castM j) 1 = c • Pi.single (idxW m) 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPcol (castM j)]
      simp only [cols, j.2, ↓reduceDIte, show M *ᵥ (bV j : Fin (m + 2) → ℂ) = c • w from hc.symm,
        Matrix.mulVec_smul, hPinvw]
    change (Pinv * M * P) i (castM j) = 0
    simpa [Matrix.mulVec_single_one, Pi.single_eq_of_ne hi] using congrFun hcol i
  have hvSurj : ∀ x : Fin m → ℂ, ∃ M ∈ S', c2vLM m M = x := by
    suffices htop : S'.map (c2vLM m) = ⊤ from fun x => by
      obtain ⟨M, hM, hEq⟩ := mem_map.mp (htop.symm ▸ Submodule.mem_top (x := x)); exact ⟨M, hM, hEq⟩
    by_contra hne
    have hlt : finrank ℂ (S'.map (c2vLM m)) < m := lt_of_le_of_ne
      (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (S'.map (c2vLM m)))
      fun hEq => hne (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hEq))
    let A : Submodule ℂ (Fin m → ℂ) :=
      ⟨⟨⟨{x | ∀ y ∈ S'.map (c2vLM m), y ⬝ᵥ x = 0},
        fun a b y hy => by rw [dotProduct_add, a y hy, b y hy, add_zero]⟩,
        fun _ _ => dotProduct_zero _⟩,
        fun _ _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩
    have hAdim : finrank ℂ A + finrank ℂ (S'.map (c2vLM m)) = m :=
      finrank_dotProduct_annihilator_add (S'.map (c2vLM m))
    obtain ⟨x₀, hx₀A, hx₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := A) fun hb => by
      rw [hb, finrank_bot] at hAdim; omega
    let x : Fin (m + 2) → ℂ := fun k => if hk : (k : ℕ) < m then x₀ ⟨k.1, hk⟩ else 0
    have hx0 : x = 0 := hNoR' x fun M hM => funext fun i => by
      simp only [Matrix.mulVec, dotProduct, sum_fin_add_two, Pi.zero_apply]
      have hW : x (idxW m) = 0 := by simp [x]
      have hE : x (idxE m) = 0 := by simp [x]
      rw [hW, hE, mul_zero, mul_zero, add_zero, add_zero]
      by_cases hiW : i = idxW m
      · subst hiW; simpa [x, dotProduct] using hx₀A (c2vLM m M) (mem_map_of_mem hM)
      · exact Finset.sum_eq_zero fun j _ => by rw [hZeroL M hM i j hiW, zero_mul]
    exact hx₀ne (funext fun j => by simpa [x, j.2] using congrFun hx0 (castM j))
  have hfNe : ∃ M ∈ S', c2fLM m M = 1 := by
    obtain ⟨M, hMS, hMf⟩ : ∃ M ∈ S', c2fLM m M ≠ 0 := by
      by_contra h; push Not at h
      let U : Submodule ℂ (Fin (m + 2) → ℂ) :=
        ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 2) => ℂ) (idxE m))
      rcases hIrred' U (fun M hM v hv => mem_ker.mpr <| by
        have hvE : v (idxE m) = 0 := mem_ker.mp hv
        change (M *ᵥ v) (idxE m) = 0
        simp only [Matrix.mulVec, dotProduct, sum_fin_add_two, hvE, mul_zero, add_zero]
        rw [Finset.sum_eq_zero fun j _ => by
            rw [hZeroL M hM (idxE m) j (by simp [Fin.ext_iff]), zero_mul],
          zero_add, show M (idxE m) (idxW m) = 0 from h M hM, zero_mul]) with hbot | htop
      · have h0 : Pi.single (idxW m) (1 : ℂ) ∈ U := mem_ker.mpr (by simp [Fin.ext_iff])
        rw [hbot, Submodule.mem_bot] at h0
        exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 (idxW m))
      · have hE : Pi.single (idxE m) (1 : ℂ) ∈ U := htop.symm ▸ Submodule.mem_top
        simp [U, mem_ker] at hE
    exact ⟨(c2fLM m M)⁻¹ • M, S'.smul_mem _ hMS,
      by change (c2fLM m M)⁻¹ * c2fLM m M = 1; exact inv_mul_cancel₀ hMf⟩
  exact ⟨hIrred', ⟨fun M hM i j => hZeroL M hM (castM i) j (by simp [Fin.ext_iff]; omega),
    fun M hM j => hZeroL M hM (idxE m) j (by simp [Fin.ext_iff]), hvSurj, hfNe, hNoR', hNoL'⟩⟩

/-! ## Section 3: Shear and `GL_m(ℂ) ⊕ I_2` gauge symmetries preserving `CodimTwoStd` -/

private theorem conjByMat_preserve_kernels {d : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    {P Pinv : Matrix (Fin d) (Fin d) ℂ} (h1 : P * Pinv = 1) (h2 : Pinv * P = 1)
    (hNoR : ∀ x : Fin d → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0)
    (hNoL : ∀ y : Fin d → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0) :
    let S' := S.map (conjByMat P Pinv h1 h2).toAlgHom.toLinearMap
    (∀ x : Fin d → ℂ, (∀ M ∈ S', M *ᵥ x = 0) → x = 0) ∧
    (∀ y : Fin d → ℂ, (∀ M ∈ S', Mᵀ *ᵥ y = 0) → y = 0) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hPx := hNoR (P *ᵥ x) fun M hM => by
      have h := congrArg (P *ᵥ ·) (hx (conjByMat P Pinv h1 h2 M) (mem_map_of_mem hM))
      change P *ᵥ ((Pinv * M * P) *ᵥ x) = _ at h
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h
    simpa [Matrix.mulVec_mulVec, h2] using congrArg (Pinv *ᵥ ·) hPx
  · have hPy := hNoL (Pinvᵀ *ᵥ y) fun M hM => by
      have h := congrArg (Pinvᵀ *ᵥ ·) (hy (conjByMat P Pinv h1 h2 M) (mem_map_of_mem hM))
      change Pinvᵀ *ᵥ ((Pinv * M * P)ᵀ *ᵥ y) = _ at h
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one,
        Matrix.one_mul, ← Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h2] using congrArg (Pᵀ *ᵥ ·) hPy

/-- Extension of `u : Fin (m + 1) → ℂ` to `Fin (m + 2) → ℂ` with last entry `0`. -/
def c2ShearExt {m : ℕ} (u : Fin (m + 1) → ℂ) (i : Fin (m + 2)) : ℂ :=
  if hi : (i : ℕ) ≤ m then u ⟨i.1, by omega⟩ else 0

private def c2ShearNilp {m : ℕ} (u : Fin (m + 1) → ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.of fun i j => if j = idxE m then c2ShearExt u i else 0

/-- Shear matrix `G = I + (u, 0) e_{m+1}ᵀ` on `M_{m+2}(ℂ)`. -/
def c2ShearMat {m : ℕ} (u : Fin (m + 1) → ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  1 + c2ShearNilp u

private lemma c2ShearNilp_neg {m : ℕ} (u : Fin (m + 1) → ℂ) :
    c2ShearNilp (-u) = -c2ShearNilp u := Matrix.ext fun i j => by
  dsimp only [c2ShearNilp, c2ShearExt, Matrix.neg_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma c2ShearNilp_mul_nilp {m : ℕ} (u v : Fin (m + 1) → ℂ) :
    c2ShearNilp u * c2ShearNilp v = 0 := Matrix.ext fun i j => by
  rw [Matrix.mul_apply, Finset.sum_eq_single (idxE m) (fun k _ hk => by
    simp [c2ShearNilp, hk]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [c2ShearNilp, c2ShearExt]

lemma c2ShearMat_mul_neg {m : ℕ} (u : Fin (m + 1) → ℂ) :
    c2ShearMat u * c2ShearMat (-u) = 1 := by
  rw [c2ShearMat, c2ShearMat, c2ShearNilp_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp [c2ShearNilp_mul_nilp]

/-- Exact entrywise formula for shear conjugation `c2ShearMat (-u) * M * c2ShearMat u`. -/
lemma c2ShearConj_apply {m : ℕ} (u : Fin (m + 1) → ℂ)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i j : Fin (m + 2)) :
    (c2ShearMat (-u) * M * c2ShearMat u) i j =
      M i j - c2ShearExt u i * M (idxE m) j +
        if j = idxE m then (M *ᵥ c2ShearExt u) i - c2ShearExt u i * (M *ᵥ c2ShearExt u) (idxE m)
        else 0 := by
  have hUM (X : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (r c : Fin (m + 2)) :
      (c2ShearNilp u * X) r c = c2ShearExt u r * X (idxE m) c := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (idxE m) (fun k _ hk => by
      simp [c2ShearNilp, hk]) (fun h => absurd (Finset.mem_univ _) h)]; simp [c2ShearNilp]
  have hMU (r c : Fin (m + 2)) :
      (M * c2ShearNilp u) r c = if c = idxE m then (M *ᵥ c2ShearExt u) r else 0 := by
    by_cases hc : c = idxE m
    · subst hc; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, c2ShearNilp]
    · simp [Matrix.mul_apply, c2ShearNilp, hc]
  have hUMU (r c : Fin (m + 2)) :
      (c2ShearNilp u * M * c2ShearNilp u) r c =
        if c = idxE m then c2ShearExt u r * (M *ᵥ c2ShearExt u) (idxE m) else 0 := by
    rw [Matrix.mul_assoc, hUM, hMU]; split_ifs <;> simp
  have hExp : c2ShearMat (-u) * M * c2ShearMat u =
      M - c2ShearNilp u * M + M * c2ShearNilp u - c2ShearNilp u * M * c2ShearNilp u := by
    simp only [c2ShearMat, c2ShearNilp_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.one_mul, Matrix.mul_one]; abel
  rw [hExp, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, hUM, hMU, hUMU]
  by_cases hj : j = idxE m
  · simp [hj]; ring
  · simp [hj]

lemma c2ShearConj_entry {m : ℕ} (u : Fin (m + 1) → ℂ)
    {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hZero : ∀ (i : Fin (m + 2)) (j : Fin m), i ≠ idxW m → M i (castM j) = 0) :
    let N := c2ShearMat (-u) * M * c2ShearMat u
    (∀ (i : Fin (m + 2)) (j : Fin m), i ≠ idxW m → N i (castM j) = 0) ∧
    c2vLM m N = c2vLM m M ∧ c2fLM m N = c2fLM m M ∧
    (∀ i : Fin m, c2aLM m N i = c2aLM m M i - c2fLM m M * u ⟨i.1, by omega⟩) ∧
    (∀ i : Fin m, c2bLM m N i = c2bLM m M i - u ⟨i.1, by omega⟩ * c2gLM m M +
      u ⟨m, by omega⟩ * c2aLM m M i - u ⟨i.1, by omega⟩ * u ⟨m, by omega⟩ * c2fLM m M) ∧
    c2cLM m N = c2cLM m M - c2fLM m M * u ⟨m, by omega⟩ ∧
    c2gLM m N = c2gLM m M + u ⟨m, by omega⟩ * c2fLM m M := by
  intro N
  have hMuE : (M *ᵥ c2ShearExt u) (idxE m) = u ⟨m, by omega⟩ * c2fLM m M := by
    simp only [Matrix.mulVec, dotProduct, sum_fin_add_two]
    rw [Finset.sum_eq_zero fun k _ => by rw [hZero (idxE m) k (by simp [Fin.ext_iff]), zero_mul]]
    simp only [c2ShearExt, le_refl, ↓reduceDIte, show ¬((idxE m : ℕ) ≤ m) by dsimp; omega,
      mul_zero, zero_add, add_zero, c2fLM_apply]
    ring
  have hMuA (i : Fin m) : (M *ᵥ c2ShearExt u) (castM i) = u ⟨m, by omega⟩ * c2aLM m M i := by
    simp only [Matrix.mulVec, dotProduct, sum_fin_add_two]
    rw [Finset.sum_eq_zero fun k _ => by
      rw [hZero (castM i) k (by simp [Fin.ext_iff]; omega), zero_mul]]
    simp only [c2ShearExt, le_refl, ↓reduceDIte, show ¬((idxE m : ℕ) ≤ m) by dsimp; omega,
      mul_zero, zero_add, add_zero, c2aLM_apply]
    ring
  refine ⟨fun i j hi => ?_, funext fun j => ?_, ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · dsimp only [N]
    rw [c2ShearConj_apply, hZero i j hi, hZero (idxE m) j (by simp [Fin.ext_iff])]
    simp [Fin.ext_iff]; omega
  · dsimp only [N]
    rw [c2vLM_apply, c2vLM_apply, c2ShearConj_apply, hZero (idxE m) j (by simp [Fin.ext_iff])]
    simp [Fin.ext_iff]; omega
  · dsimp only [N]; rw [c2fLM_apply, c2fLM_apply, c2ShearConj_apply]
    simp [c2ShearExt, Fin.ext_iff]
  · dsimp only [N]; rw [c2aLM_apply, c2aLM_apply, c2fLM_apply, c2ShearConj_apply]
    simp only [c2ShearExt, show ((castM i : Fin (m + 2)) : ℕ) ≤ m by dsimp; omega, ↓reduceDIte,
      show idxW m ≠ idxE m by simp [Fin.ext_iff], ↓reduceIte, add_zero]
    ring
  · dsimp only [N]; rw [c2bLM_apply, c2bLM_apply, c2gLM_apply, c2aLM_apply, c2fLM_apply,
      c2ShearConj_apply, hMuA i, hMuE]
    simp only [c2ShearExt, show ((castM i : Fin (m + 2)) : ℕ) ≤ m by dsimp; omega, ↓reduceDIte,
      ↓reduceIte, c2aLM_apply, c2fLM_apply]
    ring
  · dsimp only [N]; rw [c2cLM_apply, c2cLM_apply, c2fLM_apply, c2ShearConj_apply]
    simp only [c2ShearExt, le_refl, ↓reduceDIte, show idxW m ≠ idxE m by simp [Fin.ext_iff],
      ↓reduceIte, add_zero]
    ring
  · dsimp only [N]; rw [c2gLM_apply, c2gLM_apply, c2fLM_apply, c2ShearConj_apply, hMuE]
    simp only [c2ShearExt, show ¬((idxE m : ℕ) ≤ m) by dsimp; omega, ↓reduceDIte, ↓reduceIte,
      zero_mul, sub_zero, c2fLM_apply]

/-- Shear conjugation preserves `CodimTwoStd`. -/
theorem c2ShearConj_codimTwoStd {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (u : Fin (m + 1) → ℂ) :
    let h1 := c2ShearMat_mul_neg u
    let h2 := mul_eq_one_comm.mp h1
    CodimTwoStd
      (S.map (conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2).toAlgHom.toLinearMap) := by
  intro h1 h2
  obtain ⟨hNoR', hNoL'⟩ := conjByMat_preserve_kernels h1 h2 hStd.no_right_ker hStd.no_left_ker
  refine ⟨?_, ?_, ?_, ?_, hNoR', hNoL'⟩
  · rintro _ ⟨M, hM, rfl⟩ i j
    exact (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hM hr k)).1 (castM i) j
      (by simp [Fin.ext_iff]; omega)
  · rintro _ ⟨M, hM, rfl⟩ j
    exact (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hM hr k)).1 (idxE m) j
      (by simp [Fin.ext_iff])
  · intro w; obtain ⟨M, hM, hv⟩ := hStd.v_surj w
    exact ⟨_, mem_map_of_mem hM,
      (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hM hr k)).2.1.trans hv⟩
  · obtain ⟨M, hM, hf⟩ := hStd.f_ne_zero
    exact ⟨_, mem_map_of_mem hM,
      (c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hM hr k)).2.2.1.trans hf⟩

/-- Shear conjugation preserves `finrank ℂ (S.map (c2ahatLM m))`. -/
lemma c2ShearConj_finrank_ahat {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    (u : Fin (m + 1) → ℂ) :
    let h1 := c2ShearMat_mul_neg u
    let h2 := mul_eq_one_comm.mp h1
    finrank ℂ ((S.map (conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2).toAlgHom.toLinearMap).map
      (c2ahatLM m)) = finrank ℂ (S.map (c2ahatLM m)) := by
  intro h1 h2
  let e : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    { toFun := fun x i => if (i : ℕ) < m then x i - x ⟨m, by omega⟩ * u i else x i
      map_add' := fun x y => funext fun i => by
        by_cases h : (i : ℕ) < m
        · simp [h]; ring
        · simp [h]
      map_smul' := fun r x => funext fun i => by
        by_cases h : (i : ℕ) < m
        · simp [h]; ring
        · simp [h]
      invFun := fun x i => if (i : ℕ) < m then x i + x ⟨m, by omega⟩ * u i else x i
      left_inv := fun x => funext fun i => by by_cases h : (i : ℕ) < m <;> simp [h]
      right_inv := fun x => funext fun i => by by_cases h : (i : ℕ) < m <;> simp [h] }
  have hEq : ∀ M ∈ S, c2ahatLM m (c2ShearMat (-u) * M * c2ShearMat u) = e (c2ahatLM m M) :=
    fun M hM => funext fun i => by
      have he := c2ShearConj_entry u (fun r k hr => hStd.zero_left_ne_W hM hr k)
      by_cases hi : (i : ℕ) < m
      · have ha := he.2.2.2.1 ⟨i.1, hi⟩
        simpa [e, c2ahatLM, hi] using ha
      · have hiEq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        rw [hiEq]; simpa [e, c2ahatLM] using he.2.2.1
  have hMap : (S.map (conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2).toAlgHom.toLinearMap).map
      (c2ahatLM m) = (S.map (c2ahatLM m)).map e.toLinearMap := by
    ext v; constructor
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨c2ahatLM m M, mem_map_of_mem hM, (hEq M hM).symm⟩
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨_, mem_map_of_mem hM, hEq M hM⟩
  rw [hMap, ← (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]

/-- Block-diagonal matrix `diag(T, I_2)` on `M_{m+2}(ℂ)`. -/
def c2BlockDiagMat {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  (Matrix.fromBlocks T 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

lemma c2BlockDiagMat_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    c2BlockDiagMat A * c2BlockDiagMat B = c2BlockDiagMat (A * B) := by
  simp [c2BlockDiagMat, Matrix.fromBlocks_multiply]

lemma c2BlockDiagMat_one (m : ℕ) : c2BlockDiagMat (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  simp [c2BlockDiagMat, Matrix.fromBlocks_one]

lemma c2BlockDiagConj_entry {m : ℕ} {T Tinv : Matrix (Fin m) (Fin m) ℂ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (hZero : ∀ (i : Fin (m + 2)) (j : Fin m), i ≠ idxW m → M i (castM j) = 0) :
    let N := c2BlockDiagMat Tinv * M * c2BlockDiagMat T
    (∀ (i : Fin (m + 2)) (j : Fin m), i ≠ idxW m → N i (castM j) = 0) ∧
    c2aLM m N = Tinv *ᵥ c2aLM m M ∧ c2bLM m N = Tinv *ᵥ c2bLM m M ∧
    c2vLM m N = Tᵀ *ᵥ c2vLM m M ∧ c2cLM m N = c2cLM m M ∧ c2dLM m N = c2dLM m M ∧
    c2fLM m N = c2fLM m M ∧ c2gLM m N = c2gLM m M := by
  intro N
  let M' := M.submatrix finSumFinEquiv finSumFinEquiv
  have hN : N = (Matrix.fromBlocks (Tinv * M'.toBlocks₁₁ * T) (Tinv * M'.toBlocks₁₂)
      (M'.toBlocks₂₁ * T) M'.toBlocks₂₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    have hM : M = M'.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by simp [M']
    dsimp only [N]; conv_lhs => rw [hM]
    rw [c2BlockDiagMat, c2BlockDiagMat, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.fromBlocks_toBlocks M', Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hInl (j : Fin m) : finSumFinEquiv.symm (castM j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
  have hW : finSumFinEquiv.symm (idxW m) = Sum.inr 0 :=
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
  have hE : finSumFinEquiv.symm (idxE m) = Sum.inr 1 :=
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
  have hInl' (k : Fin m) : finSumFinEquiv (Sum.inl k) = castM k := Fin.ext rfl
  have hW' : finSumFinEquiv (Sum.inr (0 : Fin 2)) = idxW m := Fin.ext (by simp)
  have hE' : finSumFinEquiv (Sum.inr (1 : Fin 2)) = idxE m := Fin.ext (by simp)
  have hInl'' (k : Fin m) : Fin.castAdd 2 k = castM k := rfl
  have hW'' : Fin.natAdd m (0 : Fin 2) = idxW m := Fin.ext (by simp)
  have hE'' : Fin.natAdd m (1 : Fin 2) = idxE m := Fin.ext (by simp)
  have hM11 : M'.toBlocks₁₁ = 0 := Matrix.ext fun i j => by
    simpa [M', Matrix.toBlocks₁₁, hInl'] using hZero (castM i) j (by simp [Fin.ext_iff]; omega)
  refine ⟨fun i j hi => ?_, funext fun i => ?_, funext fun i => ?_, funext fun j => ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hN, Matrix.submatrix_apply, hInl j]
    rcases (by omega : (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1) with h1 | h2 | h3
    · rw [show i = castM ⟨i.1, h1⟩ from Fin.ext rfl, hInl]; simp [hM11]
    · exact absurd (Fin.ext h2) hi
    · rw [show i = idxE m from Fin.ext h3, hE]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.toBlocks₂₁, Matrix.of_apply,
        M', Matrix.submatrix_apply]
      exact Finset.sum_eq_zero fun k _ => by
        rw [hE', hInl', hZero (idxE m) k (by simp [Fin.ext_iff]), zero_mul]
  · rw [c2aLM_apply, hN, Matrix.submatrix_apply, hInl i, hW]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂, M', hInl'', hW'']
  · rw [c2bLM_apply, hN, Matrix.submatrix_apply, hInl i, hE]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₂, M', hInl'', hE'']
  · rw [c2vLM_apply, hN, Matrix.submatrix_apply, hW, hInl j]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toBlocks₂₁, Matrix.transpose_apply,
      M', hInl'', hW'', mul_comm]
  · rw [c2cLM_apply, c2cLM_apply, hN, Matrix.submatrix_apply, hW]
    simp [Matrix.toBlocks₂₂, M', hW'']
  · rw [c2dLM_apply, c2dLM_apply, hN, Matrix.submatrix_apply, hW, hE]
    simp [Matrix.toBlocks₂₂, M', hW'', hE'']
  · rw [c2fLM_apply, c2fLM_apply, hN, Matrix.submatrix_apply, hE, hW]
    simp [Matrix.toBlocks₂₂, M', hW'', hE'']
  · rw [c2gLM_apply, c2gLM_apply, hN, Matrix.submatrix_apply, hE]
    simp [Matrix.toBlocks₂₂, M', hE'']

/-- Block-diagonal `GL_m(ℂ) ⊕ I_2` conjugation preserves `CodimTwoStd`. -/
theorem c2BlockDiagConj_codimTwoStd {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    {T Tinv : Matrix (Fin m) (Fin m) ℂ} (hTTi : T * Tinv = 1) (hTiT : Tinv * T = 1) :
    let h1 : c2BlockDiagMat T * c2BlockDiagMat Tinv = 1 := by
      rw [c2BlockDiagMat_mul, hTTi, c2BlockDiagMat_one]
    let h2 : c2BlockDiagMat Tinv * c2BlockDiagMat T = 1 := by
      rw [c2BlockDiagMat_mul, hTiT, c2BlockDiagMat_one]
    CodimTwoStd
      (S.map (conjByMat (c2BlockDiagMat T) (c2BlockDiagMat Tinv) h1 h2).toAlgHom.toLinearMap) := by
  intro h1 h2
  obtain ⟨hNoR', hNoL'⟩ := conjByMat_preserve_kernels h1 h2 hStd.no_right_ker hStd.no_left_ker
  refine ⟨?_, ?_, ?_, ?_, hNoR', hNoL'⟩
  · rintro _ ⟨M, hM, rfl⟩ i j
    exact (c2BlockDiagConj_entry M (fun r k hr => hStd.zero_left_ne_W hM hr k)).1 (castM i) j
      (by simp [Fin.ext_iff]; omega)
  · rintro _ ⟨M, hM, rfl⟩ j
    exact (c2BlockDiagConj_entry M (fun r k hr => hStd.zero_left_ne_W hM hr k)).1 (idxE m) j
      (by simp [Fin.ext_iff])
  · intro w; obtain ⟨M, hM, hv⟩ := hStd.v_surj (Tinvᵀ *ᵥ w)
    refine ⟨_, mem_map_of_mem hM, ?_⟩
    change c2vLM m (c2BlockDiagMat Tinv * M * c2BlockDiagMat T) = w
    rw [(c2BlockDiagConj_entry M (fun r k hr => hStd.zero_left_ne_W hM hr k)).2.2.2.1, hv,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hTiT, Matrix.transpose_one, Matrix.one_mulVec]
  · obtain ⟨M, hM, hf⟩ := hStd.f_ne_zero
    exact ⟨_, mem_map_of_mem hM,
      (c2BlockDiagConj_entry M (fun r k hr => hStd.zero_left_ne_W hM hr k)).2.2.2.2.2.2.1.trans hf⟩

/-- Block-diagonal `GL_m(ℂ) ⊕ I_2` conjugation preserves `finrank ℂ (S.map (c2ahatLM m))`. -/
lemma c2BlockDiagConj_finrank_ahat {m : ℕ}
    {S : Submodule ℂ (Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)} (hStd : CodimTwoStd S)
    {T Tinv : Matrix (Fin m) (Fin m) ℂ} (hTTi : T * Tinv = 1) (hTiT : Tinv * T = 1) :
    let h1 : c2BlockDiagMat T * c2BlockDiagMat Tinv = 1 := by
      rw [c2BlockDiagMat_mul, hTTi, c2BlockDiagMat_one]
    let h2 : c2BlockDiagMat Tinv * c2BlockDiagMat T = 1 := by
      rw [c2BlockDiagMat_mul, hTiT, c2BlockDiagMat_one]
    finrank ℂ ((S.map
      (conjByMat (c2BlockDiagMat T) (c2BlockDiagMat Tinv) h1 h2).toAlgHom.toLinearMap).map
      (c2ahatLM m)) = finrank ℂ (S.map (c2ahatLM m)) := by
  intro h1 h2
  let e : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    { toFun := fun x i => if hi : (i : ℕ) < m then
        (Tinv *ᵥ (fun k : Fin m => x ⟨k.1, by omega⟩)) ⟨i.1, hi⟩ else x i
      map_add' := fun x y => funext fun i => by
        by_cases hi : (i : ℕ) < m
        · simp [hi, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        · simp [hi]
      map_smul' := fun r x => funext fun i => by
        by_cases hi : (i : ℕ) < m
        · simp [hi, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
        · simp [hi]
      invFun := fun x i => if hi : (i : ℕ) < m then
        (T *ᵥ (fun k : Fin m => x ⟨k.1, by omega⟩)) ⟨i.1, hi⟩ else x i
      left_inv := fun x => funext fun i => by
        by_cases hi : (i : ℕ) < m
        · simp only [hi, ↓reduceDIte, Fin.is_lt]
          exact congrFun (by rw [Matrix.mulVec_mulVec, hTTi, Matrix.one_mulVec] :
            T *ᵥ Tinv *ᵥ (fun k : Fin m => x ⟨k.1, by omega⟩) = _) ⟨i.1, hi⟩
        · simp [hi]
      right_inv := fun x => funext fun i => by
        by_cases hi : (i : ℕ) < m
        · simp only [hi, ↓reduceDIte, Fin.is_lt]
          exact congrFun (by rw [Matrix.mulVec_mulVec, hTiT, Matrix.one_mulVec] :
            Tinv *ᵥ T *ᵥ (fun k : Fin m => x ⟨k.1, by omega⟩) = _) ⟨i.1, hi⟩
        · simp [hi] }
  have hEq : ∀ M ∈ S, c2ahatLM m (c2BlockDiagMat Tinv * M * c2BlockDiagMat T) = e (c2ahatLM m M) :=
    fun M hM => funext fun i => by
      have he := c2BlockDiagConj_entry (T := T) (Tinv := Tinv) M
        (fun r k hr => hStd.zero_left_ne_W hM hr k)
      by_cases hi : (i : ℕ) < m
      · have ha := congrFun he.2.1 ⟨i.1, hi⟩
        simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, c2ahatLM, hi,
          ↓reduceDIte, Fin.is_lt]
        exact ha
      · have hiEq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        rw [hiEq]; simpa [e, c2ahatLM] using he.2.2.2.2.2.2.1
  have hMap : (S.map
      (conjByMat (c2BlockDiagMat T) (c2BlockDiagMat Tinv) h1 h2).toAlgHom.toLinearMap).map
      (c2ahatLM m) = (S.map (c2ahatLM m)).map e.toLinearMap := by
    ext v; constructor
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨c2ahatLM m M, mem_map_of_mem hM, (hEq M hM).symm⟩
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨_, mem_map_of_mem hM, hEq M hM⟩
  rw [hMap, ← (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]

end Matrix
