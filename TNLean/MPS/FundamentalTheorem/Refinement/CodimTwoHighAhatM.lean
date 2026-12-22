/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.CodimTwoDetPerturb

/-!
# Normalization and rank-2 `(f, g)` square invertibility for `dim â(S) = m`

Normalizes irreducible `(m, 1)`-compressed `S ≤ M_{m+2}(ℂ)` in `CodimTwoStd` form with
`dim â(S) = m` (`m = k + 1 ≥ 3`) so `a₀ ≡ 0` and `(a₁, ..., a_{m-1}, f)` spans `ℂᵐ`.
Proves `∃ Z ∈ S^2, IsUnit Z` when `dim range(f, g) = 2`. Source context:
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818.

1. `Matrix.c2ct1bLM`: linear functional `c(M) - r ⬝ᵥ a(M) - rf * f(M)`.
2. `Matrix.exists_conj_dim_ahat_eq_m_std`: normalizes `dim â(S) = k + 1` to `a₀ ≡ 0` with
   basis family `A : Fin (k + 1) → S'`.
3. `Matrix.c2DimM_Z0_entries`: row-swapped block entries of `L * (∑ j, A j * V j)`.
4. `Matrix.exists_isUnit_mem_sq_dim_ahat_m_fg_two`: `dim range(f, g) = 2` branch (`m ≥ 3`).

**Scope restriction (`dim â(S) = m` normalization and rank-2 `(f, g)` branch):** Supplies the
`dim â(S) = m` normalization and `dim range(f, g) = 2` invertible-square theorem; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (mem_map mem_map_of_mem mul_mem_mul)
open LinearMap (ker mem_ker)
open scoped Matrix BigOperators Polynomial

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace Matrix

/-- Linear functional `ct₁b(M) = c(M) - r ⬝ᵥ a(M) - rf * f(M)` giving the `(idxW, castM)`
coefficient of `c2LeftRowOp r rf * (M * N)`. -/
def c2ct1bLM {m : ℕ} (r : Fin m → ℂ) (rf : ℂ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ →ₗ[ℂ] ℂ :=
  c2cLM m - (∑ j : Fin m, r j • (LinearMap.proj j ∘ₗ c2aLM m)) - rf • c2fLM m

lemma c2ct1bLM_apply {m : ℕ} (r : Fin m → ℂ) (rf : ℂ)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    c2ct1bLM r rf M = c2cLM m M - r ⬝ᵥ c2aLM m M - rf * c2fLM m M := by
  simp [c2ct1bLM, dotProduct]

/-- Normalization for `dim â(S) = k + 1`: after a shear and `GL_{k+1}(ℂ) ⊕ I_2` conjugation,
`a₀ ≡ 0` and there exists `A : Fin (k + 1) → S'` with `a(A j) = e_j, f(A j) = 0` for `j ≠ 0`
and `a(A 0) = 0, f(A 0) = 1`. -/
theorem exists_conj_dim_ahat_eq_m_std {k : ℕ}
    {S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)}
    (hStd : CodimTwoStd S) (hDim : finrank ℂ (S.map (c2ahatLM (k + 1))) = k + 1) :
    ∃ (P Pinv : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)
      (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1),
      let S' := S.map (conjByMat P Pinv hPPi hPiP).toAlgHom.toLinearMap
      CodimTwoStd S' ∧ (∀ M ∈ S', c2aLM (k + 1) M 0 = 0) ∧
      ∃ A : Fin (k + 1) → Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ,
        (∀ j, A j ∈ S') ∧
        (∀ j : Fin (k + 1), j ≠ 0 → c2aLM (k + 1) (A j) = Pi.single j 1 ∧
          c2fLM (k + 1) (A j) = 0) ∧
        c2aLM (k + 1) (A 0) = 0 ∧ c2fLM (k + 1) (A 0) = 1 := by
  let m := k + 1
  obtain ⟨Mf, hMfS, hMf1⟩ := hStd.f_ne_zero
  let u : Fin (m + 1) → ℂ := fun i => if hi : (i : ℕ) < m then c2aLM m Mf ⟨i.1, hi⟩ else 0
  have h1 := c2ShearMat_mul_neg u; have h2 := mul_eq_one_comm.mp h1
  let c₁ := conjByMat (c2ShearMat u) (c2ShearMat (-u)) h1 h2
  let S₁ := S.map c₁.toAlgHom.toLinearMap
  have hStd₁ := c2ShearConj_codimTwoStd hStd u
  have hDim₁ : finrank ℂ (S₁.map (c2ahatLM m)) = m :=
    (c2ShearConj_finrank_ahat hStd u).trans hDim
  let Mf₁ := c₁ Mf
  have hMf₁S : Mf₁ ∈ S₁ := mem_map_of_mem hMfS
  have hMf₁a : c2aLM m Mf₁ = 0 := funext fun i => by
    have he := (c2ShearConj_entry u (fun r l hr => hStd.zero_left_ne_W hMfS hr l)).2.2.2.1 i
    change c2aLM m (c2ShearMat (-u) * Mf * c2ShearMat u) i = 0
    rw [he, hMf1]; simp [u, i.2]
  have hMf₁f : c2fLM m Mf₁ = 1 :=
    (c2ShearConj_entry u (fun r l hr => hStd.zero_left_ne_W hMfS hr l)).2.2.1.trans hMf1
  let Wa : Submodule ℂ (Fin m → ℂ) := S₁.map (c2aLM m)
  have hWaDim : finrank ℂ Wa = k := by
    let π : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
      { toFun := fun x i => x ⟨i.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Ah := S₁.map (c2ahatLM m)
    have hMap : Ah.map π = Wa := by
      ext v; simp only [mem_map, Ah, Wa, π, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨M, hM, funext fun i => (c2ahatLM_apply_cast M i).symm⟩
      · rintro ⟨M, hM, rfl⟩
        exact ⟨c2ahatLM m M, ⟨M, hM, rfl⟩, funext fun i => c2ahatLM_apply_cast M i⟩
    have hKer : Ah ⊓ ker π = Submodule.span ℂ {Pi.single (Fin.last m) (1 : ℂ)} := by
      apply le_antisymm
      · rintro x ⟨_, hxK⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨x (Fin.last m), funext fun i => ?_⟩
        by_cases hi : (i : ℕ) < m
        · have h0 := congrFun (mem_ker.mp hxK) ⟨i.1, hi⟩
          have hne : i ≠ Fin.last m := by intro h; rw [h] at hi; exact lt_irrefl m hi
          simpa [π, Pi.single_eq_of_ne hne] using h0.symm
        · have heq : i = Fin.last m := Fin.ext (by simp; omega)
          subst heq; simp
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨⟨Mf₁, hMf₁S, funext fun i => ?_⟩, mem_ker.mpr (funext fun i => ?_)⟩
        · by_cases hi : (i : ℕ) < m
          · have hne : i ≠ Fin.last m := by intro h; rw [h] at hi; exact lt_irrefl m hi
            have hAi : Mf₁ (castM ⟨i.1, hi⟩) (idxW m) = 0 := by
              simpa [c2aLM_apply] using congrFun hMf₁a ⟨i.1, hi⟩
            rw [show i = ⟨(⟨i.1, hi⟩ : Fin m).1, by omega⟩ from rfl,
              c2ahatLM_apply_cast, hAi, Pi.single_eq_of_ne hne]
          · have heq : i = Fin.last m := Fin.ext (by simp; omega)
            subst heq
            have hF1 : Mf₁ (idxE m) (idxW m) = 1 := hMf₁f
            rw [show Fin.last m = ⟨m, by omega⟩ from Fin.ext (by simp),
              c2ahatLM_apply_last, hF1]
            simp
        · have hne : (⟨i.1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
            simp [Fin.ext_iff]; omega
          simp [π, Pi.single_eq_of_ne hne]
    have hKerDim : finrank ℂ (Ah ⊓ ker π : Submodule ℂ _) = 1 := by
      rw [hKer]; exact finrank_span_singleton (fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa using congrFun h (Fin.last m)))
    have hrn := Submodule.finrank_map_add_finrank_inf_ker π Ah
    rw [hMap, hKerDim, hDim₁] at hrn
    have hrn' : finrank ℂ Wa + 1 = k + 1 := hrn
    omega
  obtain ⟨C, hCompl⟩ := Submodule.exists_isCompl Wa
  have hCdim : finrank ℂ C = 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hCompl
    rw [Module.finrank_fin_fun ℂ, hWaDim] at h
    have h' : k + finrank ℂ C = k + 1 := h
    omega
  let bC := Module.finBasisOfFinrankEq ℂ C hCdim
  let bW := Module.finBasisOfFinrankEq ℂ Wa hWaDim
  let eIdx : Fin 1 ⊕ Fin k ≃ Fin m :=
    (finSumFinEquiv (m := 1) (n := k)).trans (finCongr (by omega))
  let eProd := Submodule.prodEquivOfIsCompl C Wa hCompl.symm
  let b : Module.Basis (Fin m) ℂ (Fin m → ℂ) := ((bC.prod bW).map eProd).reindex eIdx
  have hbe0 : eIdx (Sum.inl 0) = 0 := Fin.ext (by simp [eIdx])
  have hbW (j : Fin m) (hj : j ≠ 0) : b j ∈ Wa := by
    rcases hs : eIdx.symm j with i | i
    · fin_cases i; exfalso; apply hj
      have h1 := congrArg eIdx hs; rw [Equiv.apply_symm_apply] at h1; exact h1.trans hbe0
    · have hjEq : j = eIdx (Sum.inr i) := by
        have h1 := congrArg eIdx hs; rwa [Equiv.apply_symm_apply] at h1
      rw [hjEq]
      have hbEq : b (eIdx (Sum.inr i)) = (bW i : Fin m → ℂ) := by
        simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
          Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply]
        change (0 : Fin m → ℂ) + (bW i : Fin m → ℂ) = (bW i : Fin m → ℂ)
        exact zero_add _
      rw [hbEq]; exact (bW i).2
  let T := (Pi.basisFun ℂ (Fin m)).toMatrix b
  let Tinv := b.toMatrix (Pi.basisFun ℂ (Fin m))
  have hTTi : T * Tinv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hTiT : Tinv * T = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have h1' : c2BlockDiagMat T * c2BlockDiagMat Tinv = 1 := by
    rw [c2BlockDiagMat_mul, hTTi, c2BlockDiagMat_one]
  have h2' : c2BlockDiagMat Tinv * c2BlockDiagMat T = 1 := by
    rw [c2BlockDiagMat_mul, hTiT, c2BlockDiagMat_one]
  let P := c2ShearMat u * c2BlockDiagMat T
  let Pinv := c2BlockDiagMat Tinv * c2ShearMat (-u)
  have hPPi : P * Pinv = 1 := by
    calc P * Pinv = c2ShearMat u * (c2BlockDiagMat T * c2BlockDiagMat Tinv) * c2ShearMat (-u) :=
          by simp only [P, Pinv, Matrix.mul_assoc]
      _ = 1 := by rw [h1', Matrix.mul_one, h1]
  have hPiP : Pinv * P = 1 := by
    calc Pinv * P = c2BlockDiagMat Tinv * (c2ShearMat (-u) * c2ShearMat u) * c2BlockDiagMat T :=
          by simp only [P, Pinv, Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, h2']
  let c₂ := conjByMat (c2BlockDiagMat T) (c2BlockDiagMat Tinv) h1' h2'
  have hMapEq : S.map (conjByMat P Pinv hPPi hPiP).toAlgHom.toLinearMap =
      S₁.map c₂.toAlgHom.toLinearMap := by
    ext N; simp only [mem_map, S₁]; constructor
    · rintro ⟨M, hM, rfl⟩
      refine ⟨c₁ M, ⟨M, hM, rfl⟩, ?_⟩
      change c2BlockDiagMat Tinv * (c2ShearMat (-u) * M * c2ShearMat u) * c2BlockDiagMat T =
        Pinv * M * P
      simp only [P, Pinv, Matrix.mul_assoc]
    · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
      refine ⟨M, hM, ?_⟩
      change Pinv * M * P =
        c2BlockDiagMat Tinv * (c2ShearMat (-u) * M * c2ShearMat u) * c2BlockDiagMat T
      simp only [P, Pinv, Matrix.mul_assoc]
  have hTinv_mulVec (x : Fin m → ℂ) : Tinv *ᵥ x = b.repr x := funext fun i => by
    have hx : x = ∑ l : Fin m, x l • (Pi.basisFun ℂ (Fin m) l) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum, ← Finsupp.lapply_apply (R := ℂ), map_sum]
    simp only [Tinv, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Pi.basisFun_apply,
      map_smul, Finsupp.lapply_apply, smul_eq_mul, mul_comm]
  refine ⟨P, Pinv, hPPi, hPiP, ?_, ?_, ?_⟩
  · rw [hMapEq]; exact c2BlockDiagConj_codimTwoStd hStd₁ hTTi hTiT
  · rw [hMapEq]
    rintro _ ⟨M, hM, rfl⟩
    change (c2aLM m (c2BlockDiagMat Tinv * M * c2BlockDiagMat T)) 0 = 0
    rw [(c2BlockDiagConj_entry M (fun r l hr => hStd₁.zero_left_ne_W hM hr l)).2.1, hTinv_mulVec]
    have hMemWa : c2aLM m M ∈ Wa := mem_map_of_mem hM
    have hRep := b.sum_repr (c2aLM m M)
    have hSum : ∑ j ∈ Finset.univ.erase (0 : Fin m), b.repr (c2aLM m M) j • b j ∈ Wa :=
      Submodule.sum_mem Wa fun j hj => Wa.smul_mem _ (hbW j (Finset.ne_of_mem_erase hj))
    have hC0 : b 0 ∈ C := by
      have hbEq : b 0 = (bC 0 : Fin m → ℂ) := by
        rw [← hbe0]
        simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
          Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
        change (bC 0 : Fin m → ℂ) + (0 : Fin m → ℂ) = (bC 0 : Fin m → ℂ)
        exact add_zero _
      rw [hbEq]; exact (bC 0).2
    have hSplit : b.repr (c2aLM m M) 0 • b 0 =
        c2aLM m M - ∑ j ∈ Finset.univ.erase (0 : Fin m), b.repr (c2aLM m M) j • b j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))] at hRep
      exact eq_sub_of_add_eq hRep
    have hInBoth : b.repr (c2aLM m M) 0 • b 0 ∈ Wa ⊓ C :=
      ⟨hSplit ▸ Wa.sub_mem hMemWa hSum, C.smul_mem _ hC0⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hInBoth
    exact (smul_eq_zero.mp hInBoth).resolve_right (b.ne_zero 0)
  · rw [hMapEq]
    have hEx (j : Fin m) : ∃ M ∈ S₁.map c₂.toAlgHom.toLinearMap,
        (j ≠ 0 → c2aLM m M = Pi.single j 1 ∧ c2fLM m M = 0) ∧
        (j = 0 → c2aLM m M = 0 ∧ c2fLM m M = 1) := by
      by_cases hj : j = 0
      · subst hj
        refine ⟨c₂ Mf₁, mem_map_of_mem hMf₁S,
          fun h => absurd rfl h, fun _ => ⟨?_, ?_⟩⟩
        · change c2aLM m (c2BlockDiagMat Tinv * Mf₁ * c2BlockDiagMat T) = 0
          rw [(c2BlockDiagConj_entry Mf₁
            (fun r l hr => hStd₁.zero_left_ne_W hMf₁S hr l)).2.1, hMf₁a, Matrix.mulVec_zero]
        · exact (c2BlockDiagConj_entry Mf₁
            (fun r l hr => hStd₁.zero_left_ne_W hMf₁S hr l)).2.2.2.2.2.2.1.trans hMf₁f
      · obtain ⟨M, hMS, hMa⟩ := mem_map.mp (hbW j hj)
        let M₂ := c₂ M - c2fLM m (c₂ M) • c₂ Mf₁
        have hM2S : M₂ ∈ S₁.map c₂.toAlgHom.toLinearMap :=
          Submodule.sub_mem _ (mem_map_of_mem hMS) (Submodule.smul_mem _ _ (mem_map_of_mem hMf₁S))
        have hMf₂a : c2aLM m (c₂ Mf₁) = 0 := by
          change c2aLM m (c2BlockDiagMat Tinv * Mf₁ * c2BlockDiagMat T) = 0
          rw [(c2BlockDiagConj_entry Mf₁
            (fun r l hr => hStd₁.zero_left_ne_W hMf₁S hr l)).2.1, hMf₁a, Matrix.mulVec_zero]
        have hMf₂f : c2fLM m (c₂ Mf₁) = 1 :=
          (c2BlockDiagConj_entry Mf₁
            (fun r l hr => hStd₁.zero_left_ne_W hMf₁S hr l)).2.2.2.2.2.2.1.trans hMf₁f
        have hMa₂ : c2aLM m (c₂ M) = Pi.single j 1 := by
          change c2aLM m (c2BlockDiagMat Tinv * M * c2BlockDiagMat T) = Pi.single j 1
          rw [(c2BlockDiagConj_entry M (fun r l hr => hStd₁.zero_left_ne_W hMS hr l)).2.1, hMa,
            hTinv_mulVec]
          ext i; simp [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
        refine ⟨M₂, hM2S, fun _ => ⟨?_, ?_⟩, fun h => absurd h hj⟩
        · dsimp only [M₂]; rw [map_sub, map_smul, hMa₂, hMf₂a, smul_zero, sub_zero]
        · dsimp only [M₂]; rw [map_sub, map_smul, hMf₂f]; simp
    choose A hAS hA1 hA0 using hEx
    exact ⟨A, hAS, hA1, (hA0 0 rfl).1, (hA0 0 rfl).2⟩

/-- Row-swapped product entries for `Z₀ = ∑ j, A j * V j` in normalized `dim â = m` form,
where `σ = Equiv.swap (castM 0) (idxE m)` puts row `idxE` into row `0` and row `0` into row
`idxE`. -/
lemma c2DimM_Z0_entries {k : ℕ}
    {S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM (k + 1) M 0 = 0)
    {A V : Fin (k + 1) → Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S)
    (hAnz : ∀ j : Fin (k + 1), j ≠ 0 → c2aLM (k + 1) (A j) = Pi.single j 1 ∧
      c2fLM (k + 1) (A j) = 0)
    (hA0a : c2aLM (k + 1) (A 0) = 0) (hA0f : c2fLM (k + 1) (A 0) = 1)
    (hVS : ∀ j, V j ∈ S) (hVv : ∀ j, c2vLM (k + 1) (V j) = Pi.single j 1) :
    let m := k + 1
    let r : Fin m → ℂ := fun j => if j = 0 then 0 else c2cLM m (A j)
    let rf : ℂ := c2cLM m (A 0)
    let L := c2LeftRowOp r rf
    let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (castM (0 : Fin m)) (idxE m)
    let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
    (∀ j : Fin m, c2ct1bLM r rf (A j) = 0) ∧
    (∀ i c : Fin m, ((L * Z₀).submatrix σ id) (castM i) (castM c) = if i = c then 1 else 0) ∧
    (∀ c : Fin m, ((L * Z₀).submatrix σ id) (idxW m) (castM c) = 0) ∧
    (∀ c : Fin m, ((L * Z₀).submatrix σ id) (idxE m) (castM c) = 0) := by
  intro m r rf L σ Z₀
  have hctA (j : Fin m) : c2ct1bLM r rf (A j) = 0 := by
    rw [c2ct1bLM_apply]
    by_cases hj : j = 0
    · subst hj; rw [hA0a, hA0f]; simp [rf]
    · rw [(hAnz j hj).1, (hAnz j hj).2, dotProduct, Finset.sum_eq_single j
        (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [r, hj]
  refine ⟨hctA, fun i c => ?_, fun c => ?_, fun c => ?_⟩
  · simp only [Matrix.submatrix_apply, id_eq, Z₀, Matrix.mul_sum, Matrix.sum_apply]
    by_cases hi : i = 0
    · subst hi
      rw [show σ (castM (0 : Fin m)) = idxE m from Equiv.swap_apply_left _ _]
      rw [Finset.sum_eq_single (0 : Fin m) (fun j _ hj => by
        have h := (c2LeftRowOp_mul_prod hStd r rf (hAS j) (hVS j)).2.2.2.2.2.2.1 c
        rw [(hAnz j hj).2] at h; simpa [L] using h) (fun h => absurd (Finset.mem_univ _) h)]
      have h := (c2LeftRowOp_mul_prod hStd r rf (hAS 0) (hVS 0)).2.2.2.2.2.2.1 c
      rw [hA0f, hVv 0] at h
      simpa [L, Pi.single_apply, eq_comm] using h
    · have hne1 : castM i ≠ castM (0 : Fin m) := fun h =>
        hi (Fin.ext (by simpa using Fin.val_eq_of_eq h))
      have hne2 : castM i ≠ idxE m := fun h => by
        have hv := Fin.val_eq_of_eq h; dsimp only [castM, idxE] at hv; omega
      rw [show σ (castM i) = castM i from Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [Finset.sum_eq_single i (fun j _ hj => by
        have h := (c2LeftRowOp_mul_prod hStd r rf (hAS j) (hVS j)).1 i c
        by_cases hj0 : j = 0
        · subst hj0; rw [hA0a] at h; simpa [L] using h
        · rw [(hAnz j hj0).1] at h
          simpa [L, Pi.single_eq_of_ne (Ne.symm hj)] using h)
        (fun h => absurd (Finset.mem_univ _) h)]
      have h := (c2LeftRowOp_mul_prod hStd r rf (hAS i) (hVS i)).1 i c
      rw [(hAnz i hi).1, hVv i] at h
      simpa [L, Pi.single_apply, eq_comm] using h
  · have hσW : σ (idxW m) = idxW m :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    simp only [Matrix.submatrix_apply, id_eq, hσW, Z₀, Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := (c2LeftRowOp_mul_prod hStd r rf (hAS j) (hVS j)).2.2.2.1 c
    have hct := hctA j; rw [c2ct1bLM_apply] at hct
    rw [show L = c2LeftRowOp r rf from rfl, h, hct, zero_mul]
  · simp only [Matrix.submatrix_apply, id_eq, show σ (idxE m) = castM (0 : Fin m) from
      Equiv.swap_apply_right _ _, Z₀, Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := (c2LeftRowOp_mul_prod hStd r rf (hAS j) (hVS j)).1 0 c
    rw [ha0 (A j) (hAS j)] at h; simpa [L] using h

/-- Subcase 1b-i (`dim â(S) = m`, `dim range(f, g) = 2`, `m ≥ 3`): `S^2` contains a unit. -/
theorem exists_isUnit_mem_sq_dim_ahat_m_fg_two {k : ℕ} (hk : 2 ≤ k)
    {S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)}
    (hStd : CodimTwoStd S) (ha0 : ∀ M ∈ S, c2aLM (k + 1) M 0 = 0)
    {A : Fin (k + 1) → Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ}
    (hAS : ∀ j, A j ∈ S)
    (hAnz : ∀ j : Fin (k + 1), j ≠ 0 → c2aLM (k + 1) (A j) = Pi.single j 1 ∧
      c2fLM (k + 1) (A j) = 0)
    (hA0a : c2aLM (k + 1) (A 0) = 0) (hA0f : c2fLM (k + 1) (A 0) = 1)
    {Ng : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ}
    (hNgS : Ng ∈ S) (hNgf : c2fLM (k + 1) Ng = 0) (hNgg : c2gLM (k + 1) Ng = 1) :
    ∃ Z ∈ (S * S : Submodule ℂ (Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ)),
      IsUnit Z := by
  let m := k + 1
  have hm : 3 ≤ m := by omega
  obtain ⟨Mb, hMbS, hMbb0⟩ : ∃ Mb ∈ S, c2bLM m Mb 0 = 1 := by
    have hEx : ∃ M ∈ S, c2bLM m M 0 ≠ 0 := by
      by_contra h; push Not at h
      have h0 := hStd.ab_no_ann (Pi.single 0 (1 : ℂ)) fun M hMS =>
        ⟨by simp only [single_dotProduct, one_mul]; exact ha0 M hMS,
         by simp only [single_dotProduct, one_mul]; exact h M hMS⟩
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 0)
    obtain ⟨M, hMS, hb⟩ := hEx
    exact ⟨(c2bLM m M 0)⁻¹ • M, S.smul_mem _ hMS,
      by rw [map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hb]⟩
  choose V hVS hVv using fun j : Fin m => hStd.v_surj (Pi.single j 1)
  let r : Fin m → ℂ := fun j => if j = 0 then 0 else c2cLM m (A j)
  let rf : ℂ := c2cLM m (A 0)
  let L := c2LeftRowOp r rf
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (castM (0 : Fin m)) (idxE m)
  let Z₀ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := ∑ j : Fin m, A j * V j
  have hZ0S : Z₀ ∈ (S * S : Submodule ℂ _) :=
    Submodule.sum_mem _ fun j _ => mul_mem_mul (hAS j) (hVS j)
  obtain ⟨hctA, hZ0_tl, hZ0_w, hZ0_e⟩ :
      (∀ j : Fin m, c2ct1bLM r rf (A j) = 0) ∧
      (∀ i c : Fin m,
        ((L * Z₀).submatrix σ id) (castM i) (castM c) = if i = c then 1 else 0) ∧
      (∀ c : Fin m, ((L * Z₀).submatrix σ id) (idxW m) (castM c) = 0) ∧
      (∀ c : Fin m, ((L * Z₀).submatrix σ id) (idxE m) (castM c) = 0) :=
    c2DimM_Z0_entries hStd ha0 hAS hAnz hA0a hA0f hVS hVv
  obtain ⟨Mv, hMvS, hMvv0, hMvct, k₀, hMvk⟩ := exists_v_ne_zero_in_ker_two hm hStd.v_surj
    (LinearMap.proj (0 : Fin m) ∘ₗ c2vLM m) (c2ct1bLM r rf)
  have hk0ne : k₀ ≠ 0 := fun h => hMvk (by simpa [h] using hMvv0)
  have hσW : σ (idxW m) = idxW m :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hσE : σ (idxE m) = castM (0 : Fin m) := Equiv.swap_apply_right _ _
  have hUnitBack (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
      (hDet : ((L * Z).submatrix σ id).det ≠ 0) : IsUnit Z := by
    have hLZ : (L * Z).det ≠ 0 := by
      rw [Matrix.det_permute σ] at hDet
      intro h0; rw [h0, mul_zero] at hDet; exact hDet rfl
    rw [Matrix.det_mul] at hLZ
    exact (Matrix.isUnit_iff_isUnit_det Z).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hLZ))
  have hMvAk_w (c : Fin m) : ((L * (Mv * A k₀)).submatrix σ id) (idxW m) (castM c) = 0 := by
    rw [Matrix.submatrix_apply, id_eq, hσW]
    have h := (c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k₀)).2.2.2.1 c
    rw [c2ct1bLM_apply] at hMvct; rw [show L = c2LeftRowOp r rf from rfl, h, hMvct, zero_mul]
  have hMvAk_e (c : Fin m) : ((L * (Mv * A k₀)).submatrix σ id) (idxE m) (castM c) = 0 := by
    rw [Matrix.submatrix_apply, id_eq, hσE]
    have h := (c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k₀)).1 0 c
    rw [ha0 Mv hMvS] at h; simpa [L] using h
  have hMvAk_ww : ((L * (Mv * A k₀)).submatrix σ id) (idxW m) (idxW m) = c2vLM m Mv k₀ := by
    rw [Matrix.submatrix_apply, id_eq, hσW]
    have h := (c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k₀)).2.2.2.2.1
    rw [c2ct1bLM_apply] at hMvct
    rw [show L = c2LeftRowOp r rf from rfl, h, (hAnz k₀ hk0ne).1, (hAnz k₀ hk0ne).2, hMvct]
    simp [dotProduct, Pi.single_apply, m]
  have hMvAk_ew : ((L * (Mv * A k₀)).submatrix σ id) (idxE m) (idxW m) = 0 := by
    rw [Matrix.submatrix_apply, id_eq, hσE]
    have h := (c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k₀)).2.1 0
    rw [ha0 Mv hMvS, (hAnz k₀ hk0ne).2] at h; simpa [L] using h
  by_cases hMb1 : ∃ Mb₁ ∈ S, c2ct1bLM r rf Mb₁ = 0 ∧ c2bLM m Mb₁ 0 ≠ 0
  · obtain ⟨Mb₁, hMb1S, hMb1ct, hMb1b⟩ := hMb1
    let L' := L.submatrix σ id
    have hL'mul (Z : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) : L' * Z = (L * Z).submatrix σ id :=
      rfl
    let e := finSumFinEquiv (m := m) (n := 2)
    have hInl'' (i : Fin m) : Fin.castAdd 2 i = castM i := rfl
    have hW'' : Fin.natAdd m (0 : Fin 2) = idxW m := Fin.ext (by simp)
    have hE'' : Fin.natAdd m (1 : Fin 2) = idxE m := Fin.ext (by simp)
    let M₀ := (L' * Z₀).submatrix e e
    let M₁ := (L' * (Mv * A k₀)).submatrix e e
    let M₂ := (L' * (Mb₁ * Ng)).submatrix e e
    have hM2_ew : (L' * (Mb₁ * Ng)) (idxE m) (idxW m) = 0 := by
      rw [hL'mul, Matrix.submatrix_apply, id_eq, hσE]
      have h := (c2LeftRowOp_mul_prod hStd r rf hMb1S hNgS).2.1 0
      rw [ha0 Mb₁ hMb1S, hNgf] at h; simpa [L] using h
    have hM2_ee : (L' * (Mb₁ * Ng)) (idxE m) (idxE m) = c2bLM m Mb₁ 0 := by
      rw [hL'mul, Matrix.submatrix_apply, id_eq, hσE]
      have h := (c2LeftRowOp_mul_prod hStd r rf hMb1S hNgS).2.2.1 0
      rw [ha0 Mb₁ hMb1S, hNgg] at h; simpa [L] using h
    have hW1_10 : M₁.toBlocks₂₂ 1 0 = 0 := by
      change (L' * (Mv * A k₀)) (e (Sum.inr 1)) (e (Sum.inr 0)) = 0
      simpa [e, hW'', hE'', hL'mul] using hMvAk_ew
    have hW2_10 : M₂.toBlocks₂₂ 1 0 = 0 := by
      change (L' * (Mb₁ * Ng)) (e (Sum.inr 1)) (e (Sum.inr 0)) = 0
      simpa [e, hW'', hE''] using hM2_ew
    have hW1_00 : M₁.toBlocks₂₂ 0 0 ≠ 0 := by
      change (L' * (Mv * A k₀)) (e (Sum.inr 0)) (e (Sum.inr 0)) ≠ 0
      rw [show e (Sum.inr 0) = idxW m from hW'', hL'mul, hMvAk_ww]; exact hMvk
    have hW2_11 : M₂.toBlocks₂₂ 1 1 ≠ 0 := by
      change (L' * (Mb₁ * Ng)) (e (Sum.inr 1)) (e (Sum.inr 1)) ≠ 0
      rw [show e (Sum.inr 1) = idxE m from hE'', hM2_ee]; exact hMb1b
    obtain ⟨s, hsU⟩ := exists_isUnit_two_by_two_upper hW1_10 hW2_10 hW1_00 hW2_11
    let Z₁ := s • (Mv * A k₀) + Mb₁ * Ng
    have hM0_tl : ((L' * Z₀).submatrix e e).toBlocks₁₁ = 1 := Matrix.ext fun i j => by
      change (L' * Z₀) (e (Sum.inl i)) (e (Sum.inl j)) = _
      rw [show e (Sum.inl i) = castM i from rfl, show e (Sum.inl j) = castM j from rfl, hL'mul,
        hZ0_tl i j, Matrix.one_apply]
    have hM0_bl : ((L' * Z₀).submatrix e e).toBlocks₂₁ = 0 := Matrix.ext fun i j => by
      fin_cases i
      · change (L' * Z₀) (e (Sum.inr 0)) (e (Sum.inl j)) = 0
        rw [show e (Sum.inr 0) = idxW m from hW'', show e (Sum.inl j) = castM j from rfl,
          hL'mul, hZ0_w j]
      · change (L' * Z₀) (e (Sum.inr 1)) (e (Sum.inl j)) = 0
        rw [show e (Sum.inr 1) = idxE m from hE'', show e (Sum.inl j) = castM j from rfl,
          hL'mul, hZ0_e j]
    have hZ1_eq : (L' * Z₁).submatrix e e = s • M₁ + M₂ := Matrix.ext fun i j => by
      simp only [Z₁, M₁, M₂, Matrix.mul_add, Matrix.mul_smul, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hM12_bl : ((L' * Z₁).submatrix e e).toBlocks₂₁ = 0 := Matrix.ext fun i j => by
      rw [hZ1_eq]; fin_cases i
      · have h2 : (L' * (Mb₁ * Ng)) (idxW m) (castM j) = 0 := by
          rw [hL'mul, Matrix.submatrix_apply, id_eq, hσW]
          have h := (c2LeftRowOp_mul_prod hStd r rf hMb1S hNgS).2.2.2.1 j
          rw [c2ct1bLM_apply] at hMb1ct
          rw [show L = c2LeftRowOp r rf from rfl, h, hMb1ct, zero_mul]
        change s * (L' * (Mv * A k₀)) (e (Sum.inr 0)) (e (Sum.inl j)) +
          (L' * (Mb₁ * Ng)) (e (Sum.inr 0)) (e (Sum.inl j)) = 0
        rw [show e (Sum.inr 0) = idxW m from hW'', show e (Sum.inl j) = castM j from rfl,
          h2, hL'mul, hMvAk_w j]; ring
      · have h2 : (L' * (Mb₁ * Ng)) (idxE m) (castM j) = 0 := by
          rw [hL'mul, Matrix.submatrix_apply, id_eq, hσE]
          have h := (c2LeftRowOp_mul_prod hStd r rf hMb1S hNgS).1 0 j
          rw [ha0 Mb₁ hMb1S] at h; simpa [L] using h
        change s * (L' * (Mv * A k₀)) (e (Sum.inr 1)) (e (Sum.inl j)) +
          (L' * (Mb₁ * Ng)) (e (Sum.inr 1)) (e (Sum.inl j)) = 0
        rw [show e (Sum.inr 1) = idxE m from hE'', show e (Sum.inl j) = castM j from rfl,
          h2, hL'mul, hMvAk_e j]; ring
    have hBrU : IsUnit ((L' * Z₁).submatrix e e).toBlocks₂₂ := by
      have hEq : ((L' * Z₁).submatrix e e).toBlocks₂₂ =
          s • M₁.toBlocks₂₂ + M₂.toBlocks₂₂ := by
        rw [hZ1_eq]; ext i j; simp [Matrix.toBlocks₂₂]
      rw [hEq]; exact hsU
    obtain ⟨t, htU⟩ := exists_isUnit_smul_add_of_block_upper hM0_bl hM12_bl
      (by rw [hM0_tl]; exact isUnit_one) hBrU
    exact ⟨t • Z₀ + Z₁, (S * S).add_mem ((S * S).smul_mem t hZ0S) ((S * S).add_mem
      ((S * S).smul_mem s (mul_mem_mul hMvS (hAS k₀))) (mul_mem_mul hMb1S hNgS)), htU⟩
  · push Not at hMb1
    have hZ0_eRow (j : Fin (m + 2)) : ((L * Z₀).submatrix σ id) (idxE m) j = 0 := by
      simp only [Matrix.submatrix_apply, id_eq, hσE, Z₀, Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hbl : c2bLM m (A l) 0 = 0 := hMb1 (A l) (hAS l) (hctA l)
      rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
      · rw [show j = castM ⟨j.1, h1⟩ from Fin.ext rfl]
        have h := (c2LeftRowOp_mul_prod hStd r rf (hAS l) (hVS l)).1 0 ⟨j.1, h1⟩
        rw [ha0 _ (hAS l)] at h; simpa [L] using h
      · rw [show j = idxW m from Fin.ext h2]
        have h := (c2LeftRowOp_mul_prod hStd r rf (hAS l) (hVS l)).2.1 0
        rw [ha0 _ (hAS l), hbl] at h; simpa [L] using h
      · rw [show j = idxE m from Fin.ext h3]
        have h := (c2LeftRowOp_mul_prod hStd r rf (hAS l) (hVS l)).2.2.1 0
        rw [ha0 _ (hAS l), hbl] at h; simpa [L] using h
    have hMvAk_eRow (j : Fin (m + 2)) : ((L * (Mv * A k₀)).submatrix σ id) (idxE m) j = 0 := by
      rw [Matrix.submatrix_apply, id_eq, hσE]
      have hbm : c2bLM m Mv 0 = 0 := hMb1 Mv hMvS hMvct
      rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
      · rw [show j = castM ⟨j.1, h1⟩ from Fin.ext rfl]
        have h := (c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k₀)).1 0 ⟨j.1, h1⟩
        rw [ha0 Mv hMvS] at h; simpa [L] using h
      · rw [show j = idxW m from Fin.ext h2]
        have h := (c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k₀)).2.1 0
        rw [ha0 Mv hMvS, hbm] at h; simpa [L] using h
      · rw [show j = idxE m from Fin.ext h3]
        have h := (c2LeftRowOp_mul_prod hStd r rf hMvS (hAS k₀)).2.2.1 0
        rw [ha0 Mv hMvS, hbm] at h; simpa [L] using h
    have hMbNg_eRow (j : Fin (m + 2)) :
        ((L * (Mb * Ng)).submatrix σ id) (idxE m) j = if j = idxE m then 1 else 0 := by
      rw [Matrix.submatrix_apply, id_eq, hσE]
      rcases (by omega : (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1) with h1 | h2 | h3
      · have hne : j ≠ idxE m := by simp [Fin.ext_iff]; omega
        simp only [hne, ↓reduceIte]
        rw [show j = castM ⟨j.1, h1⟩ from Fin.ext rfl]
        have h := (c2LeftRowOp_mul_prod hStd r rf hMbS hNgS).1 0 ⟨j.1, h1⟩
        rw [ha0 Mb hMbS] at h; simpa [L] using h
      · have hne : j ≠ idxE m := by simp [Fin.ext_iff]; omega
        simp only [hne, ↓reduceIte]
        rw [show j = idxW m from Fin.ext h2]
        have h := (c2LeftRowOp_mul_prod hStd r rf hMbS hNgS).2.1 0
        rw [ha0 Mb hMbS, hNgf] at h; simpa [L] using h
      · rw [show j = idxE m from Fin.ext h3]; simp only [↓reduceIte]
        have h := (c2LeftRowOp_mul_prod hStd r rf hMbS hNgS).2.2.1 0
        rw [ha0 Mb hMbS, hMbb0, hNgg] at h; simpa [L] using h
    let A₂ := ((L * Z₀).submatrix σ id).submatrix (idxE m).succAbove (idxE m).succAbove
    let A₁ :=
      ((L * (Mv * A k₀)).submatrix σ id).submatrix (idxE m).succAbove (idxE m).succAbove
    let A₀ := ((L * (Mb * Ng)).submatrix σ id).submatrix (idxE m).succAbove (idxE m).succAbove
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X] :=
      Matrix.of fun i j =>
        Polynomial.C (A₂ i j) * Polynomial.X ^ 2 +
        Polynomial.C (A₁ i j) * Polynomial.X + Polynomial.C (A₀ i j)
    have hPne : P.det ≠ 0 := by
      have hSuccCast (i : Fin m) : (idxE m).succAbove i.castSucc = castM i := by
        rw [show idxE m = Fin.last (m + 1) from Fin.ext rfl, Fin.succAbove_last]; rfl
      have hSuccLast : (idxE m).succAbove (Fin.last m) = idxW m := by
        rw [show idxE m = Fin.last (m + 1) from Fin.ext rfl, Fin.succAbove_last]; rfl
      have hDegCX (a : ℂ) : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le).trans
          (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
      refine det_poly_ne_zero_of_diag_deg_two P (fun i => ?_) (fun i j hij => ?_)
        (fun i => ?_) (fun j => ?_) ?_
      · have hA2 : A₂ i.castSucc i.castSucc = 1 := by
          simpa [A₂, hSuccCast] using hZ0_tl i i
        have hPij : P i.castSucc i.castSucc =
            Polynomial.X ^ 2 + (Polynomial.C (A₁ i.castSucc i.castSucc) * Polynomial.X +
              Polynomial.C (A₀ i.castSucc i.castSucc)) := by
          simp only [P, Matrix.of_apply, hA2, map_one, one_mul]; ring
        have hLt : (Polynomial.C (A₁ i.castSucc i.castSucc) * Polynomial.X +
            Polynomial.C (A₀ i.castSucc i.castSucc)).natDegree <
            (Polynomial.X ^ 2 : ℂ[X]).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt
            (lt_of_le_of_lt (hDegCX _) (by omega)) (by rw [Polynomial.natDegree_C]; omega))
        rw [hPij]
        refine ⟨(Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hLt), ?_⟩
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hLt, Polynomial.natDegree_X_pow]
      · have hA2 : A₂ i.castSucc j.castSucc = 0 := by
          simpa [A₂, hSuccCast, hij] using hZ0_tl i j
        simp only [P, Matrix.of_apply, hA2, map_zero, zero_mul, zero_add]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (hDegCX _)
          (by rw [Polynomial.natDegree_C]; omega))
      · simp only [P, Matrix.of_apply]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_mul_le).trans (by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]))
            ((hDegCX _).trans (by omega))))
          (by rw [Polynomial.natDegree_C]; omega))
      · have hA2 : A₂ (Fin.last m) j.castSucc = 0 := by
          simpa [A₂, hSuccCast, hSuccLast] using hZ0_w j
        have hA1 : A₁ (Fin.last m) j.castSucc = 0 := by
          simpa [A₁, hSuccCast, hSuccLast] using hMvAk_w j
        simp only [P, Matrix.of_apply, hA2, hA1, map_zero, zero_mul, add_zero, zero_add,
          Polynomial.natDegree_C]
      · have hA1 : A₁ (Fin.last m) (Fin.last m) = c2vLM m Mv k₀ := by
          simpa [A₁, hSuccLast] using hMvAk_ww
        have hCoeff1 : (P (Fin.last m) (Fin.last m)).coeff 1 = c2vLM m Mv k₀ := by
          simp [P, hA1, Polynomial.coeff_X_pow]
        have hne : P (Fin.last m) (Fin.last m) ≠ 0 := fun h0 =>
          hMvk (by rw [← hCoeff1, h0, Polynomial.coeff_zero])
        refine ⟨hne, ?_⟩
        by_contra hlt
        have hDeg0 : (P (Fin.last m) (Fin.last m)).natDegree < 1 := by omega
        exact hMvk (hCoeff1 ▸ Polynomial.coeff_eq_zero_of_natDegree_lt hDeg0)
    obtain ⟨u, hu⟩ := exists_forall_eval_ne_zero Finset.univ ![P.det]
      (fun i _ => by fin_cases i; exact hPne)
    let Z := u ^ 2 • Z₀ + u • (Mv * A k₀) + Mb * Ng
    refine ⟨Z, (S * S).add_mem ((S * S).add_mem ((S * S).smul_mem _ hZ0S)
      ((S * S).smul_mem _ (mul_mem_mul hMvS (hAS k₀)))) (mul_mem_mul hMbS hNgS),
      hUnitBack Z ?_⟩
    refine det_ne_zero_of_single_row (idxE m) (idxE m) (fun j hj => by
      have h1 := hZ0_eRow j; have h2 := hMvAk_eRow j; have h3 := hMbNg_eRow j
      simp only [hj, ↓reduceIte] at h3
      simp only [Z, Matrix.mul_add, Matrix.mul_smul, Matrix.submatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, id_eq] at h1 h2 h3 ⊢
      rw [h1, h2, h3]; ring) (by
      have h1 := hZ0_eRow (idxE m); have h2 := hMvAk_eRow (idxE m); have h3 := hMbNg_eRow (idxE m)
      simp only [↓reduceIte] at h3
      simp only [Z, Matrix.mul_add, Matrix.mul_smul, Matrix.submatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, id_eq] at h1 h2 h3 ⊢
      rw [h1, h2, h3]; norm_num) ?_
    have hEval : ((L * Z).submatrix σ id).submatrix (idxE m).succAbove (idxE m).succAbove =
        (Polynomial.evalRingHom u).mapMatrix P := Matrix.ext fun i j => by
      simp only [Z, A₂, A₁, A₀, P, RingHom.mapMatrix_apply, Matrix.map_apply,
        Polynomial.coe_evalRingHom, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Matrix.submatrix_apply,
        Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hEval, ← RingHom.map_det]
    simpa [Polynomial.coe_evalRingHom] using hu 0 (Finset.mem_univ 0)

end Matrix
