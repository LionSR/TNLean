/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZEdgeMPU
public import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolBlocking
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Analysis.Norm.L2OpNormReindex

/-!
# Hamiltonian conjugation by bond-2 commuting-gate matrix product unitaries

Conjugating a two-local translation-invariant Hamiltonian by the commuting-gate matrix product
unitary `edgeMPU Q₀ Q₁ Φ` yields again a nearest-neighbour Hamiltonian once three sites are
blocked into one supersite:
* `chain3Equiv`: identification of `N` blocked three-site supersites with a chain of `N * 3`
  sites.
* `edgeConj3`, `edgeConj3_isHermitian`, `norm_edgeConj3_le`, `continuous_edgeConj3`: the
  three-site-blocked nearest-neighbour interaction obtained from the exact four-site
  conjugation `edge4Op` of a two-site term, its Hermiticity, norm bound, and continuity.
* `hamiltonian_edgeConj3`: on rings of `N ≥ 2` blocks, the periodic Hamiltonian of
  `edgeConj3` is one third of the conjugate of the unblocked periodic Hamiltonian by
  `edgeMPU`, read on the blocked chain.

## References
* Stephen, arXiv:2404.15883, §6.3 (disentangling commuting-gate MPUs for split-index MPS).
-/

@[expose] public section

noncomputable section

open ManyBody MPOTensor MPSTensor MPTensor TNLean.MPS.LSymbolBlocking
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

namespace ControlledZGauging

/-- The window of four consecutive sites starting at site `s` of six. -/
def win4in6 (s : Fin 3) : Fin 4 ↪ Fin 6 :=
  ⟨fun i ↦ ⟨s.val + i.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩

/-- Reindexing equivalence identifying `N` blocked three-site supersites `Fin (d ^ 3)` with a
chain of `N * 3` sites `Fin d`. -/
def chain3Equiv (d N : ℕ) : (Fin N → Fin (d ^ 3)) ≃ (Fin (N * 3) → Fin d) :=
  (Equiv.piCongrRight fun _ ↦ (blockFinEquiv d 3).symm).trans (Kraus.blockConfigEquiv (Fin d) N 3)

/-- Three-site-blocked nearest-neighbour interaction obtained by conjugating a two-site
interaction `h` by `edgeMPU Q₀ Q₁ Φ`, averaging the three 4-site terms inside each 6-site
window of two adjacent 3-site blocks (`arXiv:2404.15883`, §6.3). -/
def edgeConj3 {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ)
    (h : MPOTensor.ChainOperator d 2) : MPOTensor.ChainOperator (d ^ 3) 2 :=
  ((1 / 3 : ℝ) : ℂ) • ((∑ s : Fin 3, placeAlong (X := fun _ : Fin 6 ↦ Fin d) (win4in6 s)
    (edge4Op Q₀ Q₁ Φ * placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
      (edge4Op Q₀ Q₁ Φ)ᴴ)).submatrix (chain3Equiv d 2) (chain3Equiv d 2))

/-- `edgeConj3` preserves Hermiticity (`arXiv:2404.15883`, §6.3). -/
theorem edgeConj3_isHermitian {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ)
    {h : MPOTensor.ChainOperator d 2} (hh : h.IsHermitian) :
    (edgeConj3 Q₀ Q₁ Φ h).IsHermitian := by
  have hsum : (∑ s : Fin 3, placeAlong (X := fun _ : Fin 6 ↦ Fin d) (win4in6 s)
      (edge4Op Q₀ Q₁ Φ * placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
        (edge4Op Q₀ Q₁ Φ)ᴴ))ᴴ =
      ∑ s : Fin 3, placeAlong (X := fun _ : Fin 6 ↦ Fin d) (win4in6 s)
        (edge4Op Q₀ Q₁ Φ * placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
          (edge4Op Q₀ Q₁ Φ)ᴴ) := by
    rw [Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← placeAlong_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← placeAlong_conjTranspose, hh.eq, Matrix.mul_assoc]
  rw [Matrix.IsHermitian, edgeConj3, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_submatrix, hsum]

/-- `edgeConj3` is non-expansive in the `L²` operator norm (`arXiv:2404.15883`, §6.3). -/
theorem norm_edgeConj3_le {d : ℕ} (ed : EdgeMPUData d) (h : MPOTensor.ChainOperator d 2) :
    ‖edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h‖ ≤ ‖h‖ := by
  let V : unitary (Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) :=
    ⟨edge4Op ed.Q₀ ed.Q₁ ed.Φ, edge4Op_mem_unitaryGroup ed⟩
  rw [edgeConj3, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∀ A : MPOTensor.ChainOperator d 6,
      A.submatrix (chain3Equiv d 2) (chain3Equiv d 2) =
        Matrix.reindex (chain3Equiv d 2).symm (chain3Equiv d 2).symm A from fun _ ↦ rfl,
    Matrix.l2_opNorm_reindex_equiv]
  have hsum : ‖∑ s : Fin 3, placeAlong (X := fun _ : Fin 6 ↦ Fin d) (win4in6 s)
      (edge4Op ed.Q₀ ed.Q₁ ed.Φ * placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
        (edge4Op ed.Q₀ ed.Q₁ ed.Φ)ᴴ)‖ ≤ ∑ _s : Fin 3, ‖h‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ (norm_placeAlong_le _ _).trans ?_)
    have hc : ‖(V : Matrix _ _ ℂ) *
        placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
        ((star V : unitary _) : Matrix _ _ ℂ)‖ =
        ‖placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h‖ := by
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hc.le.trans (norm_placeAlong_le _ _)
  have h3 : (∑ _s : Fin 3, ‖h‖) = 3 * ‖h‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hsum.trans_eq h3) (by positivity : (0 : ℝ) ≤ 1 / 3)]

/-- `edgeConj3 Q₀ Q₁ Φ` is continuous on finite-dimensional two-site operators
(`arXiv:2404.15883`, §6.3). -/
theorem continuous_edgeConj3 {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (edgeConj3 Q₀ Q₁ Φ) := by
  let L : MPOTensor.ChainOperator d 2 →ₗ[ℂ] MPOTensor.ChainOperator (d ^ 3) 2 :=
    { toFun := edgeConj3 Q₀ Q₁ Φ
      map_add' := fun x y ↦ by
        ext σ τ; simp [edgeConj3, placeAlong_add, Matrix.add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext σ τ; simp [edgeConj3, placeAlong_smul, ← Finset.smul_sum]; ring }
  exact L.continuous_of_finiteDimensional

/-- Exact periodic Hamiltonian conjugation for `edgeConj3` on rings of `N ≥ 2` three-site blocks
(`arXiv:2404.15883`, §6.3). -/
theorem hamiltonian_edgeConj3 {d N : ℕ} [NeZero N] (h2N : 2 ≤ N) (ed : EdgeMPUData d)
    (h : MPOTensor.ChainOperator d 2) :
    haveI : NeZero (N * 3) := ⟨by omega⟩
    (Interaction.translationInvariant N (edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h)).hamiltonian =
      ((1 / 3 : ℝ) : ℂ) •
        ((mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *
          (Interaction.translationInvariant (N * 3) h).hamiltonian *
          (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3))ᴴ).submatrix
            (chain3Equiv d N) (chain3Equiv d N)) := by
  have : NeZero (N * 3) := ⟨by omega⟩
  have h6 : 6 ≤ N * 3 := by omega
  have h2M : 2 ≤ N * 3 := by omega
  have h4M : 4 ≤ N * 3 := by omega
  let conj4 := edge4Op ed.Q₀ ed.Q₁ ed.Φ *
    placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h * (edge4Op ed.Q₀ ed.Q₁ ed.Φ)ᴴ
  have hplace (k : Fin N) (X : MPOTensor.ChainOperator d 6) :
      placeAlong (X := fun _ : Fin N ↦ Fin (d ^ 3)) (ringWindow h2N k)
        (X.submatrix (chain3Equiv d 2) (chain3Equiv d 2)) =
      (placeAlong (X := fun _ : Fin (N * 3) ↦ Fin d)
        (ringWindow h6 ⟨k.val * 3, by omega⟩) X).submatrix
          (chain3Equiv d N) (chain3Equiv d N) := by
    have hw (t : Fin (2 * 3)) :
        finProdFinEquiv.symm (ringWindow h6 ⟨k.val * 3, by omega⟩ t) =
          (ringWindow h2N k ((finProdFinEquiv (m := 2) (n := 3)).symm t).1,
            ((finProdFinEquiv (m := 2) (n := 3)).symm t).2) := by
      apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
      simp only [ringWindow_apply, Fin.val_add, Fin.val_castLE, finProdFinEquiv, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk, Fin.val_mk]
      change (k.val * 3 + t.val) % (N * 3) = t.val % 3 + 3 * ((k.val + t.val / 3) % N)
      by_cases ht : t.val < 3
      · rw [Nat.div_eq_of_lt ht, add_zero, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt k.isLt,
          Nat.mod_eq_of_lt (by omega)]; omega
      · have hq : t.val / 3 = 1 := by omega
        rw [hq]; by_cases hk : k.val + 1 < N
        · rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show k.val + 1 = N by omega, Nat.mod_self, mul_zero, add_zero,
            show k.val * 3 + t.val = (t.val - 3) + N * 3 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
    ext σ τ; rw [Matrix.submatrix_apply, placeAlong_apply, placeAlong_apply]
    have hcond : (∀ v : Fin N, (∀ u : Fin 2, ringWindow h2N k u ≠ v) → σ v = τ v) ↔
        ∀ m : Fin (N * 3), (∀ t : Fin 6, ringWindow h6 ⟨k.val * 3, by omega⟩ t ≠ m) →
          chain3Equiv d N σ m = chain3Equiv d N τ m := by
      constructor
      · intro h1 m hm; simp only [chain3Equiv, Equiv.trans_apply, Kraus.blockConfigEquiv_apply,
          Equiv.piCongrRight_apply, Pi.map_apply]
        rw [h1 _ fun u hu ↦ hm (finProdFinEquiv (m := 2) (n := 3) (u, (finProdFinEquiv.symm m).2))
          (finProdFinEquiv.symm.injective (by rw [hw, Equiv.symm_apply_apply, hu]))]
      · intro h2 v hv; apply (blockFinEquiv d 3).symm.injective; funext r
        have hm := h2 (finProdFinEquiv (v, r)) fun t ht ↦ by
          have hp := congrArg finProdFinEquiv.symm ht
          rw [hw, Equiv.symm_apply_apply] at hp; exact hv _ (congrArg Prod.fst hp)
        simpa [chain3Equiv, Kraus.blockConfigEquiv_apply] using hm
    split_ifs with h1 h2 h2
    · rw [Matrix.submatrix_apply]; congr 1 <;>
        (funext t; simp only [chain3Equiv, Equiv.trans_apply, Kraus.blockConfigEquiv_apply,
          Equiv.piCongrRight_apply, Pi.map_apply, hw])
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · rfl
  have hH_L : (Interaction.translationInvariant N (edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h)).hamiltonian =
      ((1 / 3 : ℝ) : ℂ) • ((∑ k : Fin N, ∑ s : Fin 3,
        placeAlong (X := fun _ : Fin (N * 3) ↦ Fin d)
          (ringWindow h4M (finProdFinEquiv (k, s))) conj4).submatrix
            (chain3Equiv d N) (chain3Equiv d N)) := by
    change ∑ k : Fin N, (Interaction.translationInvariant N _).term k = _
    simp_rw [Interaction.translationInvariant_term_of_le _ h2N, edgeConj3, placeAlong_smul,
      ← Finset.smul_sum, hplace, placeAlong_sum, ← Matrix.submatrix_sum]
    refine congrArg (fun M : MPOTensor.ChainOperator d (N * 3) ↦
        ((1 / 3 : ℝ) : ℂ) • M.submatrix (chain3Equiv d N) (chain3Equiv d N))
      (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_)
    have hemb : (win4in6 s).trans (ringWindow h6 ⟨k.val * 3, by omega⟩) =
        ringWindow h4M (finProdFinEquiv (k, s)) := by
      ext i
      simp only [Function.Embedding.trans_apply, ringWindow_apply, win4in6, Fin.val_add,
        Fin.val_castLE, finProdFinEquiv, Equiv.coe_fn_mk]
      exact congrArg (· % (N * 3)) (by change k.val * 3 + (s.val + i.val) = _; omega)
    rw [placeAlong_placeAlong, hemb]
  rw [hH_L]; change _ = ((1 / 3 : ℝ) : ℂ) • ((mpo _ (N * 3) *
    (∑ j : Fin (N * 3), (Interaction.translationInvariant (N * 3) h).term j) *
      (mpo _ (N * 3))ᴴ).submatrix _ _)
  congr 2; rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Interaction.translationInvariant_term_of_le _ h2M]
  rw [← Fintype.sum_prod_type']; simp only [Prod.mk.eta]
  rw [Equiv.sum_comp (finProdFinEquiv (m := N) (n := 3))
    (fun j ↦ placeAlong (X := fun _ : Fin (N * 3) ↦ Fin d) (ringWindow h4M j) conj4)]
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (N * 3))) _ _ fun j ↦
    (mpo_edgeMPU_conj_placeAlong_two h6 ed j h).symm

end ControlledZGauging
