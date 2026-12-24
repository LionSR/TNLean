/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.RectangularChain
public import TNLean.MPS.ParentHamiltonian.OpenBoundary.VaryingPhysicalParentHamiltonian

/-!
# The unique ground-state line of an open parent Hamiltonian

Consider an open chain of \(N\ge2\) sites with one-dimensional end bonds, whose site matrices
satisfy \(\sum_xA^{[k]}_xA^{[k]\dagger}_x=\mathbb 1\) and span the full space of rectangular
matrices at each site. The physical alphabets and the bond dimensions may vary along the chain.
Then the kernel of the parent Hamiltonian is the line spanned by the normalized chain state.

The proof is the induction of the source. Suppose the coefficients of a kernel vector are
\(\operatorname{tr}(Z_\sigma P_{m+1}(\sigma))\), where \(P_m\) is the ordered product over the
first \(m\) sites and \(Z_\sigma\) depends only on the letters after them. The equation at the
pair \(m,m+1\) writes the same coefficients as
\(\operatorname{tr}(X_\sigma A^{[m]}_{\sigma_m}A^{[m+1]}_{\sigma_{m+1}})\). Since the matrices at
site \(m\) span, \(Z_\sigma P_m=A^{[m+1]}_{\sigma_{m+1}}X_\sigma\), and
\(\sum_wP_m(w)P_m(w)^\dagger=\mathbb 1\) gives
\(Z_\sigma=A^{[m+1]}_{\sigma_{m+1}}\sum_wX_{w\sigma}P_m(w)^\dagger\). This moves the site
\(m+1\) into the product.

**Local fix (chains with an adjacent pair):** the kernel statements assume \(N\ge2\), the source's
setup of a Hamiltonian summed over adjacent pairs; a one-site chain has no interaction term.
Documented in `docs/paper-gaps/pgvwc07_open_parent_domain.tex`.

Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 9 and proof,
`Papers/quant-ph_0608197/MPSarchive.tex`, lines 1195–1237.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-- If \(\operatorname{tr}(MB_j)=\operatorname{tr}(M'B_j)\) for a spanning family \(B_j\), then
\(M=M'\). This is the use of condition C1 in PGVWC07, Theorem 9 proof, lines 1220–1224. -/
private theorem eq_of_trace_mul_spanning {b c J : Type*} [Fintype b] [Fintype c]
    (B : J → Matrix b c ℂ) (hB : Submodule.span ℂ (Set.range B) = ⊤) (M M' : Matrix c b ℂ)
    (h : ∀ j, Matrix.trace (M * B j) = Matrix.trace (M' * B j)) : M = M' := by
  have hlin :
      (Matrix.traceLinearMap c ℂ ℂ).comp (_root_.mulLeftLinearMap c ℂ M) =
        (Matrix.traceLinearMap c ℂ ℂ).comp (_root_.mulLeftLinearMap c ℂ M') :=
    LinearMap.ext_on_range hB h
  exact Matrix.ext_iff_trace_mul_right.mpr fun T ↦ DFunLike.congr_fun hlin T

variable {α : ℕ → Type*} (D : ℕ → ℕ) {N : ℕ}
  (A : ∀ k : Fin N, α k.val → Matrix (Fin (D k.val)) (Fin (D (k.val + 1))) ℂ)

/-- The ordered product of the matrices at the first `m` sites. -/
private noncomputable def prefixProduct {m : ℕ} (hm : m ≤ N) (w : (k : Fin m) → α k.val) :
    Matrix (Fin (D 0)) (Fin (D m)) ℂ :=
  Kraus.Chain.eval α (fun k ↦ Fin (D k)) (fun k : Fin m ↦ A (k.castLE hm)) w

private theorem prefixProduct_succ {m : ℕ} (hm : m + 1 ≤ N) (w : (k : Fin (m + 1)) → α k.val) :
    prefixProduct D A hm w =
      prefixProduct D A (Nat.le_of_succ_le hm) (fun k ↦ w k.castSucc) *
        A ⟨m, hm⟩ (w ⟨m, m.lt_succ_self⟩) :=
  Kraus.Chain.eval_succ' α (fun k ↦ Fin (D k)) _ w

/-- Sitewise row normalization passes to the ordered products over all words.
Source: PGVWC07, Theorem 9 proof, lines 1225–1237. -/
private theorem sum_eval_mul_conjTranspose {n : ℕ} (α : ℕ → Type*) [∀ k, Fintype (α k)]
    (D : ℕ → ℕ) (A : ∀ k : Fin n, α k.val → Matrix (Fin (D k.val)) (Fin (D (k.val + 1))) ℂ)
    (hA : ∀ k, ∑ x, A k x * (A k x)ᴴ = 1) :
    ∑ w, Kraus.Chain.eval α (fun k ↦ Fin (D k)) A w *
      (Kraus.Chain.eval α (fun k ↦ Fin (D k)) A w)ᴴ = 1 := by
  have h : Kraus.Chain.transfer α (fun k ↦ Fin (D k)) A 1 = 1 := by
    induction n generalizing α D with
    | zero => rfl
    | succ n ih =>
      rw [Kraus.Chain.transfer, LinearMap.comp_apply,
        ih (fun k ↦ α (k + 1)) (fun k ↦ D (k + 1)) (fun k ↦ A k.succ) (fun k ↦ hA k.succ),
        Kraus.mapLM_apply, Kraus.map_apply]
      simpa only [Matrix.mul_one] using hA ⟨0, n.succ_pos⟩
  simpa only [Kraus.Chain.transfer_apply, Matrix.mul_one] using h

/-- Replace the first `m` letters of a configuration. -/
private def replacePrefix (m : ℕ) (w : (k : Fin m) → α k.val) (σ : (k : Fin N) → α k.val) :
    (k : Fin N) → α k.val :=
  fun k ↦ if h : k.val < m then w ⟨k.val, h⟩ else σ k

/-- If a coefficient family has a boundary representation at every adjacent pair, one boundary
matrix represents it on the whole chain.
Source: PGVWC07, Theorem 9 proof, lines 1212–1237. -/
theorem exists_boundary_of_adjacent_pair_boundaries [∀ k, Fintype (α k)] (hN : 2 ≤ N)
    (hA : ∀ k, ∑ x, A k x * (A k x)ᴴ = 1)
    (hC1 : ∀ k, Submodule.span ℂ (Set.range (A k)) = ⊤)
    (ψ : ((k : Fin N) → α k.val) → ℂ)
    (hpair : ∀ (p : ℕ) (hp : p + 1 < N),
      ∃ X : ((k : Fin N) → α k.val) → Matrix (Fin (D (p + 2))) (Fin (D p)) ℂ,
        (∀ σ τ, (∀ k : Fin N, k.val ≠ p → k.val ≠ p + 1 → σ k = τ k) → X σ = X τ) ∧
          ∀ σ, ψ σ = Matrix.trace (X σ * A ⟨p, by omega⟩ (σ ⟨p, by omega⟩) *
            A ⟨p + 1, hp⟩ (σ ⟨p + 1, hp⟩))) :
    ∃ Z : Matrix (Fin (D N)) (Fin (D 0)) ℂ, ∀ σ,
      ψ σ = Matrix.trace (Z * Kraus.Chain.eval α (fun k ↦ Fin (D k)) A σ) := by
  classical
  have hrep : ∀ m, 1 ≤ m → ∀ hm : m + 1 ≤ N,
      ∃ Z : ((k : Fin N) → α k.val) → Matrix (Fin (D (m + 1))) (Fin (D 0)) ℂ,
        (∀ σ τ, (∀ k : Fin N, m + 1 ≤ k.val → σ k = τ k) → Z σ = Z τ) ∧
          ∀ σ, ψ σ = Matrix.trace (Z σ * prefixProduct D A hm fun k ↦ σ (k.castLE hm)) := by
    intro m hm₁
    induction m, hm₁ using Nat.le_induction with
    | base =>
      intro hm
      obtain ⟨X, hindep, hX⟩ := hpair 0 (by omega)
      refine ⟨X, fun σ τ h ↦ hindep σ τ fun k _ _ ↦ h k (by omega), fun σ ↦ ?_⟩
      rw [hX, prefixProduct_succ, prefixProduct_succ]
      rw [prefixProduct, Kraus.Chain.eval_zero, Matrix.one_mul, Matrix.mul_assoc]
      rfl
    | succ m hm₁ ih =>
      intro hm
      obtain ⟨Z, hZindep, hZ⟩ := ih (by omega)
      obtain ⟨X, hXindep, hX⟩ := hpair m (by omega)
      let P := prefixProduct D A (show m ≤ N by omega)
      -- The matrices at site `m` span, so the two representations agree before that site.
      have hmatch (σ : (k : Fin N) → α k.val) (w : (k : Fin m) → α k.val) :
          Z σ * P w = A ⟨m + 1, hm⟩ (σ ⟨m + 1, hm⟩) * X (replacePrefix m w σ) := by
        refine eq_of_trace_mul_spanning _ (hC1 ⟨m, by omega⟩) _ _ fun x ↦ ?_
        let ρ := Function.update (replacePrefix m w σ) ⟨m, by omega⟩ x
        have hρm : ρ ⟨m, by omega⟩ = x := Function.update_self ..
        have hρ (k : Fin N) (hk : k.val ≠ m) : ρ k = replacePrefix m w σ k :=
          Function.update_of_ne (fun h ↦ hk (congrArg Fin.val h)) ..
        have h₁ := hZ ρ
        have h₂ := hX ρ
        rw [hZindep ρ σ fun k hk ↦ by
            rw [hρ k (by omega), replacePrefix, dite_eq_right (by omega)],
          prefixProduct_succ, show (fun k : Fin m ↦ ρ (k.castSucc.castLE (by omega))) = w by
            funext k
            rw [hρ _ (by simp; omega)]
            exact dite_eq_left k.isLt] at h₁
        rw [hXindep ρ (replacePrefix m w σ) fun k hk _ ↦ hρ k hk, hρm,
          hρ ⟨m + 1, hm⟩ (by simp), show replacePrefix m w σ ⟨m + 1, hm⟩ = σ ⟨m + 1, hm⟩ from
            dite_eq_right (by simp), Matrix.trace_mul_cycle] at h₂
        rw [Matrix.mul_assoc]
        exact (congrArg _ (congrArg _ (congrArg _ (congrArg _ hρm.symm)))).trans
          (h₁.symm.trans h₂)
      refine ⟨fun σ ↦ ∑ w, X (replacePrefix m w σ) * (P w)ᴴ, fun σ τ h ↦ ?_, fun σ ↦ ?_⟩
      · refine Finset.sum_congr rfl fun w _ ↦ congrArg (· * _) (hXindep _ _ fun k hk hk' ↦ ?_)
        simp only [replacePrefix]
        split_ifs
        · rfl
        · exact h k (by omega)
      · have hZσ : Z σ = A ⟨m + 1, hm⟩ (σ ⟨m + 1, hm⟩) *
            ∑ w, X (replacePrefix m w σ) * (P w)ᴴ := by
          rw [Matrix.mul_sum, ← Matrix.mul_one (Z σ),
            ← show ∑ w, P w * (P w)ᴴ = 1 from
              sum_eval_mul_conjTranspose α D _ fun k ↦ hA (k.castLE (by omega)), Matrix.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hmatch σ w]
        rw [hZ, hZσ, prefixProduct_succ D A hm, Matrix.mul_assoc, Matrix.trace_mul_comm,
          ← Matrix.mul_assoc]
        rfl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  obtain ⟨Z, hindep, hZ⟩ := hrep (m + 1) (by omega) le_rfl
  by_cases hne : Nonempty ((k : Fin (m + 2)) → α k.val)
  · obtain ⟨σ₀⟩ := hne
    refine ⟨Z σ₀, fun σ ↦ ?_⟩
    rw [hindep σ₀ σ fun k hk ↦ absurd k.isLt (by omega)]
    exact hZ σ
  · exact ⟨0, fun σ ↦ (hne ⟨σ⟩).elim⟩

/-- The state of an open chain with one-dimensional end bonds: its coefficients are the entries
of the ordered matrix products. Source: PGVWC07, Theorem 9, lines 1195–1205. -/
noncomputable def varyingPhysicalScalarState (hleft : D 0 = 1) (hright : D N = 1) :
    EuclideanSpace ℂ ((k : Fin N) → α k.val) :=
  WithLp.toLp 2 fun σ ↦ Kraus.Chain.eval α (fun k ↦ Fin (D k)) A σ
    (Fin.cast hleft.symm 0) (Fin.cast hright.symm 0)

/-- Sitewise row normalization and one-dimensional end bonds normalize the chain state.
Source: PGVWC07, canonical form and Theorem 9 proof, lines 1195–1237. -/
theorem norm_varyingPhysicalScalarState_eq_one [∀ k, Fintype (α k)]
    (hleft : D 0 = 1) (hright : D N = 1)
    (hA : ∀ k, ∑ x, A k x * (A k x)ᴴ = 1) :
    ‖varyingPhysicalScalarState D A hleft hright‖ = 1 := by
  let _ : Unique (Fin (D N)) := (finCongr hright).unique
  let l : Fin (D 0) := Fin.cast hleft.symm 0
  have h := congrArg (fun M : Matrix (Fin (D 0)) (Fin (D 0)) ℂ ↦ (M l l).re)
    (sum_eval_mul_conjTranspose α D A hA)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_unique, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at h
  have hsq : ‖varyingPhysicalScalarState D A hleft hright‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← h]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Subsingleton.elim (default : Fin (D N)) (Fin.cast hright.symm 0)]
    rfl
  nlinarith [norm_nonneg (varyingPhysicalScalarState D A hleft hright)]

/-- The chain state is annihilated by its parent Hamiltonian, without any spanning or
normalization assumption. Source: PGVWC07, Theorem 9, lines 1195–1217. -/
theorem varyingPhysicalParentHamiltonian_apply_varyingPhysicalScalarState [∀ k, Fintype (α k)]
    (hleft : D 0 = 1) (hright : D N = 1) :
    varyingPhysicalParentHamiltonian (fun k : Fin N ↦ α k.val) D A
      (varyingPhysicalScalarState D A hleft hright) = 0 := by
  rw [varyingPhysicalParentHamiltonian_apply_eq_zero_iff]
  intro p hp
  obtain ⟨q, rfl⟩ : ∃ q, N = p + 2 + q := ⟨N - (p + 2), by omega⟩
  let l : Fin (D 0) := Fin.cast hleft.symm 0
  let r : Fin (D (p + 2 + q)) := Fin.cast hright.symm 0
  let S (σ : (k : Fin (p + 2 + q)) → α k.val) :
      Matrix (Fin (D (p + 2))) (Fin (D (p + 2 + q))) ℂ :=
    Kraus.Chain.eval (fun k ↦ α (p + 2 + k)) (fun k ↦ Fin (D (p + 2 + k)))
      (fun k ↦ A (Fin.natAdd (p + 2) k)) (fun k ↦ σ (Fin.natAdd (p + 2) k))
  let P (σ : (k : Fin (p + 2 + q)) → α k.val) :=
    prefixProduct D A (show p ≤ p + 2 + q by omega) fun k ↦ σ (k.castLE (by omega))
  refine ⟨fun σ ↦ S σ * Matrix.single r l (1 : ℂ) * P σ, fun σ τ h ↦ ?_, fun σ ↦ ?_⟩
  · have hS : S σ = S τ := Kraus.Chain.eval_congr _ _ fun k ↦
      congrArg _ (h _ (by simp; omega) (by simp; omega))
    have hP : P σ = P τ := Kraus.Chain.eval_congr _ _ fun k ↦
      congrArg _ (h _ (by simp; omega) (by simp; omega))
    simp only [hS, hP]
  · have hsplit : Kraus.Chain.eval α (fun k ↦ Fin (D k)) A σ =
        prefixProduct D A (show p + 2 ≤ p + 2 + q by omega)
          (fun k ↦ σ (k.castLE (by omega))) * S σ :=
      Kraus.Chain.eval_add α (fun k ↦ Fin (D k)) A σ
    rw [prefixProduct_succ, prefixProduct_succ] at hsplit
    have htrace (M : Matrix (Fin (D 0)) (Fin (D (p + 2 + q))) ℂ) :
        Matrix.trace (Matrix.single r l (1 : ℂ) * M) = M l r := by
      rw [Matrix.trace_single_mul, one_smul]
    refine (htrace _).symm.trans ?_
    rw [hsplit, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (S σ)]
    simp only [Matrix.mul_assoc]
    rfl

/-- **Unique ground state of the open parent Hamiltonian.** On a chain of at least two sites with
one-dimensional end bonds, normalized rows and spanning site matrices, the kernel of the parent
Hamiltonian is the line of the chain state. The physical alphabets may vary with the site.
Source: PGVWC07, Theorem 9 and equation unique-OBC, lines 1195–1237. -/
theorem ker_varyingPhysicalParentHamiltonian_eq_span [∀ k, Fintype (α k)]
    (hN : 2 ≤ N) (hleft : D 0 = 1) (hright : D N = 1)
    (hA : ∀ k, ∑ x, A k x * (A k x)ᴴ = 1)
    (hC1 : ∀ k, Submodule.span ℂ (Set.range (A k)) = ⊤) :
    LinearMap.ker (varyingPhysicalParentHamiltonian (fun k : Fin N ↦ α k.val) D A) =
      Submodule.span ℂ {varyingPhysicalScalarState D A hleft hright} := by
  refine le_antisymm (fun ψ hψ ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (varyingPhysicalParentHamiltonian_apply_varyingPhysicalScalarState D A hleft hright))
  obtain ⟨Z, hZ⟩ := exists_boundary_of_adjacent_pair_boundaries D A hN hA hC1 ψ
    ((varyingPhysicalParentHamiltonian_apply_eq_zero_iff _ D A ψ).mp hψ)
  let _ : Unique (Fin (D 0)) := (finCongr hleft).unique
  let _ : Unique (Fin (D N)) := (finCongr hright).unique
  refine Submodule.mem_span_singleton.mpr ⟨Z default default, PiLp.ext fun σ ↦ ?_⟩
  rw [hZ σ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_unique]
  rw [PiLp.smul_apply, smul_eq_mul]
  congr 2

/-- The ground space of the open parent Hamiltonian is one-dimensional.
Source: PGVWC07, Theorem 9, lines 1195–1237. -/
theorem finrank_ker_varyingPhysicalParentHamiltonian_eq_one [∀ k, Fintype (α k)]
    (hN : 2 ≤ N) (hleft : D 0 = 1) (hright : D N = 1)
    (hA : ∀ k, ∑ x, A k x * (A k x)ᴴ = 1)
    (hC1 : ∀ k, Submodule.span ℂ (Set.range (A k)) = ⊤) :
    Module.finrank ℂ
      (LinearMap.ker (varyingPhysicalParentHamiltonian (fun k : Fin N ↦ α k.val) D A)) = 1 := by
  rw [ker_varyingPhysicalParentHamiltonian_eq_span D A hN hleft hright hA hC1]
  refine finrank_span_singleton fun hzero ↦ ?_
  have hnorm := norm_varyingPhysicalScalarState_eq_one D A hleft hright hA
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

end Matrix
