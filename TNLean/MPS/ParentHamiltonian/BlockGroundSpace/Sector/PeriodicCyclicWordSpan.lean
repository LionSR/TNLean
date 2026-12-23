/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace
import TNLean.MPS.CanonicalForm.Periodic.CyclicBlockedWordSpan
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSumSelectors
import TNLean.MPS.Transfer.Primitivity.ShitovBounds
import TNLean.MPS.Transfer.Spectrum.PrimitiveOverlap
import TNLean.MPS.Tensor.GroundSpace.GroundSpace
import QICLean.Kraus.IrreducibleAction

/-!
# Quantitative cyclic word-span threshold and open-chain intersection for periodic blocks

For any periodic MPS tensor \(A\) of period \(m\) and bond dimension \(D_j \le D\),
combining cyclic primitive-sector resolution, Shitov's quadratic quantum Wielandt bound
on the smallest cyclic sector \(j_*\) (of dimension \(s_* \le D / m\), giving block
injectivity at \(k_* = s_*^2 + 2 s_* - 3\)), smallest-sector propagation to every cyclic
sector at blocked length \(k_* + 1\), and three-block selector spanning gives an explicit
quadratic threshold \(L_{\mathrm{cyc}}(D) = 6 D^2\) such that for every \(L \ge 6 D^2\),
the length-\(L\) word span of \(A\) equals the cyclic-shift subspace \(\mathcal{C}(Q, L)\)
for a family of nonzero mutually orthogonal cyclic projections \(Q_u\)
(\(u \in \mathbb{Z}/m\mathbb{Z}\)) satisfying \(Q_u A^i = A^i Q_{u+1}\).

From this cyclic word-span equality and left-canonical normalization, we establish:
* smallest-sector propagation of block injectivity across cyclic sectors;
* the dual cyclic subspace \(\mathcal{C}^*(Q, n)\) and nondegenerate trace pairing with
  \(\mathcal{C}(Q, n)\);
* the one-step open-chain intersection property: for \(n \ge L_0 + 1\), if every
  first-letter and last-letter restriction of \(\psi\) lies in \(\mathcal{G}_n(A)\), then
  \(\psi \in \mathcal{G}_{n+1}(A)\);
* inductive propagation of \(\mathcal{G}_{L_0+1}(B) \le \mathcal{G}_{L_0+1}(A)\) to all
  lengths \(N \ge L_0 + 1\).

## References

* Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, direct-sum lemma.
* De las Cuevas--Cirac--Schuch--Perez-Garcia, arXiv:1708.00029, Lemma `bdcf`.
* Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.10)--(3.11).
* Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete, Wolf and
  Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open scoped Matrix BigOperators
open MPTensor

namespace MPSTensor

/-- Explicit quadratic single-block cyclic word-span threshold \(6 D^2\) for periodic blocks
of bond dimension at most \(D\). -/
def periodicWordSpanBound (D : ℕ) : ℕ := 6 * D ^ 2

/-- Bundle of cyclic orthogonal projections attached to a periodic block \(A\) of period \(m\),
satisfying \(Q_u A^i = A^i Q_{u+1}\) and spanning \(\mathcal{C}(Q, L)\) for all
\(L \ge L_0\). -/
structure PeriodicCyclicSpanData {α : Type*} [Fintype α] {D : ℕ}
    (A : MPTensor α (Fin D)) (m L₀ : ℕ) [NeZero m] where
  /-- Cyclic sector orthogonal projections indexed by \(\mathbb{Z}/m\mathbb{Z}\). -/
  Q : ZMod m → Matrix (Fin D) (Fin D) ℂ
  /-- Each sector projection is an orthogonal projection. -/
  proj : ∀ u, IsOrthogonalProjection (Q u)
  /-- Each sector projection is nonzero. -/
  ne_zero : ∀ u, Q u ≠ 0
  /-- Distinct sector projections are mutually orthogonal. -/
  ortho : ∀ u v, u ≠ v → Q u * Q v = 0
  /-- Resolution of the identity. -/
  sum_eq_one : ∑ u : ZMod m, Q u = 1
  /-- Cyclic shift intertwining \(Q_u A^i = A^i Q_{u+1}\). -/
  shift : ∀ u i, Q u * A i = A i * Q (u + 1)
  /-- Exact cyclic word span at every length \(L \ge L_0\). -/
  wordSpan_eq : ∀ L, L₀ ≤ L → Kraus.wordSpan A L = cyclicMatrixSubspace Q L

/-- Pairwise orthogonality of orthogonal projections summing to \(1\). -/
theorem orthogonal_of_isOrthogonalProjection_sum_eq_one {ι : Type*} [Fintype ι]
    {D : ℕ} {P : ι → Matrix (Fin D) (Fin D) ℂ}
    (hP : ∀ i, IsOrthogonalProjection (P i)) (hSum : ∑ i, P i = 1)
    {i j : ι} (hij : i ≠ j) : P i * P j = 0 := by
  classical
  have hsq : ∑ k : ι, P i * P k * P i = P i := by
    calc ∑ k : ι, P i * P k * P i
        = P i * (∑ k : ι, P k) * P i := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = P i * P i := by rw [hSum, Matrix.mul_one]
      _ = P i := (hP i).2
  have hrem : ∑ k ∈ Finset.univ.erase i, P i * P k * P i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ P i * P k * P i) (Finset.mem_univ i)
    rw [hsq, (hP i).2, (hP i).2] at hsplit
    exact add_left_cancel (hsplit.trans (add_zero (P i)).symm)
  have htr : ∑ k ∈ Finset.univ.erase i, Matrix.trace ((P k * P i)ᴴ * (P k * P i)) = 0 := by
    have heq : ∀ k : ι, (P k * P i)ᴴ * (P k * P i) = P i * P k * P i := fun k ↦ by
      rw [Matrix.conjTranspose_mul, (hP k).1.eq, (hP i).1.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (P k), (hP k).2, Matrix.mul_assoc]
    simp_rw [heq, ← Matrix.trace_sum, hrem, Matrix.trace_zero]
  have hre_norm : ∀ M : Matrix (Fin D) (Fin D) ℂ,
      (Matrix.trace (Mᴴ * M)).re = ∑ r : Fin D, ∑ c : Fin D, ‖M r c‖ ^ 2 := fun M ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnonneg : ∀ k ∈ Finset.univ.erase i,
      0 ≤ (Matrix.trace ((P k * P i)ᴴ * (P k * P i))).re := fun k _ ↦ by
    rw [hre_norm]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hre_sum : ∑ k ∈ Finset.univ.erase i,
      (Matrix.trace ((P k * P i)ᴴ * (P k * P i))).re = 0 := by
    have := congrArg Complex.re htr
    simpa only [Matrix.conjTranspose_mul, Finset.mem_univ, Finset.sum_erase_eq_sub, Complex.sub_re,
      Complex.re_sum, Complex.zero_re] using this
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre_sum j
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  have hzero : P j * P i = 0 := by
    have hsum_norm : ∑ r : Fin D, ∑ c : Fin D, ‖(P j * P i) r c‖ ^ 2 = 0 := by
      rw [← hre_norm, hterm]
    ext r c
    have hr := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)).mp hsum_norm r (Finset.mem_univ r)
    have hc := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ ↦ sq_nonneg _)).mp hr c (Finset.mem_univ c)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc)
  have hadj := congrArg Matrix.conjTranspose hzero
  rw [Matrix.conjTranspose_mul, (hP i).1.eq, (hP j).1.eq, Matrix.conjTranspose_zero] at hadj
  exact hadj

/-! ### Smallest-sector propagation across cyclic sectors -/

private theorem isIrreducibleFamily_conjTranspose {α : Type*} {D : ℕ}
    {A : MPTensor α (Fin D)} (hIrr : Kraus.IsIrreducibleFamily A) :
    Kraus.IsIrreducibleFamily (fun i ↦ (A i)ᴴ) := by
  intro ⟨P, hP, hP0, hP1, hInv⟩
  apply hIrr
  refine ⟨1 - P, ⟨?_, ?_⟩, sub_ne_zero.mpr hP1.symm, ?_, fun i ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq]
  · calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP.2]; abel
  · intro h
    exact hP0 (by have h' := congrArg (1 - ·) h; simpa using h')
  · have h := congrArg Matrix.conjTranspose (hInv i)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, hP.1.eq,
      Matrix.mul_assoc] at h
    calc (1 - (1 - P)) * A i * (1 - P) = P * (A i * (1 - P)) := by noncomm_ring
      _ = 0 := h

private theorem proj_shift_evalWord {α : Type*} {D m : ℕ} [NeZero m]
    (A : MPTensor α (Fin D)) (P : ZMod m → Matrix (Fin D) (Fin D) ℂ)
    (hShift : ∀ u i, P (u + 1) * A i = A i * P u)
    (u : ZMod m) (w : List α) :
    P (u + (w.length : ZMod m)) * Kraus.evalWord A w = Kraus.evalWord A w * P u := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Kraus.evalWord_cons]
    rw [← add_assoc, ← Matrix.mul_assoc, hShift (u + (w.length : ZMod m)) a,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private theorem range_proj_le_span_evalWord {α : Type*} {D m : ℕ} [NeZero m]
    (A : MPTensor α (Fin D)) (hIrr : Kraus.IsIrreducibleFamily A)
    {P : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (P u))
    (hOrtho : ∀ u v, u ≠ v → P u * P v = 0)
    (hNe : ∀ u, P u ≠ 0)
    (hShift : ∀ u i, P (u + 1) * A i = A i * P u)
    (u₀ : ZMod m) {r : ℕ} (hr : r < m) :
    LinearMap.range (Matrix.toLin' (P (u₀ + (r : ZMod m)))) ≤
      Submodule.span ℂ {v : Fin D → ℂ |
        ∃ (w : Fin r → α) (x : Fin D → ℂ),
          Kraus.evalWord A (List.ofFn w) *ᵥ (P u₀ *ᵥ x) = v} := by
  classical
  let W (t : ℕ) : Submodule ℂ (Fin D → ℂ) :=
    Submodule.span ℂ {v : Fin D → ℂ |
      ∃ (w : Fin t → α) (x : Fin D → ℂ),
        Kraus.evalWord A (List.ofFn w) *ᵥ (P u₀ *ᵥ x) = v}
  have hW_fix : ∀ t : ℕ, ∀ v ∈ W t, P (u₀ + (t : ZMod m)) *ᵥ v = v := by
    intro t v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨w, x, rfl⟩
      rw [Matrix.mulVec_mulVec]
      have hlen : (List.ofFn w).length = t := List.length_ofFn
      have hsh := proj_shift_evalWord A P hShift u₀ (List.ofFn w)
      rw [hlen] at hsh
      rw [hsh, Matrix.mulVec_mulVec, Matrix.mul_assoc, (hProj u₀).2, ← Matrix.mulVec_mulVec]
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add, hx, hy]
    · intro c x _ hx; rw [Matrix.mulVec_smul, hx]
  have hW0_mem : ∀ v : Fin D → ℂ, P u₀ *ᵥ v = v → v ∈ W 0 := by
    intro v hv
    exact Submodule.subset_span ⟨Fin.elim0, v, by simp [hv]⟩
  let Wtot : Submodule ℂ (Fin D → ℂ) := ⨆ t : Fin m, W t.val
  have hWtot_ne_bot : Wtot ≠ ⊥ := by
    have hex : ∃ x : Fin D → ℂ, P u₀ *ᵥ x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hNe u₀
      ext i j
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hall (Pi.single j 1)) i
    obtain ⟨x, hx⟩ := hex
    intro hbot
    have hmem : P u₀ *ᵥ x ∈ Wtot :=
      le_iSup (fun s : Fin m ↦ W s.val) ⟨0, NeZero.pos m⟩
        (hW0_mem (P u₀ *ᵥ x) (by rw [Matrix.mulVec_mulVec, (hProj u₀).2]))
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx hmem
  have hWtot_inv : Matrix.IsInvariantSubmodule A Wtot := by
    intro i v hv
    have hmap : Wtot.map (Matrix.toLin' (A i)) ≤ Wtot := by
      rw [Submodule.map_iSup, iSup_le_iff]
      intro t
      rw [Submodule.map_span_le]
      rintro _ ⟨w, x, rfl⟩
      have hstep : Matrix.toLin' (A i) (Kraus.evalWord A (List.ofFn w) *ᵥ (P u₀ *ᵥ x)) =
          Kraus.evalWord A (List.ofFn (Fin.cons i w)) *ᵥ (P u₀ *ᵥ x) := by
        simp [Kraus.evalWord_cons, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hstep]
      by_cases ht : t.val + 1 < m
      · exact le_iSup (fun s : Fin m ↦ W s.val) ⟨t.val + 1, ht⟩
          (Submodule.subset_span ⟨Fin.cons i w, x, rfl⟩)
      · have htm : t.val + 1 = m := by omega
        have hmem0 : Kraus.evalWord A (List.ofFn (Fin.cons i w)) *ᵥ (P u₀ *ᵥ x) ∈ W 0 := by
          apply hW0_mem
          have hfix := hW_fix (t.val + 1) _ (Submodule.subset_span ⟨Fin.cons i w, x, rfl⟩)
          simpa [htm, ZMod.natCast_self] using hfix
        exact le_iSup (fun s : Fin m ↦ W s.val) ⟨0, NeZero.pos m⟩ hmem0
    exact hmap ⟨v, hv, rfl⟩
  have hWtot_top : Wtot = ⊤ :=
    (Kraus.isIrreducibleAction_of_isIrreducibleFamily A hIrr Wtot hWtot_inv).resolve_left
      hWtot_ne_bot
  have hproj_Wtot : Wtot.map (Matrix.toLin' (P (u₀ + (r : ZMod m)))) ≤ W r := by
    rw [Submodule.map_iSup, iSup_le_iff]
    intro t
    rintro _ ⟨v, hv, rfl⟩
    by_cases htr : t.val = r
    · subst htr
      simpa [hW_fix t.val v hv] using hv
    · have hne : u₀ + (r : ZMod m) ≠ u₀ + (t.val : ZMod m) := by
        intro heq
        have hcast : (r : ZMod m) = (t.val : ZMod m) := add_left_cancel heq
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt t.isLt] at hval
        exact htr hval.symm
      have hzero : P (u₀ + (r : ZMod m)) *ᵥ v = 0 := by
        rw [← hW_fix t.val v hv, Matrix.mulVec_mulVec, hOrtho _ _ hne, Matrix.zero_mulVec]
      simp [hzero]
  rintro _ ⟨x, rfl⟩
  exact hproj_Wtot ⟨x, hWtot_top.symm ▸ Submodule.mem_top, rfl⟩

/-- Every word of length `n * m` is the concatenation of `n` words of length `m`. -/
private theorem exists_ofFn_divNat_modNat_eq {α : Type*} {n m : ℕ} (w : List α)
    (hw : w.length = n * m) :
    ∃ τ : Fin n → Fin m → α, List.ofFn (fun t : Fin (n * m) ↦ τ t.divNat t.modNat) = w := by
  refine ⟨fun a b ↦ w[a.val * m + b.val]'(by
    have h1 : a.val * m + b.val < (a.val + 1) * m := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (a.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m a.isLt
    omega), ?_⟩
  apply List.ext_getElem
  · simp [hw]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, Fin.divNat, Fin.modNat]
    congr 1
    exact Nat.div_add_mod' i m

/-- A subspace of matrices containing the rank-one matrices `y₁ y₂ᴴ` for all `y₁` and `y₂` in two
spanning sets of vectors is the full matrix space. -/
private theorem eq_top_of_vecMulVec_star_mem {n : ℕ}
    {W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {S₁ S₂ : Set (Fin n → ℂ)}
    (hS₁ : Submodule.span ℂ S₁ = ⊤) (hS₂ : Submodule.span ℂ S₂ = ⊤)
    (hW : ∀ y₁ ∈ S₁, ∀ y₂ ∈ S₂, Matrix.vecMulVec y₁ (star y₂) ∈ W) : W = ⊤ := by
  have hvec_left : ∀ (y₁ : Fin n → ℂ), ∀ y₂ ∈ S₂, Matrix.vecMulVec y₁ (star y₂) ∈ W := by
    intro y₁ y₂ hy₂
    have hy₁ : y₁ ∈ Submodule.span ℂ S₁ := hS₁.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy₁
    · exact fun y₁ hy₁ ↦ hW y₁ hy₁ y₂ hy₂
    · have hz : Matrix.vecMulVec (0 : Fin n → ℂ) (star y₂) = 0 := by
        ext p q; simp [Matrix.vecMulVec_apply]
      rw [hz]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      have hadd : Matrix.vecMulVec (a + b) (star y₂) =
          Matrix.vecMulVec a (star y₂) + Matrix.vecMulVec b (star y₂) := by
        ext p q; simp [Matrix.vecMulVec_apply, add_mul]
      rw [hadd]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have hsmul : Matrix.vecMulVec (c • a) (star y₂) = c • Matrix.vecMulVec a (star y₂) := by
        ext p q; simp [Matrix.vecMulVec_apply, mul_assoc]
      rw [hsmul]; exact Submodule.smul_mem _ c ha
  have hvec_both : ∀ y₁ y₂ : Fin n → ℂ, Matrix.vecMulVec y₁ (star y₂) ∈ W := by
    intro y₁ y₂
    have hy₂ : y₂ ∈ Submodule.span ℂ S₂ := hS₂.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy₂
    · exact fun y₂ hy₂ ↦ hvec_left y₁ y₂ hy₂
    · have hz : Matrix.vecMulVec y₁ (star (0 : Fin n → ℂ)) = 0 := by
        ext p q; simp [Matrix.vecMulVec_apply]
      rw [hz]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      have hadd : Matrix.vecMulVec y₁ (star (a + b)) =
          Matrix.vecMulVec y₁ (star a) + Matrix.vecMulVec y₁ (star b) := by
        ext p q; simp [Matrix.vecMulVec_apply, mul_add]
      rw [hadd]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have hsmul : Matrix.vecMulVec y₁ (star (c • a)) =
          star c • Matrix.vecMulVec y₁ (star a) := by
        ext p q; simp [Matrix.vecMulVec_apply, star_smul]; ring
      rw [hsmul]; exact Submodule.smul_mem _ (star c) ha
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
  have hunit : Matrix.single a b (M a b) =
      M a b • Matrix.vecMulVec (Pi.single a (1 : ℂ)) (star (Pi.single b (1 : ℂ))) := by
    ext p q
    by_cases hp : a = p <;> by_cases hq : b = q <;> simp [Matrix.vecMulVec_apply, hp, hq]
  rw [hunit]
  exact Submodule.smul_mem _ _ (hvec_both _ _)

/-- **Smallest-sector propagation of cyclic-sector block injectivity:**
for an irreducible cyclic-sector resolution of period `m`, if one sector `u₀` has full word span
at blocked length `k` (`Kraus.IsNBlkInjective (B u₀) k`), then every other sector `u ≠ u₀` has
full word span at blocked length `k + 1`. -/
theorem isNBlkInjective_succ_of_cyclicSector_ne {α : Type*} {D m : ℕ} [NeZero m]
    (A : MPTensor α (Fin D)) (hIrr : Kraus.IsIrreducibleFamily A)
    {dim : ZMod m → ℕ} (hdim : ∀ u, 0 < dim u)
    (B : (u : ZMod m) → MPTensor (Fin m → α) (Fin (dim u)))
    {P : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    {V : (u : ZMod m) → Matrix (Fin D) (Fin (dim u)) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (P u))
    (hOrtho : ∀ u v, u ≠ v → P u * P v = 0)
    (hShift : ∀ u i, P (u + 1) * A i = A i * P u)
    (hIso : ∀ u, (V u)ᴴ * V u = 1)
    (hV : ∀ u, V u * (V u)ᴴ = P u)
    (hInt : ∀ u i, Kraus.block A m i * V u = V u * B u i)
    {u₀ u : ZMod m} (hne : u ≠ u₀) {k : ℕ}
    (hk : Kraus.IsNBlkInjective (B u₀) k) :
    Kraus.IsNBlkInjective (B u) (k + 1) := by
  classical
  have hNe : ∀ v : ZMod m, P v ≠ 0 := fun v h0 ↦ by
    have htr : Matrix.trace (P v) = (dim v : ℂ) := by
      rw [← hV v, Matrix.trace_mul_comm, hIso v, Matrix.trace_one, Fintype.card_fin]
    rw [h0, Matrix.trace_zero] at htr
    exact (Nat.cast_ne_zero.mpr (hdim v).ne') htr.symm
  let r : ℕ := (u - u₀).val
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : (u - u₀).val = 0 := by omega
    exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hr0))
  have hr_lt : r < m := ZMod.val_lt _
  let r' : ℕ := m - r
  have hr'_lt : r' < m := by dsimp only [r']; omega
  have hrr' : r + r' = m := by dsimp only [r']; omega
  have hu_eq : u₀ + (r : ZMod m) = u := by
    dsimp only [r]; rw [ZMod.natCast_zmod_val]; ring
  have hu'_eq : u + (r' : ZMod m) = u₀ := by
    rw [← hu_eq, add_assoc, ← Nat.cast_add, hrr', ZMod.natCast_self, add_zero]
  let L (w₁ : Fin r → α) : Matrix (Fin (dim u)) (Fin (dim u₀)) ℂ :=
    (V u)ᴴ * Kraus.evalWord A (List.ofFn w₁) * V u₀
  let R (w₃ : Fin r' → α) : Matrix (Fin (dim u₀)) (Fin (dim u)) ℂ :=
    (V u₀)ᴴ * Kraus.evalWord A (List.ofFn w₃) * V u
  have hPV : ∀ v : ZMod m, P v * V v = V v := fun v ↦ by
    rw [← hV v, Matrix.mul_assoc, hIso v, Matrix.mul_one]
  -- Step 1: `L w₁ * M * R w₃ ∈ Kraus.wordSpan (B u) (k + 1)` for every matrix `M` on sector `u₀`.
  have hLMR : ∀ (w₁ : Fin r → α) (M : Matrix (Fin (dim u₀)) (Fin (dim u₀)) ℂ) (w₃ : Fin r' → α),
      L w₁ * M * R w₃ ∈ Kraus.wordSpan (B u) (k + 1) := by
    intro w₁ M w₃
    have hM : M ∈ Kraus.wordSpan (B u₀) k := hk.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨σ, rfl⟩
      let w₂ : List α := (List.ofFn σ).flatMap List.ofFn
      let w : List α := List.ofFn w₁ ++ w₂ ++ List.ofFn w₃
      have hw₂_len : w₂.length = k * m := by
        simp only [w₂, List.length_flatMap, List.map_ofFn, Function.comp_def, List.length_ofFn,
          List.ofFn_const, List.sum_replicate, smul_eq_mul]
      have hw_len : w.length = (k + 1) * m := by
        simp only [w, List.length_append, List.length_ofFn, hw₂_len]
        rw [Nat.add_mul, one_mul]
        omega
      obtain ⟨τ, hτ_flat⟩ := exists_ofFn_divNat_modNat_eq w hw_len
      have hτ_eval : Kraus.evalWord (B u) (List.ofFn τ) =
          L w₁ * Kraus.evalWord (B u₀) (List.ofFn σ) * R w₃ := by
        have hblock_u : Kraus.evalWord (Kraus.block A m) (List.ofFn τ) * V u =
            V u * Kraus.evalWord (B u) (List.ofFn τ) :=
          Kraus.evalWord_intertwine _ _ _ (hInt u) (List.ofFn τ)
        have hblock_u0 : Kraus.evalWord (Kraus.block A m) (List.ofFn σ) * V u₀ =
            V u₀ * Kraus.evalWord (B u₀) (List.ofFn σ) :=
          Kraus.evalWord_intertwine _ _ _ (hInt u₀) (List.ofFn σ)
        have hshift3 : P u₀ * Kraus.evalWord A (List.ofFn w₃) =
            Kraus.evalWord A (List.ofFn w₃) * P u := by
          have h := proj_shift_evalWord A P hShift u (List.ofFn w₃)
          rwa [List.length_ofFn, hu'_eq] at h
        have hstep3 : Kraus.evalWord A (List.ofFn w₃) * V u = V u₀ * R w₃ := by
          calc Kraus.evalWord A (List.ofFn w₃) * V u
              = Kraus.evalWord A (List.ofFn w₃) * P u * V u := by
                rw [Matrix.mul_assoc, hPV u]
            _ = P u₀ * Kraus.evalWord A (List.ofFn w₃) * V u := by rw [← hshift3]
            _ = V u₀ * R w₃ := by simp only [R, ← hV u₀, Matrix.mul_assoc]
        calc Kraus.evalWord (B u) (List.ofFn τ)
            = (V u)ᴴ * (V u * Kraus.evalWord (B u) (List.ofFn τ)) := by
              rw [← Matrix.mul_assoc, hIso u, Matrix.one_mul]
          _ = (V u)ᴴ * (Kraus.evalWord (Kraus.block A m) (List.ofFn τ) * V u) := by rw [hblock_u]
          _ = (V u)ᴴ * (Kraus.evalWord A w * V u) := by
              rw [Kraus.evalWord_block_ofFn, hτ_flat]
          _ = (V u)ᴴ * (Kraus.evalWord A (List.ofFn w₁) *
                (Kraus.evalWord (Kraus.block A m) (List.ofFn σ) * (V u₀ * R w₃))) := by
              simp only [w, w₂, Kraus.evalWord_append, Kraus.evalWord_block, Matrix.mul_assoc,
                hstep3]
          _ = L w₁ * Kraus.evalWord (B u₀) (List.ofFn σ) * R w₃ := by
              rw [← Matrix.mul_assoc (Kraus.evalWord (Kraus.block A m) _), hblock_u0]
              simp only [L, Matrix.mul_assoc]
      rw [← hτ_eval]
      exact Submodule.subset_span ⟨τ, rfl⟩
    · simp
    · intro M₁ M₂ _ _ h₁ h₂
      simpa [Matrix.mul_add, Matrix.add_mul] using Submodule.add_mem _ h₁ h₂
    · intro c M₁ _ h₁
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c h₁
  -- Step 2: Left-spanning and right-spanning of transition vectors from sector `u₀` to sector `u`.
  have hLeftSpan : Submodule.span ℂ {y : Fin (dim u) → ℂ |
      ∃ (w₁ : Fin r → α) (x : Fin (dim u₀) → ℂ), L w₁ *ᵥ x = y} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hmem_range : V u *ᵥ y ∈ LinearMap.range (Matrix.toLin' (P (u₀ + (r : ZMod m)))) := by
      rw [hu_eq]
      exact ⟨V u *ᵥ y, by rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          hPV u]⟩
    have hmem_span := range_proj_le_span_evalWord A hIrr hProj hOrtho hNe hShift u₀ hr_lt hmem_range
    have hmap_le : (Submodule.span ℂ {v : Fin D → ℂ |
        ∃ (w : Fin r → α) (x : Fin D → ℂ), Kraus.evalWord A (List.ofFn w) *ᵥ (P u₀ *ᵥ x) = v}).map
        (Matrix.toLin' (V u)ᴴ) ≤
        Submodule.span ℂ {y : Fin (dim u) → ℂ |
          ∃ (w₁ : Fin r → α) (x : Fin (dim u₀) → ℂ), L w₁ *ᵥ x = y} := by
      rw [Submodule.map_span_le]
      rintro _ ⟨w₁, x, rfl⟩
      refine Submodule.subset_span ⟨w₁, (V u₀)ᴴ *ᵥ x, ?_⟩
      simp only [L, Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← hV u₀, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
    have hy : Matrix.toLin' (V u)ᴴ (V u *ᵥ y) = y := by
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hIso u,
          Matrix.one_mulVec]
    rw [← hy]
    exact hmap_le ⟨V u *ᵥ y, hmem_span, rfl⟩
  have hRightSpan : Submodule.span ℂ {y : Fin (dim u) → ℂ |
      ∃ (w₃ : Fin r' → α) (z : Fin (dim u₀) → ℂ), (R w₃)ᴴ *ᵥ z = y} = ⊤ := by
    let A' : MPTensor α (Fin D) := fun i ↦ (A i)ᴴ
    let P' : ZMod m → Matrix (Fin D) (Fin D) ℂ := fun v ↦ P (-v)
    have hShift' : ∀ v i, P' (v + 1) * A' i = A' i * P' v := fun v i ↦ by
      have h := congrArg Matrix.conjTranspose (hShift (-v - 1) i)
      have h1 : -v - 1 + 1 = -v := by ring
      have h2 : -v - 1 = -(v + 1) := by ring
      rw [h1, h2] at h
      simpa only [P', A', Matrix.conjTranspose_mul, (hProj _).1.eq] using h.symm
    have hneg_eq : -(-u₀ + (r' : ZMod m)) = u := by
      rw [← hu'_eq]; ring
    rw [eq_top_iff]
    intro y _
    have hmem_range : V u *ᵥ y ∈ LinearMap.range (Matrix.toLin' (P' (-u₀ + (r' : ZMod m)))) := by
      change V u *ᵥ y ∈ LinearMap.range (Matrix.toLin' (P (-(-u₀ + (r' : ZMod m)))))
      rw [hneg_eq]
      exact ⟨V u *ᵥ y, by rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          hPV u]⟩
    have hmem_span := range_proj_le_span_evalWord A' (isIrreducibleFamily_conjTranspose hIrr)
      (fun v ↦ hProj (-v)) (fun v w hvw ↦ hOrtho (-v) (-w) (fun h ↦ hvw (neg_injective h)))
      (fun v ↦ hNe (-v)) hShift' (-u₀) hr'_lt hmem_range
    have hmap_le : (Submodule.span ℂ {v : Fin D → ℂ |
        ∃ (w : Fin r' → α) (x : Fin D → ℂ),
          Kraus.evalWord A' (List.ofFn w) *ᵥ (P' (-u₀) *ᵥ x) = v}).map
        (Matrix.toLin' (V u)ᴴ) ≤
        Submodule.span ℂ {y : Fin (dim u) → ℂ |
          ∃ (w₃ : Fin r' → α) (z : Fin (dim u₀) → ℂ), (R w₃)ᴴ *ᵥ z = y} := by
      rw [Submodule.map_span_le]
      rintro _ ⟨w, x, rfl⟩
      refine Submodule.subset_span ⟨w ∘ Fin.rev, (V u₀)ᴴ *ᵥ x, ?_⟩
      have hrev : List.ofFn w = (List.ofFn (w ∘ Fin.rev)).reverse := by
        rw [List.ofFn_reverse]
        congr 1; funext i; simp
      have heval : Kraus.evalWord A' (List.ofFn w) =
          (Kraus.evalWord A (List.ofFn (w ∘ Fin.rev)))ᴴ := by
        rw [hrev, ← Kraus.evalWord_conjTranspose]
      have hRdag : (R (w ∘ Fin.rev))ᴴ =
          (V u)ᴴ * (Kraus.evalWord A (List.ofFn (w ∘ Fin.rev)))ᴴ * V u₀ := by
        simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hPu0 : P' (-u₀) = V u₀ * (V u₀)ᴴ := by simp [P', hV u₀]
      rw [hRdag, Matrix.toLin'_apply', Matrix.mulVecLin_apply, heval, hPu0]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hy : Matrix.toLin' (V u)ᴴ (V u *ᵥ y) = y := by
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hIso u,
          Matrix.one_mulVec]
    rw [← hy]
    exact hmap_le ⟨V u *ᵥ y, hmem_span, rfl⟩
  -- Step 3: Rank-one assembly spans every matrix on sector `u`.
  have hvec_gen : ∀ (w₁ : Fin r → α) (x : Fin (dim u₀) → ℂ)
      (w₃ : Fin r' → α) (z : Fin (dim u₀) → ℂ),
      Matrix.vecMulVec (L w₁ *ᵥ x) (star ((R w₃)ᴴ *ᵥ z)) ∈ Kraus.wordSpan (B u) (k + 1) := by
    intro w₁ x w₃ z
    have heq : L w₁ * Matrix.vecMulVec x (star z) * R w₃ =
        Matrix.vecMulVec (L w₁ *ᵥ x) (star ((R w₃)ᴴ *ᵥ z)) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [← heq]
    exact hLMR w₁ (Matrix.vecMulVec x (star z)) w₃
  refine eq_top_of_vecMulVec_star_mem hLeftSpan hRightSpan ?_
  rintro _ ⟨w₁, x, rfl⟩ _ ⟨w₃, z, rfl⟩
  exact hvec_gen w₁ x w₃ z

/-- **Quantitative single-block cyclic word-span theorem:**
for every periodic block \(A\) of period \(m\) and bond dimension \(D_j \le D\), the period
satisfies \(m \le D_j\), and there exist nonzero mutually orthogonal cyclic projections
\(Q_u\) (\(u \in \mathbb{Z}/m\mathbb{Z}\)) such that the length-\(L\) word span equals
\(\mathcal{C}(Q, L)\) for every \(L \ge 6 D^2\). -/
theorem exists_cyclic_wordSpan_eq_of_isPeriodic {α : Type*} [Fintype α] {D D_j m : ℕ}
    (A : MPTensor α (Fin D_j)) (hA : IsPeriodic m A) (hD_le : D_j ≤ D) :
    let _ : NeZero m := ⟨Nat.ne_of_gt hA.period_pos⟩
    m ≤ D_j ∧ Nonempty (PeriodicCyclicSpanData A m (periodicWordSpanBound D)) := by
  classical
  have hm_pos : 0 < m := hA.period_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hDj_pos : 0 < D_j := Nat.pos_of_ne_zero hA.bondDim_ne_zero
  have hD_pos : 0 < D := lt_of_lt_of_le hDj_pos hD_le
  obtain ⟨dim, hdim, B, P, V, ρ, hP, hρ, hSep, hProj, hSum, hShift, hIso, hV, hInt, _⟩ :=
    hA.exists_cyclic_primitive_sector_resolution
  have : ∀ j, NeZero (dim j) := fun j ↦ ⟨(hdim j).ne'⟩
  -- Sum of sector dimensions equals `D_j`, forcing `m ≤ D_j`.
  have hsum_dim : ∑ j : Fin m, dim j = D_j := by
    have htr : ∀ j : Fin m, Matrix.trace (P j) = (dim j : ℂ) := fun j ↦ by
      rw [← hV j, Matrix.trace_mul_comm, hIso j, Matrix.trace_one, Fintype.card_fin]
    have htot : (∑ j : Fin m, (dim j : ℂ)) = (D_j : ℂ) := by
      simp_rw [← htr, ← Matrix.trace_sum, hSum, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast htot
  have hm_le : m ≤ D_j := by
    calc m = ∑ _ : Fin m, 1 := by simp
      _ ≤ ∑ j : Fin m, dim j := Finset.sum_le_sum fun j _ ↦ hdim j
      _ = D_j := hsum_dim
  -- Sign-flipped cyclic projections `Q : ZMod m → Matrix (Fin D_j) (Fin D_j) ℂ` obeying
  -- `Q u * A i = A i * Q (u + 1)`.
  let toFin : ZMod m ≃ Fin m :=
    { toFun := fun u ↦ ⟨u.val, ZMod.val_lt u⟩
      invFun := fun k ↦ (k.val : ZMod m)
      left_inv := fun u ↦ ZMod.natCast_zmod_val u
      right_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
  let Q : ZMod m → Matrix (Fin D_j) (Fin D_j) ℂ := fun u ↦ P (toFin (-u))
  have hQ_proj : ∀ u, IsOrthogonalProjection (Q u) := fun u ↦ hProj (toFin (-u))
  have hQ_sum : ∑ u : ZMod m, Q u = 1 := by
    have hneg : Function.Bijective (fun u : ZMod m ↦ toFin (-u)) :=
      toFin.bijective.comp neg_bijective
    exact (Fintype.sum_bijective _ hneg _ _ fun _ ↦ rfl).trans hSum
  have hQ_ortho : ∀ u v, u ≠ v → Q u * Q v = 0 := fun u v huv ↦
    orthogonal_of_isOrthogonalProjection_sum_eq_one hQ_proj hQ_sum huv
  have hQ_ne : ∀ u, Q u ≠ 0 := fun u hzero ↦ by
    let j := toFin (-u)
    have htr : Matrix.trace (P j) = (dim j : ℂ) := by
      rw [← hV j, Matrix.trace_mul_comm, hIso j, Matrix.trace_one, Fintype.card_fin]
    have h0 : Matrix.trace (P j) = 0 := by
      change Matrix.trace (Q u) = 0
      rw [hzero, Matrix.trace_zero]
    rw [h0] at htr
    exact (Nat.cast_ne_zero.mpr (hdim j).ne') htr.symm
  have hQ_shift : ∀ u i, Q u * A i = A i * Q (u + 1) := fun u i ↦ by
    have hadd : toFin (-u) = toFin (-(u + 1)) + 1 := by
      by_cases hm1 : m = 1
      · subst hm1; exact Subsingleton.elim _ _
      · have : Fact (1 < m) := ⟨by omega⟩
        apply Fin.ext
        have hmod : ((toFin (-(u + 1))).val + 1) % m = (-(u + 1) + 1 : ZMod m).val := by
          rw [ZMod.val_add, ZMod.val_one]
          rfl
        have hfin : (toFin (-(u + 1)) + 1).val = ((toFin (-(u + 1))).val + 1) % m := by
          change ((toFin (-(u + 1))).val + (1 : Fin m).val) % m = _
          have h1val : (1 : Fin m).val = 1 % m := rfl
          rw [h1val, Nat.add_mod_mod]
        rw [hfin, hmod]
        have hsimp : -(u + 1) + 1 = -u := by ring
        rw [hsimp]
        rfl
    change P (toFin (-u)) * A i = A i * P (toFin (-(u + 1)))
    rw [hadd]
    exact hShift (toFin (-(u + 1))) i
  -- Quantitative simultaneous word-span threshold via Shitov's bound on the smallest sector `j_*`
  -- (`m * dim j_* ≤ D`) propagated across all cyclic sectors.
  have hSpanB : ∃ q : ℕ, q * m ≤ periodicWordSpanBound D ∧ WordTupleSpanTop B q := by
    by_cases hm1 : m = 1
    · let Ls : ℕ := max 1 (D ^ 2 + 2 * D - 3)
      have hBlk0 : ∀ j : Fin m, Kraus.IsNBlkInjective (B j) Ls := fun j ↦
        isNBlkInjective_of_isNormal_of_bondDim_le_shitov (B j)
          (isNormal_of_hasComplementaryFixedPointGap_with_posDef (hP j) (hρ j))
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
            (hsum_dim.le.trans hD_le)) (le_max_right 1 _)
      refine ⟨Ls, ?_, wordTupleSpanTop_of_card_eq_one_of_isNBlkInjective B hm1 hBlk0⟩
      dsimp only [periodicWordSpanBound, Ls]
      rw [hm1, mul_one]
      have h1 : 1 ≤ 6 * D ^ 2 := by nlinarith only [hD_pos]
      have h2 : D ^ 2 + 2 * D - 3 ≤ 6 * D ^ 2 := by
        have hq : D ^ 2 + 2 * D ≤ 6 * D ^ 2 := by nlinarith only []
        omega
      exact max_le h1 h2
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨jStar, _, hjStar_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) dim
        ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      let sStar : ℕ := dim jStar
      have hsStar_pos : 1 ≤ sStar := hdim jStar
      have hm_sStar_le : m * sStar ≤ D := by
        calc m * sStar = ∑ _ : Fin m, sStar := by simp
          _ ≤ ∑ j : Fin m, dim j := Finset.sum_le_sum fun j _ ↦ hjStar_min j (Finset.mem_univ j)
          _ = D_j := hsum_dim
          _ ≤ D := hD_le
      let kStar : ℕ := sStar ^ 2 + 2 * sStar - 3
      let L₀ : ℕ := kStar + 1
      have hL₀_pos : 0 < L₀ := Nat.succ_pos kStar
      have hNorm_star : Kraus.IsNormal (B jStar) :=
        isNormal_of_hasComplementaryFixedPointGap_with_posDef (hP jStar) (hρ jStar)
      have hBlk_star : Kraus.IsNBlkInjective (B jStar) kStar :=
        isNBlkInjective_of_isNormal_of_bondDim_le_shitov (B jStar) hNorm_star le_rfl le_rfl
      let PZ : ZMod m → Matrix (Fin D_j) (Fin D_j) ℂ := fun u ↦ P (toFin u)
      have hPZ_ortho : ∀ u v, u ≠ v → PZ u * PZ v = 0 := fun u v huv ↦ by
        have h := hQ_ortho (-u) (-v) (fun h' ↦ huv (neg_injective h'))
        simpa only [PZ, Q, neg_neg] using h
      have hPZ_shift : ∀ u i, PZ (u + 1) * A i = A i * PZ u := fun u i ↦ by
        have h := hQ_shift (-(u + 1)) i
        have h1 : -(u + 1) + 1 = -u := by ring
        rw [h1] at h
        simpa only [PZ, Q, neg_neg] using h
      have hBlk_starZ : Kraus.IsNBlkInjective (B (toFin (toFin.symm jStar))) kStar := by
        have heq := toFin.apply_symm_apply jStar
        generalize toFin (toFin.symm jStar) = j' at heq ⊢
        subst heq
        exact hBlk_star
      have hBlk0 : ∀ j : Fin m, Kraus.IsNBlkInjective (B j) L₀ := fun j ↦ by
        by_cases hj : j = jStar
        · subst hj
          exact isNBlkInjective_of_isNormal_of_bondDim_le_shitov (B j) hNorm_star le_rfl
            (Nat.le_succ kStar)
        · have hne : toFin.symm j ≠ toFin.symm jStar := fun h ↦ hj (toFin.symm.injective h)
          have hprop := isNBlkInjective_succ_of_cyclicSector_ne A hA.irreducible
            (dim := fun u ↦ dim (toFin u)) (fun u ↦ hdim (toFin u))
            (fun u ↦ B (toFin u)) (P := PZ) (V := fun u ↦ V (toFin u))
            (fun u ↦ hProj (toFin u)) hPZ_ortho hPZ_shift
            (fun u ↦ hIso (toFin u)) (fun u ↦ hV (toFin u)) (fun u i ↦ hInt (toFin u) i)
            hne hBlk_starZ
          have heq := toFin.apply_symm_apply j
          generalize toFin (toFin.symm j) = j' at heq hprop
          subst heq
          exact hprop
      have hBlk1 : ∀ j, Kraus.IsNBlkInjective (B j) (L₀ + 1) :=
        fun j ↦ Kraus.isNBlkInjective_of_le hL₀_pos (hBlk0 j) (by omega)
      have hBlk3 : ∀ j, Kraus.IsNBlkInjective (B j)
          ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) :=
        fun j ↦ Kraus.isNBlkInjective_of_le hL₀_pos (hBlk0 j) (by omega)
      have hIrr : ∀ j, Kraus.IsIrreducibleFamily (B j) :=
        fun j ↦ (hP j).isIrreducibleFamily_of_posDef (hρ j)
      have hOverlap : ∀ j, Filter.Tendsto (fun N ↦ mpvOverlap (B j) (B j) N)
          Filter.atTop (nhds (1 : ℂ)) :=
        fun j ↦ overlap_tendsto_one_of_peripheralPrimitive_of_irreducible (B j) (hIrr j)
          (hP j).norm (hP j).isPrimitive
      have hL₀_succ_le : L₀ + 1 ≤ 2 * sStar ^ 2 := by
        dsimp only [L₀, kStar]
        rcases eq_or_lt_of_le hsStar_pos with hs1 | hs2
        · rw [← hs1]; decide
        · have : 3 ≤ sStar ^ 2 + 2 * sStar := by nlinarith only [hs2]
          have : 2 * sStar ≤ sStar ^ 2 + 1 := by nlinarith only []
          omega
      refine ⟨(m - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))), ?_,
        wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1 B hIrr
          (fun j ↦ (hP j).norm) hOverlap hSep hBlk0 hBlk1 hBlk3 hL₀_pos hm2⟩
      dsimp only [periodicWordSpanBound]
      calc (m - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) * m
          = 3 * (m * (m - 1) * (L₀ + 1)) := by ring
        _ ≤ 3 * (m * m * (2 * sStar ^ 2)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul
              (Nat.mul_le_mul_left m (Nat.sub_le m 1)) hL₀_succ_le)
        _ = 6 * (m * sStar) ^ 2 := by ring
        _ ≤ 6 * D ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hm_sStar_le 2)
  obtain ⟨q, hqm_le, hq_span⟩ := hSpanB
  have hqm_span : Kraus.wordSpan A (q * m) = cyclicMatrixSubspace Q (q * m) :=
    wordSpan_eq_cyclicMatrixSubspace_of_blocked_sector_span A Q B V hIso
      (by simpa only [hV] using hSum) hInt
      (fun j ↦ ⟨-(toFin.symm j), by simp [Q, hV j]⟩) hQ_shift hq_span
  refine ⟨hm_le, ⟨⟨Q, hQ_proj, hQ_ne, hQ_ortho, hQ_sum, hQ_shift, fun L hL ↦ ?_⟩⟩⟩
  exact wordSpan_eq_cyclicMatrixSubspace_of_ge A Q (fun u ↦ (hQ_proj u).1) hQ_shift
    hA.leftCanonical hqm_span (hqm_le.trans hL)

/-! ### Dual cyclic subspace, projection, and one-step open-chain intersection -/

/-- The trace-dual cyclic matrix subspace
\(\{X : \forall u, Q_{u+n} X = X Q_u\}\), consisting of matrices whose conjugate transpose
lies in \(\mathcal{C}(Q, n)\). -/
def dualCyclicMatrixSubspace {D m : ℕ} (Q : ZMod m → Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) where
  carrier := {X | ∀ u : ZMod m, Q (u + (n : ZMod m)) * X = X * Q u}
  zero_mem' := by simp
  add_mem' := fun hX hY u ↦ by simp only [Matrix.mul_add, Matrix.add_mul, hX u, hY u]
  smul_mem' := fun c _ hX u ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, hX u]

/-- A matrix \(X\) lies in \(\mathcal{C}^*(Q, n)\) if and only if \(X^\dagger\) lies in
\(\mathcal{C}(Q, n)\). -/
theorem conjTranspose_mem_cyclicMatrixSubspace_iff {D m : ℕ}
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ} (hQ : ∀ u, (Q u).IsHermitian)
    {n : ℕ} {X : Matrix (Fin D) (Fin D) ℂ} :
    Xᴴ ∈ cyclicMatrixSubspace Q n ↔ X ∈ dualCyclicMatrixSubspace Q n := by
  constructor
  · intro hX u
    have h := congrArg Matrix.conjTranspose (hX u)
    simpa [Matrix.conjTranspose_mul, (hQ u).eq, (hQ (u + (n : ZMod m))).eq] using h.symm
  · intro hX u
    have h := congrArg Matrix.conjTranspose (hX u)
    simpa [Matrix.conjTranspose_mul, (hQ u).eq, (hQ (u + (n : ZMod m))).eq] using h.symm

/-- Projection onto \(\mathcal{C}^*(Q, n)\) sending \(Z \mapsto \sum_u Q_{u+n} Z Q_u\). -/
def dualCyclicProject {D m : ℕ} [NeZero m] (Q : ZMod m → Matrix (Fin D) (Fin D) ℂ) (n : ℕ)
    (Z : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ u : ZMod m, Q (u + (n : ZMod m)) * Z * Q u

/-- The projected matrix \(\sum_u Q_{u+n} Z Q_u\) lies in \(\mathcal{C}^*(Q, n)\). -/
theorem dualCyclicProject_mem {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hOrtho : ∀ u v, u ≠ v → Q u * Q v = 0)
    (n : ℕ) (Z : Matrix (Fin D) (Fin D) ℂ) :
    dualCyclicProject Q n Z ∈ dualCyclicMatrixSubspace Q n := by
  intro v
  simp only [dualCyclicProject, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [Finset.sum_eq_single v, Finset.sum_eq_single v]
  · rw [← Matrix.mul_assoc, (hProj (v + (n : ZMod m))).2, (hProj v).2]
  · intro u _ huv
    rw [hOrtho u v huv, Matrix.mul_zero, Matrix.mul_zero]
  · intro h; exact absurd (Finset.mem_univ v) h
  · intro u _ huv
    have hne : v + (n : ZMod m) ≠ u + (n : ZMod m) := fun h ↦ huv (add_right_cancel h).symm
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hOrtho _ _ hne, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- Projecting \(Z\) onto \(\mathcal{C}^*(Q, n)\) preserves \(\operatorname{tr}(Z Y)\) for
every \(Y \in \mathcal{C}(Q, n)\). -/
theorem trace_dualCyclicProject_mul {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hSum : ∑ u : ZMod m, Q u = 1)
    {n : ℕ} (Z : Matrix (Fin D) (Fin D) ℂ) {Y : Matrix (Fin D) (Fin D) ℂ}
    (hY : Y ∈ cyclicMatrixSubspace Q n) :
    Matrix.trace (dualCyclicProject Q n Z * Y) = Matrix.trace (Z * Y) := by
  calc Matrix.trace (dualCyclicProject Q n Z * Y)
      = ∑ u : ZMod m, Matrix.trace (Q (u + (n : ZMod m)) * Z * Q u * Y) := by
        simp only [dualCyclicProject, Matrix.sum_mul, Matrix.trace_sum]
    _ = ∑ u : ZMod m, Matrix.trace (Z * (Q u * Y * Q (u + (n : ZMod m)))) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.mul_assoc (Q (u + (n : ZMod m))), Matrix.mul_assoc (Q (u + (n : ZMod m))),
          Matrix.trace_mul_comm (Q (u + (n : ZMod m))), Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Q u)]
    _ = ∑ u : ZMod m, Matrix.trace (Z * (Q u * Y)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.mul_assoc (Q u), ← hY u, ← Matrix.mul_assoc (Q u), (hProj u).2]
    _ = Matrix.trace (Z * ((∑ u : ZMod m, Q u) * Y)) := by
        rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul]
    _ = Matrix.trace (Z * Y) := by rw [hSum, Matrix.one_mul]

/-- Trace nondegeneracy on \(\mathcal{C}^*(Q, n)\): a dual-cyclic matrix orthogonal in trace
to every length-\(n\) word of \(A\) (with \(n \ge L_0\)) vanishes identically. -/
theorem eq_zero_of_trace_mul_evalWord_eq_zero {α : Type*} [Fintype α] {D m L₀ : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (C : PeriodicCyclicSpanData A m L₀)
    {n : ℕ} (hn : L₀ ≤ n) {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ dualCyclicMatrixSubspace C.Q n)
    (htr : ∀ σ : Fin n → α, Matrix.trace (X * Kraus.evalWord A (List.ofFn σ)) = 0) :
    X = 0 := by
  have hmem : Xᴴ ∈ Kraus.wordSpan A n := by
    rw [C.wordSpan_eq n hn]
    exact (conjTranspose_mem_cyclicMatrixSubspace_iff (fun u ↦ (C.proj u).1)).mpr hX
  have hzero : Matrix.trace (X * Xᴴ) = 0 := by
    let φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap (Fin D) ℂ ℂ).comp (LinearMap.mulLeft ℂ X)
    have hker : Kraus.wordSpan A n ≤ LinearMap.ker φ := by
      rw [Kraus.wordSpan, Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      exact htr σ
    exact hker hmem
  have hsum : ∑ r : Fin D, ∑ c : Fin D, ‖X r c‖ ^ 2 = 0 := by
    have hre : (Matrix.trace (X * Xᴴ)).re = ∑ r : Fin D, ∑ c : Fin D, ‖X r c‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hre, hzero, Complex.zero_re]
  ext r c
  have hr := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)).mp hsum r (Finset.mem_univ r)
  have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg _)).mp hr c (Finset.mem_univ c)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc)

/-- **One-step open-chain intersection property for a periodic block:**
if \(n \ge L_0 + 1\) and every first-letter and last-letter restriction of \(\psi\) lies in
\(\mathcal{G}_n(A)\), then \(\psi \in \mathcal{G}_{n+1}(A)\).
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.10)--(3.11). -/
theorem groundSpace_succ_of_shift_mem {α : Type*} [Fintype α] {D m L₀ : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (hLeft : IsLeftCanonical A) (C : PeriodicCyclicSpanData A m L₀)
    {n : ℕ} (hn : L₀ + 1 ≤ n) {ψ : NSiteSpace α (n + 1)}
    (hFirst : ∀ i₀ : α, (fun τ : Fin n → α ↦ ψ (Fin.cons i₀ τ)) ∈ groundSpace A n)
    (hLast : ∀ iₙ : α, (fun σ : Fin n → α ↦ ψ (Fin.snoc σ iₙ)) ∈ groundSpace A n) :
    ψ ∈ groundSpace A (n + 1) := by
  choose X₀ hX₀ using hFirst
  choose Y₀ hY₀ using hLast
  let X : α → Matrix (Fin D) (Fin D) ℂ := fun i₀ ↦ dualCyclicProject C.Q n (X₀ i₀)
  let Y : α → Matrix (Fin D) (Fin D) ℂ := fun iₙ ↦ dualCyclicProject C.Q n (Y₀ iₙ)
  have hX_mem : ∀ i₀, X i₀ ∈ dualCyclicMatrixSubspace C.Q n :=
    fun i₀ ↦ dualCyclicProject_mem C.proj C.ortho n (X₀ i₀)
  have hY_mem : ∀ iₙ, Y iₙ ∈ dualCyclicMatrixSubspace C.Q n :=
    fun iₙ ↦ dualCyclicProject_mem C.proj C.ortho n (Y₀ iₙ)
  have hX_eq : ∀ i₀ (τ : Fin n → α),
      Matrix.trace (X i₀ * Kraus.evalWord A (List.ofFn τ)) = ψ (Fin.cons i₀ τ) := fun i₀ τ ↦ by
    have hmem : Kraus.evalWord A (List.ofFn τ) ∈ cyclicMatrixSubspace C.Q n := by
      simpa [List.length_ofFn] using evalWord_mem_cyclicMatrixSubspace A C.Q C.shift (List.ofFn τ)
    rw [trace_dualCyclicProject_mul C.proj C.sum_eq_one (X₀ i₀) hmem, Matrix.trace_mul_comm,
      ← groundSpaceMap_apply, hX₀ i₀]
  have hY_eq : ∀ iₙ (σ : Fin n → α),
      Matrix.trace (Y iₙ * Kraus.evalWord A (List.ofFn σ)) = ψ (Fin.snoc σ iₙ) := fun iₙ σ ↦ by
    have hmem : Kraus.evalWord A (List.ofFn σ) ∈ cyclicMatrixSubspace C.Q n := by
      simpa [List.length_ofFn] using evalWord_mem_cyclicMatrixSubspace A C.Q C.shift (List.ofFn σ)
    rw [trace_dualCyclicProject_mul C.proj C.sum_eq_one (Y₀ iₙ) hmem, Matrix.trace_mul_comm,
      ← groundSpaceMap_apply, hY₀ iₙ]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hAX_eq_YA : ∀ i₀ iₙ : α, A iₙ * X i₀ = Y iₙ * A i₀ := fun i₀ iₙ ↦ by
    apply sub_eq_zero.mp
    apply eq_zero_of_trace_mul_evalWord_eq_zero C (by omega : L₀ ≤ k)
    · intro u
      have hAX : C.Q (u + (k : ZMod m)) * (A iₙ * X i₀) = (A iₙ * X i₀) * C.Q u := by
        rw [← Matrix.mul_assoc, C.shift, Matrix.mul_assoc,
          show u + (k : ZMod m) + 1 = u + ((k + 1 : ℕ) : ZMod m) by push_cast; ring,
          hX_mem i₀ u, Matrix.mul_assoc]
      have hYA : C.Q (u + (k : ZMod m)) * (Y iₙ * A i₀) = (Y iₙ * A i₀) * C.Q u := by
        have hstep : u + (k : ZMod m) = (u - 1) + ((k + 1 : ℕ) : ZMod m) := by push_cast; ring
        rw [← Matrix.mul_assoc, hstep, hY_mem iₙ (u - 1), Matrix.mul_assoc, C.shift]
        simp [Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, hAX, hYA]
    · intro w
      rw [Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero]
      have hcons_snoc :
          Fin.cons (α := fun _ ↦ α) i₀ (Fin.snoc (α := fun _ ↦ α) w iₙ) =
            Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) i₀ w) iₙ := by
        ext j
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [Fin.snoc]
        · refine Fin.lastCases ?_ (fun j'' ↦ ?_) j'
          · simp [Fin.snoc]
          · have hj : j''.castSucc.succ = j''.succ.castSucc := Fin.ext rfl
            rw [Fin.cons_succ, Fin.snoc_castSucc, hj, Fin.snoc_castSucc, Fin.cons_succ]
      have h1 : Matrix.trace ((A iₙ * X i₀) * Kraus.evalWord A (List.ofFn w)) =
          ψ (Fin.cons (α := fun _ ↦ α) i₀ (Fin.snoc (α := fun _ ↦ α) w iₙ)) := by
        rw [← hX_eq i₀ (Fin.snoc w iₙ), List.ofFn_snoc, Kraus.evalWord_append,
          Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_assoc,
          Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have h2 : Matrix.trace ((Y iₙ * A i₀) * Kraus.evalWord A (List.ofFn w)) =
          ψ (Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) i₀ w) iₙ) := by
        rw [← hY_eq iₙ (Fin.cons i₀ w), List.ofFn_cons, Kraus.evalWord_cons, Matrix.mul_assoc]
      rw [h1, h2, hcons_snoc]
  refine ⟨∑ iₙ : α, (A iₙ)ᴴ * Y iₙ, ?_⟩
  funext σ
  rw [groundSpaceMap_apply, Matrix.trace_mul_comm]
  have hσ : σ = Fin.cons (σ 0) (Fin.tail σ) := (Fin.cons_self_tail σ).symm
  conv_rhs => rw [hσ]
  rw [← hX_eq (σ 0) (Fin.tail σ)]
  have hX_rec : X (σ 0) = (∑ iₙ : α, (A iₙ)ᴴ * Y iₙ) * A (σ 0) := by
    calc X (σ 0) = (∑ iₙ : α, (A iₙ)ᴴ * A iₙ) * X (σ 0) := by rw [hLeft, Matrix.one_mul]
      _ = ∑ iₙ : α, (A iₙ)ᴴ * (A iₙ * X (σ 0)) := by simp only [Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ iₙ : α, (A iₙ)ᴴ * (Y iₙ * A (σ 0)) := by
          refine Finset.sum_congr rfl fun iₙ _ ↦ by rw [hAX_eq_YA (σ 0) iₙ]
      _ = (∑ iₙ : α, (A iₙ)ᴴ * Y iₙ) * A (σ 0) := by simp only [Matrix.sum_mul, Matrix.mul_assoc]
  rw [hX_rec, Matrix.mul_assoc]
  congr 1
  conv_lhs => rw [hσ, List.ofFn_cons, Kraus.evalWord_cons]

/-- Ground-space inclusion at length \(L_0 + 1\) propagates inductively to all lengths
\(N \ge L_0 + 1\). -/
theorem groundSpace_le_of_groundSpace_le_succ {α : Type*} [Fintype α] {D₁ D₂ m L₀ : ℕ} [NeZero m]
    {B : MPTensor α (Fin D₁)} {A : MPTensor α (Fin D₂)}
    (hLeft : IsLeftCanonical A) (C : PeriodicCyclicSpanData A m L₀)
    (hBase : groundSpace B (L₀ + 1) ≤ groundSpace A (L₀ + 1)) :
    ∀ N, L₀ + 1 ≤ N → groundSpace B N ≤ groundSpace A N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact hBase
  | succ n hn ih =>
    rintro _ ⟨Z, rfl⟩
    refine groundSpace_succ_of_shift_mem hLeft C hn ?_ ?_
    · intro i₀
      have hmem : groundSpaceMap B n (Z * B i₀) ∈ groundSpace A n := ih ⟨Z * B i₀, rfl⟩
      convert hmem using 1
      funext τ
      simp only [groundSpaceMap_apply, List.ofFn_cons, Kraus.evalWord_cons, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (B i₀), Matrix.mul_assoc]
    · intro iₙ
      have hmem : groundSpaceMap B n (B iₙ * Z) ∈ groundSpace A n := ih ⟨B iₙ * Z, rfl⟩
      convert hmem using 1
      funext σ
      simp only [groundSpaceMap_apply, List.ofFn_snoc, Kraus.evalWord_append,
        Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_assoc]

end MPSTensor
