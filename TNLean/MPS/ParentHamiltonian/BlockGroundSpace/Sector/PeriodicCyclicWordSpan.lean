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

/-!
# Quantitative cyclic word-span threshold and open-chain intersection for periodic blocks

For any periodic MPS tensor \(A\) of period \(m\) and bond dimension \(D_j \le D\),
combining cyclic primitive-sector resolution, Shitov's quadratic quantum Wielandt bound
(\(\max(1, s^2 + 2s - 3)\) on each sector of dimension \(d_k \le s := D + 1 - m\)), and
three-block selector spanning gives an explicit polynomial threshold
\(L_{\mathrm{cyc}}(D) = 3 D^4\) such that for every \(L \ge 3 D^4\), the length-\(L\)
word span of \(A\) equals the cyclic-shift subspace \(\mathcal{C}(Q, L)\) for a family of
nonzero mutually orthogonal cyclic projections \(Q_u\) (\(u \in \mathbb{Z}/m\mathbb{Z}\))
satisfying \(Q_u A^i = A^i Q_{u+1}\).

From this cyclic word-span equality and left-canonical normalization, we establish:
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

/-- Explicit polynomial single-block cyclic word-span threshold \(3 D^4\) for periodic blocks
of bond dimension at most \(D\). -/
def periodicWordSpanBound (D : ℕ) : ℕ := 3 * D ^ 4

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
    simpa [Complex.re_sum] using this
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

/-- **Quantitative single-block cyclic word-span theorem:**
for every periodic block \(A\) of period \(m\) and bond dimension \(D_j \le D\), the period
satisfies \(m \le D_j\), and there exist nonzero mutually orthogonal cyclic projections
\(Q_u\) (\(u \in \mathbb{Z}/m\mathbb{Z}\)) such that the length-\(L\) word span equals
\(\mathcal{C}(Q, L)\) for every \(L \ge 3 D^4\). -/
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
  -- Sum of sector dimensions equals `D_j`, forcing `m ≤ D_j` and `dim j ≤ D + 1 - m`.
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
  have hm_le_D : m ≤ D := hm_le.trans hD_le
  let s : ℕ := D + 1 - m
  have hs_pos : 1 ≤ s := by dsimp only [s]; omega
  have hdim_le_s : ∀ j : Fin m, dim j ≤ s := fun j ↦ by
    have hrest : m - 1 ≤ ∑ k ∈ Finset.univ.erase j, dim k := by
      calc m - 1 = (Finset.univ.erase j).card := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
        _ = ∑ _ ∈ Finset.univ.erase j, 1 := by simp
        _ ≤ ∑ k ∈ Finset.univ.erase j, dim k := Finset.sum_le_sum fun k _ ↦ hdim k
    have hsplit := Finset.add_sum_erase Finset.univ dim (Finset.mem_univ j)
    dsimp only [s]
    omega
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
  -- Quantitative simultaneous word-span threshold on the `m` primitive sectors `B` via Shitov's
  -- quadratic quantum Wielandt bound at sector dimension `s = D + 1 - m`.
  let Ls : ℕ := max 1 (s ^ 2 + 2 * s - 3)
  have hLs_pos : 0 < Ls := by dsimp only [Ls]; omega
  have hLs_le : Ls ≤ 2 * s ^ 2 := by
    have h1 : 1 ≤ 2 * s ^ 2 := by nlinarith
    have h2 : s ^ 2 + 2 * s - 3 ≤ 2 * s ^ 2 := by
      have hquad : s ^ 2 + 2 * s ≤ 2 * s ^ 2 + 3 := by
        rcases lt_or_ge s 2 with h | h
        · have hs1 : s = 1 := by omega
          rw [hs1]
          decide
        · nlinarith
      omega
    exact max_le h1 h2
  have hBlk0 : ∀ j : Fin m, Kraus.IsNBlkInjective (B j) Ls := fun j ↦
    isNBlkInjective_of_isNormal_of_bondDim_le_shitov (B j)
      (isNormal_of_hasComplementaryFixedPointGap_with_posDef (hP j) (hρ j))
      (hdim_le_s j) (le_max_right 1 _)
  have hSpanB : ∃ q : ℕ, q * m ≤ periodicWordSpanBound D ∧ WordTupleSpanTop B q := by
    by_cases hm1 : m = 1
    · refine ⟨Ls, ?_, wordTupleSpanTop_of_card_eq_one_of_isNBlkInjective B hm1 hBlk0⟩
      have hsD : s = D := by dsimp only [s]; omega
      have hD24 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right hD_pos (by omega)
      dsimp only [periodicWordSpanBound]
      rw [hm1, mul_one]
      rw [hsD] at hLs_le
      omega
    · have hm2 : 2 ≤ m := by omega
      have hBlk1 : ∀ j, Kraus.IsNBlkInjective (B j) (Ls + 1) :=
        fun j ↦ Kraus.isNBlkInjective_of_le hLs_pos (hBlk0 j) (by omega)
      have hBlk3 : ∀ j, Kraus.IsNBlkInjective (B j)
          ((Ls + 1) + ((Ls + 1) + (Ls + 1))) :=
        fun j ↦ Kraus.isNBlkInjective_of_le hLs_pos (hBlk0 j) (by omega)
      have hIrr : ∀ j, Kraus.IsIrreducibleFamily (B j) :=
        fun j ↦ (hP j).isIrreducibleFamily_of_posDef (hρ j)
      have hOverlap : ∀ j, Filter.Tendsto (fun N ↦ mpvOverlap (B j) (B j) N)
          Filter.atTop (nhds (1 : ℂ)) :=
        fun j ↦ overlap_tendsto_one_of_peripheralPrimitive_of_irreducible (B j) (hIrr j)
          (hP j).norm (hP j).isPrimitive
      refine ⟨(m - 1) * ((Ls + 1) + ((Ls + 1) + (Ls + 1))), ?_,
        wordTupleSpanTop_threeBlock_mul_pred_of_blocksNotGaugePhaseEquiv_c1 B hIrr
          (fun j ↦ (hP j).norm) hOverlap hSep hBlk0 hBlk1 hBlk3 hLs_pos hm2⟩
      let a : ℕ := m - 1
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      have hm_eq : m = a + 1 := by dsimp only [a]; omega
      have hD_eq : D = a + s := by dsimp only [a, s]; omega
      have h1 : a ^ 2 ≤ a ^ 4 := Nat.pow_le_pow_right ha1 (by omega)
      have h2 : a ≤ a ^ 3 * s :=
        (Nat.le_self_pow (by decide : 3 ≠ 0) a).trans (Nat.le_mul_of_pos_right _ hs_pos)
      have h3 : a * s ^ 2 ≤ a * s ^ 3 :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_right hs_pos (by omega))
      have hstep : (a + 1) * a * (2 * s ^ 2 + 1) ≤ (a + s) ^ 4 := by
        have hexp : (a + s) ^ 4 =
            a ^ 4 + 4 * (a ^ 3 * s) + 6 * (a ^ 2 * s ^ 2) + 4 * (a * s ^ 3) + s ^ 4 := by ring
        have hlhs : (a + 1) * a * (2 * s ^ 2 + 1) =
            2 * (a ^ 2 * s ^ 2) + 2 * (a * s ^ 2) + a ^ 2 + a := by ring
        omega
      have h4 : (m - 1) * ((Ls + 1) + ((Ls + 1) + (Ls + 1))) * m =
          3 * ((a + 1) * a * (Ls + 1)) := by
        have : m - 1 = a := rfl
        rw [this, hm_eq]
        ring
      dsimp only [periodicWordSpanBound]
      rw [h4, hD_eq]
      calc 3 * ((a + 1) * a * (Ls + 1))
          ≤ 3 * ((a + 1) * a * (2 * s ^ 2 + 1)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hLs_le 1))
        _ ≤ 3 * (a + s) ^ 4 := Nat.mul_le_mul_left 3 hstep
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
