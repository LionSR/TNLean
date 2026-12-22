/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Unitary.IsometricFrameEmbedding
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedReconstruction
import TNLean.MPS.CanonicalForm.BNTPresentation.SectorBlocking
import TNLean.MPS.Tensor.BondReindex
import TNLean.MPS.Tensor.Gauge.CoisometryGauge
import TNLean.MPS.FundamentalTheorem.Sectors.Fundamental

/-!
# BNT equal-MPV global-gauge witness

This module states the equal-MPV theorem `ft_sector_bnt_equal_global_gauge`
in the form of the equal-MPV corollary labelled II_cor2 in CPSV16 §II.C:
the main-text statement is at lines 354–361, the appendix restatement is at
lines 1172–1179, the copy-weight comparison is at line 1188, and the
global-gauge construction is at lines 1189–1192 of the Appendix MPV proof.

The bundled-witness theorem `ft_sector_bnt_equal_mps_gaugeEquiv_witnesses`
exposes, for any two BNT sector decompositions $P$ and $Q$ satisfying
`IsLeftCanonicalBNTPresentation` and generating the same MPV family at every positive
length:

* the basis bijection $β : \{1,\dots,g_Q\} \simeq \{1,\dots,g_P\}$ between
  corresponding BNT sectors;
* per-block bond-dimension equalities $D_P^{(βk)} = D_Q^{(k)}$;
* matched copy multiplicities $r_{βk}^P = r_k^Q$;
* matched copy permutations $τ_k$;
* per-block unit-modulus gauge phases $ζ_k$;
* per-block gauge matrices $X_k \in \mathrm{GL}(D_Q^{(k)},\mathbb{C})$;
* the equality of total bond dimensions $\sum_k r_k D_k$;
* the explicit global gauge $X \in \mathrm{GL}(\sum_s D^{(s)},\mathbb{C})$;

together with the three CPSV16 conjugation identities from the Appendix MPV
proof:

* $B_k = ζ_k\,X_k\,A_{βk}\,X_k^{-1}$ (per basis block, lines 1182–1183);
* $ν_{k,q} = ζ_k^{-1}\,μ_{βk,\,τ_k q}$ (per copy weight, line 1188);
* $V_Q = X\,V_P\,X^{-1}$ at every site (global gauge equation, in matched
  flattened-copy coordinates, lines 1189–1192).

The global equation is stated in the matched coordinates of $Q$'s flattened
copy index; this is the direct-sum gauge construction of CPSV16 Appendix MPV
proof, lines 1189–1192.
Converting the right-hand side from the matched-coordinate `toTensorFromBlocks`
into a literal `cast`-of-`P.toTensor` requires assembling a sector-permutation
matrix from `sectorFlatEquiv` and conjugating; the present module records the
witness bundle that matches the CPSV16 equal-MPV corollary form, while
the permutation-matrix conjugation is left for a follow-up module.

**Local fix (nonzero coefficients):** The canonical-form data used throughout
this module list only nonzero block coefficients, following the retained-block
convention documented in
`docs/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.tex`.

Paper anchors:

* CPSV16 §II.C lines 354–361 and Appendix MPV proof lines 1172–1179:
  statement of the equal-MPV corollary labelled II_cor2.
* CPSV16 Appendix MPV proof, lines 1182–1183: per-basis-block gauge-phase
  matching from the proportional theorem.
* CPSV16 Appendix MPV proof, line 1188: copy multiplicity and copy-weight
  identification from finite power-sum comparison.
* CPSV16 Appendix MPV proof, lines 1189–1192: explicit global gauge
  $X = \bigoplus_k (𝟙_{r_k} \otimes X_k)$ and the global conjugation equation.
-/

open MPTensor

open scoped Matrix BigOperators
open Filter Topology

namespace MPSTensor

variable {d : ℕ}

/-- **BNT equal-MPV global-gauge witness.**

If two BNT sector decompositions satisfying `IsLeftCanonicalBNTPresentation` generate the
same MPV family at every positive length, then there exist:

* a basis bijection $β : \{1,\dots,g_Q\} \simeq \{1,\dots,g_P\}$,
* per-block bond-dimension equalities $D_P^{(βk)} = D_Q^{(k)}$,
* matched copy multiplicities $r_{βk}^P = r_k^Q$,
* per-block copy permutations $τ_k$,
* per-block unit-modulus gauge phases $ζ_k$,
* per-block gauge matrices $X_k \in \mathrm{GL}(D_Q^{(k)},\mathbb{C})$,
* a total bond-dimension equality $\sum_k r_k D_k = \sum_k r_k' D_k'$, and
* an explicit global gauge $X \in \mathrm{GL}\bigl(\sum_s D^{(s)},
  \mathbb{C}\bigr)$ of the form $X = \bigoplus_k (𝟙_{r_k}\otimes X_k)$,

such that the three CPSV16 Appendix MPV proof identities

* $B_k = ζ_k\,X_k\,A_{βk}\,X_k^{-1}$ (per basis block, lines 1182–1183),
* $ν_{k,q} = ζ_k^{-1}\,μ_{βk,\,τ_k q}$ (per copy weight, line 1188),
* $V_Q^i = X\,V_P^i\,X^{-1}$ at every physical site $i$ (global gauge,
  lines 1189–1192),

hold simultaneously.  The final global identity is exposed here in the
matched flattened-copy coordinates of $Q$: writing the $P$-side block tensors
through the matched bijections gives the
`toTensorFromBlocks`-tensor that conjugates to $Q.toTensor$ under $X$.

CPSV16 §II.C lines 354–361 and Appendix MPV proof lines 1172–1179 state the
equal-MPV corollary; Appendix MPV proof lines 1182–1192 supply the block
matching, copy-weight comparison, and global-gauge construction used here. -/
theorem ft_sector_bnt_equal_mps_gaugeEquiv_witnesses
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (_hCopies : ∀ k : Fin Q.basisCount, P.copies (β k) = Q.copies k)
      (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
      (ζ : Fin Q.basisCount → ℂ)
      (Xblock : (k : Fin Q.basisCount) → GL (Fin (Q.basisDim k)) ℂ)
      (_hTotal : P.totalDim = Q.totalDim)
      (X : GL (Fin (∑ s : Fin Q.totalCopies, Q.flatDim s)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : Fin d),
        Q.basis k i =
          ζ k • ((Xblock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (MPSTensor d) (hDim k)) (P.basis (β k))) i *
            (((Xblock k)⁻¹ : GL (Fin (Q.basisDim k)) ℂ) :
              Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ))) ∧
      (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
        Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
      (∀ i : Fin d,
        Q.toTensor i =
          (X : Matrix (Fin (∑ s : Fin Q.totalCopies, Q.flatDim s))
                      (Fin (∑ s : Fin Q.totalCopies, Q.flatDim s)) ℂ) *
            toTensorFromBlocks (α := Fin d)
              (μ := matched_p_weight (P := P) (Q := Q) β τ)
              (matched_p_basis (P := P) (Q := Q) β hDim) i *
            (((X)⁻¹ : GL (Fin (∑ s : Fin Q.totalCopies, Q.flatDim s)) ℂ) :
              Matrix (Fin (∑ s : Fin Q.totalCopies, Q.flatDim s))
                     (Fin (∑ s : Fin Q.totalCopies, Q.flatDim s)) ℂ)) := by
  classical
  obtain ⟨β, hDim, hCopies, τ, ζ, Xblock, hζ_norm, hConj, hWeight, X, _hXdef, hGauge⟩ :=
    ft_sector_bnt_equal_global_gauge hP hQ hEqual
  -- `P.totalDim = Q.totalDim` follows from `sectorFlatEquiv` plus matched dims
  have hTotal : P.totalDim = Q.totalDim :=
    SectorDecomposition.totalDim_eq_of_match (P := P) (Q := Q) β hDim τ
  -- the bond-dimension index `Q.totalDim` and `∑ s, Q.flatDim s` agree definitionally
  refine ⟨β, hDim, hCopies, τ, ζ, Xblock, hTotal, X, hζ_norm, hConj, hWeight, ?_⟩
  intro i
  exact hGauge i

/-! ## Coordinate identification between matched and literal blocks

The matched-coordinate `toTensorFromBlocks` and the literal `P.toTensor`
differ only by a $\Sigma$-level permutation of flattened sector indices
along `sectorFlatSigmaEquiv`; equivalently a permutation of
`Fin Q.totalDim` (after the bond-dimension equality) by
`sectorFlatDimEquiv`.  This lets us upgrade the matched-coordinate gauge
equation of `ft_sector_bnt_equal_mps_gaugeEquiv_witnesses` into the literal
form `ft_sector_bnt_equal_mps_gaugeEquiv_literal`, the equal-MPV corollary
form (CPSV16 §II.C lines 354–361). -/

/-- Coordinate identification of `matched_p_basis` with a cast of `P.flatBasis`
at the matched flat sector. -/
private lemma matched_p_basis_eq_cast_flatBasis
    {P Q : SectorDecomposition (Fin d)}
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
    (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
    (s : Fin Q.totalCopies) :
    matched_p_basis (P := P) (Q := Q) β hDim s =
      cast (congr_arg (MPSTensor d)
        (SectorDecomposition.flatDim_sectorFlatEquiv
          (P := P) (Q := Q) β hDim τ s))
        (P.flatBasis (SectorDecomposition.sectorFlatEquiv
          (P := P) (Q := Q) β τ s)) := by
  classical
  set k : Fin Q.basisCount := (Q.flatIndexEquiv.symm s).fst with hk_def
  -- `matched_p_basis β hDim s` reduces to `cast (hDim k) (P.basis (β k))`.
  have hMatched :
      matched_p_basis (P := P) (Q := Q) β hDim s =
        cast (congr_arg (MPSTensor d) (hDim k)) (P.basis (β k)) := rfl
  -- `P.flatBasis (sectorFlatEquiv β τ s)` reduces to `P.basis (...).fst`, where
  -- `(...).fst = β k` via `hsym`.
  have hsym :
      P.flatIndexEquiv.symm
          (SectorDecomposition.sectorFlatEquiv (P := P) (Q := Q) β τ s) =
        ⟨β k, τ k (Q.flatIndexEquiv.symm s).snd⟩ := by
    rw [SectorDecomposition.sectorFlatEquiv_apply, Equiv.symm_apply_apply]
  -- The dependent index `(P.flatIndexEquiv.symm (sectorFlatEquiv β τ s)).fst` equals `β k`.
  have hk1 :
      (P.flatIndexEquiv.symm
          (SectorDecomposition.sectorFlatEquiv (P := P) (Q := Q) β τ s)).fst =
        β k := congrArg Sigma.fst hsym
  rw [hMatched]
  -- Use HEq-elimination: both sides are casts of `P.basis (...)` at indices
  -- that equal `β k`.  We prove the underlying terms HEq, then transport.
  apply eq_of_heq
  refine HEq.trans (cast_heq _ _) ?_
  refine HEq.trans ?_ (HEq.symm (cast_heq _ _))
  -- Goal: HEq (P.basis (β k)) (P.flatBasis (sectorFlatEquiv β τ s))
  -- which unfolds to HEq (P.basis (β k)) (P.basis ((P.flatIndexEquiv.symm _).fst))
  change HEq (P.basis (β k))
    (P.basis (P.flatIndexEquiv.symm
      (SectorDecomposition.sectorFlatEquiv (P := P) (Q := Q) β τ s)).fst)
  -- Generalize the dependent index so we can perform `subst`.
  set k' : Fin P.basisCount :=
    (P.flatIndexEquiv.symm
      (SectorDecomposition.sectorFlatEquiv (P := P) (Q := Q) β τ s)).fst
    with hk'_def
  have hk1' : k' = β k := hk1
  clear_value k'
  subst hk1'
  rfl

/-- Pointwise identity: the matched-coordinate basis tensor at flattened sector
`s` equals the `P`-basis at the matched flattened sector, after reindexing the
inner bond-dimension `Fin`s by `flatDim_sectorFlatEquiv`. -/
private lemma matched_p_basis_apply
    {P Q : SectorDecomposition (Fin d)}
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
    (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
    (s : Fin Q.totalCopies) (i : Fin d) (m m' : Fin (Q.flatDim s)) :
    matched_p_basis (P := P) (Q := Q) β hDim s i m m' =
      P.flatBasis (SectorDecomposition.sectorFlatEquiv (P := P) (Q := Q) β τ s) i
        (finCongr (SectorDecomposition.flatDim_sectorFlatEquiv
            (P := P) (Q := Q) β hDim τ s).symm m)
        (finCongr (SectorDecomposition.flatDim_sectorFlatEquiv
            (P := P) (Q := Q) β hDim τ s).symm m') := by
  let hFlat :
      P.flatDim (SectorDecomposition.sectorFlatEquiv
        (P := P) (Q := Q) β τ s) = Q.flatDim s :=
    SectorDecomposition.flatDim_sectorFlatEquiv
      (P := P) (Q := Q) β hDim τ s
  rw [matched_p_basis_eq_cast_flatBasis (P := P) (Q := Q) β hDim τ s,
      cast_eq_reindex hFlat, reindex_apply_apply hFlat]

/-- `matched_p_weight β τ s = P.flatWeight (sectorFlatEquiv β τ s)`. -/
private lemma matched_p_weight_eq_flatWeight
    {P Q : SectorDecomposition (Fin d)}
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
    (s : Fin Q.totalCopies) :
    matched_p_weight (P := P) (Q := Q) β τ s =
      P.flatWeight (SectorDecomposition.sectorFlatEquiv (P := P) (Q := Q) β τ s) := by
  set k : Fin Q.basisCount := (Q.flatIndexEquiv.symm s).fst
  have hsym :
      P.flatIndexEquiv.symm
          (SectorDecomposition.sectorFlatEquiv (P := P) (Q := Q) β τ s) =
        ⟨β k, τ k (Q.flatIndexEquiv.symm s).snd⟩ := by
    rw [SectorDecomposition.sectorFlatEquiv_apply, Equiv.symm_apply_apply]
  change P.weight (β k) (τ k _) = P.weight _ _
  rw [hsym]

/-- The matched-coordinate tensor equals the submatrix of `P.toTensor` along
`sectorFlatDimEquiv` (the sector permutation between flat bond-dim indices). -/
private lemma matched_toTensor_eq_submatrix
    {P Q : SectorDecomposition (Fin d)}
    (β : Fin Q.basisCount ≃ Fin P.basisCount)
    (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
    (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
    (i : Fin d) :
    toTensorFromBlocks (α := Fin d)
        (μ := matched_p_weight (P := P) (Q := Q) β τ)
        (matched_p_basis (P := P) (Q := Q) β hDim) i =
      (P.toTensor i).submatrix
        (SectorDecomposition.sectorFlatDimEquiv (P := P) (Q := Q) β hDim τ)
        (SectorDecomposition.sectorFlatDimEquiv (P := P) (Q := Q) β hDim τ) := by
  classical
  -- Unfold both sides to `reindex finSigmaFinEquiv` applied to `blockDiagonal'`.
  -- Then identify the underlying blockDiagonal matrices via a Σ-level submatrix.
  ext j₁ j₂
  -- Decompose j₁, j₂ as flat-Q Σ-indices.
  obtain ⟨s, m⟩ : (s : Fin Q.totalCopies) × Fin (Q.flatDim s) :=
    finSigmaFinEquiv.symm j₁
  obtain ⟨s', m'⟩ : (s' : Fin Q.totalCopies) × Fin (Q.flatDim s') :=
    finSigmaFinEquiv.symm j₂
  -- LHS: matched-block-diagonal at (⟨s,m⟩, ⟨s',m'⟩).
  -- RHS: P-block-diagonal at (σ_Sigma ⟨s,m⟩, σ_Sigma ⟨s',m'⟩) where σ_Sigma is
  -- the sigma-level equiv induced by sectorFlatDimEquiv.
  -- Compute both:
  have hLHS :
      toTensorFromBlocks (α := Fin d)
          (μ := matched_p_weight (P := P) (Q := Q) β τ)
          (matched_p_basis (P := P) (Q := Q) β hDim) i j₁ j₂ =
        Matrix.blockDiagonal' (fun s : Fin Q.totalCopies =>
          matched_p_weight (P := P) (Q := Q) β τ s •
            matched_p_basis (P := P) (Q := Q) β hDim s i)
          (finSigmaFinEquiv.symm j₁) (finSigmaFinEquiv.symm j₂) := by
    simp [toTensorFromBlocks, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hRHS :
      ((P.toTensor i).submatrix
            (SectorDecomposition.sectorFlatDimEquiv (P := P) (Q := Q) β hDim τ)
            (SectorDecomposition.sectorFlatDimEquiv (P := P) (Q := Q) β hDim τ))
          j₁ j₂ =
        Matrix.blockDiagonal' (fun k : Fin P.totalCopies =>
          P.flatWeight k • P.flatBasis k i)
          (SectorDecomposition.sectorFlatSigmaEquiv (P := P) (Q := Q) β hDim τ
            (finSigmaFinEquiv.symm j₁))
          (SectorDecomposition.sectorFlatSigmaEquiv (P := P) (Q := Q) β hDim τ
            (finSigmaFinEquiv.symm j₂)) := by
    simp [Matrix.submatrix_apply,
      SectorDecomposition.sectorFlatDimEquiv_apply,
      SectorDecomposition.toTensor, toTensorFromBlocks,
      Matrix.reindex_apply, Equiv.symm_apply_apply]
  rw [hLHS, hRHS]
  -- Now compare two blockDiagonal' entries.  Case split on whether the
  -- Σ-base indices agree.
  -- finSigmaFinEquiv.symm j₁ = ⟨a, b⟩ for some a, b; we keep the let-binding
  -- abstract and split on the .fst components.
  set xs : (s : Fin Q.totalCopies) × Fin (Q.flatDim s) := finSigmaFinEquiv.symm j₁
  set xs' : (s : Fin Q.totalCopies) × Fin (Q.flatDim s) := finSigmaFinEquiv.symm j₂
  by_cases hss : xs.fst = xs'.fst
  · -- Diagonal case: identify the matched data with the P-data at the matched sector.
    rcases xs with ⟨s₀, m₀⟩
    rcases xs' with ⟨s₀', m₀'⟩
    simp only at hss
    subst hss
    rw [Matrix.blockDiagonal'_apply_eq, SectorDecomposition.sectorFlatSigmaEquiv_apply,
      SectorDecomposition.sectorFlatSigmaEquiv_apply, Matrix.blockDiagonal'_apply_eq,
      Matrix.smul_apply, Matrix.smul_apply,
      matched_p_basis_apply (P := P) (Q := Q) β hDim τ s₀ i m₀ m₀',
      matched_p_weight_eq_flatWeight (P := P) (Q := Q) β τ s₀]
  · -- Off-diagonal case: both sides are zero.
    rcases xs with ⟨s₀, m₀⟩
    rcases xs' with ⟨s₀', m₀'⟩
    simp only at hss
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hss,
      SectorDecomposition.sectorFlatSigmaEquiv_apply,
      SectorDecomposition.sectorFlatSigmaEquiv_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ (fun h => hss
        ((SectorDecomposition.sectorFlatEquiv
          (P := P) (Q := Q) β τ).injective h))]

/-- The general linear group element associated with a permutation of a finite
type: realized as the unit whose underlying matrix is `Equiv.Perm.permMatrix σ`
and whose inverse is `Equiv.Perm.permMatrix σ.symm`. -/
noncomputable def permGL {n : Type*} [DecidableEq n] [Fintype n]
    (σ : Equiv.Perm n) : GL n ℂ :=
  ⟨Equiv.Perm.permMatrix ℂ σ, Equiv.Perm.permMatrix ℂ σ.symm,
    by
      have hmul : Equiv.Perm.permMatrix ℂ σ * Equiv.Perm.permMatrix ℂ σ.symm =
          Equiv.Perm.permMatrix ℂ (σ.symm * σ) :=
        (Matrix.permMatrix_mul (σ := σ.symm) (τ := σ)).symm
      rw [hmul]
      change Equiv.Perm.permMatrix ℂ (σ⁻¹ * σ) = 1
      rw [inv_mul_cancel]
      exact Matrix.permMatrix_one,
    by
      have hmul : Equiv.Perm.permMatrix ℂ σ.symm * Equiv.Perm.permMatrix ℂ σ =
          Equiv.Perm.permMatrix ℂ (σ * σ.symm) :=
        (Matrix.permMatrix_mul (σ := σ) (τ := σ.symm)).symm
      rw [hmul]
      change Equiv.Perm.permMatrix ℂ (σ * σ⁻¹) = 1
      rw [mul_inv_cancel]
      exact Matrix.permMatrix_one⟩

@[simp]
theorem permGL_val {n : Type*} [DecidableEq n] [Fintype n] (σ : Equiv.Perm n) :
    (permGL σ : Matrix n n ℂ) = Equiv.Perm.permMatrix ℂ σ := rfl

@[simp]
theorem permGL_inv_val {n : Type*} [DecidableEq n] [Fintype n] (σ : Equiv.Perm n) :
    (((permGL σ)⁻¹ : GL n ℂ) : Matrix n n ℂ) = Equiv.Perm.permMatrix ℂ σ.symm := rfl

/-- Conjugating a square matrix by a permutation matrix gives a `submatrix` of
the original by the permutation index map. -/
lemma permMatrix_conj_eq_submatrix {n : Type*}
    [DecidableEq n] [Fintype n] (σ : Equiv.Perm n) (M : Matrix n n ℂ) :
    Equiv.Perm.permMatrix ℂ σ * M * Equiv.Perm.permMatrix ℂ σ.symm =
      M.submatrix σ σ := by
  rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_submatrix]
  simp

/-- **Canonical Form II unitary refinement, equal case** (CPSV16 Corollary A.6,
lines 1197--1199).

If two BNT canonical forms generate the same MPV family at every positive
length, their literal total tensors are related by one unitary global gauge
after identifying their equal total bond dimensions.  The gauge is the product
of the block-diagonal direct sum of the matched sector unitaries and the
unitary permutation that restores the original sector coordinates. -/
theorem fundamentalTheorem_equal_canonicalForm_unitary
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (hTotal : P.totalDim = Q.totalDim) (Y : GL (Fin Q.totalDim) ℂ),
      (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) ∈
        Matrix.unitaryGroup (Fin Q.totalDim) ℂ ∧
      ∀ i : Fin d,
        Q.toTensor i =
          (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
            cast (by rw [hTotal] :
                Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
              (P.toTensor i) *
            (((Y)⁻¹ : GL (Fin Q.totalDim) ℂ) :
              Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) := by
  classical
  obtain ⟨β, hDim, _hCopies, τ, _ζ, _U, X, _hζ, _hConj,
      _hWeight, hXunitary, hGauge⟩ :=
    ft_sector_bnt_equal_unitary_global_gauge_witnesses hP hQ hEqual
  have hTotal : P.totalDim = Q.totalDim :=
    SectorDecomposition.totalDim_eq_of_match (P := P) (Q := Q) β hDim τ
  refine ⟨hTotal, ?_⟩
  set ρ : Equiv.Perm (Fin Q.totalDim) :=
    (SectorDecomposition.sectorFlatDimEquiv (P := P) (Q := Q) β hDim τ).trans
      (finCongr hTotal) with hρ_def
  let X' : GL (Fin Q.totalDim) ℂ := X
  have hYunitary :
      (X' * permGL ρ : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) ∈
        Matrix.unitaryGroup (Fin Q.totalDim) ℂ :=
    (Matrix.unitaryGroup (Fin Q.totalDim) ℂ).mul_mem hXunitary (by
      simpa only [permGL_val] using Equiv.Perm.permMatrix_mem_unitaryGroup ρ)
  refine ⟨X' * permGL ρ, hYunitary, fun i => ?_⟩
  have hCast :
      cast (by rw [hTotal] :
          Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
          Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
        (P.toTensor i) =
        (P.toTensor i).submatrix (finCongr hTotal.symm) (finCongr hTotal.symm) := by
    have hgen : ∀ (n m : ℕ) (h : n = m) (M : Matrix (Fin n) (Fin n) ℂ),
        cast (by rw [h] : Matrix (Fin n) (Fin n) ℂ = Matrix (Fin m) (Fin m) ℂ) M =
          M.submatrix (finCongr h.symm) (finCongr h.symm) := by
      intro n m h M; subst h; simp [finCongr]
    exact hgen P.totalDim Q.totalDim hTotal (P.toTensor i)
  have hPerm :
      (permGL ρ : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
          cast (by rw [hTotal] :
              Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
              Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
            (P.toTensor i) *
          (((permGL ρ)⁻¹ : GL (Fin Q.totalDim) ℂ) :
            Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) =
        toTensorFromBlocks (α := Fin d)
            (μ := matched_p_weight (P := P) (Q := Q) β τ)
            (matched_p_basis (P := P) (Q := Q) β hDim) i := by
    rw [permGL_val, permGL_inv_val, hCast, permMatrix_conj_eq_submatrix,
      Matrix.submatrix_submatrix, matched_toTensor_eq_submatrix (P := P) (Q := Q) β hDim τ i]
    rfl
  change toTensorFromBlocks (α := Fin d) (μ := Q.flatWeight) Q.flatBasis i = _
  rw [hGauge i, ← hPerm]
  simp only [Units.val_mul, mul_inv_rev, Matrix.mul_assoc]
  rfl

/-- **BNT equal-MPV literal global-gauge form.**

If two BNT sector decompositions satisfying `IsLeftCanonicalBNTPresentation` generate the
same MPV family at every positive length, then their total bond dimensions
agree, and there exists an explicit
$Y \in \mathrm{GL}(Q.\mathrm{totalDim},\mathbb{C})$ realizing the global gauge
equation
$$V_Q^i \;=\; Y \,\bigl(\mathrm{cast}\;V_P^i\bigr)\, Y^{-1}$$
at every physical site $i$, where the inner factor is the bond-dim cast of the
literal $P$-tensor along the total-dimension equality.

This reformulates the matched-coordinate gauge equation
`ft_sector_bnt_equal_mps_gaugeEquiv_witnesses` (CPSV16 Appendix MPV proof,
lines 1189–1192) into the equal-MPV corollary labelled II_cor2 in CPSV16
§II.C lines 354–361 by composing the matched-coordinate global gauge with the
sector permutation.

CPSV16 §II.C lines 354–361. -/
theorem ft_sector_bnt_equal_mps_gaugeEquiv_literal
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (hTotal : P.totalDim = Q.totalDim) (Y : GL (Fin Q.totalDim) ℂ),
      ∀ i : Fin d,
        Q.toTensor i =
          (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
            cast (by rw [hTotal] :
                Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
              (P.toTensor i) *
            (((Y)⁻¹ : GL (Fin Q.totalDim) ℂ) :
              Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) := by
  obtain ⟨hTotal, Y, _, hConj⟩ := fundamentalTheorem_equal_canonicalForm_unitary hP hQ hEqual
  exact ⟨hTotal, Y, hConj⟩

/-- **Equal-case fundamental theorem** (CPSV16 Corollary 2.11, lines 354--361;
CPSV21 Corollary 4.5).

Two BNT canonical forms generating the same MPV family at every positive
length are globally conjugate: their total bond dimensions agree, and a single
invertible gauge `Y` carries one total tensor to the other.
-/
theorem fundamentalTheorem_equal_canonicalForm
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (hTotal : P.totalDim = Q.totalDim) (Y : GL (Fin Q.totalDim) ℂ),
      ∀ i : Fin d,
        Q.toTensor i =
          (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
            cast (by rw [hTotal] :
                Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
              (P.toTensor i) *
            (((Y)⁻¹ : GL (Fin Q.totalDim) ℂ) :
              Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) :=
  ft_sector_bnt_equal_mps_gaugeEquiv_literal hP hQ hEqual

/-- **Proportional multi-block fundamental theorem** (CPSV16 Theorem 2.10,
lines 349--352; CPSV21 Theorem 4.4).

Eventual projective proportionality of the generated MPV families of two BNT
canonical forms matches the normal-tensor sectors bijectively.  For each
`Q`-sector `k`, the matched `P`-sector `β k` has the same bond dimension
(`g_a = g_b` via the bijection `β`), and `Q.basis k` is obtained from
`P.basis (β k)` by a unit phase and gauge conjugation.
-/
theorem fundamentalTheorem_proportional_canonicalForm
    {P Q : SectorDecomposition (Fin d)}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (ζ : Fin Q.basisCount → ℂ)
      (Y : (k : Fin Q.basisCount) → GL (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : Fin d),
        Q.basis k i =
          ζ k • ((Y k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (MPSTensor d) (hDim k)) (P.basis (β k))) i *
            (((Y k)⁻¹ : GL (Fin (Q.basisDim k)) ℂ) :
              Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ))) := by
  classical
  obtain ⟨β, hDim, ζ, Y, hζ_norm, hConj, _hMpv⟩ :=
    ft_sector_bnt_proportional_sector_match_witnesses
      (P := P) (Q := Q) hP hQ hProp
  exact ⟨β, hDim, ζ, Y, hζ_norm, hConj⟩

/-! ## Finite-alphabet unitary BNT transports -/

section FintypeTransport

variable {α : Type*}

/-- Unwind a reindexed phase-unitary conjugation identity across `e : Fin m ≃ α`. -/
private lemma unreindex_phase_conj {m D₁ D₂ : ℕ} (e : Fin m ≃ α) (hDim : D₁ = D₂)
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {ζ : ℂ}
    {U : Matrix.unitaryGroup (Fin D₂) ℂ}
    (hConj : ∀ i : Fin m, B (e i) =
      ζ • ((U : Matrix _ _ ℂ) * (cast (congr_arg (fun n => MPTensor (Fin m) (Fin n)) hDim)
        (Kraus.reindexPhysical e A)) i * (U : Matrix _ _ ℂ)ᴴ)) (w : α) :
    B w = ζ • ((U : Matrix _ _ ℂ) * (cast (congr_arg (fun n => MPTensor α (Fin n)) hDim) A) w *
      (U : Matrix _ _ ℂ)ᴴ) := by
  have hraw := hConj (e.symm w)
  rw [← reindexPhysical_cast_dim e hDim A] at hraw
  simpa only [Kraus.reindexPhysical, Equiv.apply_symm_apply] using hraw

/-- Transport proportional unitary sector matching, MPV phase identities, and the
scalar-threaded coefficient identity from `Fin d` to any finite physical alphabet `α`. -/
theorem ft_sector_bnt_proportional_unitary_sector_match_fintype [Fintype α]
    {P Q : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (ζ : Fin Q.basisCount → ℂ)
      (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α),
        Q.basis k i =
          ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
            (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
      (∀ (k : Fin Q.basisCount) (N : ℕ) (σ : Fin N → α),
        mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ) ∧
      ∃ c : ℕ → ℂ, (∀ᶠ N in atTop, c N ≠ 0) ∧
        ∃ N₀ : ℕ, ∀ N > N₀, ∀ k : Fin Q.basisCount,
          P.coeff N (β k) = c N * (ζ k) ^ N * Q.coeff N k := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hP' := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hP e
  have hQ' := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hQ e
  have hProp' : EventuallyNonzeroProportionalMPV₂
      (P.reindexPhysical e).toTensor (Q.reindexPhysical e).toTensor :=
    hProp.mono fun _ ⟨c, hc, hEq⟩ => ⟨c, hc, fun σ => by
      change mpv (Kraus.reindexPhysical e P.toTensor) σ =
        c * mpv (Kraus.reindexPhysical e Q.toTensor) σ
      rw [mpv_reindexPhysical, mpv_reindexPhysical]; exact hEq fun n => e (σ n)⟩
  obtain ⟨β', hDim', ζ', U', hζ', hConj'⟩ :=
    ft_sector_bnt_proportional_unitary_sector_match_witnesses hP' hQ' hProp'
  let β : Fin Q.basisCount ≃ Fin P.basisCount := β'
  have hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k := hDim'
  let U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ := U'
  have hConj : ∀ (k : Fin Q.basisCount) (i : α),
      Q.basis k i =
        ζ' k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
          (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
          (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ) :=
    fun k => unreindex_phase_conj e (hDim k) (hConj' k)
  have hMpv : ∀ (k : Fin Q.basisCount) (N : ℕ) (σ : Fin N → α),
      mpv (Q.basis k) σ = (ζ' k) ^ N * mpv (P.basis (β k)) σ := fun k N σ => by
    rw [mpv_eq_pow_mul_of_gaugePhase
      (A := cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k)))
      (B := Q.basis k) (unitaryGL (U k)) (ζ' k) (hConj k) N σ,
      mpv_cast_dim (hDim k) (P.basis (β k)) N σ]
  obtain ⟨c, hc_ne, N₀, hCoeff'⟩ :=
    coeff_identity_via_matched_mpv_phase_proportional hP' hProp' β' ζ' fun k N σ => by
      change mpv (Kraus.reindexPhysical e (Q.basis k)) σ =
        (ζ' k) ^ N * mpv (Kraus.reindexPhysical e (P.basis (β k))) σ
      rw [mpv_reindexPhysical, mpv_reindexPhysical]; exact hMpv k N fun n => e (σ n)
  exact ⟨β, hDim, ζ', U, hζ', hConj, hMpv, c, hc_ne, N₀, hCoeff'⟩

/-- Transport the equal-case unitary BNT sector matching, copy weights, and global unitary gauge
from `Fin d` to any finite physical alphabet `α`. -/
theorem fundamentalTheorem_equal_canonicalForm_unitary_fintype [Fintype α]
    {P Q : SectorDecomposition α}
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
      (ζ : Fin Q.basisCount → ℂ)
      (Ublock : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ)
      (hTotal : P.totalDim = Q.totalDim)
      (U : Matrix.unitaryGroup (Fin Q.totalDim) ℂ),
      (∀ k : Fin Q.basisCount, P.copies (β k) = Q.copies k) ∧
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α), Q.basis k i =
        ζ k • ((Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
          (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
          (Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
      (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
        Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
      (∀ i : α, Q.toTensor i =
        (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
          cast (by rw [hTotal] :
            Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
            Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) *
          (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ) := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hP' := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hP e
  have hQ' := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical hQ e
  have hEq' : SameMPV₂Pos (P.reindexPhysical e).toTensor (Q.reindexPhysical e).toTensor :=
    fun N hN σ => by
      change mpv (Kraus.reindexPhysical e P.toTensor) σ =
        mpv (Kraus.reindexPhysical e Q.toTensor) σ
      rw [mpv_reindexPhysical, mpv_reindexPhysical]; exact hEqual N hN fun n => e (σ n)
  obtain ⟨β', hDim', hCopies', τ', ζ', Ublock', _, hζ', hConj', hWeight', _, _⟩ :=
    ft_sector_bnt_equal_unitary_global_gauge_witnesses hP' hQ' hEq'
  obtain ⟨hTotal', Y', hYunit', hGlobalGL⟩ :=
    fundamentalTheorem_equal_canonicalForm_unitary hP' hQ' hEq'
  let β : Fin Q.basisCount ≃ Fin P.basisCount := β'
  let hDim : ∀ k, P.basisDim (β k) = Q.basisDim k := hDim'
  let τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)) := τ'
  let Ublock : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ := Ublock'
  let hTotal : P.totalDim = Q.totalDim := hTotal'
  let Y : GL (Fin Q.totalDim) ℂ := Y'
  have hYunit : (Y : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin Q.totalDim) ℂ := hYunit'
  refine ⟨β, hDim, τ, ζ', Ublock, hTotal, ⟨_, hYunit⟩, hCopies', hζ',
    fun k => unreindex_phase_conj e (hDim k) (hConj' k), hWeight', fun w => ?_⟩
  have hg : Q.toTensor (e (e.symm w)) =
      (Y : Matrix _ _ ℂ) * cast (by rw [hTotal] :
          Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
          Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor (e (e.symm w))) *
        ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) : Matrix _ _ ℂ) := hGlobalGL (e.symm w)
  rw [Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup Y hYunit] at hg
  simpa only [Equiv.apply_symm_apply] using hg

end FintypeTransport

/-! ## Equal-ambient fundamental theorem for CPSV canonical forms -/

section CanonicalFormData

variable {D : ℕ} {A B : MPSTensor d D}

open MPTensor.CanonicalFormData

private lemma _root_.MPTensor.CanonicalFormData.coisometry_cast_rows {n m : ℕ} (h : n = m)
    (U : Matrix (Fin n) (Fin D) ℂ) (hU : U * Uᴴ = 1) :
    let V := cast (congr_arg (fun r => Matrix (Fin r) (Fin D) ℂ) h) U
    V * Vᴴ = 1 := by
  subst h
  exact hU

private lemma _root_.MPTensor.CanonicalFormData.reconstruction_cast_rows {n m : ℕ} (h : n = m)
    (T : MPSTensor d n) (U : Matrix (Fin n) (Fin D) ℂ)
    (hRec : ∀ i, A i = Uᴴ * T i * U) :
    let T' := cast (congr_arg (MPSTensor d) h) T
    let U' := cast (congr_arg (fun r => Matrix (Fin r) (Fin D) ℂ) h) U
    ∀ i, A i = U'ᴴ * T' i * U' := by
  subst h
  exact hRec

/-- Casting both tensors along an equality of bond dimensions preserves gauge equivalence. -/
lemma _root_.MPTensor.CanonicalFormData.gaugeEquiv_cast_dim {n m : ℕ} (h : n = m)
    {S T : MPSTensor d n} (hGauge : GaugeEquiv S T) :
    GaugeEquiv (cast (congr_arg (MPSTensor d) h) S)
      (cast (congr_arg (MPSTensor d) h) T) := by
  subst h
  exact hGauge

/-- **Equal-ambient CPSV fundamental theorem.**

Two nonzero CPSV canonical-form tensors in the same ambient bond
dimension that generate the same matrix product vectors at every positive length
are gauge equivalent. Unused ambient coordinates are allowed: the ambient lifting
aligns the possibly different coisometric inclusions of the two exact reconstructions.

This theorem is explicitly homogeneous in the ambient dimension \(D\); it makes no
heterogeneous ambient-dimension claim. The ambient lifting is a project-derived
corollary of the cited fundamental theorem and the coisometry-alignment lemma.

**Scope restriction (equal ambient dimension and nonzero tensors):** The theorem
assumes a common ambient bond dimension and excludes zero tensors. It does not prove
the heterogeneous ambient statement of the cited source corollary. See
`docs/paper-gaps/tnlean_bnt_ft_theorem_surface.tex`.

Source: arXiv:2011.12127v2, lines 1831--1906; arXiv:1606.00608,
lines 237--301 and 1135--1199. -/
theorem _root_.MPTensor.CanonicalFormData.fundamentalTheorem_equal_ambient_canonicalForm
    (dataA : CanonicalFormData A)
    (dataB : CanonicalFormData B)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hEqual : SameMPV₂Pos A B) :
    GaugeEquiv A B := by
  obtain ⟨P, hPBNT, _hPDim, UA, hUA, XA, hRecA⟩ :=
    dataA.exists_isLeftCanonicalBNTPresentation_exact hA
  obtain ⟨Q, hQBNT, _hQDim, UB, hUB, XB, hRecB⟩ :=
    dataB.exists_isLeftCanonicalBNTPresentation_exact hB
  let C : MPSTensor d P.totalDim := fun i =>
    (XA : Matrix _ _ ℂ) * P.toTensor i * (↑(XA⁻¹) : Matrix _ _ ℂ)
  let E : MPSTensor d Q.totalDim := fun i =>
    (XB : Matrix _ _ ℂ) * Q.toTensor i * (↑(XB⁻¹) : Matrix _ _ ℂ)
  have hGaugePC : GaugeEquiv P.toTensor C := ⟨XA, fun _ => rfl⟩
  have hGaugeQE : GaugeEquiv Q.toTensor E := ⟨XB, fun _ => rfl⟩
  have hAC : SameMPV₂Pos A C :=
    sameMPV₂Pos_of_coisometry_reconstruction A C UA hUA hRecA
  have hBE : SameMPV₂Pos B E :=
    sameMPV₂Pos_of_coisometry_reconstruction B E UB hUB hRecB
  have hPC : SameMPV₂Pos P.toTensor C :=
    fun N _hN w => GaugeEquiv.sameMPV hGaugePC N w
  have hQE : SameMPV₂Pos Q.toTensor E :=
    fun N _hN w => GaugeEquiv.sameMPV hGaugeQE N w
  have hPQ : SameMPV₂Pos P.toTensor Q.toTensor :=
    hPC.trans (hAC.symm.trans (hEqual.trans (hBE.trans hQE.symm)))
  obtain ⟨hTotal, Y, hGauge⟩ :=
    fundamentalTheorem_equal_canonicalForm hPBNT hQBNT hPQ
  let P' := cast (congr_arg (MPSTensor d) hTotal) P.toTensor
  let C' := cast (congr_arg (MPSTensor d) hTotal) C
  let UA' := cast
    (congr_arg (fun r => Matrix (Fin r) (Fin D) ℂ) hTotal) UA
  have hP'Q : GaugeEquiv P' Q.toTensor := by
    refine ⟨Y, fun i => ?_⟩
    have hPi : P' i =
        cast (by rw [hTotal] :
          Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
            Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) := by
      let hm : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
          Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ := by rw [hTotal]
      have hp : congr_arg (fun r => Matrix (Fin r) (Fin r) ℂ) hTotal = hm :=
        Subsingleton.elim _ _
      calc
        P' i = cast (congr_arg (fun r => Matrix (Fin r) (Fin r) ℂ) hTotal)
            (P.toTensor i) := by
              dsimp [P']
              rw [cast_eq_reindex hTotal P.toTensor]
              exact reindex_apply_eq_cast hTotal P.toTensor i
        _ = cast hm (P.toTensor i) := by rw [hp]
    rw [hPi]
    exact hGauge i
  have hP'C' : GaugeEquiv P' C' :=
    gaugeEquiv_cast_dim hTotal hGaugePC
  have hCE : GaugeEquiv C' E :=
    hP'C'.symm.trans (hP'Q.trans hGaugeQE)
  have hUA' : UA' * UA'ᴴ = 1 :=
    coisometry_cast_rows hTotal UA hUA
  have hRecA' : ∀ i, A i = UA'ᴴ * C' i * UA' :=
    reconstruction_cast_rows hTotal C UA hRecA
  exact GaugeEquiv.of_coisometry_reconstruction
    UA' UB hUA' hUB hRecA' hRecB hCE

end CanonicalFormData

end MPSTensor
