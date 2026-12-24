/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Stationary.UpperTriangularDecomp
public import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalOpenInteractionExpectation
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.PrimitiveQuasiLocalUniqueness
public import TNLean.QCA.QuasiLocal.IntervalTranslation

/-!
# Diagonal periodic support of translation-invariant GVBS boundary states

For an arbitrary finite tensor $T : \operatorname{Fin} d \to M_k(\mathbb{C})$,
block-upper-triangular decomposition yields irreducible diagonal blocks whose
nonzero members normalize to left-canonical periodic tensors. If a
translation-invariant quasi-local state $\omega$ is supported in the
open-boundary spaces $G_T(n)$ for every $n$, then a pigeonhole bound on pairwise
commuting disjoint placements of the diagonal complement projection forces
$\omega$ to be supported in the direct sum of the normalized nonzero diagonal
blocks on every positive-length finite interval.

Source: Fannes--Nachtergaele--Werner (1992), Lemma 3.5 and Proposition 3.7;
Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.1)--(3.5),
lines 1387--1451.
-/

@[expose] public section

open MPTensor SpinChain
open SpinSystem (quasiLocalTranslation)
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

variable {d k : ℕ}

private def pathProd {m : ℕ} (P : Fin m → Matrix (Fin k) (Fin k) ℂ) :
    {q : ℕ} → (Fin q → Matrix (Fin k) (Fin k) ℂ) → (Fin (q + 1) → Fin m) →
      Matrix (Fin k) (Fin k) ℂ
  | 0, _, path => P (path 0)
  | q + 1, M, path =>
      pathProd P (M ∘ Fin.castSucc) (path ∘ Fin.castSucc) * M (Fin.last q) *
        P (path (Fin.last (q + 1)))

private theorem sum_pathProd {m q : ℕ} (P : Fin m → Matrix (Fin k) (Fin k) ℂ)
    (hSum : ∑ j, P j = 1) (M : Fin q → Matrix (Fin k) (Fin k) ℂ) :
    (∑ path : Fin (q + 1) → Fin m, pathProd P M path) = (List.ofFn M).prod := by
  induction q with
  | zero =>
    change (∑ path : Fin 1 → Fin m, P (path 0)) = 1
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin m)).symm]
    simpa only [Equiv.funUnique, Fin.isValue, Equiv.piUnique_symm_apply,
      uniqueElim_const] using hSum
  | succ q ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      ← ih (fun i => M i.castSucc)]
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (q + 2) => Fin m))]
    rw [Fintype.sum_prod_type]
    have hterm (j : Fin m) (path' : Fin (q + 1) → Fin m) :
        pathProd P M (Fin.snoc path' j) =
          pathProd P (M ∘ Fin.castSucc) path' * M (Fin.last q) * P j := by
      simp only [pathProd]
      have h1 : Fin.snoc path' j ∘ Fin.castSucc = path' := by
        funext i
        exact Fin.snoc_castSucc (α := fun _ => Fin m) j path' i
      rw [h1, Fin.snoc_last]
    simp_rw [Fin.snocEquiv_apply, hterm]
    rw [Finset.sum_comm]
    simp_rw [← Matrix.mul_sum, hSum, Matrix.mul_one]
    rw [← Finset.sum_mul]
    rfl

private theorem pathProd_mul_last {m q : ℕ} (P : Fin m → Matrix (Fin k) (Fin k) ℂ)
    (hIdem : ∀ j, P j * P j = P j)
    (M : Fin q → Matrix (Fin k) (Fin k) ℂ) (path : Fin (q + 1) → Fin m) :
    pathProd P M path * P (path (Fin.last q)) = pathProd P M path := by
  cases q with
  | zero => exact hIdem (path 0)
  | succ q =>
    simp only [pathProd, Matrix.mul_assoc, hIdem]

private theorem pathProd_split_at {m q : ℕ} (P : Fin m → Matrix (Fin k) (Fin k) ℂ)
    (hIdem : ∀ j, P j * P j = P j)
    (M : Fin q → Matrix (Fin k) (Fin k) ℂ) (path : Fin (q + 1) → Fin m) (a : Fin q) :
    ∃ L R : Matrix (Fin k) (Fin k) ℂ,
      ∀ N : Fin q → Matrix (Fin k) (Fin k) ℂ,
        (∀ b : Fin q, b ≠ a → N b = M b) →
          pathProd P N path = L * (P (path a.castSucc) * N a * P (path a.succ)) * R := by
  induction q with
  | zero => exact a.elim0
  | succ q ih =>
    refine Fin.lastCases ?_ (fun a' => ?_) a
    · refine ⟨pathProd P (M ∘ Fin.castSucc) (path ∘ Fin.castSucc), 1, fun N hN => ?_⟩
      have hEq : N ∘ Fin.castSucc = M ∘ Fin.castSucc := by
        funext b
        exact hN b.castSucc (Fin.castSucc_lt_last b).ne
      simp only [pathProd, hEq, Matrix.mul_one]
      have hR := pathProd_mul_last P hIdem (M ∘ Fin.castSucc) (path ∘ Fin.castSucc)
      dsimp only [Function.comp_apply] at hR
      have hsucc : (Fin.last q).succ = Fin.last (q + 1) := Fin.succ_last q
      rw [hsucc]
      calc
        pathProd P (M ∘ Fin.castSucc) (path ∘ Fin.castSucc) * N (Fin.last q) *
            P (path (Fin.last (q + 1)))
            = (pathProd P (M ∘ Fin.castSucc) (path ∘ Fin.castSucc) *
                P (path (Fin.last q).castSucc)) * N (Fin.last q) *
                P (path (Fin.last (q + 1))) := by rw [hR]
        _ = pathProd P (M ∘ Fin.castSucc) (path ∘ Fin.castSucc) *
              (P (path (Fin.last q).castSucc) * N (Fin.last q) *
                P (path (Fin.last (q + 1)))) := by simp only [Matrix.mul_assoc]
    · obtain ⟨L, R, hLR⟩ := ih (M ∘ Fin.castSucc) (path ∘ Fin.castSucc) a'
      refine ⟨L, R * M (Fin.last q) * P (path (Fin.last (q + 1))), fun N hN => ?_⟩
      have hlast : N (Fin.last q) = M (Fin.last q) :=
        hN (Fin.last q) (Fin.castSucc_lt_last a').ne'
      have hprev := hLR (N ∘ Fin.castSucc) (fun b hb => hN b.castSucc (by
        intro h; exact hb (Fin.castSucc_inj.mp h)))
      simp only [pathProd]
      rw [hprev, hlast]
      have hc : (path ∘ Fin.castSucc) a'.castSucc = path a'.castSucc.castSucc := rfl
      have hs : (path ∘ Fin.castSucc) a'.succ = path a'.castSucc.succ := by
        change path a'.succ.castSucc = path a'.castSucc.succ
        rw [Fin.succ_castSucc]
      rw [hc, hs]
      simp only [Function.comp_apply, Matrix.mul_assoc]

private theorem pigeonhole_monotone_fin {m q : ℕ} (path : Fin (q + 1) → Fin m)
    (hMono : ∀ a : Fin q, path a.castSucc ≤ path a.succ)
    (S : Finset (Fin q)) (hS : S.card = m) :
    ∃ a ∈ S, path a.castSucc = path a.succ := by
  by_contra hAll
  push Not at hAll
  have hStrict : ∀ a ∈ S, (path a.castSucc).val + 1 ≤ (path a.succ).val := fun a ha =>
    Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne (hMono a) (hAll a ha)))
  have hsum_le : S.card ≤ ∑ a : Fin q, ((path a.succ).val - (path a.castSucc).val) := by
    calc
      S.card = ∑ _a ∈ S, 1 := by simp
      _ ≤ ∑ a ∈ S, ((path a.succ).val - (path a.castSucc).val) :=
        Finset.sum_le_sum fun a ha => by have := hStrict a ha; omega
      _ ≤ ∑ a : Fin q, ((path a.succ).val - (path a.castSucc).val) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have htelesc : (∑ a : Fin q, ((path a.succ).val - (path a.castSucc).val)) =
      (path (Fin.last q)).val - (path 0).val := by
    clear S hS hAll hStrict hsum_le
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (path ∘ Fin.castSucc) (fun a => by
        change path a.castSucc.castSucc ≤ path a.succ.castSucc
        rw [← Fin.succ_castSucc]
        exact hMono a.castSucc)
      have h0 : (path 0).val ≤ (path (Fin.last q).castSucc).val := by
        have hle : ∀ i : Fin (q + 2), (path 0).val ≤ (path i).val := by
          intro i
          induction i using Fin.induction with
          | zero => exact le_rfl
          | succ j ihj => exact le_trans ihj (Fin.le_def.mp (hMono j))
        exact hle (Fin.last q).castSucc
      have hlast : (path (Fin.last q).castSucc).val ≤ (path (Fin.last (q + 1))).val := by
        have h := Fin.le_def.mp (hMono (Fin.last q))
        rwa [Fin.succ_last] at h
      have hsum_eq :
          (∑ i : Fin q, ((path i.castSucc.succ).val - (path i.castSucc.castSucc).val)) =
            (path (Fin.last q).castSucc).val - (path 0).val := by
        have hcongr :
            (∑ i : Fin q, ((path i.castSucc.succ).val - (path i.castSucc.castSucc).val)) =
              ∑ i : Fin q, (((path ∘ Fin.castSucc) i.succ).val -
                ((path ∘ Fin.castSucc) i.castSucc).val) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change (path i.castSucc.succ).val - (path i.castSucc.castSucc).val =
            (path i.succ.castSucc).val - (path i.castSucc.castSucc).val
          rw [Fin.succ_castSucc]
        rw [hcongr, hprev]
        rfl
      have hfl : path (Fin.last q).succ = path (Fin.last (q + 1)) := by
        rw [Fin.succ_last]
      rw [hsum_eq, hfl]
      omega
  rw [hS, htelesc] at hsum_le
  have hm_lt : (path (Fin.last q)).val < m := (path (Fin.last q)).isLt
  omega

private theorem blockCfg_evalWord_prod {R q : ℕ} (T : MPSTensor d k)
    (σ : Cfg d (q * R)) :
    Kraus.evalWord T (List.ofFn σ) =
      (List.ofFn fun a : Fin q =>
        Kraus.evalWord T (List.ofFn fun u : Fin R =>
          σ (ManyBody.chainWindow (a.val * R) (by nlinarith only [a.isLt]) u))).prod := by
  induction q with
  | zero =>
    simp [Kraus.evalWord_nil]
  | succ q ih =>
    have hsplit : List.ofFn σ =
        List.ofFn (fun i : Fin (q * R) => σ ⟨i.val, by nlinarith [i.isLt]⟩) ++
        List.ofFn (fun u : Fin R =>
          σ (ManyBody.chainWindow (q * R) (by linarith) u)) := by
      apply List.ext_getElem
      · simp [Nat.succ_mul]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        split_ifs with hlt
        · rfl
        · congr 1
          apply Fin.ext
          simp only [ManyBody.val_chainWindow]
          omega
    rw [hsplit, Kraus.evalWord_append, ih, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_singleton]
    rfl

/-- Rescaling by a nonzero scalar and gauging preserves open-boundary ground
spaces at every length. -/
theorem groundSpace_eq_of_gaugeEquiv_smul {D : ℕ} {A B : MPSTensor d D}
    {ζ : ℂ} (hζ : ζ ≠ 0) (hG : GaugeEquiv (fun s => ζ • A s) B) (N : ℕ) :
    groundSpace A N = groundSpace B N := by
  obtain ⟨X, hX⟩ := hG
  have hinv : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
      (X : Matrix (Fin D) (Fin D) ℂ) = 1 := Units.inv_mul X
  have hinvR : (X : Matrix (Fin D) (Fin D) ℂ) *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) = 1 := Units.mul_inv X
  have hEval (w : List (Fin d)) :
      Kraus.evalWord B w = ζ ^ w.length •
        ((X : Matrix (Fin D) (Fin D) ℂ) * Kraus.evalWord A w *
          ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
    induction w with
    | nil =>
      simp only [List.length_nil, pow_zero, one_smul, Kraus.evalWord_nil, Matrix.mul_one, hinvR]
    | cons s ws ih =>
      simp only [Kraus.evalWord_cons, List.length_cons, pow_succ', ih, hX s,
        smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
      rw [mul_comm (ζ ^ ws.length) ζ]
      congr 2
      rw [← Matrix.mul_assoc ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ),
        hinv, Matrix.one_mul]
  ext f
  constructor
  · rintro ⟨Z, rfl⟩
    refine ⟨(ζ ^ N)⁻¹ • ((X : Matrix (Fin D) (Fin D) ℂ) * Z *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)), ?_⟩
    funext σ
    simp only [groundSpaceMap_apply, hEval, List.length_ofFn, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul]
    have htr : Matrix.trace (((X : Matrix (Fin D) (Fin D) ℂ) *
        Kraus.evalWord A (List.ofFn σ) *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) *
        ((X : Matrix (Fin D) (Fin D) ℂ) * Z *
          ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) =
        Matrix.trace (Kraus.evalWord A (List.ofFn σ) * Z) := by
      calc
        _ = Matrix.trace (((X : Matrix (Fin D) (Fin D) ℂ) *
              (Kraus.evalWord A (List.ofFn σ) * Z)) *
              ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
              (X : Matrix (Fin D) (Fin D) ℂ), hinv, Matrix.one_mul]
        _ = Matrix.trace (Kraus.evalWord A (List.ofFn σ) * Z) := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [htr, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hζ), one_mul]
  · rintro ⟨Z, rfl⟩
    refine ⟨ζ ^ N • (((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * Z *
      (X : Matrix (Fin D) (Fin D) ℂ)), ?_⟩
    funext σ
    simp only [groundSpaceMap_apply, hEval, List.length_ofFn, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ (X : Matrix (Fin D) (Fin D) ℂ)]
    simp only [Matrix.mul_assoc]

private theorem evalWord_zero_eq_zero {D : ℕ} (B : MPSTensor d D) (hB : ∀ s, B s = 0)
    (w : List (Fin d)) (hw : w ≠ []) :
    Kraus.evalWord B w = 0 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons s ws => simp [Kraus.evalWord_cons, hB s]

/-- Lattice translation shifts the anchor of a consecutive interval observable
without changing its coordinate matrix. -/
theorem quasiLocalTranslation_quasiLocalIntervalObservable_eq [NeZero d]
    (a b : ℤ) (N : ℕ) (X : Matrix (Cfg d N) (Cfg d N) ℂ) :
    quasiLocalTranslation ℤ (Fin d) b (quasiLocalIntervalObservable (Fin d) a N X) =
      quasiLocalIntervalObservable (Fin d) (a + b) N X := by
  change quasiLocalTranslation ℤ (Fin d) b
    (quasiLocalObservable (Fin d) (finiteChainRegion a N)
      ((intervalCoordinates (Fin d) a N).symm X)) = _
  rw [quasiLocalTranslation_intervalCoordinates, StarAlgEquiv.apply_symm_apply]
  rfl

private theorem inner_toEuclideanLin_conjTranspose_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (x : EuclideanSpace ℂ α) :
    inner ℂ (Matrix.toEuclideanLin (Aᴴ * B) x) x =
      inner ℂ (Matrix.toEuclideanLin B x) (Matrix.toEuclideanLin A x) := by
  have h1 : Matrix.toEuclideanLin (Aᴴ * B) x =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A)
        (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) B x) := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      ← map_star (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ)), Matrix.star_eq_conjTranspose,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ))]
    rfl
  rw [h1, ContinuousLinearMap.adjoint_inner_left]
  rfl

private theorem block_window_le {q R : ℕ} (i : Fin q) : i.val * R + R ≤ q * R := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right R i.isLt

private theorem commute_placeAlong_chainWindow_blocks {R q : ℕ}
    (h : Matrix (Cfg d R) (Cfg d R) ℂ) (i j : Fin q) :
    Commute
      (ManyBody.placeAlong (X := fun _ => Fin d)
        (ManyBody.chainWindow (i.val * R) (block_window_le i)) h)
      (ManyBody.placeAlong (X := fun _ => Fin d)
        (ManyBody.chainWindow (j.val * R) (block_window_le j)) h) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · refine ManyBody.commute_placeAlong_of_disjoint (X := fun _ => Fin d) _
      (Finset.disjoint_left.mpr fun x hx1 hx2 => ?_) _ _
    rw [Finset.mem_map] at hx1 hx2
    obtain ⟨u, _, rfl⟩ := hx1
    obtain ⟨w, _, hw⟩ := hx2
    have hval := congrArg Fin.val hw
    simp only [ManyBody.val_chainWindow] at hval
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i.val + 1) * R ≤ j.val * R := Nat.mul_le_mul_right R hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (j.val + 1) * R ≤ i.val * R := Nat.mul_le_mul_right R hgt
      rw [Nat.add_mul, one_mul] at this
      omega

private theorem pigeonhole_block_kill {m q R : ℕ} (hR : 0 < R) {dim : Fin m → ℕ}
    (T : MPSTensor d k) (V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ)
    (B : ∀ j, MPSTensor d (dim j))
    (hiso : ∀ j, (V j)ᴴ * V j = 1) (hcompl : (∑ j, V j * (V j)ᴴ) = 1)
    (horth : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0)
    (hBdiag : ∀ j s, B j s = (V j)ᴴ * T s * V j)
    (hut : ∀ i j, j < i → ∀ s, (V i)ᴴ * T s * V j = 0)
    (h : Matrix (Cfg d R) (Cfg d R) ℂ)
    (hKillDiag : ∀ u : Fin m, (∃ s, B u s ≠ 0) →
      ∀ f : Cfg d R → ℂ, f ∈ groundSpace (B u) R → h *ᵥ f = 0)
    (v : EuclideanSpace ℂ (Cfg d (q * R)))
    (hv : v ∈ ((groundSpace T (q * R)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap))
    (l : List (Fin q)) (hl : l.Nodup) (hlen : l.length = m) :
    let Pblk : Fin q → Matrix (Cfg d (q * R)) (Cfg d (q * R)) ℂ := fun i =>
      ManyBody.placeAlong (X := fun _ => Fin d)
        (ManyBody.chainWindow (i.val * R) (block_window_le i)) h
    Matrix.toEuclideanLin (l.map Pblk).prod v = 0 := by
  intro Pblk
  have hPcomm (i j : Fin q) : Commute (Pblk i) (Pblk j) :=
    commute_placeAlong_chainWindow_blocks h i j
  let Pmat : Fin m → Matrix (Fin k) (Fin k) ℂ := fun j => V j * (V j)ᴴ
  have hPmatIdem (j : Fin m) : Pmat j * Pmat j = Pmat j := by
    calc
      V j * (V j)ᴴ * (V j * (V j)ᴴ)
          = V j * ((V j)ᴴ * V j) * (V j)ᴴ := by simp only [Matrix.mul_assoc]
      _ = V j * (V j)ᴴ := by rw [hiso j, Matrix.mul_one]
  obtain ⟨Z, hZ⟩ := (mem_map_groundSpace_iff T (q * R) v).mp hv
  change groundSpaceMap T (q * R) Z = v.ofLp at hZ
  have hv_eq : v.ofLp =
      ∑ path : Fin (q + 1) → Fin m, fun σ : Cfg d (q * R) =>
        Matrix.trace (pathProd Pmat (fun i : Fin q =>
          Kraus.evalWord T (List.ofFn fun u : Fin R =>
            σ (ManyBody.chainWindow (i.val * R) (block_window_le i) u))) path * Z) := by
    funext σ
    have hσ := congrFun hZ σ
    rw [← hσ, groundSpaceMap_apply, blockCfg_evalWord_prod, ← sum_pathProd Pmat hcompl,
      Finset.sum_mul, Matrix.trace_sum, Finset.sum_apply]
  have hvec_eq : Matrix.toEuclideanLin (l.map Pblk).prod v =
      WithLp.toLp 2 ((l.map Pblk).prod *ᵥ v.ofLp) := rfl
  rw [hvec_eq, hv_eq, Matrix.mulVec_sum]
  suffices hsum0 : (∑ path : Fin (q + 1) → Fin m,
      (l.map Pblk).prod *ᵥ fun σ : Cfg d (q * R) =>
        Matrix.trace (pathProd Pmat (fun i : Fin q =>
          Kraus.evalWord T (List.ofFn fun u : Fin R =>
            σ (ManyBody.chainWindow (i.val * R) (block_window_le i) u))) path * Z)) = 0 by
    rw [hsum0]; rfl
  refine Finset.sum_eq_zero fun path _ => ?_
  let ψ : Cfg d (q * R) → ℂ := fun σ =>
    Matrix.trace (pathProd Pmat (fun i : Fin q =>
      Kraus.evalWord T (List.ofFn fun u : Fin R =>
        σ (ManyBody.chainWindow (i.val * R) (block_window_le i) u))) path * Z)
  change (l.map Pblk).prod *ᵥ ψ = 0
  by_cases hMono : ∀ i : Fin q, path i.castSucc ≤ path i.succ
  · obtain ⟨i₀, hi₀S, hi₀eq⟩ := pigeonhole_monotone_fin path hMono l.toFinset
      ((List.toFinset_card_of_nodup hl).trans hlen)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hi₀S)
    have hprod : ((l₁ ++ i₀ :: l₂).map Pblk).prod =
        (l₁.map Pblk).prod * (l₂.map Pblk).prod * Pblk i₀ := by
      have h : Commute (Pblk i₀) (l₂.map Pblk).prod :=
        Commute.list_prod_right _ _ fun X hX ↦ by
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hX
          exact hPcomm i₀ j
      rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons, h.eq, Matrix.mul_assoc]
    rw [hprod, ← Matrix.mulVec_mulVec]
    suffices hPi₀ : Pblk i₀ *ᵥ ψ = 0 by rw [hPi₀, Matrix.mulVec_zero]
    funext σ
    change (ManyBody.placeAlong (X := fun _ => Fin d)
      (ManyBody.chainWindow (i₀.val * R) (block_window_le i₀)) h *ᵥ ψ) σ = 0
    rw [placeAlong_chainWindow_mulVec_apply]
    let Mσ : Fin q → Matrix (Fin k) (Fin k) ℂ := fun i =>
      Kraus.evalWord T (List.ofFn fun u : Fin R =>
        σ (ManyBody.chainWindow (i.val * R) (block_window_le i) u))
    obtain ⟨L, Rmat, hLR⟩ := pathProd_split_at Pmat hPmatIdem Mσ path i₀
    let u := path i₀.castSucc
    have hrestr (ωCfg : Cfg d R) :
        contiguousRestrictₗ (i₀.val * R) R σ ψ ωCfg =
          Matrix.trace (Kraus.evalWord (B u) (List.ofFn ωCfg) *
            ((V u)ᴴ * Rmat * Z * L * V u)) := by
      change ψ (contiguousCfg (i₀.val * R) R ωCfg σ) = _
      have hN := hLR (fun i =>
        Kraus.evalWord T (List.ofFn fun v : Fin R =>
          contiguousCfg (i₀.val * R) R ωCfg σ
            (ManyBody.chainWindow (i.val * R) (block_window_le i) v)))
        (fun b hb => by
          congr 1
          apply List.ext_getElem
          · simp
          · intro x hx1 hx2
            simp only [List.getElem_ofFn]
            unfold contiguousCfg
            rw [dite_eq_right]
            rintro ⟨h1, h2⟩
            simp only [ManyBody.val_chainWindow] at h1 h2
            rcases lt_or_gt_of_ne hb with hlt | hgt
            · have : b.val + 1 ≤ i₀.val := hlt
              have hxR : x < R := by simpa using hx1
              have := Nat.mul_le_mul_right R this
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            · have : i₀.val + 1 ≤ b.val := hgt
              have := Nat.mul_le_mul_right R this
              rw [Nat.add_mul, Nat.one_mul] at this
              omega)
      have hi₀_cfg : (fun v : Fin R =>
          contiguousCfg (i₀.val * R) R ωCfg σ
            (ManyBody.chainWindow (i₀.val * R) (block_window_le i₀) v)) = ωCfg := by
        funext v
        unfold contiguousCfg
        rw [dite_eq_left (by simp only [ManyBody.val_chainWindow]; omega)]
        congr 1
        apply Fin.ext
        simp only [ManyBody.val_chainWindow]
        omega
      change Matrix.trace (pathProd Pmat _ path * Z) = _
      rw [hN, hi₀_cfg, ← hi₀eq]
      have hmid : Pmat u * Kraus.evalWord T (List.ofFn ωCfg) * Pmat u =
          V u * Kraus.evalWord (B u) (List.ofFn ωCfg) * (V u)ᴴ := by
        dsimp only [Pmat]
        calc
          V u * (V u)ᴴ * Kraus.evalWord T (List.ofFn ωCfg) * (V u * (V u)ᴴ)
              = V u * ((V u)ᴴ * Kraus.evalWord T (List.ofFn ωCfg) * V u) * (V u)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = V u * Kraus.evalWord (B u) (List.ofFn ωCfg) * (V u)ᴴ := by
                rw [(upperTriangular_evalWord T V B hiso hcompl horth hBdiag hut _).2 u]
      rw [hmid]
      calc
        Matrix.trace (L * (V u * Kraus.evalWord (B u) (List.ofFn ωCfg) * (V u)ᴴ) * Rmat * Z)
            = Matrix.trace ((L * V u) *
                (Kraus.evalWord (B u) (List.ofFn ωCfg) * ((V u)ᴴ * Rmat * Z))) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Kraus.evalWord (B u) (List.ofFn ωCfg) *
              ((V u)ᴴ * Rmat * Z * L * V u)) := by
              rw [Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
    have hKillVec : h *ᵥ contiguousRestrictₗ (i₀.val * R) R σ ψ = 0 := by
      by_cases hnz : ∃ s, B u s ≠ 0
      · refine hKillDiag u hnz _ ⟨(V u)ᴴ * Rmat * Z * L * V u, ?_⟩
        funext ωCfg
        exact (hrestr ωCfg).symm
      · push Not at hnz
        have hzero_f : contiguousRestrictₗ (i₀.val * R) R σ ψ = 0 := by
          funext ωCfg
          rw [hrestr, evalWord_zero_eq_zero (B u) hnz]
          · simp
          · intro hnil
            have := congrArg List.length hnil
            simp at this
            omega
        rw [hzero_f, Matrix.mulVec_zero]
    rw [hKillVec]
    rfl
  · push Not at hMono
    obtain ⟨i₀, hi₀lt⟩ := hMono
    have hψ0 : ψ = 0 := by
      funext σ
      dsimp only [ψ]
      let Mσ : Fin q → Matrix (Fin k) (Fin k) ℂ := fun i =>
        Kraus.evalWord T (List.ofFn fun u : Fin R =>
          σ (ManyBody.chainWindow (i.val * R) (block_window_le i) u))
      obtain ⟨L, Rmat, hLR⟩ := pathProd_split_at Pmat hPmatIdem Mσ path i₀
      rw [hLR Mσ (fun _ _ => rfl)]
      have hmid0 : Pmat (path i₀.castSucc) * Mσ i₀ * Pmat (path i₀.succ) = 0 := by
        dsimp only [Pmat]
        calc
          V (path i₀.castSucc) * (V (path i₀.castSucc))ᴴ * Mσ i₀ *
              (V (path i₀.succ) * (V (path i₀.succ))ᴴ)
              = V (path i₀.castSucc) *
                  ((V (path i₀.castSucc))ᴴ * Mσ i₀ * V (path i₀.succ)) *
                  (V (path i₀.succ))ᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by
              rw [(upperTriangular_evalWord T V B hiso hcompl horth hBdiag hut _).1
                (path i₀.castSucc) (path i₀.succ) hi₀lt, Matrix.mul_zero, Matrix.zero_mul]
      rw [hmid0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
      rfl
    rw [hψ0, Matrix.mulVec_zero]

/-- Let `P i` be commuting projections such that every product of `m` of them annihilates the
ground space of `T` on `N` sites, with projection `Q`; then `Q (∑ i, P i) Q ≤ m Q`. -/
private theorem posSemidef_smul_sub_compression_sum_of_kill {m q N : ℕ} (T : MPSTensor d k)
    (Pblk : Fin q → Matrix (Cfg d N) (Cfg d N) ℂ) (hPproj : ∀ i, IsStarProjection (Pblk i))
    (hPcomm : ∀ i j, Commute (Pblk i) (Pblk j))
    (hKill : ∀ v ∈ (groundSpace T N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap,
      ∀ l : List (Fin q), l.Nodup → l.length = m →
        Matrix.toEuclideanLin (l.map Pblk).prod v = 0) :
    ((m : ℂ) • groundSpaceProjectionMatrix T N -
      groundSpaceProjectionMatrix T N * (∑ i : Fin q, Pblk i) *
        groundSpaceProjectionMatrix T N).PosSemidef := by
  let Q := groundSpaceProjectionMatrix T N
  have hQproj : IsStarProjection Q := isStarProjection_groundSpaceProjectionMatrix T N
  change ((m : ℂ) • Q - Q * (∑ i : Fin q, Pblk i) * Q).PosSemidef
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  have hQHerm : Qᴴ = Q := by
    simpa [Matrix.star_eq_conjTranspose] using hQproj.isSelfAdjoint.star_eq
  refine ⟨?_, fun x => ?_⟩
  · apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    have hSHerm : (∑ i : Fin q, Pblk i)ᴴ = ∑ i : Fin q, Pblk i := by
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [Matrix.star_eq_conjTranspose] using (hPproj i).isSelfAdjoint.star_eq
    change ((m : ℂ) • Q - Q * (∑ i : Fin q, Pblk i) * Q)ᴴ = _
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hQHerm, hSHerm, Complex.star_def,
      Complex.conj_natCast, Matrix.mul_assoc]
  · let v := Matrix.toEuclideanLin Q x
    have hvMem : v ∈ ((groundSpace T N).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
      change Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ) Q x ∈ _
      simp only [Q, groundSpaceProjectionMatrix, StarAlgEquiv.apply_symm_apply]
      exact Submodule.starProjection_apply_mem _ x
    have hinner1 : inner ℂ (Matrix.toEuclideanLin Q x) x = (‖v‖ ^ 2 : ℂ) := by
      have hidem : Q = Qᴴ * Q := by rw [hQHerm, hQproj.isIdempotentElem.eq]
      conv_lhs => rw [hidem]
      rw [inner_toEuclideanLin_conjTranspose_mul_left, inner_self_eq_norm_sq_to_K]
      rfl
    have hinner2 : inner ℂ (Matrix.toEuclideanLin (Q * (∑ i : Fin q, Pblk i) * Q) x) x =
        inner ℂ (Matrix.toEuclideanLin (∑ i : Fin q, Pblk i) v) v := by
      conv_lhs => rw [show Q * (∑ i : Fin q, Pblk i) * Q =
        Qᴴ * ((∑ i : Fin q, Pblk i) * Q) by rw [hQHerm, Matrix.mul_assoc]]
      rw [inner_toEuclideanLin_conjTranspose_mul_left]
      change inner ℂ (Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ)
        ((∑ i : Fin q, Pblk i) * Q) x) v = _
      rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rfl
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_left, inner_smul_left, hinner1, hinner2]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.mul_re, Complex.conj_natCast,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hsq_re : ((‖v‖ ^ 2 : ℂ)).re = ‖v‖ ^ 2 := by norm_cast
    rw [hsq_re]
    let F := Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ)
    have hbound := norm_sum_starProjection_apply_le (P := fun i ↦ F (Pblk i))
      (fun i ↦ (hPproj i).map F) (fun i j ↦ (hPcomm i j).map F) m Finset.univ v
      fun l hl _ hlen ↦ by
        have h := hKill v hvMem l hl hlen
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at h
        change F (l.map Pblk).prod v = 0 at h
        rwa [map_list_prod, List.map_map] at h
    have hsum : Matrix.toEuclideanLin (∑ i : Fin q, Pblk i) v = ∑ i, F (Pblk i) v := by
      rw [map_sum, LinearMap.sum_apply]; rfl
    rw [hsum]
    nlinarith [re_inner_le_norm (𝕜 := ℂ) (∑ i, F (Pblk i) v) v, norm_nonneg v,
      show RCLike.re (inner ℂ (∑ i, F (Pblk i) v) v) = (inner ℂ (∑ i, F (Pblk i) v) v).re from rfl]

/-- Main diagonal-support reduction: for any raw tensor
$T : \operatorname{Fin} d \to M_k(\mathbb{C})$ and any translation-invariant quasi-local state
$\omega$ supported in $G_T(n)$ for all $n$, there exists a nonempty finite family of
left-canonical periodic tensors with total bond dimension at most $k$ whose direct sum
$D_{\mathrm{diag}}$ supports $\omega$ on every positive-length finite interval.
Source: FNW92, Lemma 3.5 and Proposition 3.7; Nachtergaele, arXiv:cond-mat/9410110,
Section 3, equations (3.1)--(3.5). -/
theorem exists_periodic_diagonal_support_of_translationInvariant_groundSpace_support
    [NeZero d] (T : MPSTensor d k) (ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ)
    (hω : ω ∈ quasiLocalStateSpace (Fin d))
    (hTrans : ∀ (b : ℤ) (X : QuasiLocalAlgebra (Fin d)),
      ω (quasiLocalTranslation ℤ (Fin d) b X) = ω X)
    (hSupp : ∀ (a : ℤ) (n : ℕ),
      ω (quasiLocalIntervalObservable (Fin d) a n (groundSpaceProjectionMatrix T n)) = 1) :
    ∃ (r : ℕ) (_ : 0 < r) (bdim : Fin r → ℕ), (∀ j, 0 < bdim j) ∧ (∑ j, bdim j) ≤ k ∧
      ∃ (C : ∀ j, MPSTensor d (bdim j)) (per : Fin r → ℕ),
        (∀ j, IsPeriodic (per j) (C j)) ∧
        ∀ (a : ℤ) (R : ℕ), 0 < R →
          ω (quasiLocalIntervalObservable (Fin d) a R
            (groundSpaceProjectionMatrix (toTensorFromBlocks (μ := fun _ => 1) C) R)) = 1 := by
  classical
  obtain ⟨m, dim, hdim, hsum_dim, V, B, hiso, hcompl, horth, hBdiag, hut, hirr⟩ :=
    exists_upperTriangular_irreducible_decomp T
  let nz := {j : Fin m // ∃ s, B j s ≠ 0}
  let r := Fintype.card nz
  let e : Fin r ≃ nz := (Fintype.equivFin nz).symm
  let bdim : Fin r → ℕ := fun j => dim (e j).val
  have hbdimPos : ∀ j, 0 < bdim j := fun j => hdim (e j).val
  let : ∀ j, NeZero (bdim j) := fun j => ⟨Nat.ne_of_gt (hbdimPos j)⟩
  have hbdimSum : (∑ j, bdim j) ≤ k := by
    rw [← hsum_dim]
    calc
      (∑ j : Fin r, dim (e j).val) = ∑ x : nz, dim x.val :=
        Fintype.sum_equiv e (fun j => dim (e j).val) (fun x => dim x.val) (fun _ => rfl)
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∃ s, B j s ≠ 0), dim j := by
        symm
        exact Finset.sum_subtype (Finset.univ.filter (fun j : Fin m => ∃ s, B j s ≠ 0))
          (fun _ => by simp) (fun j => dim j)
      _ ≤ ∑ j : Fin m, dim j :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  choose C ζ per hζ hGauge _hmpv hPer using fun j : Fin r =>
    exists_leftCanonical_periodic_scale_of_irreducible (D := bdim j) (hirr (e j).val) (e j).property
  let Ddiag := toTensorFromBlocks (μ := fun _ => 1) C
  have hGS_le (j : Fin r) (R : ℕ) : groundSpace (B (e j).val) R ≤ groundSpace Ddiag R := by
    rw [groundSpace_eq_of_gaugeEquiv_smul (hζ j) (hGauge j) R]
    intro f hf
    have hmap := map_groundSpace_block_le_toTensorFromBlocks (fun _ => 1) C
      (fun _ => one_ne_zero) j R ((mem_map_groundSpace_iff (C j) R (WithLp.toLp 2 f)).mpr hf)
    exact (mem_map_groundSpace_iff Ddiag R (WithLp.toLp 2 f)).mp hmap
  have hSuppDiag : ∀ (a : ℤ) (R : ℕ), 0 < R →
      ω (quasiLocalIntervalObservable (Fin d) a R (groundSpaceProjectionMatrix Ddiag R)) = 1 := by
    intro a R hR
    let h : Matrix (Cfg d R) (Cfg d R) ℂ := 1 - groundSpaceProjectionMatrix Ddiag R
    have hhProj : IsStarProjection h :=
      (isStarProjection_groundSpaceProjectionMatrix Ddiag R).one_sub
    have hKer : ∀ f : Cfg d R → ℂ, f ∈ groundSpace Ddiag R → h *ᵥ f = 0 := by
      intro f hf
      have hfmap : WithLp.toLp 2 f ∈ ((groundSpace Ddiag R).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) :=
        (mem_map_groundSpace_iff Ddiag R (WithLp.toLp 2 f)).mpr hf
      have hv : Matrix.toEuclideanCLM (n := Cfg d R) (𝕜 := ℂ) h (WithLp.toLp 2 f) = 0 := by
        rw [map_sub, map_one]
        simp only [groundSpaceProjectionMatrix, StarAlgEquiv.apply_symm_apply,
          sub_apply, one_apply_eq_self,
          Submodule.starProjection_eq_self_iff.mpr hfmap, sub_self]
      have hvec : WithLp.toLp 2 (h *ᵥ f) = 0 := by
        simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toLpLin_apply] using hv
      exact congrArg WithLp.ofLp hvec
    have hKillDiag : ∀ u : Fin m, (∃ s, B u s ≠ 0) →
        ∀ f : Cfg d R → ℂ, f ∈ groundSpace (B u) R → h *ᵥ f = 0 := by
      intro u hnz f hf
      have hGS_u : groundSpace (B u) R ≤ groundSpace Ddiag R := by
        have h1 := hGS_le (e.symm ⟨u, hnz⟩) R
        have heq : e (e.symm ⟨u, hnz⟩) = ⟨u, hnz⟩ := e.apply_symm_apply ⟨u, hnz⟩
        rw [heq] at h1
        exact h1
      exact hKer f (hGS_u hf)
    have hBound (q : ℕ) :
        (q : ℝ) * (ω (quasiLocalIntervalObservable (Fin d) a R h)).re ≤ (m : ℝ) := by
      let Pblk : Fin q → Matrix (Cfg d (q * R)) (Cfg d (q * R)) ℂ := fun i =>
        ManyBody.placeAlong (X := fun _ => Fin d)
          (ManyBody.chainWindow (i.val * R) (block_window_le i)) h
      have hPproj (i : Fin q) : IsStarProjection (Pblk i) := by
        rw [isStarProjection_iff']
        constructor
        · change Pblk i * Pblk i = Pblk i
          rw [← ManyBody.placeAlong_mul, hhProj.isIdempotentElem.eq]
        · rw [Matrix.star_eq_conjTranspose, ← ManyBody.placeAlong_conjTranspose,
            ← Matrix.star_eq_conjTranspose, hhProj.isSelfAdjoint.star_eq]
      have hPcomm (i j : Fin q) : Commute (Pblk i) (Pblk j) :=
        commute_placeAlong_chainWindow_blocks h i j
      let Q := groundSpaceProjectionMatrix T (q * R)
      have hQproj : IsStarProjection Q := isStarProjection_groundSpaceProjectionMatrix T (q * R)
      have hPos : ((m : ℂ) • Q - Q * (∑ i : Fin q, Pblk i) * Q).PosSemidef :=
        posSemidef_smul_sub_compression_sum_of_kill T Pblk hPproj hPcomm
          (pigeonhole_block_kill hR T V B hiso hcompl horth hBdiag hut h hKillDiag)
      let f := intervalStateFunctional ω hω.2.2 a (q * R)
      have hfQ : f Q = f 1 := by
        change ω (quasiLocalIntervalObservable (Fin d) a (q * R) Q) =
          ω (quasiLocalIntervalObservable (Fin d) a (q * R) 1)
        rw [hSupp a (q * R), map_one, hω.2.1]
      have hfComp : f (Q * (∑ i : Fin q, Pblk i) * Q) = f (∑ i : Fin q, Pblk i) :=
        f.apply_projection_compression_eq Q (∑ i : Fin q, Pblk i)
          hQproj.isSelfAdjoint.star_eq hQproj.isIdempotentElem hfQ
      have hNonneg : 0 ≤ f ((m : ℂ) • Q - Q * (∑ i : Fin q, Pblk i) * Q) :=
        f.map_nonneg hPos.nonneg
      rw [map_sub, map_smul, hfComp, show f Q = 1 from hSupp a (q * R), smul_eq_mul,
        mul_one] at hNonneg
      have hEvalSum : f (∑ i : Fin q, Pblk i) =
          (q : ℂ) * ω (quasiLocalIntervalObservable (Fin d) a R h) := by
        change ω (quasiLocalIntervalObservable (Fin d) a (q * R) (∑ i : Fin q, Pblk i)) = _
        rw [map_sum, map_sum ω]
        have hterm (i : Fin q) :
            ω (quasiLocalIntervalObservable (Fin d) a (q * R) (Pblk i)) =
              ω (quasiLocalIntervalObservable (Fin d) a R h) := by
          dsimp only [Pblk]
          rw [quasiLocalIntervalObservable_placeAlong_chainWindow,
            ← quasiLocalTranslation_quasiLocalIntervalObservable_eq a ((i.val * R : ℕ) : ℤ) R h,
            hTrans]
        simp_rw [hterm]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hEvalSum] at hNonneg
      have hre := (Complex.le_def.mp hNonneg).1
      simp only [Complex.zero_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
        Complex.natCast_im, zero_mul, sub_zero] at hre
      linarith
    have hhNonneg : 0 ≤ ω (quasiLocalIntervalObservable (Fin d) a R h) :=
      (intervalStateFunctional ω hω.2.2 a R).map_nonneg hhProj.nonneg
    have hhReNonneg : 0 ≤ (ω (quasiLocalIntervalObservable (Fin d) a R h)).re :=
      (Complex.le_def.mp hhNonneg).1
    have hhImZero : (ω (quasiLocalIntervalObservable (Fin d) a R h)).im = 0 :=
      (Complex.le_def.mp hhNonneg).2.symm
    have hhReZero : (ω (quasiLocalIntervalObservable (Fin d) a R h)).re = 0 := by
      by_contra hne
      have hpos : 0 < (ω (quasiLocalIntervalObservable (Fin d) a R h)).re :=
        lt_of_le_of_ne hhReNonneg (Ne.symm hne)
      obtain ⟨q, hq⟩ :=
        exists_nat_gt ((m : ℝ) / (ω (quasiLocalIntervalObservable (Fin d) a R h)).re)
      have hmul : (m : ℝ) < (q : ℝ) * (ω (quasiLocalIntervalObservable (Fin d) a R h)).re :=
        (div_lt_iff₀ hpos).mp hq
      linarith [hBound q]
    have hhZero : ω (quasiLocalIntervalObservable (Fin d) a R h) = 0 :=
      Complex.ext hhReZero hhImZero
    have hSub : ω (quasiLocalIntervalObservable (Fin d) a R h) =
        1 - ω (quasiLocalIntervalObservable (Fin d) a R (groundSpaceProjectionMatrix Ddiag R)) := by
      dsimp only [h]
      rw [map_sub, map_sub ω, map_one, hω.2.1]
    exact (sub_eq_zero.mp (hSub.symm.trans hhZero)).symm
  have hrPos : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_not_pos hr0
    have hGS0 : groundSpace Ddiag 1 = ⊥ := by
      rw [eq_bot_iff]
      intro f ⟨Z, hZ⟩
      rw [Submodule.mem_bot]
      funext σ
      rw [← hZ, groundSpaceMap_apply]
      have hD0 : (∑ j : Fin r, bdim j) = 0 := by simp [hr_eq]
      have hZ0 : Z = 0 := by
        ext a b
        exact False.elim (Nat.not_lt_zero a.val (hD0 ▸ a.isLt))
      simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, Kraus.evalWord_cons,
        Kraus.evalWord_nil, mul_one, hZ0, mul_zero, Matrix.trace_zero, Pi.zero_apply]
    have hP0 : groundSpaceProjectionMatrix Ddiag 1 = 0 := by
      have hmap : ((groundSpace Ddiag 1).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) = ⊥ := by
        rw [hGS0, Submodule.map_bot]
      apply (Matrix.toEuclideanCLM (n := Cfg d 1) (𝕜 := ℂ)).injective
      change Matrix.toEuclideanCLM (n := Cfg d 1) (𝕜 := ℂ) (groundSpaceProjectionMatrix Ddiag 1) =
        Matrix.toEuclideanCLM (n := Cfg d 1) (𝕜 := ℂ) 0
      rw [groundSpaceProjectionMatrix, StarAlgEquiv.apply_symm_apply, map_zero]
      refine ContinuousLinearMap.ext fun x => ?_
      exact (Submodule.mem_bot ℂ).mp (hmap ▸ Submodule.starProjection_apply_mem
        ((groundSpace Ddiag 1).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) x)
    have h1 := hSuppDiag 0 1 Nat.one_pos
    rw [hP0, map_zero, map_zero ω] at h1
    exact zero_ne_one h1
  exact ⟨r, hrPos, bdim, hbdimPos, hbdimSum, C, per, hPer, hSuppDiag⟩

end MPSTensor
