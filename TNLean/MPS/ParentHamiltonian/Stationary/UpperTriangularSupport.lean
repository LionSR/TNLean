/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.PrimitiveQuasiLocalUniqueness
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.QCA.QuasiLocal.QuasiLocalTranslation
import TNLean.MPS.ParentHamiltonian.Stationary.UpperTriangularDecomp
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.QCA.QuasiLocal.IntervalTranslation
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality
import QICLean.Analysis.Order.PosSemidefCommute

/-!
# Diagonal periodic support of translation-invariant GVBS boundary states

For an arbitrary finite tensor $T : \operatorname{Fin} d \to M_k(\mathbb{C})$,
block-upper-triangular decomposition yields irreducible diagonal blocks whose
nonzero members normalize to left-canonical periodic tensors. If a
translation-invariant quasi-local state $\omega$ is supported in the
open-boundary spaces $G_T(n)$ for every $n$, then $\omega$ is supported in the
direct sum of the normalized nonzero diagonal blocks on every positive-length
finite interval. The complement projection of that direct sum turns the word on
an interval into a strictly block-upper-triangular matrix, so the product of its
placements on as many disjoint intervals as there are blocks vanishes on
$G_T(n)$, which bounds the sum of all disjoint placements in the state $\omega$.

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

/-- `X` **raises** the flag of the block isometries `V` by `n`: its corner from the block `j` to
the block `i` vanishes unless `i + n ≤ j`. Block-upper-triangular matrices raise it by `0`, and
strictly block-upper-triangular ones by `1`. -/
private def Raises {m : ℕ} {dim : Fin m → ℕ} (V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ) (n : ℕ)
    (X : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∀ i j : Fin m, j.val < i.val + n → (V i)ᴴ * X * V j = 0

private theorem Raises.mul {m a b : ℕ} {dim : Fin m → ℕ}
    {V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ} (hcompl : (∑ j, V j * (V j)ᴴ) = 1)
    {X Y : Matrix (Fin k) (Fin k) ℂ} (hX : Raises V a X) (hY : Raises V b Y) :
    Raises V (a + b) (X * Y) := fun i j hij ↦ by
  calc (V i)ᴴ * (X * Y) * V j = (V i)ᴴ * X * (∑ u, V u * (V u)ᴴ) * Y * V j := by
        rw [hcompl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ∑ u, (V i)ᴴ * X * V u * ((V u)ᴴ * Y * V j) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun u _ ↦ by
        by_cases hu : u.val < i.val + a
        · rw [hX i u hu, Matrix.zero_mul]
        · rw [hY u j (by omega), Matrix.mul_zero]

private theorem Raises.prod_ofFn {m q : ℕ} {dim : Fin m → ℕ}
    {V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ} (hcompl : (∑ j, V j * (V j)ᴴ) = 1)
    (horth : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0) {n : Fin q → ℕ}
    {M : Fin q → Matrix (Fin k) (Fin k) ℂ} (hM : ∀ a, Raises V (n a) (M a)) :
    Raises V (∑ a, n a) (List.ofFn M).prod := by
  induction q with
  | zero =>
    intro i j hij
    simpa using horth i j fun h ↦ by simp [h] at hij
  | succ q ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]
    exact (hM 0).mul hcompl (ih fun a ↦ hM a.succ)

/-- A matrix that raises a flag of `m` blocks by `m` is zero. -/
private theorem Raises.eq_zero {m : ℕ} {dim : Fin m → ℕ}
    {V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ} (hcompl : (∑ j, V j * (V j)ᴴ) = 1)
    {X : Matrix (Fin k) (Fin k) ℂ} (hX : Raises V m X) : X = 0 := by
  calc X = (∑ i, V i * (V i)ᴴ) * X * ∑ j, V j * (V j)ᴴ := by
        rw [hcompl, Matrix.one_mul, Matrix.mul_one]
    _ = ∑ i, ∑ j, V i * ((V i)ᴴ * X * V j) * (V j)ᴴ := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hX i j (by omega), Matrix.mul_zero, Matrix.zero_mul]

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
      LinearMap.adjoint (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B x) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec _ _ _).symm
  rw [h1, LinearMap.adjoint_inner_left]

private theorem one_sub_groundSpaceProjectionMatrix_mulVec {D : ℕ} (A : MPSTensor d D) (R : ℕ)
    {f : Cfg d R → ℂ} (hf : f ∈ groundSpace A R) :
    (1 - groundSpaceProjectionMatrix A R) *ᵥ f = 0 := by
  have h := Submodule.starProjection_eq_self_iff.mpr
    ((mem_map_groundSpace_iff A R (WithLp.toLp 2 f)).mpr hf)
  rw [← (Matrix.toEuclideanCLM (n := Cfg d R) (𝕜 := ℂ)).apply_symm_apply
    (Submodule.starProjection _)] at h
  have h' : groundSpaceProjectionMatrix A R *ᵥ f = f := congrArg WithLp.ofLp h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, h', sub_self]

private theorem block_window_le {q R : ℕ} (i : Fin q) : i.val * R + R ≤ q * R := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right R i.isLt

private theorem block_window_ne {q R : ℕ} {i j : Fin q} (hij : i ≠ j) (u w : Fin R) :
    ManyBody.chainWindow (i.val * R) (block_window_le i) u ≠
      ManyBody.chainWindow (j.val * R) (block_window_le j) w := by
  intro h
  have hval := congrArg Fin.val h
  simp only [ManyBody.val_chainWindow] at hval
  rcases lt_or_gt_of_ne hij with hlt | hlt
  all_goals
    have := Nat.mul_le_mul_right R (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
    rw [Nat.succ_mul] at this
    omega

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
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hx2
    exact block_window_ne hij u w hw.symm

/-- The vector on `q` blocks of `R` sites with coefficients
`tr (G₀(σ₀) G₁(σ₁) ⋯ Z)`, where `σᵢ` is the configuration of the block `i`. -/
private def blockVec {q R : ℕ} (Z : Matrix (Fin k) (Fin k) ℂ)
    (G : Fin q → Cfg d R → Matrix (Fin k) (Fin k) ℂ) : Cfg d (q * R) → ℂ := fun σ ↦
  Matrix.trace ((List.ofFn fun i ↦
    G i fun u ↦ σ (ManyBody.chainWindow (i.val * R) (block_window_le i) u)).prod * Z)

/-- An operator on a block acting on a matrix-valued function of the block configuration. -/
private def blockAct {R : ℕ} (h : Matrix (Cfg d R) (Cfg d R) ℂ)
    (g : Cfg d R → Matrix (Fin k) (Fin k) ℂ) : Cfg d R → Matrix (Fin k) (Fin k) ℂ := fun w ↦
  ∑ w', h w w' • g w'

private theorem placeAlong_mulVec_blockVec {q R : ℕ} (h : Matrix (Cfg d R) (Cfg d R) ℂ)
    (Z : Matrix (Fin k) (Fin k) ℂ) (G : Fin q → Cfg d R → Matrix (Fin k) (Fin k) ℂ) (i : Fin q) :
    ManyBody.placeAlong (X := fun _ => Fin d)
        (ManyBody.chainWindow (i.val * R) (block_window_le i)) h *ᵥ blockVec Z G =
      blockVec Z (Function.update G i (blockAct h (G i))) := by
  funext σ
  let M : Fin q → Matrix (Fin k) (Fin k) ℂ := fun j ↦
    G j fun u ↦ σ (ManyBody.chainWindow (j.val * R) (block_window_le j) u)
  let μ := MultilinearMap.mkPiAlgebraFin ℂ q (Matrix (Fin k) (Fin k) ℂ)
  have hcfg (w : Cfg d R) : contiguousRestrictₗ (i.val * R) R σ (blockVec Z G) w =
      Matrix.trace (μ (Function.update M i (G i w)) * Z) := by
    rw [MultilinearMap.mkPiAlgebraFin_apply]
    change Matrix.trace ((List.ofFn _).prod * Z) = _
    congr 4
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      refine congrArg (G j) (funext fun u ↦ (dite_eq_left (by simp)).trans ?_)
      exact congrArg w (Fin.ext (by simp))
    · rw [Function.update_of_ne hj]
      exact congrArg (G j) (funext fun u ↦
        dite_eq_right fun hv ↦ block_window_ne hj.symm ⟨_, Nat.sub_lt_left_of_lt_add hv.1 hv.2⟩ u
          (Fin.ext (Nat.add_sub_cancel' hv.1)))
  have hupd : (fun j ↦ Function.update G i (blockAct h (G i)) j fun u ↦
      σ (ManyBody.chainWindow (j.val * R) (block_window_le j) u)) =
      Function.update M i (blockAct h (G i) fun u ↦
        σ (ManyBody.chainWindow (i.val * R) (block_window_le i) u)) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne hj, M]
  rw [placeAlong_chainWindow_mulVec_apply, blockVec, hupd, ← MultilinearMap.mkPiAlgebraFin_apply
    (R := ℂ), blockAct, MultilinearMap.map_update_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hcfg, MultilinearMap.map_update_smul, Matrix.smul_mul, Matrix.trace_smul]
  rfl

private theorem prod_placeAlong_mulVec_blockVec {q R : ℕ} (h : Matrix (Cfg d R) (Cfg d R) ℂ)
    (Z : Matrix (Fin k) (Fin k) ℂ) (G : Fin q → Cfg d R → Matrix (Fin k) (Fin k) ℂ)
    {l : List (Fin q)} (hl : l.Nodup) :
    (l.map fun i ↦ ManyBody.placeAlong (X := fun _ => Fin d)
        (ManyBody.chainWindow (i.val * R) (block_window_le i)) h).prod *ᵥ blockVec Z G =
      blockVec Z fun i ↦ if i ∈ l then blockAct h (G i) else G i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih hl, placeAlong_mulVec_blockVec]
    congr 1
    funext i
    rcases eq_or_ne i a with rfl | hi
    · simp [ha]
    · simp [hi]

/-- If `h` annihilates the ground spaces of the diagonal blocks of a block-upper-triangular
tensor with `m` blocks, then the product of its placements on `m` disjoint intervals annihilates
the ground space of the tensor: `h` turns the word on an interval into a strictly
block-upper-triangular matrix, and a product with `m` such factors vanishes. -/
private theorem prod_placeAlong_eq_zero_of_kill_diagonal {m q R : ℕ} {dim : Fin m → ℕ}
    (T : MPSTensor d k) (V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ)
    (B : ∀ j, MPSTensor d (dim j))
    (hiso : ∀ j, (V j)ᴴ * V j = 1) (hcompl : (∑ j, V j * (V j)ᴴ) = 1)
    (horth : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0)
    (hBdiag : ∀ j s, B j s = (V j)ᴴ * T s * V j)
    (hut : ∀ i j, j < i → ∀ s, (V i)ᴴ * T s * V j = 0)
    (h : Matrix (Cfg d R) (Cfg d R) ℂ)
    (hKillDiag : ∀ u : Fin m, ∀ f ∈ groundSpace (B u) R, h *ᵥ f = 0)
    (v : EuclideanSpace ℂ (Cfg d (q * R)))
    (hv : v ∈ ((groundSpace T (q * R)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap))
    (l : List (Fin q)) (hl : l.Nodup) (hlen : l.length = m) :
    Matrix.toEuclideanLin (l.map fun i ↦ ManyBody.placeAlong (X := fun _ => Fin d)
      (ManyBody.chainWindow (i.val * R) (block_window_le i)) h).prod v = 0 := by
  have hword := upperTriangular_evalWord T V B hiso hcompl horth hBdiag hut
  let G : Cfg d R → Matrix (Fin k) (Fin k) ℂ := fun w ↦ Kraus.evalWord T (List.ofFn w)
  have hG (w) : Raises V 0 (G w) := fun i j hij ↦ (hword _).1 i j (Fin.lt_def.mpr (by omega))
  have hhG (w) : Raises V 1 (blockAct h G w) := fun i j hij ↦ by
    have hsum : (V i)ᴴ * blockAct h G w * V j = ∑ w', h w w' • ((V i)ᴴ * G w' * V j) := by
      simp only [blockAct, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum]
    rcases (show j ≤ i from Fin.le_def.mpr (by omega)).lt_or_eq with hji | rfl
    · exact Finset.sum_eq_zero fun w' _ ↦ by rw [(hword _).1 i j hji, smul_zero]
    · ext x y
      have hker := congrFun (hKillDiag j _ ⟨Matrix.single y x 1, rfl⟩) w
      simpa [G, (hword _).2 j, Matrix.sum_apply, Matrix.mulVec, dotProduct,
        Matrix.trace_mul_single] using hker
  obtain ⟨Z, hZ⟩ := (mem_map_groundSpace_iff T (q * R) v).mp hv
  have hvec : v.ofLp = blockVec Z fun _ : Fin q ↦ G := by
    rw [← show groundSpaceMap T (q * R) Z = v.ofLp from hZ]
    funext σ
    rw [groundSpaceMap_apply, blockCfg_evalWord_prod]
    rfl
  refine congrArg (WithLp.toLp 2) (?_ : _ *ᵥ v.ofLp = 0)
  rw [hvec, prod_placeAlong_mulVec_blockVec h Z _ hl]
  funext σ
  have hdeg : ∑ i : Fin q, (if i ∈ l then 1 else 0) = m := by
    rw [← hlen, ← List.toFinset_card_of_nodup hl, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  have hzero := Raises.eq_zero hcompl (hdeg ▸ Raises.prod_ofFn hcompl horth
    (n := fun i ↦ if i ∈ l then 1 else 0)
    (M := fun i ↦ (if i ∈ l then blockAct h G else G) fun u ↦
      σ (ManyBody.chainWindow (i.val * R) (block_window_le i) u)) fun i ↦ by
        split_ifs
        exacts [hhG _, hG _])
  rw [blockVec, hzero, Matrix.zero_mul, Matrix.trace_zero]
  rfl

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
      exact congrArg (inner ℂ · v)
        (congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec _ _ _).symm)
    rw [map_sub, LinearEquiv.map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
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
    rw [← groundSpace_smul_eq _ _ (hζ j) R, show groundSpace (ζ j • B (e j).val) R = _ from
      (hGauge j).groundSpace_eq R]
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
    have hKer : ∀ f : Cfg d R → ℂ, f ∈ groundSpace Ddiag R → h *ᵥ f = 0 :=
      fun _ hf => one_sub_groundSpaceProjectionMatrix_mulVec Ddiag R hf
    have hKillDiag (u : Fin m) : ∀ f ∈ groundSpace (B u) R, h *ᵥ f = 0 := by
      intro f hf
      by_cases hnz : ∃ s, B u s ≠ 0
      · have h1 := hGS_le (e.symm ⟨u, hnz⟩) R
        rw [e.apply_symm_apply] at h1
        exact hKer f (h1 hf)
      · obtain ⟨Z, rfl⟩ := hf
        push Not at hnz
        obtain ⟨R, rfl⟩ := Nat.exists_eq_add_one.mpr hR
        rw [show groundSpaceMap (B u) (R + 1) Z = 0 by
          funext σ; simp [List.ofFn_succ, Kraus.evalWord_cons, hnz], Matrix.mulVec_zero]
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
          (prod_placeAlong_eq_zero_of_kill_diagonal T V B hiso hcompl horth hBdiag hut h
            hKillDiag)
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
    have hhImZero : (ω (quasiLocalIntervalObservable (Fin d) a R h)).im = 0 :=
      (Complex.le_def.mp hhNonneg).2.symm
    have hhReZero : (ω (quasiLocalIntervalObservable (Fin d) a R h)).re = 0 := by
      refine ((Complex.le_def.mp hhNonneg).1.eq_or_lt.resolve_right fun hpos => ?_).symm
      obtain ⟨q, hq⟩ := exists_nat_gt
        ((m : ℝ) / (ω (quasiLocalIntervalObservable (Fin d) a R h)).re)
      exact absurd ((div_lt_iff₀ hpos).mp hq) (not_lt.mpr (hBound q))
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
      simp only [groundSpaceProjectionMatrix, hGS0, Submodule.map_bot,
        Submodule.starProjection_bot, map_zero]
    have h1 := hSuppDiag 0 1 Nat.one_pos
    rw [hP0, map_zero, map_zero ω] at h1
    exact zero_ne_one h1
  exact ⟨r, hrPos, bdim, hbdimPos, hbdimSum, C, per, hPer, hSuppDiag⟩

end MPSTensor
