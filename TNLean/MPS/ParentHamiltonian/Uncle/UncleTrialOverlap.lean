/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.ParentHamiltonian.Uncle.UncleTwoWallTrial
import TNLean.MPS.ParentHamiltonian.Uncle.UncleTrialTransferNorm
import QICLean.Spectral.Radius.PowerDecay
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.RussoDye

/-!
# Exact overlaps of the finite uncle trial with pure ground sectors

The overlap with a pure periodic sector is the trace of an ordered
mixed-transfer composition. The moving intervals retain their
single-domain-wall sums. This finite identity precedes the spectral estimate;
no overlap rate or orthogonality premise enters its statement.

Source: arXiv:1210.6613, proof of Lemma lowenergystates, item 2,
lines 1278–1288. The numbered source trial has separations 2N−1 in B
and 2N in A after joining the exterior intervals.
-/

@[expose] public section

open MPTensor

noncomputable section

open scoped Matrix BigOperators InnerProductSpace

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {a b c : ℕ}

/-- The mixed transfer map `X ↦ ∑ i, U i * X * (V i)ᴴ` of two matrix families. -/
def familyMixedMap {ι : Type*} [Fintype ι] {u v : ℕ}
    (U : ι → Matrix (Fin u) (Fin v) ℂ) (V : ι → Matrix (Fin c) (Fin c) ℂ) :
    Matrix (Fin v) (Fin c) ℂ →ₗ[ℂ] Matrix (Fin u) (Fin c) ℂ :=
  ∑ i, (mulLeftLinearMap (n := Fin c) ℂ (U i)).comp
    (mulRightLinearMap (l := Fin v) ℂ ((V i)ᴴ))

private theorem familyMixedMap_apply {ι : Type*} [Fintype ι] {u v : ℕ}
    (U : ι → Matrix (Fin u) (Fin v) ℂ) (V : ι → Matrix (Fin c) (Fin c) ℂ)
    (X : Matrix (Fin v) (Fin c) ℂ) :
    familyMixedMap U V X = ∑ i, U i * X * (V i)ᴴ := by
  simp [familyMixedMap, Matrix.mul_assoc]

private theorem familyMixedMap_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u v w : ℕ} (U : ι → Matrix (Fin u) (Fin v) ℂ)
    (V : ι → Matrix (Fin c) (Fin c) ℂ)
    (S : κ → Matrix (Fin v) (Fin w) ℂ) (T : κ → Matrix (Fin c) (Fin c) ℂ) :
    (familyMixedMap U V).comp (familyMixedMap S T) =
      familyMixedMap (fun z : ι × κ ↦ U z.1 * S z.2)
        (fun z : ι × κ ↦ V z.1 * T z.2) := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, familyMixedMap_apply,
    Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq α] in
private theorem wordMixedMap_eq_pow (A : MPTensor α (Fin a)) (C : MPTensor α (Fin c)) (n : ℕ) :
    familyMixedMap (fun σ : (Fin n → α) ↦ Kraus.evalWord A (List.ofFn σ))
        (fun σ : (Fin n → α) ↦ Kraus.evalWord C (List.ofFn σ)) =
      Kraus.mixedMapLM A C ^ n := by
  apply LinearMap.ext
  intro X
  simpa only [familyMixedMap_apply] using (Kraus.mixedMapLM_pow_apply A C n X).symm

private theorem trace_familyMixedMap {ι : Type*} [Fintype ι]
    (U : ι → Matrix (Fin a) (Fin a) ℂ) (V : ι → Matrix (Fin c) (Fin c) ℂ) :
    LinearMap.trace ℂ (Matrix (Fin a) (Fin c) ℂ) (familyMixedMap U V) =
      ∑ z, Matrix.trace (U z) * star (Matrix.trace (V z)) := by
  classical
  rw [Matrix.linearMap_trace_eq_sum_apply_single]
  simp only [familyMixedMap_apply, Matrix.sum_apply, Matrix.entry_mul_single_mul]
  rw [Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply,
    star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The wall-word map paired with a pure sector of the same physical
alphabet. Its two rectangular endpoint spaces are retained. Source:
arXiv:1210.6613, proof of Lemma lowenergystates, item 2. -/
def uncleWallMixedMap (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ) (C : MPTensor α (Fin c)) (n : ℕ) :
    Matrix (Fin b) (Fin c) ℂ →ₗ[ℂ] Matrix (Fin a) (Fin c) ℂ :=
  familyMixedMap (fun σ : (Fin n → α) ↦ uncleDomainWallWord A B R (List.ofFn σ))
    (fun σ : (Fin n → α) ↦ Kraus.evalWord C (List.ofFn σ))

omit [DecidableEq α] in
/-- The wall mixed map is its finite coefficient contraction.
Source: arXiv:1210.6613, proof of Lemma lowenergystates, item 2. -/
theorem uncleWallMixedMap_apply (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ) (C : MPTensor α (Fin c)) (n : ℕ)
    (X : Matrix (Fin b) (Fin c) ℂ) :
    uncleWallMixedMap A B R C n X = ∑ σ : (Fin n → α),
      uncleDomainWallWord A B R (List.ofFn σ) * X *
        (Kraus.evalWord C (List.ofFn σ))ᴴ := familyMixedMap_apply _ _ _

omit [DecidableEq α] in
private theorem uncleWallMixedMap_zero (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ) (C : MPTensor α (Fin c)) :
    uncleWallMixedMap A B R C 0 = 0 := by
  classical
  apply LinearMap.ext
  intro X
  simp [uncleWallMixedMap_apply, uncleDomainWallWord]

omit [DecidableEq α] in
private theorem uncleWallMixedMap_succ_left
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ) (C : MPTensor α (Fin c)) (n : ℕ) :
    uncleWallMixedMap A B R C (n + 1) =
      (Kraus.mixedMapLM A C).comp (uncleWallMixedMap A B R C n) +
        (familyMixedMap R C).comp (Kraus.mixedMapLM B C ^ n) := by
  classical
  apply LinearMap.ext
  intro X
  simp only [LinearMap.add_apply, LinearMap.comp_apply, uncleWallMixedMap_apply,
    familyMixedMap_apply, Kraus.mixedMapLM_apply, Kraus.mixedMapLM_pow_apply]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp]
  have hcons (i : α) (τ : (Fin n → α)) :
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)) (i, τ) = Fin.cons i τ := rfl
  simp only [Fintype.sum_prod_type, hcons, List.ofFn_cons,
    uncleDomainWallWord, Kraus.evalWord_cons, Matrix.conjTranspose_mul,
    Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc,
    Finset.sum_add_distrib]

omit [DecidableEq α] in
private theorem uncleWallMixedMap_succ_right
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ) (C : MPTensor α (Fin c)) (n : ℕ) :
    uncleWallMixedMap A B R C (n + 1) =
      (uncleWallMixedMap A B R C n).comp (Kraus.mixedMapLM B C) +
        (Kraus.mixedMapLM A C ^ n).comp (familyMixedMap R C) := by
  classical
  apply LinearMap.ext
  intro X
  simp only [LinearMap.add_apply, LinearMap.comp_apply, uncleWallMixedMap_apply,
    familyMixedMap_apply, Kraus.mixedMapLM_apply, Kraus.mixedMapLM_pow_apply]
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hsnocEquiv (i : α) (τ : (Fin n → α)) :
      (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α)) (i, τ) = Fin.snoc τ i := rfl
  have hsnoc (i : α) (τ : (Fin n → α)) :
      List.ofFn (Fin.snoc τ i) = List.ofFn τ ++ [i] := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
  simp only [hsnocEquiv, hsnoc, uncleDomainWallWord_append,
    uncleDomainWallWord, Kraus.evalWord_append, Kraus.evalWord_cons,
    Kraus.evalWord_nil, Matrix.mul_zero, zero_add,
    Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc, Finset.sum_add_distrib]
  exact add_comm _ _

/-- The ordered mixed-transfer contraction for the five-segment
trial against one pure periodic sector. Source: arXiv:1210.6613,
proof of Lemma lowenergystates, item 2. -/
def uncleTwoWallMixedTransfer (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) (C : MPTensor α (Fin c)) (p r q s t : ℕ) :
    Matrix (Fin a) (Fin c) ℂ →ₗ[ℂ] Matrix (Fin a) (Fin c) ℂ :=
  (Kraus.mixedMapLM A C ^ p).comp ((uncleWallMixedMap A B R C r).comp
    ((Kraus.mixedMapLM B C ^ q).comp
      ((uncleWallMixedMap B A L C s).comp (Kraus.mixedMapLM A C ^ t))))

omit [DecidableEq α] in
/-- Exact finite mixed trace, with the five-segment coefficients
and the conjugated pure-sector coefficient on their concatenated word.
Source: arXiv:1210.6613, proof of Lemma lowenergystates, item 2. -/
theorem trace_uncleTwoWallMixedTransfer_eq_sum
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) (C : MPTensor α (Fin c)) (p r q s t : ℕ) :
    LinearMap.trace ℂ (Matrix (Fin a) (Fin c) ℂ)
        (uncleTwoWallMixedTransfer A B R L C p r q s t) =
      ∑ u : (Fin p → α), ∑ v : (Fin r → α), ∑ w : (Fin q → α),
        ∑ x : (Fin s → α), ∑ y : (Fin t → α),
          uncleTwoWallCoefficient A B R L (List.ofFn u) (List.ofFn v)
              (List.ofFn w) (List.ofFn x) (List.ofFn y) *
            star (Matrix.trace (Kraus.evalWord C
              (List.ofFn u ++ List.ofFn v ++ List.ofFn w ++ List.ofFn x ++ List.ofFn y))) := by
  classical
  unfold uncleTwoWallMixedTransfer uncleWallMixedMap
  rw [← wordMixedMap_eq_pow A C p, ← wordMixedMap_eq_pow B C q,
    ← wordMixedMap_eq_pow A C t]
  simp only [familyMixedMap_comp]
  rw [trace_familyMixedMap]
  simp only [Fintype.sum_prod_type, uncleTwoWallCoefficient, Kraus.evalWord_append,
    Matrix.mul_assoc]

omit [DecidableEq α] in
/-- The inner product of a pure periodic state with the five-segment
trial is the ordered mixed-transfer trace. No overlap estimate is assumed.
Source: arXiv:1210.6613, proof of Lemma lowenergystates, item 2. -/
theorem inner_mpvState_uncleTwoWallTrial_eq_trace
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) (C : MPTensor α (Fin c)) (p r q s t : ℕ) :
    ⟪mpvState C (p + r + q + s + t),
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α (p + r + q + s + t))).symm
        (uncleTwoWallTrial A B R L p r q s t)⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin a) (Fin c) ℂ)
        (uncleTwoWallMixedTransfer A B R L C p r q s t) := by
  classical
  rw [PiLp.inner_apply]
  change (∑ σ : (Fin (p + r + q + s + t) → α),
    uncleTwoWallTrial A B R L p r q s t σ * star (mpv C σ)) = _
  rw [← (uncleFiveConfigEquiv p r q s t).sum_comp
    (fun σ ↦ uncleTwoWallTrial A B R L p r q s t σ * star (mpv C σ))]
  simp only [Fintype.sum_prod_type, uncleFiveConfigEquiv_apply,
    uncleTwoWallTrial_append_apply, mpv, coeff_eq, List.ofFn_fin_append,
    trace_uncleTwoWallMixedTransfer_eq_sum, List.append_assoc]

omit [DecidableEq α] in
/-- Joining the two exterior intervals preserves the mixed trace.
For the numbered source trial their joined A separation is exactly 2N.
Source: arXiv:1210.6613, proof of Lemma lowenergystates, item 2. -/
theorem trace_uncleTwoWallMixedTransfer_join_exterior
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) (C : MPTensor α (Fin c)) (p r q s t : ℕ) :
    LinearMap.trace ℂ (Matrix (Fin a) (Fin c) ℂ)
        (uncleTwoWallMixedTransfer A B R L C p r q s t) =
      LinearMap.trace ℂ (Matrix (Fin a) (Fin c) ℂ)
        (uncleTwoWallMixedTransfer A B R L C (p + t) r q s 0) := by
  let E := Kraus.mixedMapLM A C
  let M := (uncleWallMixedMap A B R C r).comp
    ((Kraus.mixedMapLM B C ^ q).comp (uncleWallMixedMap B A L C s))
  change LinearMap.trace ℂ (Matrix (Fin a) (Fin c) ℂ) (E ^ p * (M * E ^ t)) =
    LinearMap.trace ℂ (Matrix (Fin a) (Fin c) ℂ) (E ^ (p + t) * (M * E ^ 0))
  rw [pow_zero, mul_one, ← mul_assoc,
    LinearMap.trace_mul_comm (R := ℂ) (M := Matrix (Fin a) (Fin c) ℂ)
      (E ^ p * M) (E ^ t), ← mul_assoc, ← pow_add, Nat.add_comm t p]

omit [DecidableEq α] in
private theorem inner_mpvState_config_cast {n m : ℕ} (h : n = m)
    (C : MPTensor α (Fin c)) (f : NSiteSpace α n) :
    ⟪mpvState C m, (WithLp.linearEquiv 2 ℂ (NSiteSpace α m)).symm
      (fun σ ↦ f (σ ∘ Fin.cast h))⟫_ℂ =
      ⟪mpvState C n, (WithLp.linearEquiv 2 ℂ (NSiteSpace α n)).symm f⟫_ℂ := by
  subst m
  rfl

omit [DecidableEq α] in
/-- The source trial overlap has its exact numbered separation lengths:
2N in A after closing the exterior intervals and 2N−1 in B.
Source: arXiv:1210.6613, proof of Lemma lowenergystates, item 2. -/
theorem inner_mpvState_uncleTwoWallTrialSource_eq_trace
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ) (C : MPTensor α (Fin c))
    (N : ℕ) (hN : 0 < N) :
    ⟪mpvState C (6 * N + 1),
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
        (uncleTwoWallTrialSource A B R L N)⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin a) (Fin c) ℂ)
        (uncleTwoWallMixedTransfer A B R L C (2 * N) (N + 1)
          (2 * N - 1) (N + 1) 0) := by
  classical
  have hlen : N + (N + 1) + (2 * N - 1) + (N + 1) + N = 6 * N + 1 := by omega
  have hfun : uncleTwoWallTrialSource A B R L N = fun σ ↦
      uncleTwoWallTrial A B R L N (N + 1) (2 * N - 1) (N + 1) N
        (σ ∘ Fin.cast hlen) := funext (uncleTwoWallTrialSource_cast_apply A B R L N hN)
  rw [hfun, inner_mpvState_config_cast hlen,
    inner_mpvState_uncleTwoWallTrial_eq_trace]
  simpa only [two_mul] using
    trace_uncleTwoWallMixedTransfer_join_exterior A B R L C N (N + 1)
      (2 * N - 1) (N + 1) N

open scoped TNOperatorSpace in
omit [DecidableEq α] in
private theorem mixedMapSpectralRadius_eq_end (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b)) :
    Kraus.mixedMapSpectralRadius A B = spectralRadius ℂ (Kraus.mixedMapLM A B) := by
  rw [Kraus.mixedMapSpectralRadius, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    AlgEquiv.spectrum_eq]

section OperatorNorm

open scoped Matrix.Norms.L2Operator

omit [DecidableEq α] in
private theorem mixed_pow_norm_le_geometric (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (hSpect : Kraus.mixedMapSpectralRadius A B < 1) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ r < 1 ∧ ∀ (n : ℕ)
      (X : Matrix (Fin a) (Fin b) ℂ),
      ‖((Kraus.mixedMapLM A B) ^ n) X‖ ≤ K * r ^ n * ‖X‖ := by
  classical
  let e : Module.End ℂ (Matrix (Fin a) (Fin b) ℂ) ≃ₐ[ℂ]
      (Matrix (Fin a) (Fin b) ℂ →L[ℂ] Matrix (Fin a) (Fin b) ℂ) :=
    Module.End.toContinuousLinearMap (Matrix (Fin a) (Fin b) ℂ)
  let F : Matrix (Fin a) (Fin b) ℂ →L[ℂ] Matrix (Fin a) (Fin b) ℂ :=
    e (Kraus.mixedMapLM A B)
  have hF : spectralRadius ℂ F < 1 := by
    rw [mixedMapSpectralRadius_eq_end] at hSpect
    change spectralRadius ℂ (e (Kraus.mixedMapLM A B)) < 1
    simpa only [spectralRadius_eq_of_unital, AlgEquiv.spectrum_eq] using hSpect
  obtain ⟨K, r, hK, hr, hr1, hbound⟩ :=
    geometric_apply_bound_of_spectralRadius_lt_one F hF
  refine ⟨K, r, hK, hr, hr1, fun n X ↦ ?_⟩
  have hApply : (F ^ n) X = ((Kraus.mixedMapLM A B) ^ n) X := by
    rw [show F = e (Kraus.mixedMapLM A B) from rfl, ← map_pow]
    rfl
  simpa only [hApply] using hbound n X

omit [DecidableEq α] in
private theorem unital_transfer_norm_le (A : MPTensor α (Fin a))
    (hA : Kraus.mapLM A 1 = 1) (X : Matrix (Fin a) (Fin a) ℂ) :
    ‖Kraus.mapLM A X‖ ≤ ‖X‖ := by
  have hCP : IsCPMap (Kraus.mapLM A) := Kraus.isCPMap_mapLM A
  exact hCP.norm_apply_le_of_map_one_eq_one hA X

omit [DecidableEq α] in
/-- The wall mixed map against its left pure sector is uniformly
linear in the interval length. Strict mixed damping supplies bounded powers;
no overlap estimate is assumed. Source: arXiv:1210.6613,
proof of Lemma lowenergystates, item 2. -/
theorem uncleWallMixedMap_left_norm_le_mul
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (hA : Kraus.mapLM A 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius B A < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (X : Matrix (Fin b) (Fin a) ℂ),
      ‖uncleWallMixedMap A B R A n X‖ ≤ C * n * ‖X‖ := by
  classical
  obtain ⟨K, r, hK, hr, hr1, hbound⟩ := mixed_pow_norm_le_geometric B A hSpect
  let S := LinearMap.toContinuousLinearMap (familyMixedMap R A)
  let D := ‖S‖ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hS (X : Matrix (Fin b) (Fin a) ℂ) : ‖familyMixedMap R A X‖ ≤ D * ‖X‖ :=
    (S.le_opNorm X).trans (mul_le_mul_of_nonneg_right
      (by dsimp [D]; linarith) (norm_nonneg X))
  have hpow (n : ℕ) (X : Matrix (Fin b) (Fin a) ℂ) :
      ‖((Kraus.mixedMapLM B A) ^ n) X‖ ≤ K * ‖X‖ :=
    (hbound n X).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK.le (pow_le_one₀ hr.le hr1.le)) (norm_nonneg X))
  refine ⟨D * K, mul_pos hD hK, ?_⟩
  intro n
  induction n with
  | zero => intro X; simp [uncleWallMixedMap_zero]
  | succ n ih =>
    intro X
    rw [uncleWallMixedMap_succ_left]
    change ‖Kraus.mixedMapLM A A (uncleWallMixedMap A B R A n X) +
      familyMixedMap R A (((Kraus.mixedMapLM B A) ^ n) X)‖ ≤ _
    rw [Kraus.mixedMapLM_self]
    calc
      _ ≤ ‖Kraus.mapLM A (uncleWallMixedMap A B R A n X)‖ +
          ‖familyMixedMap R A (((Kraus.mixedMapLM B A) ^ n) X)‖ := norm_add_le _ _
      _ ≤ ‖uncleWallMixedMap A B R A n X‖ +
          D * ‖((Kraus.mixedMapLM B A) ^ n) X‖ :=
        add_le_add (unital_transfer_norm_le A hA _) (hS _)
      _ ≤ (D * K) * n * ‖X‖ + D * (K * ‖X‖) :=
        add_le_add (ih X) (mul_le_mul_of_nonneg_left (hpow n X) hD.le)
      _ = _ := by push_cast; ring

omit [DecidableEq α] in
/-- The complementary wall mixed map against its right pure sector
has the same uniform linear control. Source: arXiv:1210.6613,
proof of Lemma lowenergystates, item 2. -/
theorem uncleWallMixedMap_right_norm_le_mul
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (hB : Kraus.mapLM B 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius A B < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (X : Matrix (Fin b) (Fin b) ℂ),
      ‖uncleWallMixedMap A B R B n X‖ ≤ C * n * ‖X‖ := by
  classical
  obtain ⟨K, r, hK, hr, hr1, hbound⟩ := mixed_pow_norm_le_geometric A B hSpect
  let S := LinearMap.toContinuousLinearMap (familyMixedMap R B)
  let D := ‖S‖ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hS (X : Matrix (Fin b) (Fin b) ℂ) : ‖familyMixedMap R B X‖ ≤ D * ‖X‖ :=
    (S.le_opNorm X).trans (mul_le_mul_of_nonneg_right
      (by dsimp [D]; linarith) (norm_nonneg X))
  have hpow (n : ℕ) (X : Matrix (Fin a) (Fin b) ℂ) :
      ‖((Kraus.mixedMapLM A B) ^ n) X‖ ≤ K * ‖X‖ :=
    (hbound n X).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK.le (pow_le_one₀ hr.le hr1.le)) (norm_nonneg X))
  refine ⟨K * D, mul_pos hK hD, ?_⟩
  intro n
  induction n with
  | zero => intro X; simp [uncleWallMixedMap_zero]
  | succ n ih =>
    intro X
    rw [uncleWallMixedMap_succ_right]
    change ‖uncleWallMixedMap A B R B n (Kraus.mixedMapLM B B X) +
      ((Kraus.mixedMapLM A B) ^ n) (familyMixedMap R B X)‖ ≤ _
    rw [Kraus.mixedMapLM_self]
    calc
      _ ≤ ‖uncleWallMixedMap A B R B n (Kraus.mapLM B X)‖ +
          ‖((Kraus.mixedMapLM A B) ^ n) (familyMixedMap R B X)‖ := norm_add_le _ _
      _ ≤ (K * D) * n * ‖Kraus.mapLM B X‖ + K * ‖familyMixedMap R B X‖ :=
        add_le_add (ih _) (hpow n _)
      _ ≤ (K * D) * n * ‖X‖ + K * (D * ‖X‖) := add_le_add
        (mul_le_mul_of_nonneg_left (unital_transfer_norm_le B hB X)
          (by positivity)) (mul_le_mul_of_nonneg_left (hS X) hK.le)
      _ = _ := by push_cast; ring

omit [DecidableEq α] in
/-- The trace of the ordered contraction against the sector of `A`, with walls moving over `m`
sites, decays geometrically in the length `q` of the interval carrying the other sector.
Source: arXiv:1210.6613, proof of Lemma lowenergystates, item 2. -/
private theorem norm_trace_uncleWallMixedMap_le
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hA : Kraus.mapLM A 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius B A < 1) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ p q m : ℕ,
      ‖LinearMap.trace ℂ (Matrix (Fin a) (Fin a) ℂ)
        ((Kraus.mixedMapLM A A ^ p).comp ((uncleWallMixedMap A B R A m).comp
          ((Kraus.mixedMapLM B A ^ q).comp (uncleWallMixedMap B A L A m))))‖ ≤
        C * (m : ℝ) ^ 2 * r ^ q := by
  obtain ⟨CR, hCR, hR⟩ := uncleWallMixedMap_left_norm_le_mul A B R hA hSpect
  obtain ⟨CL, hCL, hL⟩ := uncleWallMixedMap_right_norm_le_mul B A L hA hSpect
  obtain ⟨K, r, hK, hr, hr1, hpow⟩ := mixed_pow_norm_le_geometric B A hSpect
  refine ⟨(a : ℝ) ^ 2 * (CR * K * CL) + 1, r, by positivity, hr, hr1, fun p q m ↦ ?_⟩
  refine (norm_linearMap_trace_le _ (CR * K * CL * (m : ℝ) ^ 2 * r ^ q) fun X ↦ ?_).trans ?_
  · rw [Kraus.mixedMapLM_self]
    calc
      _ ≤ CR * m * ‖(Kraus.mixedMapLM B A ^ q) (uncleWallMixedMap B A L A m X)‖ :=
        (norm_mapLM_pow_apply_le_of_mapLM_one A hA p _).trans (hR _ _)
      _ ≤ CR * m * (K * r ^ q * (CL * m * ‖X‖)) := by
        gcongr
        exact (hpow _ _).trans (by gcongr; exact hL _ _)
      _ = _ := by ring
  · have h : 0 ≤ (m : ℝ) ^ 2 * r ^ q := by positivity
    linarith

private theorem mul_succ_sq_mul_pow_le {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hr1 : r < 1)
    {N q : ℕ} (hN : 0 < N) (hq : N ≤ q) :
    C * ((N + 1 : ℕ) : ℝ) ^ 2 * r ^ q ≤ 4 * C * (N : ℝ) ^ 2 * r ^ N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by push_cast; nlinarith only [hN']
  calc
    _ ≤ C * (4 * (N : ℝ) ^ 2) * r ^ N := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h hC.le)
        (pow_le_pow_of_le_one hr.le hr1.le hq) (pow_pos hr q).le (by positivity)
    _ = _ := by ring

omit [DecidableEq α] in
/-- Against the A ground sector the source overlap has a polynomial
prefactor and a strict geometric rate. Its separating B interval is
2N−1, which is at least N for N>0. Source: arXiv:1210.6613,
proof of Lemma lowenergystates, item 2. -/
theorem norm_inner_mpvState_left_uncleTwoWallTrialSource_le_geometric_mul
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hA : Kraus.mapLM A 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius B A < 1) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ N : ℕ, 0 < N →
      ‖⟪mpvState A (6 * N + 1),
        (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
          (uncleTwoWallTrialSource A B R L N)⟫_ℂ‖ ≤ C * (N : ℝ) ^ 2 * r ^ N := by
  obtain ⟨C, r, hC, hr, hr1, h⟩ := norm_trace_uncleWallMixedMap_le A B R L hA hSpect
  refine ⟨4 * C, r, by positivity, hr, hr1, fun N hN ↦ ?_⟩
  rw [inner_mpvState_uncleTwoWallTrialSource_eq_trace A B R L A N hN]
  exact (h (2 * N) (2 * N - 1) (N + 1)).trans (mul_succ_sq_mul_pow_le hC hr hr1 hN (by omega))

omit [DecidableEq α] in
/-- Against the B ground sector it is the joined exterior A interval,
of exact length 2N, that supplies geometric damping. By cyclicity of the trace this is the
preceding estimate with the two sectors and the two walls exchanged. Source:
arXiv:1210.6613, proof of Lemma lowenergystates, item 2. -/
theorem norm_inner_mpvState_right_uncleTwoWallTrialSource_le_geometric_mul
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hB : Kraus.mapLM B 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius A B < 1) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ N : ℕ, 0 < N →
      ‖⟪mpvState B (6 * N + 1),
        (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
          (uncleTwoWallTrialSource A B R L N)⟫_ℂ‖ ≤ C * (N : ℝ) ^ 2 * r ^ N := by
  obtain ⟨C, r, hC, hr, hr1, h⟩ := norm_trace_uncleWallMixedMap_le B A L R hB hSpect
  refine ⟨4 * C, r, by positivity, hr, hr1, fun N hN ↦ ?_⟩
  rw [inner_mpvState_uncleTwoWallTrialSource_eq_trace A B R L B N hN]
  have hcyc := LinearMap.trace_comp_comm' (R := ℂ)
    ((Kraus.mixedMapLM A B ^ (2 * N)).comp (uncleWallMixedMap A B R B (N + 1)))
    ((Kraus.mixedMapLM B B ^ (2 * N - 1)).comp (uncleWallMixedMap B A L B (N + 1)))
  exact (congrArg norm hcyc.symm).trans_le ((h (2 * N - 1) (2 * N) (N + 1)).trans
    (mul_succ_sq_mul_pow_le hC hr hr1 hN (by omega)))

private theorem absorb_quadratic_geometric {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ D z : ℝ, 0 < D ∧ 0 < z ∧ z < 1 ∧ ∀ n : ℕ,
      (n : ℝ) ^ 2 * r ^ n ≤ D * z ^ n := by
  obtain ⟨z, hrz, hz1⟩ := exists_between hr1
  have hz : 0 < z := hr.trans hrz
  obtain ⟨D, hD⟩ := (Metric.isBounded_range_of_tendsto _
    (tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg hr.le hz.le)
      ((div_lt_one hz).mpr hrz))).exists_norm_le
  refine ⟨max D 1, z, by positivity, hz, hz1, fun n ↦ ?_⟩
  have h : (n : ℝ) ^ 2 * (r / z) ^ n ≤ max D 1 :=
    (Real.le_norm_self _).trans ((hD _ ⟨n, rfl⟩).trans (le_max_left D 1))
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hz n)] at h
  exact h

omit [DecidableEq α] in
/-- The overlap with the A periodic ground sector decays at a strict
geometric rate. The polynomial number of possible wall positions is absorbed
by a weaker rate between the derived mixed rate and one; no fixed printed
exponent is assumed. Source: arXiv:1210.6613, Lemma lowenergystates, item 2. -/
theorem norm_inner_mpvState_left_uncleTwoWallTrialSource_le_geometric
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hA : Kraus.mapLM A 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius B A < 1) :
    ∃ C z : ℝ, 0 < C ∧ 0 < z ∧ z < 1 ∧ ∀ N : ℕ, 0 < N →
      ‖⟪mpvState A (6 * N + 1),
        (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
          (uncleTwoWallTrialSource A B R L N)⟫_ℂ‖ ≤ C * z ^ N := by
  classical
  obtain ⟨C, r, hC, hr, hr1, hbound⟩ :=
    norm_inner_mpvState_left_uncleTwoWallTrialSource_le_geometric_mul A B R L hA hSpect
  obtain ⟨D, z, hD, hz, hz1, habsorb⟩ := absorb_quadratic_geometric hr hr1
  refine ⟨C * D, z, mul_pos hC hD, hz, hz1, fun N hN ↦ ?_⟩
  calc
    _ ≤ C * (N : ℝ) ^ 2 * r ^ N := hbound N hN
    _ = C * ((N : ℝ) ^ 2 * r ^ N) := mul_assoc _ _ _
    _ ≤ C * (D * z ^ N) := mul_le_mul_of_nonneg_left (habsorb N) hC.le
    _ = (C * D) * z ^ N := (mul_assoc _ _ _).symm

omit [DecidableEq α] in
/-- The overlap with the B periodic ground sector also decays
geometrically, with its rate derived from strict mixed damping.
Source: arXiv:1210.6613, Lemma lowenergystates, item 2. -/
theorem norm_inner_mpvState_right_uncleTwoWallTrialSource_le_geometric
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hB : Kraus.mapLM B 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius A B < 1) :
    ∃ C z : ℝ, 0 < C ∧ 0 < z ∧ z < 1 ∧ ∀ N : ℕ, 0 < N →
      ‖⟪mpvState B (6 * N + 1),
        (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
          (uncleTwoWallTrialSource A B R L N)⟫_ℂ‖ ≤ C * z ^ N := by
  classical
  obtain ⟨C, r, hC, hr, hr1, hbound⟩ :=
    norm_inner_mpvState_right_uncleTwoWallTrialSource_le_geometric_mul A B R L hB hSpect
  obtain ⟨D, z, hD, hz, hz1, habsorb⟩ := absorb_quadratic_geometric hr hr1
  refine ⟨C * D, z, mul_pos hC hD, hz, hz1, fun N hN ↦ ?_⟩
  calc
    _ ≤ C * (N : ℝ) ^ 2 * r ^ N := hbound N hN
    _ = C * ((N : ℝ) ^ 2 * r ^ N) := mul_assoc _ _ _
    _ ≤ C * (D * z ^ N) := mul_le_mul_of_nonneg_left (habsorb N) hC.le
    _ = (C * D) * z ^ N := (mul_assoc _ _ _).symm

omit [DecidableEq α] in
/-- The A-sector overlap tends to zero along the numbered source
trial, as a consequence of the derived geometric estimate.
Source: arXiv:1210.6613, Lemma lowenergystates, item 2. -/
theorem inner_mpvState_left_uncleTwoWallTrialSource_tendsto_zero
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hA : Kraus.mapLM A 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius B A < 1) :
    Filter.Tendsto (fun N : ℕ ↦ ⟪mpvState A (6 * N + 1),
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
        (uncleTwoWallTrialSource A B R L N)⟫_ℂ) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨C, z, _, hz, hz1, hbound⟩ :=
    norm_inner_mpvState_left_uncleTwoWallTrialSource_le_geometric A B R L hA hSpect
  apply squeeze_zero_norm' (a := fun N : ℕ ↦ C * z ^ N)
  · exact Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hbound N (by omega)⟩
  · simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz1)

omit [DecidableEq α] in
/-- The B-sector overlap tends to zero along the numbered source
trial, without supplying an orthogonality hypothesis.
Source: arXiv:1210.6613, Lemma lowenergystates, item 2. -/
theorem inner_mpvState_right_uncleTwoWallTrialSource_tendsto_zero
    (A : MPTensor α (Fin a)) (B : MPTensor α (Fin b))
    (R : α → Matrix (Fin a) (Fin b) ℂ)
    (L : α → Matrix (Fin b) (Fin a) ℂ)
    (hB : Kraus.mapLM B 1 = 1) (hSpect : Kraus.mixedMapSpectralRadius A B < 1) :
    Filter.Tendsto (fun N : ℕ ↦ ⟪mpvState B (6 * N + 1),
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α (6 * N + 1))).symm
        (uncleTwoWallTrialSource A B R L N)⟫_ℂ) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨C, z, _, hz, hz1, hbound⟩ :=
    norm_inner_mpvState_right_uncleTwoWallTrialSource_le_geometric A B R L hB hSpect
  apply squeeze_zero_norm' (a := fun N : ℕ ↦ C * z ^ N)
  · exact Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hbound N (by omega)⟩
  · simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz1)

end OperatorNorm

end MPSTensor
