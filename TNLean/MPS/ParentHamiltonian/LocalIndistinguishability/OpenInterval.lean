/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Norm.KroneckerOperatorNorm
public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableInsertion
public import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Channel.Choi.OperatorNormFrobenius
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.ProjectionCompression
import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableAlgebra
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GramInverseConvergence
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Spectral.Radius.PowerDecay

/-!
# Local indistinguishability of matrix product ground states on an open interval

Let \(A\) be a normal matrix product tensor and let \(P\) be the orthogonal projection onto the
space spanned by its open-chain vectors on \(m+n+m'\) sites. An operator \(O\) on the middle \(n\)
sites cannot distinguish these vectors, up to an error exponentially small in the distance
\(l\le m,m'\) to the two ends:
\[
  \Bigl\|POP-\frac{\operatorname{Tr}(PO)}{\operatorname{Tr}P}P\Bigr\|\le Cλ^l\|O\| ,
\]
with \(C\) and \(0<λ<1\) depending only on the tensor.

The proof compares the pulled back operator \(Γ^\dagger OΓ\), where \(Γ\) is the boundary map, with
the Gram operator \(Γ^\daggerΓ\). Both are reshuffled transfer maps, and the powers of the transfer
map converge exponentially fast to a rank-one projection.

## Main results

* `MPSTensor.exists_norm_groundSpace_compression_sub_le_of_isNormal`

## References

* Cirac, Michalakis, Pérez-García and Schuch, arXiv:1306.4003, Appendix "LTQO for injective MPS",
  Theorem `thm:MPS-LTQO`.
* Michalakis and Zwolak, arXiv:1109.1588, Definition `def:local_tqo`.
* Fannes, Nachtergaele and Werner, *Finitely correlated states on quantum spin chains*,
  Commun. Math. Phys. 144 (1992).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The reshuffled operator of a map is bounded by a multiple of the norm of the map. -/
theorem norm_gramReshuffle_le (Φ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    ‖gramReshuffle Φ‖ ≤ √((D : ℝ) ^ 3) * ‖LinearMap.toContinuousLinearMap Φ‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa using gramReshuffle_norm_sq_le_card_cube_mul_opNorm_sq Φ

omit [DecidableEq α] in
/-- An observable inserted into the transfer map factors through the matrix of all words. -/
theorem physicalObservableTransfer_eq_mul_kronecker_mul (A : MPTensor α (Fin D)) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (Y : Matrix (Fin D) (Fin D) ℂ) :
    physicalObservableTransfer A k X Y =
      (Matrix.of fun (i : Fin D) (p : (Fin k → α) × Fin D) ↦
          Kraus.evalWord A (List.ofFn p.1) i p.2) * (Xᵀ ⊗ₖ Y) *
        (Matrix.of fun (i : Fin D) (p : (Fin k → α) × Fin D) ↦
          Kraus.evalWord A (List.ofFn p.1) i p.2)ᴴ := by
  classical
  ext i j
  simp only [physicalObservableTransfer_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Matrix.of_apply]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin D))
    (t := Finset.univ (α := (Fin k → α)))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The transfer map with an inserted observable is bounded by the norm of the observable times
the norm of the image of the identity under the transfer map of the same length. -/
theorem norm_toContinuousLinearMap_physicalObservableTransfer_le_mul
    (A : MPTensor α (Fin D)) {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ) :
    ‖LinearMap.toContinuousLinearMap (physicalObservableTransfer A k X)‖ ≤
      ‖((Kraus.mapLM A) ^ k) 1‖ * ‖X‖ := by
  set B : Matrix (Fin D) ((Fin k → α) × Fin D) ℂ :=
    Matrix.of fun i p ↦ Kraus.evalWord A (List.ofFn p.1) i p.2 with hB
  have hBB : B * Bᴴ = ((Kraus.mapLM A) ^ k) 1 := by
    rw [← physicalObservableTransfer_one, physicalObservableTransfer_eq_mul_kronecker_mul,
      Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.mul_one]
  have hnorm : ‖B‖ * ‖B‖ = ‖((Kraus.mapLM A) ^ k) 1‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Bᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, hBB] at h
    exact h.symm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap',
    physicalObservableTransfer_eq_mul_kronecker_mul, ← hnorm]
  calc ‖B * (Xᵀ ⊗ₖ Y) * Bᴴ‖ ≤ ‖B‖ * ‖Xᵀ ⊗ₖ Y‖ * ‖Bᴴ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖B‖ * ‖B‖ * ‖X‖ * ‖Y‖ := by
        rw [Matrix.l2_opNorm_kronecker, Matrix.l2_opNorm_transpose,
          Matrix.l2_opNorm_conjTranspose]
        ring

/-- Reshuffling commutes with subtraction of a multiple. -/
theorem gramReshuffle_sub_smul (Φ Ψ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (c : ℂ) : gramReshuffle (Φ - c • Ψ) = gramReshuffle Φ - c • gramReshuffle Ψ := by
  have hmat : gramReshuffleMatrix (c • Ψ) = c • gramReshuffleMatrix Ψ := by
    ext ⟨b, a⟩ ⟨e, d⟩
    simp [gramReshuffleMatrix]
  rw [gramReshuffle_sub]
  congr 1
  rw [gramReshuffle, hmat]
  exact map_smul (toEuclideanCLM (n := Fin D × Fin D) (𝕜 := ℂ)) c _

/-- **From the boundary space to the chain.** On a chain where the boundary map is injective, the
defect of the compression of an interior observable from a multiple \(c\) of the ground projection
is bounded by the inverse Gram operator and the corresponding defect of transfer maps.
arXiv:1306.4003, Appendix "LTQO for injective MPS". -/
theorem norm_groundSpace_compression_sub_smul_le (A : MPTensor α (Fin D)) {m n m' : ℕ}
    (hInj : Function.Injective (groundSpaceMapES A (m + n + m')))
    (O : Matrix (Fin n → α) (Fin n → α) ℂ) (c : ℂ) :
    let P := ((groundSpace A (m + n + m')).map
      (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjectionMatrix
    ‖P * bulkObservable O m m' * P - c • P‖ ≤
      ‖ContinuousLinearMap.inverseGram (groundSpaceMapES A (m + n + m')) hInj‖ *
        (√((D : ℝ) ^ 3) * ‖Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)
          ((Kraus.mapLM A) ^ m * physicalObservableTransfer A n O * (Kraus.mapLM A) ^ m' -
            c • (Kraus.mapLM A) ^ (m + n + m'))‖) := by
  intro P
  have hP : toEuclideanCLM (n := Fin (m + n + m') → α) (𝕜 := ℂ) P =
      (groundSpaceMapES A (m + n + m')).range.starProjection := by
    simp only [P, Submodule.toEuclideanCLM_starProjectionMatrix, range_groundSpaceMapES]
  have hcomp := ContinuousLinearMap.norm_starProjection_comp_sub_smul_le_inverseGram
    (groundSpaceMapES A (m + n + m')) hInj
    (toEuclideanCLM (n := Fin (m + n + m') → α) (𝕜 := ℂ) (bulkObservable O m m')) c
  have hgram := groundSpaceGram_eq_gramReshuffle A (m + n + m')
  rw [groundSpaceGram] at hgram
  rw [adjoint_groundSpaceMapES_bulkObservable_groundSpaceMapES, hgram,
    ← gramReshuffle_sub_smul, ← hP] at hcomp
  have hnorm : ‖P * bulkObservable O m m' * P - c • P‖ =
      ‖(toEuclideanCLM (n := Fin (m + n + m') → α) (𝕜 := ℂ) P).comp
        ((toEuclideanCLM (n := Fin (m + n + m') → α) (𝕜 := ℂ) (bulkObservable O m m')).comp
          (toEuclideanCLM (n := Fin (m + n + m') → α) (𝕜 := ℂ) P)) -
        c • toEuclideanCLM (n := Fin (m + n + m') → α) (𝕜 := ℂ) P‖ := by
    have hsmul := map_smul (toEuclideanCLM (n := Fin (m + n + m') → α) (𝕜 := ℂ)) c P
    rw [Matrix.cstar_norm_def, map_sub, map_mul, map_mul, hsmul, mul_assoc]
    rfl
  rw [hnorm]
  exact hcomp.trans (mul_le_mul_of_nonneg_left (norm_gramReshuffle_le _) (norm_nonneg _))

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- **Exponential decoupling of an inserted observable.** For a primitive transfer map, an
observable \(O\) inserted between \(m\) and \(m'\) sites is within \(Cr^l\|O\|\) of a multiple of
the transfer map of the whole interval, for \(l\le m,m'\). The constants do not depend on the
length of the observable. arXiv:1306.4003, Appendix "LTQO for injective MPS". -/
theorem exists_norm_transfer_insertion_sub_le [NeZero D] {A : MPTensor α (Fin D)}
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hP : Kraus.HasComplementaryFixedPointGap A ρ) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ l m n m' : ℕ, l ≤ m → l ≤ m' →
      ∀ X : Matrix (Fin n → α) (Fin n → α) ℂ,
        ‖Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)
            ((Kraus.mapLM A) ^ m * physicalObservableTransfer A n X * (Kraus.mapLM A) ^ m' -
              observableInsertionExpectation A ρ X • (Kraus.mapLM A) ^ (m + n + m'))‖ ≤
          C * r ^ l * ‖X‖ := by
  classical
  have htr := hP.trace_ne_zero
  have hTP : IsTracePreservingMap (Kraus.mapLM A) :=
    Kraus.isTracePreservingMap_mapLM_of_isTP A hP.norm
  set Ψ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin D) (Fin D) ℂ) with hΨ
  have hsmul : ∀ (z : ℂ) F, Ψ (z • F) = z • Ψ F := fun _ _ ↦ rfl
  set E := Kraus.mapLM A with hE
  set Q := fixedPointProj ρ htr with hQ
  obtain ⟨C₀, r, hC₀, hr0, hr1, hbound⟩ := _root_.geometric_bound_of_spectralRadius_lt_one
    (Ψ (E - Q)) hP.complementary_transfer_map_gap
  set p := ‖Ψ Q‖ with hp
  set c₁ := C₀ + ‖Ψ (1 - Q)‖ with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hp0 : 0 ≤ p := norm_nonneg _
  have hdecay : ∀ m, ‖Ψ (E ^ m) - Ψ Q‖ ≤ c₁ * r ^ m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero, pow_zero, mul_one, ← map_sub]
      exact le_add_of_nonneg_left hC₀.le
    · have h : E ^ m - Q = (E - Q) ^ m := by
        rw [pow_eq_fixedPointProj_add_compl_pow (E := E) (ρ := ρ) (htr := htr) hTP
          hP.fixedPoint_is_fixed hm, add_sub_cancel_left]
      rw [← map_sub, h, map_pow]
      exact (hbound m).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))
  have hpow : ∀ m, ‖Ψ (E ^ m)‖ ≤ p + c₁ := fun m ↦
    calc ‖Ψ (E ^ m)‖ ≤ ‖Ψ Q‖ + ‖Ψ (E ^ m) - Ψ Q‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ p + c₁ := by
        gcongr
        exact (hdecay m).trans (mul_le_of_le_one_right hc₁0.le (pow_le_one₀ hr0.le hr1.le))
  have hQ0 : 0 < p := by
    refine norm_pos_iff.mpr fun h0 ↦ hP.fixedPoint_ne_zero ?_
    have h1 : Ψ Q ρ = 0 := by rw [h0]; rfl
    have h2 : Q ρ = ρ := by simp [hQ, fixedPointProj, htr]
    exact h2.symm.trans h1
  set b := (p + c₁) * ‖(1 : Matrix (Fin D) (Fin D) ℂ)‖ with hb
  have hb0 : 0 ≤ b := by positivity
  have hins : ∀ {n : ℕ} (X : Matrix (Fin n → α) (Fin n → α) ℂ),
      ‖Ψ (physicalObservableTransfer A n X)‖ ≤ b * ‖X‖ := fun {n} X ↦
    (norm_toContinuousLinearMap_physicalObservableTransfer_le_mul A X).trans
      (mul_le_mul_of_nonneg_right ((Ψ (E ^ n)).le_of_opNorm_le (hpow n) 1) (norm_nonneg _))
  refine ⟨(c₁ * b * (p + c₁) + p * b * c₁ + p * b * c₁) + 1, r, by positivity, hr0, hr1, ?_⟩
  intro l m n m' hm hm' X
  set T := Ψ (physicalObservableTransfer A n X) with hT
  set c := observableInsertionExpectation A ρ X with hc
  have hQTQ : Ψ Q * T * Ψ Q = c • Ψ Q := by
    rw [hT, ← map_mul, ← map_mul, ← hsmul]
    congr 1
    exact fixedPointProj_physicalObservableTransfer_fixedPointProj A ρ htr X
  have hTn : ‖T‖ ≤ b * ‖X‖ := hins X
  have hcn : ‖c‖ ≤ p * (b * ‖X‖) := by
    have h : ‖c‖ * p ≤ p * (b * ‖X‖) * p := by
      rw [← norm_smul, ← hQTQ]
      calc ‖Ψ Q * T * Ψ Q‖ ≤ ‖Ψ Q‖ * ‖T‖ * ‖Ψ Q‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right h hQ0
  have hrl : ∀ {k}, l ≤ k → r ^ k ≤ r ^ l := fun h ↦ pow_le_pow_of_le_one hr0.le hr1.le h
  have hsplit : Ψ (E ^ m * physicalObservableTransfer A n X * E ^ m' - c • E ^ (m + n + m')) =
      (Ψ (E ^ m) - Ψ Q) * T * Ψ (E ^ m') + Ψ Q * T * (Ψ (E ^ m') - Ψ Q) -
        c • (Ψ (E ^ (m + n + m')) - Ψ Q) := by
    rw [map_sub, map_mul, map_mul, hsmul, smul_sub, ← hQTQ]
    noncomm_ring
  rw [hsplit]
  have h1 : ‖(Ψ (E ^ m) - Ψ Q) * T * Ψ (E ^ m')‖ ≤ (c₁ * r ^ l) * (b * ‖X‖) * (p + c₁) :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (by
        have := (hdecay m).trans (mul_le_mul_of_nonneg_left (hrl hm) hc₁0.le)
        have := hpow m'
        gcongr)
  have h2 : ‖Ψ Q * T * (Ψ (E ^ m') - Ψ Q)‖ ≤ p * (b * ‖X‖) * (c₁ * r ^ l) :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (by
        have := (hdecay m').trans (mul_le_mul_of_nonneg_left (hrl hm') hc₁0.le)
        gcongr)
  have h3 : ‖c • (Ψ (E ^ (m + n + m')) - Ψ Q)‖ ≤ p * (b * ‖X‖) * (c₁ * r ^ l) := by
    rw [norm_smul]
    have := (hdecay (m + n + m')).trans
      (mul_le_mul_of_nonneg_left (hrl (hm.trans (by omega))) hc₁0.le)
    gcongr
  calc _ ≤ (c₁ * r ^ l) * (b * ‖X‖) * (p + c₁) + p * (b * ‖X‖) * (c₁ * r ^ l) +
        p * (b * ‖X‖) * (c₁ * r ^ l) :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = (c₁ * b * (p + c₁) + p * b * c₁ + p * b * c₁) * r ^ l * ‖X‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (pow_nonneg hr0.le l)) (norm_nonneg X)

/-- **Local indistinguishability on an open interval, normalized tensor.** See
`MPSTensor.exists_norm_groundSpace_compression_sub_le_of_isNormal` for a normal tensor without
normalization. arXiv:1306.4003, Theorem `thm:MPS-LTQO`. -/
theorem exists_norm_groundSpace_compression_sub_le [NeZero D] {A : MPTensor α (Fin D)}
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hP : Kraus.HasComplementaryFixedPointGap A ρ)
    (hρ : ρ.PosDef) :
    ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ lam < 1 ∧ ∀ l m n m' : ℕ, l ≤ m → l ≤ m' →
      ∀ O : Matrix (Fin n → α) (Fin n → α) ℂ,
        let P := ((groundSpace A (m + n + m')).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjectionMatrix
        let O' := ManyBody.placeAlong (X := fun _ ↦ α)
          (ManyBody.chainWindow m (Nat.le_add_right (m + n) m')) O
        ‖P * O' * P - ((P * O').trace / P.trace) • P‖ ≤ C * lam ^ l * ‖O‖ := by
  classical
  obtain ⟨C, r, hC, hr0, hr1, hbound⟩ := hP.exists_norm_transfer_insertion_sub_le
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
    (hP.eventually_groundSpaceMapES_injective_and_inverseGram_bound hρ
      (a := 1 / 2) (by norm_num) (by norm_num))
  set κ := 2 * ‖Ring.inverse (gramReshuffle (fixedPointProj ρ (ne_of_gt hρ.trace_pos)))‖ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set s := √((D : ℝ) ^ 3) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨2 * (κ * (s * C)) + 2 * (r ^ L)⁻¹, r, by positivity, hr0, hr1, ?_⟩
  intro l m n m' hm hm' O
  dsimp only
  set W := (groundSpace A (m + n + m')).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap with hW
  have hproj := Submodule.isStarProjection_starProjectionMatrix W
  rw [← bulkObservable_eq_placeAlong_chainWindow]
  have hOn : ‖bulkObservable O m m'‖ ≤ ‖O‖ := by
    rw [bulkObservable_eq_placeAlong_chainWindow]
    exact ManyBody.norm_placeAlong_le (X := fun _ ↦ α) _ O
  have hrl0 : 0 < r ^ l := pow_pos hr0 l
  rcases lt_or_ge (m + n + m') L with hlt | hge
  · refine (norm_compression_sub_trace_div_smul_le_two_mul_norm hproj _).trans ?_
    have h1 : 1 ≤ (r ^ L)⁻¹ * r ^ l := by
      rw [← div_eq_inv_mul, one_le_div (pow_pos hr0 L)]
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    calc 2 * ‖bulkObservable O m m'‖ ≤ 2 * (((r ^ L)⁻¹ * r ^ l) * ‖O‖) := by
          gcongr
          exact hOn.trans (le_mul_of_one_le_left (norm_nonneg _) h1)
      _ = (0 + 2 * (r ^ L)⁻¹) * r ^ l * ‖O‖ := by ring
      _ ≤ _ := by gcongr; positivity
  · obtain ⟨hInj, -, hdispl⟩ := hL _ hge
    have hinv : ‖ContinuousLinearMap.inverseGram (groundSpaceMapES A (m + n + m')) hInj‖ ≤ κ := by
      norm_num at hdispl
      have := norm_le_norm_sub_add
        (ContinuousLinearMap.inverseGram (groundSpaceMapES A (m + n + m')) hInj)
        (Ring.inverse (gramReshuffle (fixedPointProj ρ (ne_of_gt hρ.trace_pos))))
      linarith
    set c := observableInsertionExpectation A ρ O with hc
    have hmain : ‖W.starProjectionMatrix * bulkObservable O m m' * W.starProjectionMatrix -
        c • W.starProjectionMatrix‖ ≤ κ * (s * (C * r ^ l * ‖O‖)) :=
      (norm_groundSpace_compression_sub_smul_le A hInj O c).trans
        (mul_le_mul hinv (mul_le_mul_of_nonneg_left (hbound l m n m' hm hm' O) hs0)
          (by positivity) hκ0)
    refine (norm_compression_sub_trace_div_smul_le hproj _ hmain).trans ?_
    calc 2 * (κ * (s * (C * r ^ l * ‖O‖))) = (2 * (κ * (s * C)) + 0) * r ^ l * ‖O‖ := by ring
      _ ≤ _ := by gcongr; positivity

end Kraus.HasComplementaryFixedPointGap

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- **Local indistinguishability of matrix product ground states on an open interval.** For a
normal tensor \(A\) there are constants \(C\) and \(0<λ<1\) such that, for all \(m,m'\ge l\), all
\(n\), and every operator \(O\) on the middle \(n\) sites of an open interval of \(m+n+m'\) sites,
\[
  \Bigl\|POP-\frac{\operatorname{Tr}(PO)}{\operatorname{Tr}P}P\Bigr\|\le Cλ^l\|O\| ,
\]
where \(P\) is the orthogonal projection onto the span of the open-chain vectors of \(A\).
This is arXiv:1306.4003, Theorem `thm:MPS-LTQO` (local topological quantum order of an injective
matrix product state) with an explicit exponential rate, in the normalization of arXiv:1109.1588,
Definition `def:local_tqo`. -/
theorem exists_norm_groundSpace_compression_sub_le_of_isNormal [NeZero D]
    {A : MPTensor α (Fin D)} (hA : Kraus.IsNormal A) :
    ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ lam < 1 ∧ ∀ l m n m' : ℕ, l ≤ m → l ≤ m' →
      ∀ O : Matrix (Fin n → α) (Fin n → α) ℂ,
        let P := ((groundSpace A (m + n + m')).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjectionMatrix
        let O' := ManyBody.placeAlong (X := fun _ ↦ α)
          (ManyBody.chainWindow m (Nat.le_add_right (m + n) m')) O
        ‖P * O' * P - ((P * O').trace / P.trace) • P‖ ≤ C * lam ^ l * ‖O‖ := by
  obtain ⟨B, ζ, ρ, -, -, -, hP, hρ, hGS, -⟩ :=
    exists_hasComplementaryFixedPointGap_gauge_of_isNormal hA
  obtain ⟨C, lam, hC, hl0, hl1, h⟩ := hP.exists_norm_groundSpace_compression_sub_le hρ
  refine ⟨C, lam, hC, hl0, hl1, fun l m n m' hm hm' O ↦ ?_⟩
  have hB := h l m n m' hm hm' O
  dsimp only at hB ⊢
  rwa [Submodule.starProjectionMatrix_congr
    (congrArg (Submodule.map _) (hGS (m + n + m')))]

end MPSTensor
