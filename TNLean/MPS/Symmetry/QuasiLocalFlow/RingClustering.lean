/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.WindowSeparation
public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer
import TNLean.MPS.CanonicalForm.Correlation.WindowOperatorSupport
import TNLean.MPS.Tensor.Words.CyclicRotation
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import TNLean.MPS.Symmetry.QuasiLocalFlow.TwoWindowClustering
import TNLean.MPS.Symmetry.PeriodicRay.PositiveRayExpectations
import TNLean.MPS.Symmetry.GroundPath.InjectiveTracePreservingGauge
import TNLean.MPS.Symmetry.GappedPath.PreparedPolarGappedPath
import QICLean.Channel.Determinant.Bound

/-!
# Clustering of an injective matrix product state between two balls of the ring

The correlations of an injective matrix product state on a ring, between operators supported on
two balls of equal radius, decay exponentially in the number of sites between the balls, on the
shorter side. The constants do not depend on the length of the ring, on the radius, or on the
positions of the balls, and no normalization of the tensor is assumed.

This extends `MPSTensor.exists_norm_mpvExpectation_windows_le`, which treats windows that do not
wrap around the ring, for a tensor in the trace-preserving gauge.

## Main results

* `MPSTensor.exists_norm_mpvExpectation_mul_sub_mul_le_graphBall`: the clustering estimate.

## References

* arXiv:2307.01696, Supplemental Material, proof of Theorem 1, for the uniform bound on the
  transfer maps with an inserted operator.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
open ManyBody MPSPreparation MPTensor

/-- The rotation of the ring by `s` sites adds `s` to every site. -/
theorem finRotate_pow_apply_eq_add {N : ℕ} [NeZero N] (s : ℕ) (x : Fin N) :
    open Fin.CommRing in (finRotate N ^ s) x = x + (s : Fin N) := by
  open Fin.CommRing in
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]; push_cast; ring

/-- A rotation of the ring carries the ball of radius `k` about `a` into the window of `2 k + 1`
sites starting at `c`, when it carries `a` to the site `c + k` and the window does not wrap
around the ring. -/
theorem image_finRotate_pow_graphBall_subset {N : ℕ} [NeZero N] {a : Fin N} {k s c : ℕ}
    (hs : ((finRotate N ^ s) a).val = c + k) (hc : c + (2 * k + 1) ≤ N) :
    (graphBall (SimpleGraph.cycleGraph N) a k).image (finRotate N ^ s) ⊆
      window N c (2 * k + 1) := by
  open Fin.CommRing in
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [← graphNeighborhood_singleton] at hx
  obtain ⟨a', ha', m, hm, rfl⟩ := mem_graphNeighborhood_cycleGraph.mp hx
  obtain rfl := Finset.mem_singleton.mp ha'
  obtain ⟨hm1, hm2⟩ := abs_le.mp hm
  have e : (finRotate N ^ s) (a' + (m : Fin N)) = (((c + k + m).toNat : ℕ) : Fin N) := by
    rw [finRotate_pow_apply_eq_add] at hs ⊢
    have h1 : a' + (s : Fin N) = ((c + k : ℕ) : Fin N) := by
      rw [← hs, Fin.cast_val_eq_self]
    rw [add_right_comm, h1, ← Int.cast_natCast (R := Fin N) (Int.toNat _),
      Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [e, window, Finset.mem_filter, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  exact ⟨Finset.mem_univ _, by omega, by omega⟩

namespace MPSTensor

variable {d D : ℕ}

/-- Expectations in a periodic matrix product state do not change when the operator is conjugated
by a rotation of the ring. -/
theorem mpvExpectation_sitePermOp_conj (A : MPSTensor d D) {N : ℕ} (s : ℕ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) :
    mpvExpectation A N (sitePermOp (finRotate N ^ s) * O * (sitePermOp (finRotate N ^ s))ᴴ) =
      mpvExpectation A N O := by
  set T := sitePermOp (α := Fin d) (finRotate N ^ s)
  have hT : Matrix.toEuclideanLin T (mpvState A N) = mpvState A N := by
    apply PiLp.ext
    intro σ
    simp only [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sitePermOp_mulVec, mpvState_apply,
      Equiv.Perm.coe_pow]
    exact mpv_comp_finRotate_pow A s σ
  have hT' : Matrix.toEuclideanLin Tᴴ (mpvState A N) = mpvState A N := by
    conv_lhs => rw [← hT]
    rw [← Matrix.toEuclideanLin_mul_apply,
      show Tᴴ * T = 1 from (Unitary.mem_iff.mp (sitePermOp_mem_unitary _)).1]
    simp [Matrix.toEuclideanLin]
  rw [mpvExpectation_eq_div, mpvExpectation_eq_div, Matrix.toEuclideanLin_mul_apply,
    Matrix.toEuclideanLin_mul_apply, hT', ← LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hT']

/-- Expectations are linear in the operator. -/
theorem mpvExpectation_smul (A : MPSTensor d D) {N : ℕ} (c : ℂ)
    (O : Matrix (Cfg d N) (Cfg d N) ℂ) :
    mpvExpectation A N (c • O) = c * mpvExpectation A N O := by
  simp only [mpvExpectation, map_smul, LinearMap.smul_apply, inner_smul_right]
  ring

/-- **Clustering between two balls of the ring.** For an injective tensor there are constants
`C` and `r < 1` such that the correlation of two operators supported on the balls of radius `k`
about `a` and `b` is at most `C r ^ ℓ` times their norms, whenever at least `ℓ ≥ 1` sites separate
the balls on both sides. -/
theorem exists_norm_mpvExpectation_mul_sub_mul_le_graphBall [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsInjective A) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ {N : ℕ} [NeZero N] (a b : Fin N) (k ℓ : ℕ), 1 ≤ ℓ →
      a.val + 1 + 2 * k + ℓ ≤ b.val → b.val + 1 + 2 * k + ℓ ≤ a.val + N →
      ∀ P ∈ supportedOperators (fun _ : Fin N ↦ Fin d) (graphBall (SimpleGraph.cycleGraph N) a k),
      ∀ Q ∈ supportedOperators (fun _ : Fin N ↦ Fin d) (graphBall (SimpleGraph.cycleGraph N) b k),
        ‖mpvExpectation A N (P * Q) - mpvExpectation A N P * mpvExpectation A N Q‖ ≤
          C * r ^ ℓ * ‖P‖ * ‖Q‖ := by
  classical
  -- the trace-preserving gauge
  obtain ⟨B₀, c, hc, hcg, hB₀, hB₀1, -⟩ := exists_unital_parent_representative_of_isInjective A hA
  obtain ⟨B, ρ, -, hB, hTP, hρ, hρfix, hρtr, hray, -⟩ :=
    exists_tpGauge_of_isInjective_unital hB₀
      (show ∑ i, B₀ i * (B₀ i)ᴴ = 1 by
        simpa only [Kraus.transferMap_apply, Matrix.mul_one] using hB₀1)
  have hrayA : SamePositiveMpvRay A B := by
    refine SamePositiveMpvRay.trans (fun N _ ↦ ?_) hray
    have h : (mpv B₀ : (Fin N → Fin d) → ℂ) = c ^ N • mpv A := by
      funext σ
      exact (hcg.sameMPV N σ).symm.trans (mpv_smul c A σ)
    rw [h]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (pow_ne_zero N hc)) _).symm
  have hBn : Kraus.IsNBlkInjective B 1 := Kraus.isNBlkInjective_one_of_isInjective hB
  -- a bound below one on the other eigenvalues of the transfer map
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM B) μ → μ ≠ 1 → ‖μ‖ ≤ t := by
    have hprim := isPrimitive_transferMap_of_isNormal B hTP ⟨1, one_pos, hBn⟩
    have hlt : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM B) μ → μ ≠ 1 → ‖μ‖ < 1 := by
      intro μ hμ hne
      refine lt_of_le_of_ne (IsPositiveMap.eigenvalue_norm_le_one_of_tracePreserving
        (Kraus.isPositiveMap_mapLM B) (Kraus.isTracePreservingMap_mapLM_of_isTP B hTP) μ hμ)
        fun h ↦ hne ?_
      have : μ ∈ peripheralEigenvalues (Kraus.mapLM B) := ⟨hμ, h⟩
      rwa [hprim, Set.mem_singleton_iff] at this
    set F := (Module.End.finite_hasEigenvalue (Kraus.mapLM B)).toFinset.erase 1
    rcases F.eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, le_rfl, one_pos, fun μ hμ hμ1 ↦ absurd (?_ : μ ∈ F) (by simp [h0])⟩
      exact Finset.mem_erase.mpr ⟨hμ1, by simpa using hμ⟩
    · obtain ⟨μ₀, hμ₀, hmax⟩ := F.exists_max_image (‖·‖) hne
      have h1 := Finset.mem_erase.mp hμ₀
      exact ⟨‖μ₀‖, norm_nonneg _, hlt μ₀ (by simpa using h1.2) h1.1, fun μ hμ hμ1 ↦
        hmax μ (Finset.mem_erase.mpr ⟨hμ1, by simpa using hμ⟩)⟩
  obtain ⟨r, hr1, hr2⟩ := exists_between ht1
  have hr0 : 0 < r := ht0.trans_lt hr1
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  obtain ⟨C, hC, hcl⟩ := exists_norm_mpvExpectation_windows_le hBn hTP hρ hρfix hρtr
    (t := t) (by simpa only [hnt] using ht) (by rwa [hnt]) hr2.le
  have hd : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : Submodule.span ℂ (Set.range B) = ⊥ := by simp [Set.range_eq_empty]
    have h1 : (⊤ : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) = ⊥ := by rw [← h0]; exact hB.symm
    exact top_ne_bot h1
  refine ⟨C * 2, r, by positivity, hr0, hr2, fun {N} _ a b k ℓ hℓ hab hba ↦ ?_⟩
  -- operators of norm at most one
  have main : ∀ P ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
      (graphBall (SimpleGraph.cycleGraph N) a k),
      ∀ Q ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) b k), ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 →
        ‖mpvExpectation A N (P * Q) - mpvExpectation A N P * mpvExpectation A N Q‖ ≤
          C * 2 * r ^ ℓ := by
    intro P hP Q hQ nP nQ
    have hN : 0 < N := Nat.pos_of_neZero N
    set s : ℕ := N + k - a.val with hs
    set T := sitePermOp (α := Fin d) (finRotate N ^ s) with hT
    have hval : ∀ (x : Fin N) (e : ℕ), x.val + s = e + N → e < N →
        ((finRotate N ^ s) x).val = e := by
      open Fin.CommRing in
      intro x e h1 h2
      rw [finRotate_pow_apply_eq_add, ← Fin.cast_val_eq_self x, ← Nat.cast_add, h1,
        Fin.val_natCast, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have ha := image_finRotate_pow_graphBall_subset (a := a) (k := k) (s := s) (c := 0)
      (hval a _ (by omega) (by omega)) (by omega)
    have hb := image_finRotate_pow_graphBall_subset (a := b) (k := k) (s := s)
      (c := 2 * k + 1 + (b.val - a.val - (2 * k + 1)))
      (hval b _ (by omega) (by omega)) (by omega)
    obtain ⟨X, hX⟩ := exists_placeAlong_chainWindow_eq_of_mem_supportedOperators
      (by omega : 0 + (2 * k + 1) ≤ N) (supportedOperators_mono ha
        (sitePermOp_mul_mul_conjTranspose_mem_supportedOperators (finRotate N ^ s) hP))
    obtain ⟨Y, hY⟩ := exists_placeAlong_chainWindow_eq_of_mem_supportedOperators
      (by omega : 2 * k + 1 + (b.val - a.val - (2 * k + 1)) + (2 * k + 1) ≤ N)
      (supportedOperators_mono hb
        (sitePermOp_mul_mul_conjTranspose_mem_supportedOperators (finRotate N ^ s) hQ))
    have nX : ‖X‖ ≤ 1 := by
      have h := norm_placeAlong (X := fun _ : Fin N ↦ Fin d)
        (chainWindow 0 (by omega : 0 + (2 * k + 1) ≤ N)) X
      rw [← hX, norm_sitePermOp_mul_mul_conjTranspose] at h
      exact h.symm.trans_le nP
    have nY : ‖Y‖ ≤ 1 := by
      have h := norm_placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow
        (2 * k + 1 + (b.val - a.val - (2 * k + 1)))
        (by omega : 2 * k + 1 + (b.val - a.val - (2 * k + 1)) + (2 * k + 1) ≤ N)) Y
      rw [← hY, norm_sitePermOp_mul_mul_conjTranspose] at h
      exact h.symm.trans_le nQ
    have hPQ : T * (P * Q) * Tᴴ = (T * P * Tᴴ) * (T * Q * Tᴴ) := by
      have : Tᴴ * T = 1 := (Unitary.mem_iff.mp (sitePermOp_mem_unitary _)).1
      calc T * (P * Q) * Tᴴ = T * P * 1 * Q * Tᴴ := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← this]; simp only [mul_assoc]
    have key := hcl (2 * k + 1) (b.val - a.val - (2 * k + 1)) (N + a.val - b.val - (2 * k + 1)) N
      (by omega) (by omega) (by omega) X Y nX nY
    rw [← mpvExpectation_sitePermOp_conj A s (P * Q), ← mpvExpectation_sitePermOp_conj A s P,
      ← mpvExpectation_sitePermOp_conj A s Q, ← hT, hPQ, hX, hY, hrayA.mpvExpectation_eq hN,
      hrayA.mpvExpectation_eq hN, hrayA.mpvExpectation_eq hN]
    refine key.trans ?_
    have h1 : r ^ (b.val - a.val - (2 * k + 1)) ≤ r ^ ℓ :=
      pow_le_pow_of_le_one hr0.le hr2.le (by omega)
    have h2 : r ^ (N + a.val - b.val - (2 * k + 1)) ≤ r ^ ℓ :=
      pow_le_pow_of_le_one hr0.le hr2.le (by omega)
    nlinarith
  -- normalization
  intro P hP Q hQ
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [mpvExpectation]
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp [mpvExpectation]
  have nP : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have nQ : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hn : ∀ {O : Matrix (Cfg d N) (Cfg d N) ℂ}, 0 < ‖O‖ → ‖((‖O‖ : ℂ)⁻¹) • O‖ ≤ 1 :=
    fun {O} h ↦ by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h.ne']
  have key := main _ (SMulMemClass.smul_mem ((‖P‖ : ℂ)⁻¹) hP) _
    (SMulMemClass.smul_mem ((‖Q‖ : ℂ)⁻¹) hQ) (hn nP) (hn nQ)
  rw [smul_mul_smul_comm, mpvExpectation_smul, mpvExpectation_smul, mpvExpectation_smul,
    show ∀ x y u v w : ℂ, x * y * u - x * v * (y * w) = x * y * (u - v * w) from
      fun _ _ _ _ _ ↦ by ring, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real,
    Complex.norm_real, norm_norm, norm_norm] at key
  calc _ = ‖P‖⁻¹ * ‖Q‖⁻¹ * ‖mpvExpectation A N (P * Q) -
        mpvExpectation A N P * mpvExpectation A N Q‖ * (‖P‖ * ‖Q‖) := by field_simp
    _ ≤ C * 2 * r ^ ℓ * (‖P‖ * ‖Q‖) := by gcongr
    _ = _ := by ring

end MPSTensor
