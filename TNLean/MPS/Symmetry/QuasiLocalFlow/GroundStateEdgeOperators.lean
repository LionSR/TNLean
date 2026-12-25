/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.QuasiLocalFlow.GroundStateMarginals
public import TNLean.MPS.Symmetry.QuasiLocalFlow.ArcEdgeOperators
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Entropy.Filter.ChainEnergy
import QICLean.ManyBody.Sites.CutMatrix
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.RingRegions
import TNLean.MPS.Symmetry.QuasiLocalFlow.ArcEdgeFamily

/-!
# Edge operators of a gapped symmetric ground state on a ring

Let `ψ` be the unique ground state of a gapped nearest-neighbour Hamiltonian on a ring, and let the
product `v ⊗ ⋯ ⊗ v` of a one-site unitary act on `ψ` as a scalar. Then the product of `v` over an
arc acts on `ψ`, up to an error exponentially small in `r`, as the product of two contractions, one
supported on the ball of radius `r` about each end of the arc. The ground state need not be a matrix
product state, and all constants depend only on the local dimension, on a bound for the norm of the
interaction, and on the gap.

The proof has two steps. The state of the rotated vector on the interior of the arc is that of `ψ`,
by symmetry, and the interior and the exterior of the arc are nearly independent in both vectors, so
a unitary supported near the two ends of the arc carries `ψ` to nearly the rotated vector. This
unitary is a product of one operator at each end, because it factors through a third region: the arc
is the union of two arcs that meet in its middle.

## Main results

* `MPSTensor.exists_unitary_norm_sub_regionOp_le`: a unitary near the two ends of an arc.
* `MPSTensor.exists_edgeOperators`: one contraction at each end of the arc.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.F, for matrix product states.
* Ogata, arXiv:1810.01045, for the edge operators of a gapped ground state of the infinite chain.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix Matrix.Norms.L2Operator
open Matrix ManyBody

namespace MPSTensor

variable {d N : ℕ}

/-! ### Balls of a ring in coordinates -/

/-- The ball of radius `r` about the site `x` of a ring, in the coordinates `0, …, N - 1`. -/
theorem mem_graphBall_cycleGraph_iff_val {x y : Fin N} {r : ℕ} :
    y ∈ graphBall (SimpleGraph.cycleGraph N) x r ↔
      (x.val ≤ y.val + r ∧ y.val ≤ x.val + r) ∨ x.val + N ≤ y.val + r ∨ y.val + N ≤ x.val + r := by
  have hx := x.isLt
  have hy := y.isLt
  have : NeZero N := ⟨by omega⟩
  open Fin.CommRing in
  rw [mem_graphBall_cycleGraph]
  have hcast (m : ℤ) : y = x + (m : Fin N) ↔ (N : ℤ) ∣ (y.val : ℤ) - x.val - m := by
    rw [← sub_eq_zero (b := x + (m : Fin N)), ← CharP.intCast_eq_zero_iff (Fin N) N]
    push_cast
    rw [sub_sub]
  simp only [hcast]
  constructor
  · rintro ⟨m, hm, k, hk⟩
    rw [abs_le] at hm
    rcases lt_trichotomy k 0 with h | rfl | h
    · have : (N : ℤ) * k ≤ N * (-1) := by gcongr; omega
      omega
    · omega
    · have : (N : ℤ) * 1 ≤ N * k := by gcongr; omega
      omega
  · rintro (h | h | h)
    · exact ⟨(y.val : ℤ) - x.val, abs_le.mpr ⟨by omega, by omega⟩, 0, by ring⟩
    · exact ⟨(y.val : ℤ) - x.val - N, abs_le.mpr ⟨by omega, by omega⟩, 1, by ring⟩
    · exact ⟨(y.val : ℤ) - x.val + N, abs_le.mpr ⟨by omega, by omega⟩, -1, by ring⟩

/-- A ball of radius `r` of a ring has at most `2 r + 1` sites. -/
theorem card_graphBall_cycleGraph_le (x : Fin N) (r : ℕ) :
    (graphBall (SimpleGraph.cycleGraph N) x r).card ≤ 2 * r + 1 := by
  have : NeZero N := ⟨by have := x.isLt; omega⟩
  rw [graphBall_cycleGraph_eq_image]
  exact Finset.card_image_le.trans (Finset.card_range _).le

private theorem le_edist_of_notMem {x y : Fin N} {r : ℕ}
    (h : y ∉ graphBall (SimpleGraph.cycleGraph N) x r) :
    (r : ℕ∞) ≤ (SimpleGraph.cycleGraph N).edist x y := by
  rw [mem_graphBall, not_le] at h
  exact h.le

/-! ### Products of a one-site unitary over disjoint regions -/

theorem regionOp_union (v : Matrix (Fin d) (Fin d) ℂ) {I J : Finset (Fin N)} (h : Disjoint I J) :
    regionOp v (I ∪ J) = regionOp v I * regionOp v J := by
  rw [regionOp, regionOp, regionOp, piKronecker_mul]
  congr 1
  funext x
  by_cases hI : x ∈ I
  · simp [hI, Finset.disjoint_left.mp h hI]
  · simp [hI]

section Rotated

variable {v : Matrix (Fin d) (Fin d) ℂ} (hv : v ∈ unitaryGroup (Fin d) ℂ)
  {ψ : EuclideanSpace ℂ (Fin N → Fin d)}

private theorem inner_rotated (I : Finset (Fin N)) (A : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    ⟪toEuclideanLin (regionOp v I) ψ, toEuclideanLin A (toEuclideanLin (regionOp v I) ψ)⟫_ℂ =
      ⟪ψ, toEuclideanLin ((regionOp v I)ᴴ * A * regionOp v I) ψ⟫_ℂ := by
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

include hv

/-- Conjugation by the adjoint of the product of a one-site unitary over a region preserves
supports. -/
private theorem conj_mem (I S : Finset (Fin N)) {P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hP : P ∈ supportedOperators (fun _ : Fin N ↦ Fin d) S) :
    (regionOp v I)ᴴ * P * regionOp v I ∈ supportedOperators (fun _ : Fin N ↦ Fin d) S := by
  have h : (regionOp v I)ᴴ = regionOp vᴴ I := by
    rw [regionOp, regionOp, conjTranspose_piKronecker]
    congr 1
    funext x
    by_cases hx : x ∈ I <;> simp [hx]
  have h2 := regionOp_conj_mem_supportedOperators (Unitary.star_mem hv) I S hP
  rwa [star_eq_conjTranspose, ← h, conjTranspose_conjTranspose] at h2

private theorem norm_regionOp_apply (I : Finset (Fin N)) (φ : EuclideanSpace ℂ (Fin N → Fin d)) :
    ‖toEuclideanLin (regionOp v I) φ‖ = ‖φ‖ :=
  Unitary.norm_map ⟨toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (regionOp v I),
    toEuclideanCLM_mem_unitary (regionOp_mem_unitaryGroup hv I)⟩ φ

/-- A product of one-site unitaries does not change the correlations between two regions. -/
private theorem hasCorrelationsLE_rotated {P Q : Finset (Fin N)} {η : ℝ} (hη : 0 ≤ η)
    (h : HasCorrelationsLE (X := fun _ ↦ Fin d) ψ P Q η) (I : Finset (Fin N)) :
    HasCorrelationsLE (X := fun _ ↦ Fin d) (toEuclideanLin (regionOp v I) ψ) P Q η := by
  intro A hA B hB
  have hU := regionOp_mem_unitaryGroup hv I
  have hUU : regionOp v I * (regionOp v I)ᴴ = 1 := (Unitary.mem_iff.mp hU).2
  have hn : ∀ M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ,
      ‖(regionOp v I)ᴴ * M * regionOp v I‖ ≤ ‖M‖ := fun M ↦ by
    have h1 : ‖regionOp v I‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hU
    have h2 : ‖(regionOp v I)ᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans
      ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h2)))
  have h1 := h _ (conj_mem hv I P hA) _ (conj_mem hv I Q hB)
  have h2 : (regionOp v I)ᴴ * A * regionOp v I * ((regionOp v I)ᴴ * B * regionOp v I) =
      (regionOp v I)ᴴ * (A * B) * regionOp v I := by
    calc _ = (regionOp v I)ᴴ * A * (regionOp v I * (regionOp v I)ᴴ) * B * regionOp v I := by
          simp only [mul_assoc]
      _ = _ := by rw [hUU, mul_one]; simp only [mul_assoc]
  rw [h2] at h1
  rw [inner_rotated, inner_rotated, inner_rotated]
  refine h1.trans ?_
  gcongr
  · exact hn A
  · exact hn B

end Rotated

/-- A contraction supported on a region does not increase the norm of the state on the region. -/
private theorem norm_regionState_apply_le [NeZero d] {D : Finset (Fin N)}
    {A : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hA : A ∈ supportedOperators (fun _ : Fin N ↦ Fin d) D) (hA1 : ‖A‖ ≤ 1)
    (ψ : EuclideanSpace ℂ (Fin N → Fin d)) :
    ‖regionState (X := fun _ ↦ Fin d) (toEuclideanLin A ψ) D‖ ≤
      ‖regionState (X := fun _ ↦ Fin d) ψ D‖ := by
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hA
  have hK : ‖K‖ ≤ 1 := by rwa [norm_place] at hA1
  have h1 : regionState (X := fun _ ↦ Fin d) (toEuclideanLin (place D K) ψ) D =
      K * regionState (X := fun _ ↦ Fin d) ψ D * Kᴴ := by
    rw [regionState_eq_cutMatrix_mul_conjTranspose, regionState_eq_cutMatrix_mul_conjTranspose]
    have h2 : WithLp.ofLp (toEuclideanLin (place D K) ψ) = place D K *ᵥ WithLp.ofLp ψ := rfl
    rw [h2, cutMatrix_place_mulVec, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1]
  have hK' : ‖Kᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hK').trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hK)))

/-- The product of a one-site unitary over a region does not increase the norm of the state on
another region. -/
private theorem norm_regionState_regionOp_apply_le [NeZero d] {v : Matrix (Fin d) (Fin d) ℂ}
    (hv : v ∈ unitaryGroup (Fin d) ℂ) (I D : Finset (Fin N))
    (ψ : EuclideanSpace ℂ (Fin N → Fin d)) :
    ‖regionState (X := fun _ ↦ Fin d) (toEuclideanLin (regionOp v I) ψ) D‖ ≤
      ‖regionState (X := fun _ ↦ Fin d) ψ D‖ := by
  have h1 : regionOp v I = regionOp v (I \ D) * regionOp v (I ∩ D) := by
    rw [← regionOp_union v (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [h1, toEuclideanLin_mul_apply, regionState_toEuclideanLin_of_mem_supportedOperators
    (X := fun _ : Fin N ↦ Fin d) Finset.sdiff_disjoint (regionOp_mem_supportedOperators v _)
    (Unitary.mem_iff.mp (regionOp_mem_unitaryGroup hv _)).1]
  exact norm_regionState_apply_le (supportedOperators_mono (X := fun _ : Fin N ↦ Fin d)
    Finset.inter_subset_right (regionOp_mem_supportedOperators v _))
    (CStarRing.norm_le_one_of_mem_unitary (regionOp_mem_unitaryGroup hv _)) ψ

/-- A quantity whose square is at most `M (N + 1) e^{-2 c r}` is at most `√M (N + 1) e^{-c r}`. -/
private theorem le_of_sq_le {x M c : ℝ} (hM : 0 ≤ M) (n : ℕ) (r : ℝ)
    (h : x ^ 2 ≤ M * (n + 1) * Real.exp (-(2 * c * r))) :
    x ≤ √M * (n + 1) * Real.exp (-(c * r)) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h.trans ?_)
  have h1 : Real.exp (-(c * r)) ^ 2 = Real.exp (-(2 * c * r)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [mul_pow, mul_pow, Real.sq_sqrt hM, h1]
  have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
  gcongr
  nlinarith

/-- The correlations at distance `s` beat the square of the dimension `e^{3 L (r + 1)}`. -/
private theorem exp_sq_mul_sqrt_le {L C₁ c₁ c n r s : ℝ} (hC₁ : 0 ≤ C₁) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hc : 2 * c ≤ 1) (hs : 12 * L * (r + 1) + 2 * (r + 1) ≤ c₁ * s) :
    Real.exp (3 * L * (r + 1)) ^ 2 * √(C₁ * (n + 1) * Real.exp (-(c₁ * s))) ≤
      √C₁ * (n + 1) * Real.exp (-(2 * c * r)) := by
  have h4 : √(n + 1) ≤ n + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h5 : 2 * c * r ≤ r + 1 := by nlinarith
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₁, ← Real.exp_half]
  calc _ = √C₁ * √(n + 1) * (Real.exp (3 * L * (r + 1)) ^ 2 * Real.exp (-(c₁ * s) / 2)) := by
        ring
    _ = √C₁ * √(n + 1) * Real.exp (6 * L * (r + 1) - c₁ * s / 2) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 2; push_cast; ring
    _ ≤ _ := by gcongr; linarith

/-- **A unitary near the two ends of an arc.** Let `ψ` be the ground state of a gapped Hamiltonian
on a ring of even length, and let the product of a one-site unitary `v` over the ring act on `ψ` as
a scalar. For every arc `[a, b]` and every `r` a unitary supported on the balls of radius `r` about
`a` and `b` carries `ψ` to the vector obtained by the product of `v` over the arc, up to an error
`C (N + 1) e^{-c r}`. The constants depend only on `d`, `J` and `δ`. -/
theorem exists_unitary_norm_sub_regionOp_le (d : ℕ) [NeZero d] {J δ : ℝ} (hJ : 0 ≤ J)
    (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {N : ℕ} [NeZero N], Even N →
      ∀ {h : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)},
      IsGappedRingState J δ h ψ → ∀ {v : Matrix (Fin d) (Fin d) ℂ}, v ∈ unitaryGroup (Fin d) ℂ →
      ∀ {χ : ℂ}, toEuclideanLin (piKronecker fun _ : Fin N ↦ v) ψ = χ • ψ → ∀ (a b : Fin N) (r : ℕ),
      ∃ W ∈ unitaryGroup (Fin N → Fin d) ℂ, W ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
          (graphBall (SimpleGraph.cycleGraph N) a r ∪ graphBall (SimpleGraph.cycleGraph N) b r) ∧
        ‖toEuclideanLin W ψ - toEuclideanLin (regionOp v (Finset.Icc a b)) ψ‖ ≤
          C * (N + 1) * Real.exp (-(c * r)) := by
  obtain ⟨S, C₀, c₀, hC₀, hc₀, hproj⟩ := exists_projection_regionState_le d hJ hδ
  obtain ⟨C₁, c₁, hC₁, hc₁, hcorr⟩ := exists_hasCorrelationsLE d (J := J) hδ
  set c : ℝ := min (c₁ / 4) (c₀ * c₁ / 16)
  have hc : 0 < c := by positivity
  set M : ℝ := 2 * C₁ * Real.exp (2 * S) + 4 * √C₀
  have hM : 0 < M := by positivity
  refine ⟨√M, c, by positivity, hc,
    fun {N _} hN {h ψ} hψ {v} hv {χ} hχ a b r ↦ ?_⟩
  set G := SimpleGraph.cycleGraph N
  set I := Finset.Icc a b
  set P := interval N (a.val + r + 1) (b.val - r)
  set Q := Finset.univ.filter fun x : Fin N ↦ x ∉ I ∧ x ∉ graphBall G a r ∧ x ∉ graphBall G b r
  set φ := toEuclideanLin (regionOp v I) ψ
  have hφ : ‖φ‖ = 1 := (norm_regionOp_apply hv I ψ).trans hψ.norm_eq_one
  have hUu : (regionOp v I)ᴴ * regionOp v I = 1 :=
    (Unitary.mem_iff.mp (regionOp_mem_unitaryGroup hv I)).1
  have hUcu : (regionOp v Iᶜ)ᴴ * regionOp v Iᶜ = 1 :=
    (Unitary.mem_iff.mp (regionOp_mem_unitaryGroup hv Iᶜ)).1
  -- the geometry
  have hPI : P ⊆ I := fun x hx ↦ by
    rw [mem_interval] at hx
    exact Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
  have hQI : Disjoint I Q := Finset.disjoint_left.mpr fun x hx hxQ ↦
    (Finset.mem_filter.mp hxQ).2.1 hx
  have hPQ : Disjoint P Q := hQI.mono_left hPI
  have hdist : ∀ x ∈ P, ∀ y ∈ Q, (r : ℕ∞) ≤ G.edist x y := fun x hx y hy ↦ by
    refine le_edist_of_notMem fun hxy ↦ ?_
    have hy := (Finset.mem_filter.mp hy).2
    rw [mem_interval] at hx
    rw [mem_graphBall_cycleGraph_iff_val] at hxy hy
    rw [mem_graphBall_cycleGraph_iff_val, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy
    have := x.isLt; have := y.isLt; have := a.isLt; have := b.isLt
    omega
  have hcompl : (P ∪ Q)ᶜ ⊆ graphBall G a r ∪ graphBall G b r := fun x hx ↦ by
    rw [Finset.mem_compl, Finset.mem_union, not_or, mem_interval, Finset.mem_filter,
      Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx
    rw [Finset.mem_union]
    by_contra hx'
    rw [not_or] at hx'
    have h1 := hx.2
    simp only [Finset.mem_univ, true_and, hx'.1, hx'.2, not_false_eq_true, and_true, not_not]
      at h1
    rw [mem_graphBall_cycleGraph_iff_val, mem_graphBall_cycleGraph_iff_val] at hx'
    omega
  -- the states on the interior and on the exterior of the arc
  have hχ1 : ‖χ‖ = 1 := by
    have h1 : ‖toEuclideanLin (piKronecker fun _ : Fin N ↦ v) ψ‖ = ‖ψ‖ := by
      have h2 := norm_regionOp_apply hv Finset.univ ψ
      simpa [regionOp] using h2
    rw [hχ, norm_smul, hψ.norm_eq_one, mul_one] at h1
    exact h1
  have hP : regionState (X := fun _ ↦ Fin d) ψ P = regionState (X := fun _ ↦ Fin d) φ P := by
    have h1 : toEuclideanLin (regionOp v Iᶜ) φ = χ • ψ := by
      rw [← hχ, ← toEuclideanLin_mul_apply, ← regionOp_mul_regionOp_compl v I]
      rw [(commute_of_mem_supportedOperators_of_disjoint (regionOp_mem_supportedOperators v I)
        (regionOp_mem_supportedOperators v Iᶜ) disjoint_compl_right).eq]
    have h2 := regionState_toEuclideanLin_of_mem_supportedOperators (X := fun _ : Fin N ↦ Fin d)
      (S := Iᶜ) (D := P) (disjoint_compl_left.mono_right hPI)
      (regionOp_mem_supportedOperators v Iᶜ) hUcu φ
    rw [← h2, h1]
    have h3 := Entropy.regionState_smul (n := fun _ : Fin N ↦ d) P χ ψ
    rw [hχ1] at h3
    simpa using h3.symm
  have hQ : regionState (X := fun _ ↦ Fin d) φ Q = regionState (X := fun _ ↦ Fin d) ψ Q :=
    regionState_toEuclideanLin_of_mem_supportedOperators (X := fun _ : Fin N ↦ Fin d) hQI
      (regionOp_mem_supportedOperators v I) hUu ψ
  have hexp : ∀ {D : Finset (Fin N)} {A : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ},
      regionState (X := fun _ ↦ Fin d) ψ D = regionState (X := fun _ ↦ Fin d) φ D →
      A ∈ supportedOperators (fun _ : Fin N ↦ Fin d) D →
      ⟪ψ, toEuclideanLin A ψ⟫_ℂ = ⟪φ, toEuclideanLin A φ⟫_ℂ := by
    intro D A hD hA
    obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators hA
    rw [inner_place, inner_place, hD]
  -- the correlations
  set η : ℝ := C₁ * (N + 1) * Real.exp (-(c₁ * r))
  have hη : 0 ≤ η := by positivity
  have hcψ : HasCorrelationsLE (X := fun _ ↦ Fin d) ψ P Q η := hcorr hψ hdist
  have hcφ := hasCorrelationsLE_rotated hv hη hcψ I
  have hprod : ∀ A ∈ supportedOperators (fun _ : Fin N ↦ Fin d) P,
      ∀ B ∈ supportedOperators (fun _ : Fin N ↦ Fin d) Q,
      ‖⟪ψ, toEuclideanLin (A * B) ψ⟫_ℂ - ⟪φ, toEuclideanLin (A * B) φ⟫_ℂ‖ ≤
        2 * η * ‖A‖ * ‖B‖ := by
    intro A hA B hB
    have h1 := hcψ A hA B hB
    have h2 := hcφ A hA B hB
    rw [hexp hP hA, hexp hQ.symm hB] at h1
    rw [norm_sub_rev] at h2
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
          (⟪φ, toEuclideanLin A φ⟫_ℂ * ⟪φ, toEuclideanLin B φ⟫_ℂ) _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  obtain ⟨P₀, hP₀, hrank, hτ⟩ := hproj hN hψ (a.val + r + 1) (b.val - r) (w := c₁ / 4 * r)
    (by positivity)
  obtain ⟨W, hWu, hWs, hW⟩ := exists_supported_unitary_norm_sub_sq_le_of_product
    (X := fun _ : Fin N ↦ Fin d) hPQ hψ.norm_eq_one hφ hP (by positivity) hprod hP₀ hτ
  refine ⟨W, hWu, supportedOperators_mono (X := fun _ : Fin N ↦ Fin d) hcompl hWs,
    le_of_sq_le hM.le N r (hW.trans ?_)⟩
  -- the errors
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h1 : (P₀.rank : ℝ) ^ 2 * (2 * η) ≤
      2 * C₁ * Real.exp (2 * S) * (N + 1) * Real.exp (-(2 * c * r)) := by
    calc _ ≤ Real.exp (S + c₁ / 4 * r) ^ 2 * (2 * η) := by gcongr
      _ = 2 * C₁ * (N + 1) * (Real.exp (2 * S) * Real.exp (-(2 * (c₁ / 4) * r))) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          simp only [η]
          rw [show Real.exp (((2 : ℕ) : ℝ) * (S + c₁ / 4 * r)) *
            (2 * (C₁ * (N + 1) * Real.exp (-(c₁ * r)))) = 2 * C₁ * (N + 1) *
              (Real.exp (((2 : ℕ) : ℝ) * (S + c₁ / 4 * r)) * Real.exp (-(c₁ * r))) by ring,
            ← Real.exp_add]
          congr 2
          push_cast; ring
      _ ≤ 2 * C₁ * (N + 1) * (Real.exp (2 * S) * Real.exp (-(2 * c * r))) := by
          gcongr
          exact min_le_left _ _
      _ = _ := by ring
  have h2 : 4 * √(C₀ * Real.exp (-(c₀ * (c₁ / 4 * r)))) ≤
      4 * √C₀ * (N + 1) * Real.exp (-(2 * c * r)) := by
    have h3 : √(Real.exp (-(c₀ * (c₁ / 4 * r)))) = Real.exp (-(2 * (c₀ * c₁ / 16) * r)) := by
      rw [← Real.exp_half]; congr 1; ring
    rw [Real.sqrt_mul hC₀.le, h3, ← mul_assoc]
    calc _ ≤ 4 * √C₀ * 1 * Real.exp (-(2 * c * r)) := by
          rw [mul_one]
          gcongr
          exact min_le_right _ _
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by simp only [M]; ring

/-- The reduced states of a vector on a region and on its complement have the same norm, since
both are Gram matrices of the coefficient matrix across the cut. -/
private theorem norm_regionState_compl {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] (ψ : EuclideanSpace ℂ (∀ v, X v))
    (D : Finset V) : ‖regionState ψ Dᶜ‖ = ‖regionState ψ D‖ := by
  let e : RegionConfig X D ≃ ComplConfig X Dᶜ :=
    { toFun := fun x v ↦ x ⟨v, not_not.mp (mt Finset.mem_compl.mpr v.property)⟩
      invFun := fun x v ↦ x ⟨v, fun h ↦ Finset.mem_compl.mp h v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h : cutMatrix Dᶜ ψ = (cutMatrix D ψ)ᵀ.submatrix (complementEquiv X D).symm e.symm := by
    ext σ τ
    simp only [cutMatrix_apply, submatrix_apply, transpose_apply]
    refine congrArg ψ.ofLp (funext fun v ↦ ?_)
    by_cases hv : v ∈ D
    · rw [cutEquiv_symm_apply_not_mem _ _ (by simpa using hv), cutEquiv_symm_apply_mem _ _ hv]
      rfl
    · rw [cutEquiv_symm_apply_mem _ _ (by simpa using hv), cutEquiv_symm_apply_not_mem _ _ hv]
      rfl
  set C := cutMatrix D ψ
  have h1 : regionState ψ Dᶜ =
      reindex (complementEquiv X D) (complementEquiv X D) (Cᴴ * C)ᵀ := by
    rw [regionState_eq_cutMatrix_mul_conjTranspose, h, conjTranspose_submatrix,
      submatrix_mul_equiv, transpose_mul, reindex_apply]
    rfl
  rw [h1, l2_opNorm_reindex_equiv, l2_opNorm_transpose, l2_opNorm_conjTranspose_mul_self,
    regionState_eq_cutMatrix_mul_conjTranspose, ← l2_opNorm_conjTranspose C,
    ← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose]

/-- **Edge operators of a gapped symmetric ground state.** Let `ψ` be the ground state of a gapped
Hamiltonian on a ring of even length, and let the product of a one-site unitary `v` over the ring
act on `ψ` as a scalar. For every arc `[a, b]` whose length and whose complement have at least
`K (r + 1)` sites there are contractions `A` and `B`, supported on the balls of radius `r` about `a`
and `b`, such that the product of `v` over the arc carries `ψ` to `A B ψ` up to an error
`C (N + 1) e^{-c r}`. The constants depend only on `d`, `J` and `δ`. -/
theorem exists_edgeOperators (d : ℕ) [NeZero d] {J δ : ℝ} (hJ : 0 ≤ J) (hδ : 0 < δ) :
    ∃ (C c : ℝ) (K : ℕ), 0 < C ∧ 0 < c ∧ ∀ {N : ℕ} [NeZero N], Even N →
      ∀ {h : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)},
      IsGappedRingState J δ h ψ → ∀ {v : Matrix (Fin d) (Fin d) ℂ}, v ∈ unitaryGroup (Fin d) ℂ →
      ∀ {χ : ℂ}, toEuclideanLin (piKronecker fun _ : Fin N ↦ v) ψ = χ • ψ →
      ∀ (a b : Fin N) (r : ℕ), a.val + K * (r + 1) ≤ b.val → b.val + K * (r + 1) ≤ a.val + N →
      ∃ A ∈ supportedOperators (fun _ : Fin N ↦ Fin d) (graphBall (SimpleGraph.cycleGraph N) a r),
        ∃ B ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
          (graphBall (SimpleGraph.cycleGraph N) b r), ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
        ‖toEuclideanLin (regionOp v (Finset.Icc a b)) ψ - toEuclideanLin (A * B) ψ‖ ≤
          C * (N + 1) * Real.exp (-(c * r)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hunit⟩ := exists_unitary_norm_sub_regionOp_le d hJ hδ
  obtain ⟨C₁, c₁, hC₁, hc₁, hcorr⟩ := exists_hasCorrelationsLE d (J := J) hδ
  obtain ⟨p, hp, hpn⟩ := exists_le_norm_regionState d hJ hδ
  -- the distance of the regions, in units of `r + 1`
  set L : ℝ := Real.log d
  have hL : 0 ≤ L := Real.log_natCast_nonneg d
  obtain ⟨k, hk⟩ := exists_nat_ge ((12 * L + 2) / c₁)
  replace hk : 12 * L + 2 ≤ c₁ * k := (div_le_iff₀' hc₁).mp hk
  set c : ℝ := min (c₀ / 2) (1 / 2)
  have hc : 0 < c := by positivity
  set M : ℝ := (24 * C₀ + 20 * √C₁) * (1 + 1 / p)
  have hM : 0 < M := by positivity
  refine ⟨√M + C₀ + 2 * C₁, c, 2 * k + 8, by positivity, hc,
    fun {N _} hN {h ψ} hψ {v} hv {χ} hχ a b r hab hba ↦ ?_⟩
  set G := SimpleGraph.cycleGraph N
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hab' : a.val + 2 * (k * (r + 1)) + 8 * r + 8 ≤ b.val := by
    have : (2 * k + 8) * (r + 1) = 2 * (k * (r + 1)) + 8 * r + 8 := by ring
    omega
  have hba' : b.val + 2 * (k * (r + 1)) + 8 * r + 8 ≤ a.val + N := by
    have : (2 * k + 8) * (r + 1) = 2 * (k * (r + 1)) + 8 * r + 8 := by ring
    omega
  set s : ℕ := k * (r + 1) with hs
  -- the two halves of the arc
  let m : Fin N := ⟨(a.val + b.val) / 2, by omega⟩
  let m' : Fin N := ⟨(a.val + b.val) / 2 - 1, by omega⟩
  have hm : m.val = (a.val + b.val) / 2 := rfl
  have hm' : m'.val = (a.val + b.val) / 2 - 1 := rfl
  have hdisj : Disjoint (Finset.Icc m b) (Finset.Icc a m') := by
    refine Finset.disjoint_left.mpr fun x hx hx' ↦ ?_
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx hx'
    omega
  have hunion : Finset.Icc a b = Finset.Icc m b ∪ Finset.Icc a m' := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def]
    omega
  set U₂ := regionOp v (Finset.Icc m b)
  have hU₂ : U₂ ∈ unitaryGroup (Fin N → Fin d) ℂ := regionOp_mem_unitaryGroup hv _
  -- the unitaries near the ends of the arcs
  set e : ℝ := C₀ * (N + 1) * Real.exp (-(c₀ * r))
  have he : 0 ≤ e := by positivity
  obtain ⟨W, hWu, hWs, hW⟩ := hunit hN hψ hv hχ a b r
  obtain ⟨Y, hYu, hYs, hY⟩ := hunit hN hψ hv hχ m b r
  obtain ⟨X, hXu, hXs, hX⟩ := hunit hN hψ hv hχ a m' r
  set A₀ := graphBall G a r
  set B₀ := graphBall G b r
  set D₀ := graphBall G m (r + 1)
  -- the distances of the balls
  have hsep : ∀ {x y : Fin N} {r₁ r₂ : ℕ}, r₁ ≤ r + 1 → r₂ ≤ r + 1 →
      (x.val + s + 2 * r + 3 ≤ y.val ∧ y.val + s + 2 * r + 3 ≤ x.val + N ∨
        y.val + s + 2 * r + 3 ≤ x.val ∧ x.val + s + 2 * r + 3 ≤ y.val + N) →
      ∀ z ∈ graphBall G x r₁, ∀ w ∈ graphBall G y r₂, w ∉ graphBall G z s := by
    intro x y r₁ r₂ h1 h2 h3 z hz w hw hzw
    rw [mem_graphBall_cycleGraph_iff_val] at hz hw hzw
    have := x.isLt; have := y.isLt; have := z.isLt; have := w.isLt
    omega
  have hAB := hsep (x := a) (y := b) (r₁ := r) (r₂ := r) (by omega) (by omega) (by omega)
  have hAD := hsep (x := a) (y := m) (r₁ := r) (r₂ := r + 1) (by omega) (by omega) (by omega)
  have hDB := hsep (x := m) (y := b) (r₁ := r + 1) (r₂ := r) (by omega) (by omega) (by omega)
  have hBD := hsep (x := b) (y := m) (r₁ := r) (r₂ := r + 1) (by omega) (by omega) (by omega)
  have hdis : ∀ {S T : Finset (Fin N)}, (∀ z ∈ S, ∀ w ∈ T, w ∉ graphBall G z s) →
      Disjoint S T := fun {S T} h ↦ Finset.disjoint_left.mpr fun x hx hx' ↦
    h x hx x hx' (mem_graphBall_cycleGraph_iff_val.mpr (Or.inl ⟨by omega, by omega⟩))
  set η : ℝ := C₁ * (N + 1) * Real.exp (-(c₁ * s))
  have hη : 0 ≤ η := by positivity
  have hcor : ∀ {S T : Finset (Fin N)}, (∀ z ∈ S, ∀ w ∈ T, w ∉ graphBall G z s) →
      HasCorrelationsLE (X := fun _ ↦ Fin d) ψ S T η := fun h ↦
    hcorr hψ fun x hx y hy ↦ le_edist_of_notMem (h x hx y hy)
  have hs1 : 12 * L * (r + 1) + 2 * (r + 1) ≤ c₁ * s := by
    rw [hs]; push_cast
    nlinarith
  -- if the correlations are not small, the bound is trivial
  by_cases hη1 : 1 < η
  · have h1 : ‖(1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)‖ ≤ 1 :=
      CStarRing.norm_le_one_of_mem_unitary (one_mem _)
    refine ⟨1, one_mem _, 1, one_mem _, h1, h1, ?_⟩
    have h2 : η ≤ C₁ * (N + 1) * Real.exp (-(c * r)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h3 : c * r ≤ 1 / 2 * r := by gcongr; exact min_le_right _ _
      have h4 : 0 ≤ 12 * L * (r + 1) := by positivity
      linarith
    have h5 : 0 ≤ (√M + C₀) * (N + 1) * Real.exp (-(c * r)) := by positivity
    calc _ ≤ ‖toEuclideanLin (regionOp v (Finset.Icc a b)) ψ‖ +
          ‖toEuclideanLin (1 * 1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) ψ‖ := norm_sub_le _ _
      _ = 2 := by
          rw [norm_regionOp_apply hv, Matrix.mul_one, toEuclideanLin_one_apply, hψ.norm_eq_one]
          norm_num
      _ ≤ _ := by linarith
  rw [not_lt] at hη1
  have hcard : ∀ {x : Fin N} {r₁ : ℕ}, r₁ ≤ r + 1 → (Fintype.card
      (RegionConfig (fun _ : Fin N ↦ Fin d) (graphBall G x r₁)) : ℝ) ≤
        Real.exp (3 * L * (r + 1)) := by
    intro x r₁ hr₁
    have h1 := card_graphBall_cycleGraph_le x r₁
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    rw [card_regionConfig (X := fun _ : Fin N ↦ Fin d), Finset.prod_const, Fintype.card_fin]
    push_cast
    calc (d : ℝ) ^ (graphBall G x r₁).card ≤ (d : ℝ) ^ (3 * (r + 1)) :=
          pow_le_pow_right₀ hd (h1.trans (by omega))
      _ = Real.exp L ^ (3 * (r + 1)) := by rw [Real.exp_log (zero_lt_one.trans_le hd)]
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hU₂1 : ‖U₂‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hU₂
  -- the operator near the first end and near the middle
  set X' := U₂ * X * U₂ᴴ
  have hX'u : X' ∈ unitaryGroup (Fin N → Fin d) ℂ :=
    mul_mem (mul_mem hU₂ hXu) (Unitary.star_mem hU₂)
  have hX's : X' ∈ supportedOperators (fun _ : Fin N ↦ Fin d) (A₀ ∪ D₀) := by
    refine regionOp_conj_mem_supportedOperators hv _ _
      (supportedOperators_mono (X := fun _ : Fin N ↦ Fin d) ?_ hXs)
    refine Finset.union_subset_union_right fun x hx ↦ ?_
    rw [mem_graphBall_cycleGraph_iff_val] at hx ⊢
    omega
  have hYs' : Y ∈ supportedOperators (fun _ : Fin N ↦ Fin d) (D₀ ∪ B₀) := by
    refine supportedOperators_mono (X := fun _ : Fin N ↦ Fin d) ?_ hYs
    refine Finset.union_subset_union_left fun x hx ↦ ?_
    rw [mem_graphBall_cycleGraph_iff_val] at hx ⊢
    omega
  set φ := toEuclideanLin U₂ ψ
  have hφ : ‖φ‖ = 1 := (norm_regionOp_apply hv _ ψ).trans hψ.norm_eq_one
  have hWXY : ‖toEuclideanLin W ψ - toEuclideanLin (X' * Y) ψ‖ ≤ 3 * e := by
    have h1 : toEuclideanLin X' φ = toEuclideanLin U₂ (toEuclideanLin X ψ) := by
      rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
        show U₂ᴴ * U₂ = 1 from (Unitary.mem_iff.mp hU₂).1, Matrix.mul_one]
    have h2 : toEuclideanLin (regionOp v (Finset.Icc a b)) ψ =
        toEuclideanLin U₂ (toEuclideanLin (regionOp v (Finset.Icc a m')) ψ) := by
      rw [hunion, regionOp_union v hdisj, toEuclideanLin_mul_apply]
    have h3 : ‖toEuclideanLin X' (toEuclideanLin Y ψ - φ)‖ ≤ e :=
      (norm_toEuclideanLin_apply_le_of_norm_le_one
        (CStarRing.norm_le_one_of_mem_unitary hX'u) _).trans hY
    have h4 : ‖toEuclideanLin U₂ (toEuclideanLin X ψ -
        toEuclideanLin (regionOp v (Finset.Icc a m')) ψ)‖ ≤ e :=
      (norm_toEuclideanLin_apply_le_of_norm_le_one hU₂1 _).trans hX
    calc _ = ‖(toEuclideanLin W ψ - toEuclideanLin (regionOp v (Finset.Icc a b)) ψ) -
          toEuclideanLin U₂ (toEuclideanLin X ψ -
            toEuclideanLin (regionOp v (Finset.Icc a m')) ψ) -
          toEuclideanLin X' (toEuclideanLin Y ψ - φ)‖ := by
          rw [map_sub, map_sub, h1, h2, toEuclideanLin_mul_apply]
          congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 3 * e := by linarith
  -- a ball that crosses the last site is the complement of an arc
  have hpB : p ≤ ‖regionState (X := fun _ ↦ Fin d) ψ B₀‖ := by
    by_cases hbN : b.val + r < N
    · have hball : B₀ = interval N (b.val - r) (b.val + r + 1) := by
        ext x
        rw [mem_graphBall_cycleGraph_iff_val, mem_interval]
        have := x.isLt
        omega
      rw [hball]; exact hpn hN hψ _ _
    · have hball : B₀ = (interval N (b.val + r + 1 - N) (b.val - r))ᶜ := by
        ext x
        rw [mem_graphBall_cycleGraph_iff_val, Finset.mem_compl, mem_interval]
        have := x.isLt
        have := a.isLt
        have := b.isLt
        omega
      rw [hball]
      exact (hpn hN hψ _ _).trans_eq
        (norm_regionState_compl (X := fun _ ↦ Fin d) ψ _).symm
  obtain ⟨A, hA, B, hB, hA1, hB1, hfin⟩ := exists_contractions_norm_sub_sq_le
    (X := fun _ : Fin N ↦ Fin d) (hdis hAB) (hdis hAD) (hdis hDB) hWs
    (Unitary.mem_iff.mp hWu).1 hX's (CStarRing.norm_le_one_of_mem_unitary hX'u) hYs'
    (CStarRing.norm_le_one_of_mem_unitary hYu) hψ.norm_eq_one hφ (ε := 3 * e) (by positivity)
    hη hη1 hWXY (hY.trans (by linarith)) (hcor hAB) (hcor fun z hz w hw ↦
      (Finset.mem_union.mp hz).elim (fun hz ↦ hAD z hz w hw) fun hz ↦ hBD z hz w hw)
    (hcor hDB) (hasCorrelationsLE_rotated hv hη (hcor hDB) _) (hcard (by omega))
    (hcard (by omega)) (hcard le_rfl)
    (norm_regionState_regionOp_apply_le hv _ _ ψ)
  refine ⟨A, hA, B, hB, hA1, hB1, ?_⟩
  -- the errors
  have hdec : Real.exp (3 * L * (r + 1)) ^ 2 * √η ≤ √C₁ * (N + 1) * Real.exp (-(2 * c * r)) :=
    exp_sq_mul_sqrt_le hC₁.le hN0 hr0 (by linarith [min_le_right (c₀ / 2) (1 / 2)]) hs1
  have hsq : ‖toEuclideanLin W ψ - toEuclideanLin (A * B) ψ‖ ^ 2 ≤
      M * (N + 1) * Real.exp (-(2 * c * r)) := by
    have h3 : e ≤ C₀ * (N + 1) * Real.exp (-(2 * c * r)) := by
      simp only [e]
      gcongr
      linarith [min_le_left (c₀ / 2) (1 / 2)]
    refine hfin.trans ?_
    calc _ ≤ (8 * (3 * (C₀ * (N + 1) * Real.exp (-(2 * c * r)))) +
          20 * (√C₁ * (N + 1) * Real.exp (-(2 * c * r)))) * (1 + 1 / p) := by
          rw [mul_assoc 20]
          gcongr
      _ = _ := by simp only [M]; ring
  have h1 := le_of_sq_le hM.le N r hsq
  have h2 : e ≤ C₀ * (N + 1) * Real.exp (-(c * r)) := by
    simp only [e]
    gcongr
    exact (min_le_left _ _).trans (by linarith)
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (toEuclideanLin W ψ) _
    _ ≤ C₀ * (N + 1) * Real.exp (-(c * r)) + √M * (N + 1) * Real.exp (-(c * r)) :=
        add_le_add ((norm_sub_rev _ _).trans_le (hW.trans h2)) h1
    _ ≤ _ := by
        have : 0 ≤ 2 * C₁ * (N + 1) * Real.exp (-(c * r)) := by positivity
        linarith

end MPSTensor
