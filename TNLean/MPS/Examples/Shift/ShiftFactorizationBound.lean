/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.RegionExpectation
public import TNLean.MPS.Examples.Shift.Shift
import QICLean.ManyBody.Sites.CutMatrix

/-!
# The shift is far from unitaries with little transport across a cut

Let `A` be a region, `P` a unitary whose adjoint action preserves the operators supported on
`A`, and `W₁`, `W₂` unitaries supported on disjoint regions `K` and `K'`. The adjoint action
of `P W₁ W₂` can bring at most the operators of `A ∩ K` from `K` into `A`. A unitary `S` that
brings all operators of a region `D ⊆ K` with more sites than `A ∩ K` into `A` is therefore at
operator-norm distance at least `1/4` from `P W₁ W₂`. This is the counting of transported
information behind the index theorem of Gross, Nesme, Vogts and Werner (arXiv:0910.3675), in a
form that is stable in the operator norm.

The right shift on a ring brings the operators supported on `D` to those supported on the
translate of `D` by one site.

## Main results

* `MPOTensor.quarter_le_norm_sub_mul_mul` — the distance bound.
* `MPOTensor.rightShift_conj_mem_supportedOperators` — the action of the right shift on
  supported operators.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open ManyBody

namespace MPOTensor

section Obstruction

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The expectation onto `K` of an operator supported on `A` is supported on `A ∩ K`. -/
theorem regionExpectation_mem_supportedOperators_inter {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {A K : Finset V} {z : Matrix (Config X) (Config X) ℂ}
    (hz : z ∈ supportedOperators X A) :
    regionExpectation K z ∈ supportedOperators X (A ∩ K) := by
  have hE := regionExpectation_mem_supportedOperators K z
  rw [mem_supportedOperators_iff]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · by_cases hK : v ∈ K
    · have hA : v ∉ A := fun h ↦ hv (Finset.mem_inter.mpr ⟨h, hK⟩)
      rw [regionExpectation_apply]
      split_ifs with h
      · rw [Finset.sum_eq_zero, mul_zero]
        intro y _
        refine apply_eq_zero_of_mem_supportedOperators hz hA ?_
        simpa [cutEquiv, hK] using hne
      · rw [mul_zero]
    · exact apply_eq_zero_of_mem_supportedOperators hE hK hne
  · have h3' : ∀ v ∉ K, σ v = τ v := fun v hv ↦ h3 v fun h ↦ hv (Finset.mem_inter.mp h).2
    have h4' : ∀ v ∉ K, σ' v = τ' v := fun v hv ↦ h4 v fun h ↦ hv (Finset.mem_inter.mp h).2
    rw [regionExpectation_apply, regionExpectation_apply, ite_eq_left h3',
      ite_eq_left h4']
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine (mem_supportedOperators_iff.mp hz).2 _ _ _ _ ?_ ?_ ?_ ?_ <;> intro v hv <;>
      by_cases hK : v ∈ K
    · simpa [cutEquiv, hK] using h1 v (Finset.mem_inter.mpr ⟨hv, hK⟩)
    · simp [cutEquiv, hK]
    · simpa [cutEquiv, hK] using h2 v (Finset.mem_inter.mpr ⟨hv, hK⟩)
    · simp [cutEquiv, hK]
    · simpa [cutEquiv, hK] using h3 v fun h ↦ hv (Finset.mem_inter.mp h).1
    · simp [cutEquiv, hK]
    · simpa [cutEquiv, hK] using h4 v fun h ↦ hv (Finset.mem_inter.mp h).1
    · simp [cutEquiv, hK]

/-- If `D` has more sites than `G`, conjugation by any matrix `W` sends some nonzero operator
supported on `D` to an operator with zero expectation onto `G`. -/
theorem exists_ne_zero_regionExpectation_conj_eq_zero (hq : 2 ≤ q) {D G : Finset V}
    (hcard : G.card < D.card) (W : Matrix (V → Fin q) (V → Fin q) ℂ) :
    ∃ x ∈ supportedOperators (fun _ : V ↦ Fin q) D, x ≠ 0 ∧
      regionExpectation (X := fun _ : V ↦ Fin q) G (W * x * Wᴴ) = 0 := by
  classical
  have : NeZero q := ⟨by omega⟩
  let F : Matrix (RegionConfig (fun _ : V ↦ Fin q) D) (RegionConfig (fun _ : V ↦ Fin q) D) ℂ →ₗ[ℂ]
      Matrix (RegionConfig (fun _ : V ↦ Fin q) G) (RegionConfig (fun _ : V ↦ Fin q) G) ℂ :=
    { toFun := fun M ↦ Matrix.of fun a b ↦ ∑ y : ComplConfig (fun _ : V ↦ Fin q) G,
        (W * place D M * Wᴴ) ((cutEquiv (fun _ : V ↦ Fin q) G).symm (a, y))
          ((cutEquiv (fun _ : V ↦ Fin q) G).symm (b, y))
      map_add' := fun M M' ↦ by
        ext a b
        simp [place_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        ext a b
        simp [place_smul, Finset.mul_sum] }
  have hker : LinearMap.ker F ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    have hc (E : Finset V) : Fintype.card (RegionConfig (fun _ : V ↦ Fin q) E) = q ^ E.card := by
      refine (Fintype.card_congr (Equiv.refl _)).trans
        ((card_regionConfig (X := fun _ : V ↦ Fin q) E).trans ?_)
      simp
    rw [Module.finrank_matrix, Module.finrank_matrix, Module.finrank_self, mul_one, mul_one,
      hc, hc]
    exact Nat.mul_lt_mul'' (Nat.pow_lt_pow_right hq hcard) (Nat.pow_lt_pow_right hq hcard)
  obtain ⟨M, hM, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨place D M, place_mem_supportedOperators M, fun h ↦ hM0 ?_, ?_⟩
  · exact place_injective D (h.trans place_zero.symm)
  · have h : F M = 0 := hM
    change _ • place G (F M) = 0
    rw [h, place_zero, smul_zero]

/-- **The distance to unitaries with little transport.** Let the adjoint action of the unitary
`P` preserve the operators supported on `A`, and let `W₁` and `W₂` be unitaries supported on
the disjoint regions `K` and `K'`. If the unitary `S` brings every operator supported on
`D ⊆ K` into `A` and `D` has more sites than `A ∩ K`, then `‖S - P W₁ W₂‖ ≥ 1/4`. -/
theorem quarter_le_norm_sub_mul_mul (hq : 2 ≤ q) {A K K' D : Finset V} (hDK : D ⊆ K)
    (hKK' : Disjoint K K') (hcard : (A ∩ K).card < D.card)
    {S P W₁ W₂ : Matrix (V → Fin q) (V → Fin q) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (V → Fin q) ℂ) (hP : P ∈ Matrix.unitaryGroup (V → Fin q) ℂ)
    (hW₁ : W₁ ∈ Matrix.unitaryGroup (V → Fin q) ℂ)
    (hW₂ : W₂ ∈ Matrix.unitaryGroup (V → Fin q) ℂ)
    (hSD : ∀ x ∈ supportedOperators (fun _ : V ↦ Fin q) D,
      S * x * Sᴴ ∈ supportedOperators (fun _ : V ↦ Fin q) A)
    (hPA : ∀ z ∈ supportedOperators (fun _ : V ↦ Fin q) A,
      Pᴴ * z * P ∈ supportedOperators (fun _ : V ↦ Fin q) A)
    (hK : W₁ ∈ supportedOperators (fun _ : V ↦ Fin q) K)
    (hK' : W₂ ∈ supportedOperators (fun _ : V ↦ Fin q) K') :
    1 / 4 ≤ ‖S - P * W₁ * W₂‖ := by
  obtain ⟨x, hxD, hx0, hxG⟩ :=
    exists_ne_zero_regionExpectation_conj_eq_zero hq hcard W₁
  have hxK := supportedOperators_mono hDK hxD
  have hWx : W₂ * x * W₂ᴴ = x := by
    rw [← (commute_of_mem_supportedOperators_of_disjoint hxK hK' hKK').eq, Matrix.mul_assoc,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hW₂, Matrix.mul_one]
  set F := P * W₁ * W₂ with hF
  have hFU : F ∈ Matrix.unitaryGroup (V → Fin q) ℂ := mul_mem (mul_mem hP hW₁) hW₂
  set y := W₁ * x * W₁ᴴ with hy
  have hFx : Pᴴ * (F * x * Fᴴ) * P = y := by
    have h1 : F * x * Fᴴ = P * (W₁ * (W₂ * x * W₂ᴴ) * W₁ᴴ) * Pᴴ := by
      simp only [hF, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hPP : Pᴴ * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hP
    rw [h1, hWx]
    calc Pᴴ * (P * (W₁ * x * W₁ᴴ) * Pᴴ) * P
        = (Pᴴ * P) * (W₁ * x * W₁ᴴ) * (Pᴴ * P) := by simp only [Matrix.mul_assoc]
      _ = y := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
  set z := Pᴴ * (S * x * Sᴴ) * P
  have hzA : z ∈ supportedOperators (fun _ : V ↦ Fin q) A := hPA _ (hSD x hxD)
  have hPs : Pᴴ ∈ unitary (Matrix (V → Fin q) (V → Fin q) ℂ) := Unitary.star_mem hP
  have hyz : ‖z - y‖ ≤ 2 * ‖S - F‖ * ‖x‖ := by
    have h1 : z - y = Pᴴ * (S * x * Sᴴ - F * x * Fᴴ) * P := by
      rw [← hFx, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have h2 : S * x * Sᴴ - F * x * Fᴴ = (S - F) * x * Sᴴ + F * x * (S - F)ᴴ := by
      rw [Matrix.conjTranspose_sub]; noncomm_ring
    have hSs : Sᴴ ∈ unitary (Matrix (V → Fin q) (V → Fin q) ℂ) := Unitary.star_mem hS
    rw [h1, CStarRing.norm_mul_mem_unitary _ hP, CStarRing.norm_mem_unitary_mul _ hPs, h2]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mul_mem_unitary _ hSs, Matrix.mul_assoc F,
      CStarRing.norm_mem_unitary_mul _ hFU]
    have h3 := norm_mul_le (S - F) x
    have h4 := norm_mul_le x (S - F)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h4
    linarith
  have hyK : y ∈ supportedOperators (fun _ : V ↦ Fin q) K :=
    mul_mem (mul_mem hK hxK) (star_mem hK)
  set z' := regionExpectation (X := fun _ : V ↦ Fin q) K z
  have hz' : z' ∈ supportedOperators (fun _ : V ↦ Fin q) (A ∩ K) :=
    regionExpectation_mem_supportedOperators_inter hzA
  have hz'y : ‖z' - y‖ ≤ ‖z - y‖ := by
    have h := norm_regionExpectation_le (D := K) (z - y)
    rwa [regionExpectation_sub, regionExpectation_of_mem_supportedOperators hyK] at h
  have hz'0 : ‖z'‖ ≤ ‖z' - y‖ := by
    have h := norm_regionExpectation_le (D := A ∩ K) (z' - y)
    rwa [regionExpectation_sub, regionExpectation_of_mem_supportedOperators hz', hxG,
      sub_zero] at h
  have hynorm : ‖y‖ = ‖x‖ := by
    have hWs : W₁ᴴ ∈ unitary (Matrix (V → Fin q) (V → Fin q) ℂ) := Unitary.star_mem hW₁
    rw [hy, CStarRing.norm_mul_mem_unitary _ hWs, CStarRing.norm_mem_unitary_mul _ hW₁]
  have hyle : ‖y‖ ≤ ‖z'‖ + ‖z' - y‖ := by
    have h := norm_sub_le z' (z' - y)
    rwa [sub_sub_cancel] at h
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have : 1 * ‖x‖ ≤ 4 * ‖S - F‖ * ‖x‖ := by linarith
  linarith [le_of_mul_le_mul_right this hxpos]

end Obstruction

/-- **The right shift moves supports by one site.** Conjugation by the periodic operator of the
right-shift tensor sends the operators supported on `D` to operators supported on the translate
of `D` by one site. -/
theorem rightShift_conj_mem_supportedOperators {q N : ℕ} [NeZero N] {D : Finset (Fin N)}
    {x : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ}
    (hx : x ∈ supportedOperators (fun _ : Fin N ↦ Fin q) D) :
    mpo (rightShiftTensor q) N * x * (mpo (rightShiftTensor q) N)ᴴ ∈
      supportedOperators (fun _ : Fin N ↦ Fin q) (D.image (finRotate N)) := by
  have hentry (σ τ : Fin N → Fin q) :
      (mpo (rightShiftTensor q) N * x * (mpo (rightShiftTensor q) N)ᴴ) σ τ =
        x (σ ∘ finRotate N) (τ ∘ finRotate N) := by
    rw [mpo_rightShiftTensor, Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    simp only [Matrix.submatrix_apply, id_eq]
    rfl
  have hD {v : Fin N} : finRotate N v ∈ D.image (finRotate N) ↔ v ∈ D := by simp
  rw [mem_supportedOperators_iff]
  simp only [hentry]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (finRotate N).surjective v
    exact apply_eq_zero_of_mem_supportedOperators hx (fun h ↦ hv (hD.mpr h)) hne
  · exact (mem_supportedOperators_iff.mp hx).2 _ _ _ _ (fun v hv ↦ h1 _ (hD.mpr hv))
      (fun v hv ↦ h2 _ (hD.mpr hv)) (fun v hv ↦ h3 _ fun h ↦ hv (hD.mp h))
      (fun v hv ↦ h4 _ fun h ↦ hv (hD.mp h))

end MPOTensor
