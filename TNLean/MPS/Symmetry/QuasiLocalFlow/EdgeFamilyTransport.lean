/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.QuasiLocalFlow.ApproximateEdgeFamily
import QICLean.Analysis.Exponential.HermitianUnitaryPath

/-!
# Transport of approximate edge operators

Approximate edge operators for the vectors `φ` and the symmetries `u g`, in the sense of
`IsApproxEdgeFamily`, are carried to other vectors by two kinds of unitaries, without a change of
the factor system.

* `IsApproxEdgeFamily.dress`: by a product `K₁ K₂` of unitaries of the two algebras at the two
  ends, which need not commute with the symmetries.
* `IsApproxEdgeFamily.conj`: by unitaries `W` that commute with the symmetries, when the
  conjugates of the edge operators are close to operators of two other algebras.

A quasi-local evolution that commutes with the symmetry is, up to a small error, a product of
these two kinds. The formulation for sequences of finite systems with errors is this library's
own; for split states of the infinite chain see Ogata, arXiv:1810.01045.

## References

* Ogata, arXiv:1810.01045.
* Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, for the quasi-local evolutions to
  which the statements apply.
-/

@[expose] public section

open scoped InnerProductSpace Topology
open Filter

section Algebra

variable {M : Type*} [Monoid M] [StarMul M]

/-- Two dressed edge operators, multiplied in order and applied to the dressed vector, act as the
dressing of the product of the bare ones; the second identity splits the dressing itself. -/
theorem dress_apply_aux {u k₁ k₂ L R : M} (hu : star u * u = 1) (h₁ : star k₁ * k₁ = 1)
    (h₂ : star k₂ * k₂ = 1) (c₁ : Commute (star k₂) k₁) (c₂ : Commute (star k₁) (u * k₂ * star u))
    (c₃ : Commute (star k₁) R) (c₄ : Commute L (u * k₂ * star u)) :
    u * k₁ * star u * L * star k₁ * (u * k₂ * star u * R * star k₂) * (k₁ * k₂) =
        u * k₁ * star u * (u * k₂ * star u) * (L * R) ∧
      u * (k₁ * k₂) = u * k₁ * star u * (u * k₂ * star u) * u := by
  constructor
  · set p₁ := u * k₁ * star u
    set p₂ := u * k₂ * star u
    calc p₁ * L * star k₁ * (p₂ * R * star k₂) * (k₁ * k₂)
        = p₁ * L * (star k₁ * p₂) * R * (star k₂ * k₁) * k₂ := by simp only [mul_assoc]
      _ = p₁ * L * p₂ * (star k₁ * R) * k₁ * (star k₂ * k₂) := by
          rw [c₂.eq, c₁.eq]; simp only [mul_assoc]
      _ = p₁ * (L * p₂) * R * (star k₁ * k₁) := by
          rw [c₃.eq, h₂]; simp only [mul_assoc, mul_one]
      _ = p₁ * p₂ * (L * R) := by rw [c₄.eq, h₁]; simp only [mul_assoc, mul_one]
  · calc u * (k₁ * k₂) = u * k₁ * 1 * k₂ * 1 := by simp only [mul_assoc, mul_one]
      _ = _ := by rw [← hu]; simp only [mul_assoc]

/-- The multiplication rule of the left edge operators is unchanged by the dressing, for the
product of two group elements and for one. -/
theorem dress_mul_aux {u v k₁ k₂ L L' L'' : M} (hu : star u * u = 1)
    (h₁ : star k₁ * k₁ = 1) (c₁ : Commute k₂ (u * L' * star u * L)) (c₂ : Commute k₂ L'') :
    u * (v * k₁ * star v * L' * star k₁) * star u * (u * k₁ * star u * L * star k₁) * (k₁ * k₂) =
        u * v * k₁ * star (u * v) * k₂ * (u * L' * star u * L) ∧
      u * v * k₁ * star (u * v) * L'' * star k₁ * (k₁ * k₂) =
        u * v * k₁ * star (u * v) * k₂ * L'' := by
  constructor
  · calc _ = u * v * k₁ * star v * L' * (star k₁ * (star u * u) * k₁) * star u * L *
          (star k₁ * k₁) * k₂ := by simp only [mul_assoc]
      _ = u * v * k₁ * star v * 1 * L' * star u * L * k₂ := by
          rw [hu, mul_one, h₁, mul_one, mul_one, mul_one]
      _ = u * v * k₁ * star (u * v) * (u * L' * star u * L * k₂) := by
          rw [← hu, star_mul]; simp only [mul_assoc]
      _ = _ := by rw [← c₁.eq]; simp only [mul_assoc]
  · calc _ = u * v * k₁ * star (u * v) * L'' * (star k₁ * k₁) * k₂ := by simp only [mul_assoc]
      _ = u * v * k₁ * star (u * v) * (L'' * k₂) := by
          rw [h₁]; simp only [mul_assoc, one_mul]
      _ = _ := by rw [← c₂.eq]; simp only [mul_assoc]

end Algebra

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {u v K₁ K₂ L L' L'' R W X X' : H →L[ℂ] H}

/-- Dressing by unitaries at the two ends does not increase the error of the edge operators. -/
theorem norm_dress_apply_sub_le (hu : u ∈ unitary (H →L[ℂ] H)) (hK₁ : K₁ ∈ unitary (H →L[ℂ] H))
    (hK₂ : K₂ ∈ unitary (H →L[ℂ] H)) (c₁ : Commute (star K₂) K₁)
    (c₂ : Commute (star K₁) (u * K₂ * star u)) (c₃ : Commute (star K₁) R)
    (c₄ : Commute L (u * K₂ * star u)) (ψ : H) :
    ‖u ((K₁ * K₂) ψ) - (u * K₁ * star u * L * star K₁)
      ((u * K₂ * star u * R * star K₂) ((K₁ * K₂) ψ))‖ ≤ ‖u ψ - L (R ψ)‖ := by
  obtain ⟨e1, e2⟩ := dress_apply_aux (Unitary.mem_iff.mp hu).1 (Unitary.mem_iff.mp hK₁).1
    (Unitary.mem_iff.mp hK₂).1 c₁ c₂ c₃ c₄
  have e1' := congrArg (fun T : H →L[ℂ] H ↦ T ψ) e1
  have e2' := congrArg (fun T : H →L[ℂ] H ↦ T ψ) e2
  have hT : u * K₁ * star u * (u * K₂ * star u) ∈ unitary (H →L[ℂ] H) :=
    mul_mem (mul_mem (mul_mem hu hK₁) (Unitary.star_mem hu))
      (mul_mem (mul_mem hu hK₂) (Unitary.star_mem hu))
  refine ((congrArg norm (congrArg₂ (· - ·) e2' e1')).trans ?_).le
  exact (congrArg norm (map_sub (u * K₁ * star u * (u * K₂ * star u)) (u ψ) (L (R ψ))).symm).trans
    (ContinuousLinearMap.norm_map_of_mem_unitary hT _)

/-- Dressing by unitaries at the two ends does not increase the error of the product of two edge
operators. -/
theorem norm_dress_mul_sub_le (hu : u ∈ unitary (H →L[ℂ] H)) (hv : v ∈ unitary (H →L[ℂ] H))
    (hK₁ : K₁ ∈ unitary (H →L[ℂ] H)) (hK₂ : K₂ ∈ unitary (H →L[ℂ] H))
    (c₁ : Commute K₂ (u * L' * star u * L)) (c₂ : Commute K₂ L'') (c : ℂ) (ψ : H) :
    ‖(u * (v * K₁ * star v * L' * star K₁) * star u)
        ((u * K₁ * star u * L * star K₁) ((K₁ * K₂) ψ)) -
      c • (u * v * K₁ * star (u * v) * L'' * star K₁) ((K₁ * K₂) ψ)‖ ≤
      ‖(u * L' * star u) (L ψ) - c • L'' ψ‖ := by
  obtain ⟨e1, e2⟩ := dress_mul_aux (v := v) (Unitary.mem_iff.mp hu).1 (Unitary.mem_iff.mp hK₁).1
    c₁ c₂
  have e1' := congrArg (fun T : H →L[ℂ] H ↦ T ψ) e1
  have e2' := congrArg (fun T : H →L[ℂ] H ↦ c • T ψ) e2
  have huv := mul_mem hu hv
  have hT : u * v * K₁ * star (u * v) * K₂ ∈ unitary (H →L[ℂ] H) :=
    mul_mem (mul_mem (mul_mem huv hK₁) (Unitary.star_mem huv)) hK₂
  refine ((congrArg norm (congrArg₂ (· - ·) e1' e2')).trans ?_).le
  refine (congrArg norm ?_).trans (ContinuousLinearMap.norm_map_of_mem_unitary hT _)
  rw [map_sub, map_smul]
  rfl

/-- If `W` carries `v` close to `θ w` and conjugation by `W` carries `X` close to `X'`, then `W`
carries `X v` close to `θ X' w`. -/
theorem norm_apply_sub_smul_apply_le (hW : W ∈ unitary (H →L[ℂ] H)) (θ : ℂ) (v w : H) :
    ‖W (X v) - θ • X' w‖ ≤ ‖W * X * star W - X'‖ * ‖v‖ + ‖X'‖ * ‖W v - θ • w‖ := by
  have e1 : (W * X * star W) (W v) = W (X v) := by
    simpa using congrArg (fun S : H →L[ℂ] H ↦ W (X (S v))) (Unitary.mem_iff.mp hW).1
  have e : W (X v) - θ • X' w = (W * X * star W - X') (W v) + X' (W v - θ • w) := by
    rw [sub_apply, e1, map_sub, map_smul]
    abel
  rw [e, ← ContinuousLinearMap.norm_map_of_mem_unitary hW v]
  exact (norm_add_le _ _).trans (add_le_add ((W * X * star W - X').le_opNorm _) (X'.le_opNorm _))

/-- Conjugation by a unitary `u` that commutes with `W` does not change the distance of `X'` from
the conjugate of `X` by `W`. -/
theorem norm_conj_conj_sub_conj (hu : u ∈ unitary (H →L[ℂ] H)) (hWu : Commute u W) :
    ‖W * (u * X * star u) * star W - u * X' * star u‖ = ‖W * X * star W - X'‖ := by
  have hs : star u * star W = star W * star u := by
    rw [← star_mul, ← star_mul, hWu.eq]
  have e : W * (u * X * star u) * star W - u * X' * star u =
      u * (W * X * star W - X') * star u := by
    rw [mul_sub, sub_mul]
    congr 1
    calc _ = W * u * X * (star u * star W) := by simp only [mul_assoc]
      _ = _ := by rw [hs, ← hWu.eq]; simp only [mul_assoc]
  rw [e, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

end Operators

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

namespace IsApproxEdgeFamily

variable {G : Type*} [Mul G] {φ ψ : ∀ n, H n} {S₁ S₂ T₁ T₂ : ∀ n, StarSubalgebra ℂ (H n →L[ℂ] H n)}
  {u : G → ∀ n, H n →L[ℂ] H n} {ω : G → G → ℂ} {L R L' R' : G → ∀ n, H n →L[ℂ] H n}

/-- **Dressing by unitaries at the two ends.** If `L g`, `R g` are approximate edge operators for
`ψ`, and `K₁`, `K₂` are unitaries of the two algebras, then `(u g K₁ (u g)⁻¹) L g K₁⁻¹` and
`(u g K₂ (u g)⁻¹) R g K₂⁻¹` are approximate edge operators for `K₁ K₂ ψ`, with the same factor
system. -/
theorem dress (h : IsApproxEdgeFamily l ψ T₁ T₂ u ω L R)
    (hcomm : ∀ n, ∀ P ∈ T₁ n, ∀ Q ∈ T₂ n, Commute P Q)
    (hu : ∀ g n, u g n ∈ unitary (H n →L[ℂ] H n)) (humul : ∀ g k n, u (g * k) n = u g n * u k n)
    (huT₁ : ∀ g n, ∀ P ∈ T₁ n, u g n * P * star (u g n) ∈ T₁ n)
    (huT₂ : ∀ g n, ∀ P ∈ T₂ n, u g n * P * star (u g n) ∈ T₂ n)
    {K₁ K₂ : ∀ n, H n →L[ℂ] H n} (hK₁ : ∀ n, K₁ n ∈ T₁ n) (hK₂ : ∀ n, K₂ n ∈ T₂ n)
    (hK₁' : ∀ n, K₁ n ∈ unitary (H n →L[ℂ] H n)) (hK₂' : ∀ n, K₂ n ∈ unitary (H n →L[ℂ] H n)) :
    IsApproxEdgeFamily l (fun n ↦ (K₁ n * K₂ n) (ψ n)) T₁ T₂ u ω
      (fun g n ↦ u g n * K₁ n * star (u g n) * L g n * star (K₁ n))
      (fun g n ↦ u g n * K₂ n * star (u g n) * R g n * star (K₂ n)) := by
  have hbound : ∀ {K : ∀ n, H n →L[ℂ] H n} {M : G → ∀ n, H n →L[ℂ] H n},
      (∀ n, K n ∈ unitary (H n →L[ℂ] H n)) → ∀ g, (∃ C, ∀ n, ‖M g n‖ ≤ C) →
      ∃ C, ∀ n, ‖u g n * K n * star (u g n) * M g n * star (K n)‖ ≤ C := by
    rintro K M hK g ⟨C, hC⟩
    refine ⟨C, fun n ↦ ?_⟩
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hK n)), CStarRing.norm_mem_unitary_mul _
      (mul_mem (mul_mem (hu g n) (hK n)) (Unitary.star_mem (hu g n)))]
    exact hC n
  refine ⟨fun g n ↦ mul_mem (mul_mem (huT₁ g n _ (hK₁ n)) (h.left_mem g n)) (star_mem (hK₁ n)),
    fun g n ↦ mul_mem (mul_mem (huT₂ g n _ (hK₂ n)) (h.right_mem g n)) (star_mem (hK₂ n)),
    fun g ↦ hbound hK₁' g (h.norm_left_le g), fun g ↦ hbound hK₂' g (h.norm_right_le g),
    fun g ↦ squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h.apply_approxEq g),
    fun g k ↦ squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h.mul_approxEq g k)⟩
  · exact norm_dress_apply_sub_le (hu g n) (hK₁' n) (hK₂' n)
      (hcomm n _ (hK₁ n) _ (star_mem (hK₂ n))).symm
      (hcomm n _ (star_mem (hK₁ n)) _ (huT₂ g n _ (hK₂ n)))
      (hcomm n _ (star_mem (hK₁ n)) _ (h.right_mem g n))
      (hcomm n _ (h.left_mem g n) _ (huT₂ g n _ (hK₂ n))) (ψ n)
  · simp only [humul]
    exact norm_dress_mul_sub_le (hu g n) (hu k n) (hK₁' n) (hK₂' n)
      (hcomm n _ (mul_mem (huT₁ g n _ (h.left_mem k n)) (h.left_mem g n)) _ (hK₂ n)).symm
      (hcomm n _ (h.left_mem (g * k) n) _ (hK₂ n)).symm (ω g k) (ψ n)

/-- **Conjugation by symmetric unitaries.** Let `W` be unitaries that commute with the symmetries
`u g` and carry `ψ` approximately to `φ`, up to a phase. If `L g`, `R g` are approximate edge
operators for `ψ`, and `L' g`, `R' g` are operators of two other algebras whose distance to the
conjugates of `L g`, `R g` by `W` tends to zero, then `L' g`, `R' g` are approximate edge operators
for `φ`, with the same factor system. -/
theorem conj (h : IsApproxEdgeFamily l ψ T₁ T₂ u ω L R) {W : ∀ n, H n →L[ℂ] H n}
    (hu : ∀ g n, u g n ∈ unitary (H n →L[ℂ] H n)) (hW : ∀ n, W n ∈ unitary (H n →L[ℂ] H n))
    (hWu : ∀ g n, Commute (u g n) (W n)) {θ : ι → ℂ} (hθ : ∀ n, ‖θ n‖ = 1)
    (hφ : ∀ n, ‖φ n‖ ≤ 1)
    (hWψ : ApproxEq l (fun n ↦ W n (ψ n)) (fun n ↦ θ n • φ n))
    (hL' : ∀ g n, L' g n ∈ S₁ n) (hR' : ∀ g n, R' g n ∈ S₂ n)
    (hL'b : ∀ g, ∃ C, ∀ n, ‖L' g n‖ ≤ C) (hR'b : ∀ g, ∃ C, ∀ n, ‖R' g n‖ ≤ C)
    (hLL' : ∀ g, Tendsto (fun n ↦ ‖W n * L g n * star (W n) - L' g n‖) l (𝓝 0))
    (hRR' : ∀ g, Tendsto (fun n ↦ ‖W n * R g n * star (W n) - R' g n‖) l (𝓝 0)) :
    IsApproxEdgeFamily l φ S₁ S₂ u ω L' R' := by
  have nW := fun n ↦ CStarRing.norm_le_one_of_mem_unitary (hW n)
  have nu := fun g n ↦ CStarRing.norm_le_one_of_mem_unitary (hu g n)
  have phase : ∀ {v w : ∀ n, H n}, ApproxEq l (fun n ↦ θ n • v n) (fun n ↦ θ n • w n) →
      ApproxEq l v w := fun {v w} hvw ↦ by
    simpa only [ApproxEq, ← smul_sub, norm_smul, hθ, one_mul] using hvw
  -- an edge operator of `ψ`, carried by `W`, acts approximately as the one of `φ`
  have step : ∀ {X Y : ∀ n, H n →L[ℂ] H n} {v w : ∀ n, H n}, (∃ C, ∀ n, ‖Y n‖ ≤ C) →
      (∃ C, ∀ n, ‖w n‖ ≤ C) → Tendsto (fun n ↦ ‖W n * X n * star (W n) - Y n‖) l (𝓝 0) →
      ApproxEq l (fun n ↦ W n (v n)) (fun n ↦ θ n • w n) →
      ApproxEq l (fun n ↦ W n (X n (v n))) (fun n ↦ θ n • Y n (w n)) := by
    rintro X Y v w ⟨C, hC⟩ ⟨C', hC'⟩ hXY hv
    have nv : ∀ n, ‖v n‖ ≤ C' + ‖W n (v n) - θ n • w n‖ := fun n ↦ by
      have h1 := norm_sub_norm_le (W n (v n)) (θ n • w n)
      rw [ContinuousLinearMap.norm_map_of_mem_unitary (hW n), norm_smul, hθ, one_mul] at h1
      linarith [hC' n]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
      (norm_apply_sub_smul_apply_le (hW n) (θ n) (v n) (w n)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (nv n) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)))) ?_
    simpa using (hXY.mul (hv.const_add C')).add (Tendsto.const_mul C hv)
  have bφ : ∀ {Z : ∀ n, H n →L[ℂ] H n}, (∃ C, ∀ n, ‖Z n‖ ≤ C) → ∃ C, ∀ n, ‖Z n (φ n)‖ ≤ C := by
    rintro Z ⟨C, hC⟩
    exact ⟨C, fun n ↦ ((Z n).le_of_opNorm_le (hC n) _).trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans (hC n)) (hφ n))⟩
  have uW : ∀ g n (v : H n), u g n (W n v) = W n (u g n v) := fun g n v ↦
    congrArg (fun S : H n →L[ℂ] H n ↦ S v) (hWu g n).eq
  refine ⟨hL', hR', hL'b, hR'b, fun g ↦ phase ?_, fun g k ↦ phase ?_⟩
  · have a1 := hWψ.map (nu g)
    simp only [map_smul, uW] at a1
    exact a1.symm.trans (((h.apply_approxEq g).map nW).trans (step (hL'b g) (bφ (hR'b g))
      (hLL' g) (step (hR'b g) ⟨1, hφ⟩ (hRR' g) hWψ)))
  · have hc : Tendsto (fun n ↦ ‖W n * (u g n * L k n * star (u g n)) * star (W n) -
        u g n * L' k n * star (u g n)‖) l (𝓝 0) := by
      simpa only [norm_conj_conj_sub_conj (hu g _) (hWu g _)] using hLL' k
    obtain ⟨C, hC⟩ := hL'b k
    have a1 := step ⟨C, fun n ↦ by
        rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (hu g n)),
          CStarRing.norm_mem_unitary_mul _ (hu g n)]
        exact hC n⟩ (bφ (hL'b g)) hc (step (hL'b g) ⟨1, hφ⟩ (hLL' g) hWψ)
    have a2 := (h.mul_approxEq g k).map nW
    have a3 := (step (hL'b (g * k)) ⟨1, hφ⟩ (hLL' (g * k)) hWψ).smul (ω g k)
    simp only [map_smul] at a2
    exact a1.symm.trans (a2.trans (a3.trans (.of_eq fun n ↦ smul_comm _ _ _)))

end IsApproxEdgeFamily
