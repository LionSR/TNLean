/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.QuasiLocalFlow.ApproximateEdgeFamily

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

private theorem dress_apply_aux {u k₁ k₂ L R : M} (hu : star u * u = 1) (h₁ : star k₁ * k₁ = 1)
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

private theorem dress_mul_aux {u v k₁ k₂ L L' L'' : M} (hu : star u * u = 1)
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

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

/-- A unitary operator has norm at most one. -/
theorem ContinuousLinearMap.norm_le_one_of_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : T ∈ unitary (E →L[ℂ] E)) :
    ‖T‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hT, one_mul]

omit [∀ n, CompleteSpace (H n)] in
/-- Operators whose distance tends to zero agree approximately on bounded vectors. -/
theorem ApproxEq.of_tendsto_norm_sub {S T : ∀ n, H n →L[ℂ] H n} {v : ∀ n, H n} {C : ℝ}
    (h : Tendsto (fun n ↦ ‖S n - T n‖) l (𝓝 0)) (hv : ∀ n, ‖v n‖ ≤ C) :
    ApproxEq l (fun n ↦ S n (v n)) (fun n ↦ T n (v n)) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h.mul_const C)
  rw [← sub_apply]
  exact ((S n - T n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))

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
  have uu : ∀ g n, star (u g n) * u g n = 1 := fun g n ↦ (Unitary.mem_iff.mp (hu g n)).1
  have k₁ : ∀ n, star (K₁ n) * K₁ n = 1 := fun n ↦ (Unitary.mem_iff.mp (hK₁' n)).1
  have k₂ : ∀ n, star (K₂ n) * K₂ n = 1 := fun n ↦ (Unitary.mem_iff.mp (hK₂' n)).1
  have hconj : ∀ g n {K : H n →L[ℂ] H n}, K ∈ unitary (H n →L[ℂ] H n) →
      u g n * K * star (u g n) ∈ unitary (H n →L[ℂ] H n) := fun g n K hK ↦
    mul_mem (mul_mem (hu g n) hK) (Unitary.star_mem (hu g n))
  have hbound : ∀ {K : ∀ n, H n →L[ℂ] H n} {M : G → ∀ n, H n →L[ℂ] H n},
      (∀ n, K n ∈ unitary (H n →L[ℂ] H n)) → ∀ g, (∃ C, ∀ n, ‖M g n‖ ≤ C) →
      ∃ C, ∀ n, ‖u g n * K n * star (u g n) * M g n * star (K n)‖ ≤ C := by
    rintro K M hK g ⟨C, hC⟩
    refine ⟨C, fun n ↦ (norm_mul_le _ _).trans ?_⟩
    have h1 := ContinuousLinearMap.norm_le_one_of_mem_unitary (hconj g n (hK n))
    have h2 := ContinuousLinearMap.norm_le_one_of_mem_unitary (Unitary.star_mem (hK n))
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC n)
    calc _ ≤ (‖u g n * K n * star (u g n)‖ * ‖M g n‖) * 1 :=
          mul_le_mul (norm_mul_le _ _) h2 (norm_nonneg _) (by positivity)
      _ ≤ (1 * C) * 1 := by have := hC n; gcongr
      _ = C := by ring
  refine ⟨fun g n ↦ mul_mem (mul_mem (huT₁ g n _ (hK₁ n)) (h.left_mem g n)) (star_mem (hK₁ n)),
    fun g n ↦ mul_mem (mul_mem (huT₂ g n _ (hK₂ n)) (h.right_mem g n)) (star_mem (hK₂ n)),
    fun g ↦ hbound hK₁' g (h.norm_left_le g), fun g ↦ hbound hK₂' g (h.norm_right_le g),
    fun g ↦ ?_, fun g k ↦ ?_⟩
  · have e := fun n ↦ dress_apply_aux (uu g n) (k₁ n) (k₂ n)
      (hcomm n _ (hK₁ n) _ (star_mem (hK₂ n))).symm
      (hcomm n _ (star_mem (hK₁ n)) _ (huT₂ g n _ (hK₂ n)))
      (hcomm n _ (star_mem (hK₁ n)) _ (h.right_mem g n))
      (hcomm n _ (h.left_mem g n) _ (huT₂ g n _ (hK₂ n)))
    have hmap := (h.apply_approxEq g).map (T := fun n ↦ u g n * K₁ n * star (u g n) *
      (u g n * K₂ n * star (u g n))) fun n ↦ ContinuousLinearMap.norm_le_one_of_mem_unitary
        (mul_mem (hconj g n (hK₁' n)) (hconj g n (hK₂' n)))
    have e1 : ∀ n, u g n ((K₁ n * K₂ n) (ψ n)) = (u g n * K₁ n * star (u g n) *
        (u g n * K₂ n * star (u g n))) (u g n (ψ n)) := fun n ↦
      congrArg (fun T : H n →L[ℂ] H n ↦ T (ψ n)) (e n).2
    have e2 := fun n ↦ congrArg (fun T : H n →L[ℂ] H n ↦ T (ψ n)) (e n).1
    simp only [e1]
    exact hmap.trans (Eq.subst (motive := fun w ↦ ApproxEq l w _) (funext e2) (ApproxEq.refl _))
  · have e := fun n ↦ dress_mul_aux (v := u k n) (uu g n) (k₁ n)
      (hcomm n _ (mul_mem (huT₁ g n _ (h.left_mem k n)) (h.left_mem g n)) _ (hK₂ n)).symm
      (hcomm n _ (h.left_mem (g * k) n) _ (hK₂ n)).symm
    have hmap := (h.mul_approxEq g k).map (T := fun n ↦ u g n * u k n * K₁ n *
      star (u g n * u k n) * K₂ n) fun n ↦ ContinuousLinearMap.norm_le_one_of_mem_unitary
        (mul_mem (by rw [← humul]; exact hconj (g * k) n (hK₁' n)) (hK₂' n))
    have e1 := fun n ↦ congrArg (fun T : H n →L[ℂ] H n ↦ T (ψ n)) (e n).1
    have e2 := fun n ↦ congrArg (fun T : H n →L[ℂ] H n ↦ ω g k • T (ψ n)) (e n).2
    simp only [map_smul] at hmap
    simp only [← humul] at e1 e2 hmap
    exact (Eq.subst (motive := fun w ↦ ApproxEq l w _) (funext e1).symm hmap).trans
      (Eq.subst (motive := fun w ↦ ApproxEq l w _) (funext e2) (ApproxEq.refl _))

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
  have ww : ∀ n, star (W n) * W n = 1 := fun n ↦ (Unitary.mem_iff.mp (hW n)).1
  have nW := fun n ↦ ContinuousLinearMap.norm_le_one_of_mem_unitary (hW n)
  have nW' := fun n ↦ ContinuousLinearMap.norm_le_one_of_mem_unitary (Unitary.star_mem (hW n))
  have nu := fun g n ↦ ContinuousLinearMap.norm_le_one_of_mem_unitary (hu g n)
  have nu' := fun g n ↦ ContinuousLinearMap.norm_le_one_of_mem_unitary (Unitary.star_mem (hu g n))
  -- phases can be removed
  have phase : ∀ {v w : ∀ n, H n}, ApproxEq l (fun n ↦ θ n • v n) (fun n ↦ θ n • w n) →
      ApproxEq l v w := fun {v w} hvw ↦ by
    simpa only [ApproxEq, ← smul_sub, norm_smul, hθ, one_mul] using hvw
  have bconj : ∀ {A B : ∀ n, H n →L[ℂ] H n} {C : ℝ}, (∀ n, ‖A n‖ ≤ 1) → (∀ n, ‖B n‖ ≤ 1) →
      ∀ {X : ∀ n, H n →L[ℂ] H n}, (∀ n, ‖X n‖ ≤ C) → ∀ n, ‖A n * X n * B n‖ ≤ C := by
    intro A B C hA hB X hX n
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hX n)
    calc _ ≤ ‖A n‖ * ‖X n‖ * ‖B n‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * C * 1 := by have := hA n; have := hB n; have := hX n; gcongr
      _ = C := by ring
  -- vectors `W X ψ`
  have cancel : ∀ n (X : H n →L[ℂ] H n) (v : H n),
      (W n * X * star (W n)) (W n v) = W n (X v) := fun n X v ↦ by
    have := congrArg (fun S : H n →L[ℂ] H n ↦ W n (X (S v))) (ww n)
    simpa using this
  have nθ : ∀ n, ‖θ n • φ n‖ ≤ 1 := fun n ↦ by rw [norm_smul, hθ, one_mul]; exact hφ n
  -- each edge operator of `ψ`, carried by `W`, acts approximately as the one of `φ`
  have step : ∀ {X Y : ∀ n, H n →L[ℂ] H n}, (∃ C, ∀ n, ‖X n‖ ≤ C) →
      Tendsto (fun n ↦ ‖W n * X n * star (W n) - Y n‖) l (𝓝 0) →
      ApproxEq l (fun n ↦ W n (X n (ψ n))) (fun n ↦ θ n • Y n (φ n)) := by
    rintro X Y ⟨C, hC⟩ hXY
    have h1 := hWψ.map (bconj nW nW' hC)
    have h2 := ApproxEq.of_tendsto_norm_sub hXY nθ
    simp only [cancel, map_smul] at h1 h2
    exact h1.trans h2
  have step₂ : ∀ {X Y Z : ∀ n, H n →L[ℂ] H n} {v : ∀ n, H n}, (∃ C, ∀ n, ‖X n‖ ≤ C) →
      (∃ C, ∀ n, ‖Z n‖ ≤ C) → Tendsto (fun n ↦ ‖W n * X n * star (W n) - Y n‖) l (𝓝 0) →
      ApproxEq l (fun n ↦ W n (v n)) (fun n ↦ θ n • Z n (φ n)) →
      ApproxEq l (fun n ↦ W n (X n (v n))) (fun n ↦ θ n • Y n (Z n (φ n))) := by
    rintro X Y Z v ⟨C, hC⟩ ⟨C', hC'⟩ hXY hv
    have h1 := hv.map (bconj nW nW' hC)
    have h2 := ApproxEq.of_tendsto_norm_sub (v := fun n ↦ θ n • Z n (φ n)) (C := C') hXY
      fun n ↦ by
        rw [norm_smul, hθ, one_mul]
        have hC0 : 0 ≤ C' := (norm_nonneg _).trans (hC' n)
        exact ((Z n).le_of_opNorm_le (hC' n) _).trans
          (mul_le_of_le_one_right hC0 (hφ n))
    simp only [cancel, map_smul] at h1 h2
    exact h1.trans h2
  have uW : ∀ g n (v : H n), u g n (W n v) = W n (u g n v) := fun g n v ↦
    congrArg (fun S : H n →L[ℂ] H n ↦ S v) (hWu g n).eq
  refine ⟨hL', hR', hL'b, hR'b, fun g ↦ phase ?_, fun g k ↦ phase ?_⟩
  · have a1 := hWψ.map (nu g)
    have a2 := (h.apply_approxEq g).map nW
    have a3 := step₂ (h.norm_left_le g) (hR'b g) (hLL' g) (step (h.norm_right_le g) (hRR' g))
    simp only [map_smul, uW] at a1
    exact a1.symm.trans (a2.trans a3)
  · -- the conjugated operators `u g (W L k W⁻¹) (u g)⁻¹`
    have hc : Tendsto (fun n ↦ ‖W n * (u g n * L k n * star (u g n)) * star (W n) -
        u g n * L' k n * star (u g n)‖) l (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hLL' k)
      have hs : star (u g n) * star (W n) = star (W n) * star (u g n) := by
        rw [← star_mul, ← star_mul, (hWu g n).eq]
      have e : W n * (u g n * L k n * star (u g n)) * star (W n) - u g n * L' k n * star (u g n) =
          u g n * (W n * L k n * star (W n) - L' k n) * star (u g n) := by
        rw [mul_sub, sub_mul]
        congr 1
        calc _ = W n * u g n * L k n * (star (u g n) * star (W n)) := by simp only [mul_assoc]
          _ = _ := by rw [hs, ← (hWu g n).eq]; simp only [mul_assoc]
      rw [e]
      calc _ ≤ ‖u g n‖ * ‖W n * L k n * star (W n) - L' k n‖ * ‖star (u g n)‖ :=
            (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖W n * L k n * star (W n) - L' k n‖ * 1 := by
            have := nu g n; have := nu' g n; gcongr
        _ = _ := by ring
    obtain ⟨C, hC⟩ := h.norm_left_le k
    have a1 := step₂ ⟨C, bconj (nu g) (nu' g) hC⟩ (hL'b g) hc
      (step (h.norm_left_le g) (hLL' g))
    have a2 := (h.mul_approxEq g k).map nW
    have a3 := (step (h.norm_left_le (g * k)) (hLL' (g * k))).smul (ω g k)
    simp only [map_smul] at a2
    refine a1.symm.trans (a2.trans (a3.trans ?_))
    simpa only [smul_comm (ω g k)] using ApproxEq.refl (l := l) fun n ↦
      θ n • ω g k • L' (g * k) n (φ n)

end IsApproxEdgeFamily
