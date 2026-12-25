/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ReducedProjectionSumGap
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.Analysis.Norm.PiKroneckerNorm
public import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Algebra.Hermitian.ProjectionMatrixRange

/-!
# Frustration-free gaps under an on-site deformation trivial in the core

Let the local alphabet be graded by a label `sec : α → κ`, and let `h`, `h'` be orthogonal
projections on a window that preserve the labels. Call a configuration *active* if every window
carries an allowed label pattern, and suppose that `h'` is the identity on forbidden patterns.
If an invertible on-site operator `R` preserves the labels, acts as the identity on the label
`c₀`, and carries the kernel of `h` to the kernel of `h'`, and if in every active configuration
all sites outside a set `S` have the label `c₀`, then a gap of `∑ h` over the windows passes to
`∑ h'`. The constant depends on `R` and on the cardinality of `S` only.

For the windows of an open chain or of a ring, `S` consists of the two end sites, so that the
constant does not depend on the length.
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {α κ V W ι : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype ι]

section Grading

variable {sec : α → κ}

private theorem commute_diagonal_of_grading {M : Matrix (V → α) (V → α) ℂ}
    (hM : ∀ σ τ, sec ∘ σ ≠ sec ∘ τ → M σ τ = 0) {f : (V → α) → ℂ}
    (hf : ∀ σ τ, sec ∘ σ = sec ∘ τ → f σ = f τ) : Commute M (diagonal f) := by
  ext σ τ
  rw [mul_diagonal, diagonal_mul]
  by_cases h : sec ∘ σ = sec ∘ τ
  · rw [hf σ τ h, mul_comm]
  · rw [hM σ τ h, zero_mul, mul_zero]

omit [Fintype α] [DecidableEq α] [DecidableEq V] in
private theorem piKronecker_grading {R : Matrix α α ℂ} (hR : ∀ p q, sec p ≠ sec q → R p q = 0)
    (σ τ : V → α) (h : sec ∘ σ ≠ sec ∘ τ) : piKronecker (fun _ : V ↦ R) σ τ = 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ v) (hR _ _ hv)

omit [Fintype α] [DecidableEq W] in
private theorem placeAlong_grading (w : W ↪ V) {h : Matrix (W → α) (W → α) ℂ}
    (hh : ∀ σ τ, sec ∘ σ ≠ sec ∘ τ → h σ τ = 0) (σ τ : V → α) (hst : sec ∘ σ ≠ sec ∘ τ) :
    placeAlong (X := fun _ ↦ α) w h σ τ = 0 := by
  rw [placeAlong_apply]
  split_ifs with hout
  · refine hh _ _ fun heq ↦ hst (funext fun v ↦ ?_)
    by_cases hv : ∃ u, w u = v
    · obtain ⟨u, rfl⟩ := hv
      exact congrFun heq u
    · exact congrArg sec (hout v (not_exists.mp hv))
  · rfl

end Grading

/-- An on-site operator that carries the kernel of `h` into the kernel of `h'` on one window
does so after placement in the volume. -/
theorem placeAlong_mul_piKronecker (w : W ↪ V) {h h' : Matrix (W → α) (W → α) ℂ}
    {R : Matrix α α ℂ}
    (hk : h' * piKronecker (fun _ : W ↦ R) = h' * piKronecker (fun _ : W ↦ R) * h) :
    ∃ Y, placeAlong (X := fun _ ↦ α) w h' * piKronecker (fun _ : V ↦ R) =
      Y * placeAlong (X := fun _ ↦ α) w h := by
  classical
  let w' : {v // ∀ u, w u ≠ v} ↪ V := Function.Embedding.subtype _
  let T := placeAlong (X := fun _ ↦ α) w' (piKronecker fun _ ↦ R)
  have hT : T = piKronecker fun v ↦ if ∀ u, w u ≠ v then R else 1 :=
    placeAlong_piKronecker (X := fun _ ↦ α) _ _ _ (fun u ↦ ite_eq_left u.property) fun v hv ↦
      ite_eq_right fun h ↦ hv ⟨v, h⟩ rfl
  have hW : placeAlong (X := fun _ ↦ α) w (piKronecker fun _ ↦ R) =
      piKronecker fun v ↦ if ∀ u, w u ≠ v then 1 else R :=
    placeAlong_piKronecker (X := fun _ ↦ α) _ _ _
      (fun u ↦ ite_eq_right fun h ↦ h u rfl) fun v hv ↦ ite_eq_left hv
  have hsplit : piKronecker (fun _ : V ↦ R) =
      placeAlong (X := fun _ ↦ α) w (piKronecker fun _ ↦ R) * T := by
    rw [hW, hT, piKronecker_mul]
    congr 1
    funext v
    split_ifs <;> simp
  have hdisj : Disjoint (Finset.univ.map w) (Finset.univ.map w') := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨t, -, ht⟩ := Finset.mem_map.mp hv'
    exact t.property u ht.symm
  refine ⟨placeAlong w (h' * piKronecker fun _ ↦ R) * T, ?_⟩
  have he : placeAlong (X := fun _ ↦ α) w (h' * piKronecker fun _ ↦ R) =
      placeAlong w (h' * piKronecker fun _ ↦ R) * placeAlong w h := by
    rw [← placeAlong_mul, ← hk]
  conv_lhs => rw [hsplit, ← mul_assoc, ← placeAlong_mul, he]
  rw [mul_assoc, mul_assoc,
    (commute_placeAlong_of_disjoint (X := fun _ ↦ α) w hdisj h _).eq]

private theorem isSymmetricProjection_of_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (h : M.IsHermitian) (hi : M * M = M) :
    (toEuclideanLin M).IsSymmetricProjection :=
  ⟨by
    change toEuclideanLin M ∘ₗ toEuclideanLin M = _
    rw [← Matrix.toLpLin_mul_same, hi], isSymmetric_toEuclideanLin_iff.mpr h⟩

private theorem toEuclideanLin_one {n : Type*} [Fintype n] [DecidableEq n] :
    toEuclideanLin (1 : Matrix n n ℂ) = LinearMap.id := by
  ext x i
  simp

section Main

variable (w : ι → W ↪ V) {h h' : Matrix (W → α) (W → α) ℂ} (sec : α → κ) (act : (W → κ) → Prop)
  {R R' : Matrix α α ℂ}

/-- **Uniform gap transport for an on-site deformation trivial in the core.** See the module
docstring; the constant depends on the length only through the bound `k` on the number of sites
whose label may differ from `c₀`. -/
theorem forall_hasEigenvalue_sum_placeAlong_of_active
    (hh : h.IsHermitian) (hi : h * h = h) (hh' : h'.IsHermitian) (hi' : h' * h' = h')
    (hsec : ∀ σ τ, sec ∘ σ ≠ sec ∘ τ → h σ τ = 0)
    (hsec' : ∀ σ τ, sec ∘ σ ≠ sec ∘ τ → h' σ τ = 0)
    (hoff : ∀ σ τ, ¬ act (sec ∘ σ) → h' σ τ = if σ = τ then 1 else 0)
    (hRR' : R * R' = 1)
    (hR : ∀ p q, sec p ≠ sec q → R p q = 0) (hR' : ∀ p q, sec p ≠ sec q → R' p q = 0)
    {c₀ : κ} (hRc : ∀ p q, sec q = c₀ → R p q = if p = q then 1 else 0)
    (hRc' : ∀ p q, sec q = c₀ → R' p q = if p = q then 1 else 0)
    (hk : h' * piKronecker (fun _ : W ↦ R) = h' * piKronecker (fun _ : W ↦ R) * h)
    (hk' : h * piKronecker (fun _ : W ↦ R') = h * piKronecker (fun _ : W ↦ R') * h')
    (S : Finset V) {k : ℕ} (hS : S.card ≤ k)
    (hcore : ∀ σ : V → α, (∀ i, act (sec ∘ σ ∘ w i)) → ∀ v ∉ S, sec (σ v) = c₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue
      (toEuclideanLin (∑ i, placeAlong (X := fun _ ↦ α) (w i) h)) μ → μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (toEuclideanLin (∑ i, placeAlong (X := fun _ ↦ α) (w i) h')) μ →
      μ = 0 ∨ ((min (δ / ((max 1 ‖R'‖ ^ k + 1) ^ 2 * (max 1 ‖R‖ ^ k + 1) ^ 2)) 1 : ℝ) : ℂ) ≤ μ := by
  classical
  let A : (V → α) → Prop := fun σ ↦ ∀ i, act (sec ∘ σ ∘ w i)
  have hA (σ τ : V → α) (hst : sec ∘ σ = sec ∘ τ) : A σ = A τ := by
    have hi (i : ι) : sec ∘ σ ∘ w i = sec ∘ τ ∘ w i := by
      rw [← Function.comp_assoc, hst, Function.comp_assoc]
    simp only [A, hi]
  let Pi : Matrix (V → α) (V → α) ℂ := diagonal fun σ ↦ if A σ then 1 else 0
  have hPi (M : Matrix (V → α) (V → α) ℂ) (hM : ∀ σ τ, sec ∘ σ ≠ sec ∘ τ → M σ τ = 0) :
      Commute M Pi := commute_diagonal_of_grading hM fun σ τ hst ↦ by simp only [hA σ τ hst]
  have hPP : Pi * Pi = Pi := by
    simp only [Pi, diagonal_mul_diagonal]
    congr 1; funext σ; split_ifs <;> simp
  have hPH : Pi.IsHermitian := by
    refine isHermitian_diagonal_iff.mpr fun σ ↦ ?_
    simp only [IsSelfAdjoint]
    split_ifs <;> simp
  let G := piKronecker fun _ : V ↦ R
  let G' := piKronecker fun _ : V ↦ R'
  have hG : Commute G Pi := hPi _ (piKronecker_grading hR)
  have hG' : Commute G' Pi := hPi _ (piKronecker_grading hR')
  have hGG' : G * G' = 1 := by simp only [G, G', piKronecker_mul, hRR', piKronecker_one]
  have hG'G : G' * G = 1 := mul_eq_one_comm.mp hGG'
  let F := G * Pi + (1 - Pi)
  let F' := G' * Pi + (1 - Pi)
  have hprod {G G' : Matrix (V → α) (V → α) ℂ} (hGG' : G * G' = 1) (hG' : Commute G' Pi) :
      (G * Pi + (1 - Pi)) * (G' * Pi + (1 - Pi)) = 1 := by
    have h₁ : G * Pi * (G' * Pi) = Pi := by
      rw [mul_assoc, ← mul_assoc Pi, ← hG'.eq, mul_assoc G', hPP, ← mul_assoc, hGG', one_mul]
    have h₂ : G * Pi * (1 - Pi) = 0 := by rw [mul_assoc, mul_sub, mul_one, hPP, sub_self, mul_zero]
    have h₃ : (1 - Pi) * (G' * Pi) = 0 := by
      rw [hG'.eq, ← mul_assoc, sub_mul, one_mul, hPP, sub_self, zero_mul]
    have h₄ : (1 - Pi) * (1 - Pi) = 1 - Pi := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hPP, sub_self, sub_zero]
    rw [add_mul, mul_add, mul_add, h₁, h₂, h₃, h₄]
    abel
  let e : EuclideanSpace ℂ (V → α) ≃ₗ[ℂ] EuclideanSpace ℂ (V → α) :=
    LinearEquiv.ofLinearMap (toEuclideanLin F) (toEuclideanLin F')
      (by rw [← Matrix.toLpLin_mul_same, hprod hGG' hG', toEuclideanLin_one])
      (by rw [← Matrix.toLpLin_mul_same, hprod hG'G hG, toEuclideanLin_one])
  -- On active configurations the deformation is supported on `S`.
  have hbound {R : Matrix α α ℂ} (hRc : ∀ p q, sec q = c₀ → R p q = if p = q then 1 else 0) :
      ‖piKronecker (fun _ : V ↦ R) * Pi + (1 - Pi)‖ ≤ max 1 ‖R‖ ^ k + 1 := by
    let K : V → Matrix α α ℂ := fun v ↦ if v ∈ S then R else 1
    have hK : piKronecker (fun _ : V ↦ R) * Pi = piKronecker K * Pi := by
      ext σ τ
      simp only [Pi, mul_diagonal]
      by_cases hτ : A τ
      · congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ S
        · simp [K, hv]
        · change R (σ v) (τ v) = _
          rw [hRc _ _ (hcore τ hτ v hv)]
          simp only [K, ite_eq_right hv]
          exact (Matrix.one_apply (α := ℂ)).symm
      · simp [hτ]
    have hdiag (f : (V → α) → ℂ) (hf : ∀ σ, ‖f σ‖ ≤ 1) :
        ‖(diagonal f : Matrix (V → α) (V → α) ℂ)‖ ≤ 1 := by
      rw [l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hf
    have h1 : ‖(1 : Matrix α α ℂ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    have hKn : ‖piKronecker K‖ ≤ max 1 ‖R‖ ^ k := by
      refine (l2_opNorm_piKronecker_le K).trans ?_
      calc ∏ v, ‖K v‖ ≤ ∏ v, if v ∈ S then max 1 ‖R‖ else 1 := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
            by_cases hv : v ∈ S
            · simp [K, hv]
            · simpa [K, hv] using h1
        _ = max 1 ‖R‖ ^ S.card := by simp [Finset.prod_ite_mem]
        _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hS
    have hPin : ‖Pi‖ ≤ 1 := hdiag _ fun σ ↦ by split_ifs <;> simp
    have hPic : ‖1 - Pi‖ ≤ 1 := by
      rw [← diagonal_one, diagonal_sub]
      exact hdiag _ fun σ ↦ by split_ifs <;> simp
    rw [hK]
    refine (norm_add_le _ _).trans (add_le_add ?_ hPic)
    exact (norm_mul_le _ _).trans <| (mul_le_mul hKn hPin (norm_nonneg _) (by positivity)).trans
      (mul_one _).le
  have hproj {h : Matrix (W → α) (W → α) ℂ} (hh : h.IsHermitian) (hi : h * h = h) (i : ι) :
      (toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) h)).IsSymmetricProjection :=
    isSymmetricProjection_of_matrix (isHermitian_placeAlong _ hh) (by rw [← placeAlong_mul, hi])
  have hcomm {M N : Matrix (V → α) (V → α) ℂ} (h : Commute M N) :
      Commute (toEuclideanLin M) (toEuclideanLin N) := by
    rw [Commute, SemiconjBy]
    change toEuclideanLin M ∘ₗ toEuclideanLin N = toEuclideanLin N ∘ₗ toEuclideanLin M
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, h.eq]
  have happ (M N : Matrix (V → α) (V → α) ℂ) (v : EuclideanSpace ℂ (V → α)) :
      toEuclideanLin (M * N) v = toEuclideanLin M (toEuclideanLin N v) := by
    rw [Matrix.toLpLin_mul_same]; rfl
  have hmain := LinearMap.IsSymmetricProjection.forall_hasEigenvalue_sum_of_reducing
    (P := fun i ↦ toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) h))
    (P' := fun i ↦ toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) h'))
    (R := toEuclideanLin Pi) (hproj hh hi) (hproj hh' hi')
    (isSymmetricProjection_of_matrix hPH hPP)
    (fun i ↦ hcomm (hPi _ (placeAlong_grading (w i) hsec)))
    (fun i ↦ hcomm (hPi _ (placeAlong_grading (w i) hsec'))) e
    (fun v ↦ by
      change toEuclideanLin F (toEuclideanLin Pi v) = toEuclideanLin Pi (toEuclideanLin F v)
      rw [← happ, ← happ]
      congr 2
      simp only [F, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, ← hG.eq])
    (fun i v hv ↦ by
      have hFv : e v = toEuclideanLin G v := by
        change toEuclideanLin F v = _
        conv_lhs => rw [← hv]
        rw [← happ]
        conv_rhs => rw [← hv, ← happ]
        congr 2
        simp only [F, add_mul, sub_mul, one_mul, mul_assoc, hPP, sub_self, add_zero]
      rw [hFv]
      obtain ⟨Y, hY⟩ := placeAlong_mul_piKronecker (w i) hk
      obtain ⟨Y', hY'⟩ := placeAlong_mul_piKronecker (w i) hk'
      constructor
      · intro h0
        rw [← happ, hY, happ, h0, map_zero]
      · intro h0
        have : placeAlong (X := fun _ ↦ α) (w i) h =
            Y' * (placeAlong (X := fun _ ↦ α) (w i) h' * G) := by
          rw [← mul_assoc, ← hY', mul_assoc, hG'G, mul_one]
        rw [this, happ, happ, h0, map_zero])
    (fun v hv ↦ by
      have hact (σ : V → α) (hσ : A σ) : v σ = 0 := by
        have := congrArg (fun u : EuclideanSpace ℂ (V → α) ↦ u σ) hv
        simpa [Pi, toLpLin_apply, mulVec_diagonal, hσ] using this
      have hterm (i : ι) : (⟪v, toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) h') v⟫_ℂ).re =
          ‖toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) h') v‖ ^ 2 := by
        have hp := hproj hh' hi' i
        have h₁ := LinearMap.congr_fun hp.isIdempotentElem v
        have h₂ := hp.isSymmetric v
          (toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) h') v)
        change toEuclideanLin _ (toEuclideanLin _ v) = _ at h₁
        rw [h₁] at h₂
        rw [← h₂, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_re (_ ^ 2)]
        norm_cast
      rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      simp only [hterm, EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      by_cases hσ : A σ
      · rw [hact σ hσ]
        simpa using Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      · obtain ⟨i, hi⟩ := not_forall.mp hσ
        have hrow : toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) h') v σ = v σ := by
          have hent (τ : V → α) : placeAlong (X := fun _ ↦ α) (w i) h' σ τ =
              if σ = τ then 1 else 0 := by
            rw [placeAlong_apply]
            by_cases hst : σ = τ
            · subst hst
              have := hoff (fun u ↦ σ (w i u)) (fun u ↦ σ (w i u)) hi
              simpa using this
            · rw [ite_eq_right hst]
              split_ifs with hout
              · rw [hoff (fun u ↦ σ (w i u)) (fun u ↦ τ (w i u)) hi, ite_eq_right]
                intro heq
                refine hst (funext fun u ↦ ?_)
                by_cases hu : ∃ t, w i t = u
                · obtain ⟨t, rfl⟩ := hu
                  exact congrFun heq t
                · exact hout u (not_exists.mp hu)
              · rfl
          simp [toLpLin_apply, mulVec, dotProduct, hent]
        rw [← hrow]
        exact Finset.single_le_sum
          (f := fun i ↦ ‖toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) h') v σ‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i))
    (B := max 1 ‖R'‖ ^ k + 1) (C := max 1 ‖R‖ ^ k + 1) (by positivity) (by positivity) hδ
    (fun v ↦ (norm_toEuclideanLin_apply_le F v).trans
      (mul_le_mul_of_nonneg_right (hbound hRc) (norm_nonneg v)))
    (fun v ↦ (norm_toEuclideanLin_apply_le F' v).trans
      (mul_le_mul_of_nonneg_right (hbound hRc') (norm_nonneg v)))
    (by simpa only [map_sum] using hGap)
  simpa only [map_sum] using hmain

end Main

section Subspace

variable (sec : α → κ) (act : (W → κ) → Prop)

/-- The complementary projection of a subspace, as a matrix. -/
noncomputable def complementMatrix (U : Submodule ℂ (EuclideanSpace ℂ (W → α))) :
    Matrix (W → α) (W → α) ℂ :=
  toEuclideanLin.symm (1 - U.starProjection).toLinearMap

private theorem toEuclideanLin_complementMatrix (U : Submodule ℂ (EuclideanSpace ℂ (W → α)))
    (v : EuclideanSpace ℂ (W → α)) :
    toEuclideanLin (complementMatrix U) v = v - U.starProjection v := by
  rw [complementMatrix, LinearEquiv.apply_symm_apply]; rfl

private theorem complementMatrix_spec (U : Submodule ℂ (EuclideanSpace ℂ (W → α))) :
    (complementMatrix U).IsHermitian ∧
      complementMatrix U * complementMatrix U = complementMatrix U := by
  constructor
  · rw [← isSymmetric_toEuclideanLin_iff]
    intro u v
    change ⟪toEuclideanLin (complementMatrix U) u, v⟫_ℂ =
      ⟪u, toEuclideanLin (complementMatrix U) v⟫_ℂ
    rw [toEuclideanLin_complementMatrix, toEuclideanLin_complementMatrix, inner_sub_left,
      inner_sub_right, Submodule.inner_starProjection_left_eq_right]
  · apply toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same]
    refine LinearMap.ext fun v ↦ ?_
    change toEuclideanLin (complementMatrix U) (toEuclideanLin (complementMatrix U) v) = _
    rw [toEuclideanLin_complementMatrix U v, toEuclideanLin_complementMatrix, map_sub,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U v),
      sub_self, sub_zero]

private theorem complementMatrix_mul_eq_zero {U : Submodule ℂ (EuclideanSpace ℂ (W → α))}
    {M : Matrix (W → α) (W → α) ℂ}
    (h : ∀ v, toEuclideanLin M v ∈ U) : complementMatrix U * M = 0 := by
  apply toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, map_zero]
  refine LinearMap.ext fun v ↦ ?_
  change toEuclideanLin (complementMatrix U) (toEuclideanLin M v) = 0
  rw [toEuclideanLin_complementMatrix, Submodule.starProjection_eq_self_iff.mpr (h v), sub_self]

private theorem complementMatrix_carry {U U' : Submodule ℂ (EuclideanSpace ℂ (W → α))}
    {M : Matrix (W → α) (W → α) ℂ} (h : ∀ v ∈ U, toEuclideanLin M v ∈ U') :
    complementMatrix U' * M = complementMatrix U' * M * complementMatrix U := by
  have h0 : complementMatrix U' * (M * (1 - complementMatrix U)) = 0 := by
    refine complementMatrix_mul_eq_zero fun v ↦ ?_
    rw [Matrix.toLpLin_mul_same]
    refine h _ ?_
    rw [map_sub, toEuclideanLin_one, LinearMap.sub_apply, toEuclideanLin_complementMatrix]
    simp
  rw [mul_sub, mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at h0
  exact h0

private theorem complementMatrix_grading {U : Submodule ℂ (EuclideanSpace ℂ (W → α))}
    (hU : ∀ v ∈ U, ∀ s : W → κ, ∃ u ∈ U, ∀ σ, (sec ∘ σ = s → u σ = v σ) ∧
      (sec ∘ σ ≠ s → u σ = 0)) (σ τ : W → α) (hst : sec ∘ σ ≠ sec ∘ τ) :
    complementMatrix U σ τ = 0 := by
  classical
  let T : Matrix (W → α) (W → α) ℂ := diagonal fun ρ ↦ if sec ∘ ρ = sec ∘ τ then 1 else 0
  have hT : T.IsHermitian := isHermitian_diagonal_iff.mpr fun ρ ↦ by
    simp only [IsSelfAdjoint]; split_ifs <;> simp
  have hcarry : complementMatrix U * T = complementMatrix U * T * complementMatrix U :=
    complementMatrix_carry fun v hv ↦ by
      obtain ⟨u, hu, huv⟩ := hU v hv (sec ∘ τ)
      convert hu using 1
      ext ρ
      by_cases hρ : sec ∘ ρ = sec ∘ τ
      · simp [T, toLpLin_apply, mulVec_diagonal, hρ, (huv ρ).1 hρ]
      · simp [T, toLpLin_apply, mulVec_diagonal, hρ, (huv ρ).2 hρ]
  have hH := (complementMatrix_spec U).1
  have hcomm : complementMatrix U * T = T * complementMatrix U := by
    have h := congrArg conjTranspose hcarry
    simp only [conjTranspose_mul, hH.eq, hT.eq] at h
    rw [h, hcarry, mul_assoc]
  have hentry := congrFun (congrFun hcomm σ) τ
  simpa [T, mul_diagonal, diagonal_mul, hst] using hentry

/-- An on-site operator that carries the local ground spaces `U` and `U'` into each other carries
the ground spaces of the corresponding frustration-free sums into each other. -/
theorem toEuclideanLin_piKronecker_mem_ker_sum_placeAlong_complementMatrix
    (w : ι → W ↪ V) {U U' : Submodule ℂ (EuclideanSpace ℂ (W → α))} {R : Matrix α α ℂ}
    (hk : ∀ v ∈ U, toEuclideanLin (piKronecker fun _ : W ↦ R) v ∈ U')
    {v : EuclideanSpace ℂ (V → α)}
    (hv : v ∈ LinearMap.ker
      (toEuclideanLin (∑ i, placeAlong (X := fun _ ↦ α) (w i) (complementMatrix U)))) :
    toEuclideanLin (piKronecker fun _ : V ↦ R) v ∈ LinearMap.ker
      (toEuclideanLin (∑ i, placeAlong (X := fun _ ↦ α) (w i) (complementMatrix U'))) := by
  have hpos (i : ι) :
      (toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) (complementMatrix U))).IsPositive :=
    (isSymmetricProjection_of_matrix (isHermitian_placeAlong _ (complementMatrix_spec U).1)
      (by rw [← placeAlong_mul, (complementMatrix_spec U).2])).isPositive
  have hterm (i : ι) :
      toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i) (complementMatrix U)) v = 0 := by
    rw [LinearMap.mem_ker, map_sum, LinearMap.sum_apply] at hv
    have hre : ∑ i, (⟪v, toEuclideanLin (placeAlong (X := fun _ ↦ α) (w i)
        (complementMatrix U)) v⟫_ℂ).re = 0 := by
      rw [← Complex.re_sum, ← inner_sum, hv, inner_zero_right, Complex.zero_re]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      (hpos i).re_inner_nonneg_right v).mp hre i (Finset.mem_univ i)
    have hp := isSymmetricProjection_of_matrix
      (isHermitian_placeAlong (X := fun _ ↦ α) (w i) (complementMatrix_spec U).1)
      (by rw [← placeAlong_mul, (complementMatrix_spec U).2])
    rw [← LinearMap.congr_fun hp.isIdempotentElem v] at h0
    change (⟪v, toEuclideanLin _ (toEuclideanLin _ v)⟫_ℂ).re = 0 at h0
    rw [← hp.isSymmetric] at h0
    exact inner_self_eq_zero.mp (Complex.ext h0 (inner_self_im (𝕜 := ℂ) _))
  rw [LinearMap.mem_ker, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨Y, hY⟩ := placeAlong_mul_piKronecker (w i) (complementMatrix_carry hk)
  have happ (M N : Matrix (V → α) (V → α) ℂ) : toEuclideanLin (M * N) v =
      toEuclideanLin M (toEuclideanLin N v) := by rw [Matrix.toLpLin_mul_same]; rfl
  rw [← happ, hY, happ, hterm, map_zero]

/-- **Uniform gap transport between two complementary projections**, stated for the subspaces of
local ground states. See `forall_hasEigenvalue_sum_placeAlong_of_active`. -/
theorem forall_hasEigenvalue_sum_placeAlong_complementMatrix
    (w : ι → W ↪ V) {U U' : Submodule ℂ (EuclideanSpace ℂ (W → α))} {R R' : Matrix α α ℂ}
    (hU : ∀ v ∈ U, ∀ s : W → κ, ∃ u ∈ U, ∀ σ, (sec ∘ σ = s → u σ = v σ) ∧
      (sec ∘ σ ≠ s → u σ = 0))
    (hU' : ∀ v ∈ U', ∀ s : W → κ, ∃ u ∈ U', ∀ σ, (sec ∘ σ = s → u σ = v σ) ∧
      (sec ∘ σ ≠ s → u σ = 0))
    (hoff : ∀ v ∈ U', ∀ σ, ¬ act (sec ∘ σ) → v σ = 0)
    (hRR' : R * R' = 1)
    (hR : ∀ p q, sec p ≠ sec q → R p q = 0) (hR' : ∀ p q, sec p ≠ sec q → R' p q = 0)
    {c₀ : κ} (hRc : ∀ p q, sec q = c₀ → R p q = if p = q then 1 else 0)
    (hRc' : ∀ p q, sec q = c₀ → R' p q = if p = q then 1 else 0)
    (hk : ∀ v ∈ U, toEuclideanLin (piKronecker fun _ : W ↦ R) v ∈ U')
    (hk' : ∀ v ∈ U', toEuclideanLin (piKronecker fun _ : W ↦ R') v ∈ U)
    (S : Finset V) {k : ℕ} (hS : S.card ≤ k)
    (hcore : ∀ σ : V → α, (∀ i, act (sec ∘ σ ∘ w i)) → ∀ v ∉ S, sec (σ v) = c₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue
      (toEuclideanLin (∑ i, placeAlong (X := fun _ ↦ α) (w i) (complementMatrix U))) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (toEuclideanLin (∑ i, placeAlong (X := fun _ ↦ α) (w i) (complementMatrix U'))) μ →
      μ = 0 ∨ ((min (δ / ((max 1 ‖R'‖ ^ k + 1) ^ 2 * (max 1 ‖R‖ ^ k + 1) ^ 2)) 1 : ℝ) : ℂ) ≤ μ := by
  classical
  refine forall_hasEigenvalue_sum_placeAlong_of_active w sec act (complementMatrix_spec U).1
    (complementMatrix_spec U).2 (complementMatrix_spec U').1 (complementMatrix_spec U').2
    (complementMatrix_grading sec hU) (complementMatrix_grading sec hU') (fun σ τ hσ ↦ ?_)
    hRR' hR hR' hRc hRc' (complementMatrix_carry hk) (complementMatrix_carry hk') S hS hcore hδ
    hGap
  have hproj : U'.starProjection (EuclideanSpace.single σ 1) = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff U').mpr ?_
    refine (Submodule.mem_orthogonal U' _).mpr fun v hv ↦ ?_
    rw [EuclideanSpace.inner_single_right, hoff v hv σ hσ]
    simp
  have hcol (ρ : W → α) : complementMatrix U' ρ σ = if ρ = σ then 1 else 0 := by
    have h := congrArg (fun v : EuclideanSpace ℂ (W → α) ↦ v ρ)
      (toEuclideanLin_complementMatrix U' (EuclideanSpace.single σ 1))
    rw [hproj, sub_zero] at h
    simpa [toLpLin_apply, Pi.single_apply] using h
  rw [← (complementMatrix_spec U').1.apply σ τ, hcol]
  by_cases h : σ = τ
  · simp [h]
  · simp [h, Ne.symm h]

end Subspace

end ManyBody
