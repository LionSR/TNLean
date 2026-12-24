/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.OrthogonalSectors
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundaryGram
public import QICLean.Analysis.Projection.TwoProjectionCompression

/-!
# The projection defect of two overlapping intervals

Let a chain be cut into consecutive intervals of lengths \(K,M,Q\), and write \(A^u,A^m,A^w\) for
the words of \(A\) on them. All three ground spaces consist of vectors with coefficients
\(\operatorname{tr}(A^mC_{w,u})\), where the boundary matrix on the middle interval is

* \(C_{w,u}=Y_wA^u\) for the ground space of the first \(K+M\) sites,
* \(C_{w,u}=A^wX_u\) for that of the last \(M+Q\) sites,
* \(C_{w,u}=A^wZA^u\) for that of the whole chain.

Suppose that the middle boundary map \(X\mapsto\operatorname{tr}(A^mX)\) is isometric up to a
relative error \(a\) for the form
\(\langle X,Y\rangle=\sum_j\operatorname{tr}(Y_j\rho_jX_j^\dagger)\), where
\(X_j=V_j^\dagger XV_j\) are the diagonal blocks on sectors preserved by the words \(A^u\).
For the form itself the first two spaces are *exactly* perpendicular relative to the third: if
\(Y_wA^u\) is orthogonal to every \(A^wZA^u\), then
\(M_j=\sum_wA^{w\dagger}V_jV_j^\dagger Y_wV_j\) satisfies
\(\sum_u\operatorname{tr}\bigl((M_jB_j^u)\rho_j(M_jB_j^u)^\dagger\bigr)=0\), so \(M_jB_j^u=0\),
and this is all that the pairing with \(A^wX_u\) sees. Hence the only defect is the relative
error, and
\[
  \lVert G_{\text{last}}G_{\text{first}}-G\rVert\le\frac{a}{c}
\]
where \(c\) is the lower bound of the middle boundary map. Neither the lengths \(K,Q\) nor any
normalization of the outer words enters.

The estimate sharpens Fannes--Nachtergaele--Werner, *Communications in Mathematical Physics* 144
(1992), Lemma 6.2, whose coefficient is \(a(1+a)/c\); it applies to one primitive tensor, to block
sums, and to periodic tensors with a tail that is not a multiple of the period. It is the estimate
of Nachtergaele, arXiv:cond-mat/9410110, Section 6, Lemma `commutation`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The inner product of two vectors whose coefficients are middle boundary vectors, summed over
the two outer configurations. -/
private theorem inner_eq_sum_middle (A : MPTensor α (Fin D)) (K M Q : ℕ)
    {x y : EuclideanSpace ℂ (Fin (K + M + Q) → α)}
    {C C' : (Fin Q → α) × (Fin K → α) → Mat}
    (hx : ∀ u m w, x (Fin.append (Fin.append u m) w) = groundSpaceMap A M (C (w, u)) m)
    (hy : ∀ u m w, y (Fin.append (Fin.append u m) w) = groundSpaceMap A M (C' (w, u)) m) :
    ⟪x, y⟫_ℂ = ∑ p, ⟪(WithLp.toLp 2 (groundSpaceMap A M (C p)) : EuclideanSpace ℂ (Fin M → α)),
      WithLp.toLp 2 (groundSpaceMap A M (C' p))⟫_ℂ := by
  let e : ((Fin Q → α) × (Fin K → α)) × (Fin M → α) ≃ (Fin (K + M + Q) → α) :=
    (Equiv.prodAssoc _ _ _).trans <| (Equiv.prodComm _ _).trans <|
      (Equiv.prodCongr (Fin.appendEquiv K M) (Equiv.refl _)).trans (Fin.appendEquiv (K + M) Q)
  rw [PiLp.inner_apply, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change ⟪x (Fin.append (Fin.append p.2 m) p.1), y (Fin.append (Fin.append p.2 m) p.1)⟫_ℂ = _
  rw [hx, hy]

/-- Boundary matrices \(Y_wP_u\) orthogonal to all \(R_wZP_u\) are orthogonal to all \(R_wX_u\),
for the form \(\sum_j\operatorname{tr}(Y_j\rho_jX_j^\dagger)\) on the diagonal blocks of sectors
that the \(P_u\) preserve. -/
private theorem sum_sector_form_eq_zero {ι U W : Type*} [Fintype ι] [Fintype U] [Fintype W]
    {dim : ι → ℕ} (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (hV : ∀ j, (V j)ᴴ * V j = 1) (hVV : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0)
    {ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ} (hρ : ∀ j, (ρ j).PosDef)
    (P : U → Mat) (β : ∀ j, U → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hβ : ∀ j u, P u * V j = V j * β j u) (R Y : W → Mat)
    (h : ∀ Z : Mat, ∑ p : W × U, ∑ j, Matrix.trace ((V j)ᴴ * (Y p.1 * P p.2) * V j * ρ j *
      ((V j)ᴴ * (R p.1 * Z * P p.2) * V j)ᴴ) = 0) (X : U → Mat) :
    ∑ p : W × U, ∑ j, Matrix.trace ((V j)ᴴ * (Y p.1 * P p.2) * V j * ρ j *
      ((V j)ᴴ * (R p.1 * X p.2) * V j)ᴴ) = 0 := by
  classical
  let N (j : ι) : Matrix (Fin D) (Fin (dim j)) ℂ := ∑ w, (R w)ᴴ * V j * ((V j)ᴴ * Y w * V j)
  have key (X : U → Mat) : ∑ p : W × U, ∑ j, Matrix.trace ((V j)ᴴ * (Y p.1 * P p.2) * V j * ρ j *
      ((V j)ᴴ * (R p.1 * X p.2) * V j)ᴴ) =
      ∑ u, ∑ j, Matrix.trace (N j * β j u * ρ j * (X u * V j)ᴴ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [N, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    calc
      _ = Matrix.trace (((V j)ᴴ * Y w * (P u * V j) * ρ j * (X u * V j)ᴴ) * ((R w)ᴴ * V j)) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm, hβ]; simp only [Matrix.mul_assoc]
  have hZ (u : U) (j : ι) : (∑ i, N i * (V i)ᴴ) * P u * V j = N j * β j u := by
    rw [Matrix.mul_assoc, hβ, ← Matrix.mul_assoc, Matrix.sum_mul,
      Finset.sum_eq_single j (fun i _ hij ↦ by rw [Matrix.mul_assoc, hVV i j hij, Matrix.mul_zero])
        (by simp), Matrix.mul_assoc (N j), hV, Matrix.mul_one]
  have hPos (u : U) (j : ι) : (N j * β j u * ρ j * (N j * β j u)ᴴ).PosSemidef :=
    (hρ j).posSemidef.mul_mul_conjTranspose_same _
  have hzero := h (∑ i, N i * (V i)ᴴ)
  simp only [Matrix.mul_assoc (R _)] at hzero
  rw [key fun u ↦ (∑ i, N i * (V i)ᴴ) * P u] at hzero
  simp only [hZ] at hzero
  have hN (u : U) (j : ι) : N j * β j u = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun j _ ↦ (hPos u j).trace_nonneg).1 hzero u (Finset.mem_univ u)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      (hPos u j).trace_nonneg).1 h1 j (Finset.mem_univ j)
    refine Matrix.conjTranspose_mul_self_eq_zero.1
      (Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero
        (Matrix.posSemidef_conjTranspose_mul_self _) (hρ j) ?_)
    rw [← h2, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [key]
  simp only [hN, Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero]

/-- **Projection defect of overlapping intervals.** Let the middle boundary map satisfy
\(\lvert\langle\Gamma X,\Gamma Y\rangle-\langle JX,JY\rangle\rvert
\le a\lVert JX\rVert\lVert JY\rVert\)
and \(c\lVert JX\rVert^2\le\lVert\Gamma X\rVert^2\), where
\(\langle JX,JY\rangle=\sum_j\operatorname{tr}(Y_j\rho_jX_j^\dagger)\) on the diagonal blocks of
sectors preserved by the words on the first interval. Then the ground-space projections of the
two overlapping intervals satisfy
\(\lVert G_{\text{last}}G_{\text{first}}-G\rVert\le a/c\).

This implies Fannes--Nachtergaele--Werner, *Communications in Mathematical Physics* 144 (1992),
Lemma 6.2, where there is one sector and the coefficient is \(a(1+a)/c\), and it is
Nachtergaele, arXiv:cond-mat/9410110, Section 6, Lemma `commutation` (ii), lines 2443--2589,
for several sectors. -/
theorem norm_overlapping_groundProjection_defect_le {ι : Type*} [Fintype ι]
    (A : MPTensor α (Fin D)) (K M Q : ℕ) {dim : ι → ℕ}
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (hV : ∀ j, (V j)ᴴ * V j = 1) (hVV : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0)
    {ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ} (hρ : ∀ j, (ρ j).PosDef)
    (β : ∀ j, (Fin K → α) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hβ : ∀ j u, Kraus.evalWord A (List.ofFn u) * V j = V j * β j u)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (J : Mat →ₗ[ℂ] F)
    (hJ : ∀ X Y, ⟪J X, J Y⟫_ℂ =
      ∑ j, Matrix.trace ((V j)ᴴ * Y * V j * ρ j * ((V j)ᴴ * X * V j)ᴴ))
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hGram : ∀ X Y, ‖⟪(WithLp.toLp 2 (groundSpaceMap A M X) : EuclideanSpace ℂ (Fin M → α)),
      WithLp.toLp 2 (groundSpaceMap A M Y)⟫_ℂ - ⟪J X, J Y⟫_ℂ‖ ≤ a * ‖J X‖ * ‖J Y‖)
    (hLow : ∀ X, c * ‖J X‖ ^ 2 ≤
      ‖(WithLp.toLp 2 (groundSpaceMap A M X) : EuclideanSpace ℂ (Fin M → α))‖ ^ 2) :
    ‖(reassocTailBoundaryMapES A K M Q).range.starProjection ∘L
          (leftBoundaryMapES A (K + M) Q).range.starProjection -
        ((groundSpace A (K + M + Q)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection‖ ≤ a / c := by
  classical
  let P (u : Fin K → α) : Mat := Kraus.evalWord A (List.ofFn u)
  let R (w : Fin Q → α) : Mat := Kraus.evalWord A (List.ofFn w)
  -- The three boundary maps in terms of the matrix on the middle interval.
  have hTail (x) (u : Fin K → α) (m : Fin M → α) (w : Fin Q → α) :
      reassocTailBoundaryMapES A K M Q x (Fin.append (Fin.append u m) w) =
        groundSpaceMap A M (R w * boundaryFamilyEquiv (Fin K → α) x u) m := by
    rw [reassocTailBoundaryMapES_apply_threeBlock]
    simp only [groundSpaceMap_apply, List.ofFn_fin_append, Kraus.evalWord_append, R,
      Matrix.mul_assoc]
  have hLeft (x) (u : Fin K → α) (m : Fin M → α) (w : Fin Q → α) :
      leftBoundaryMapES A (K + M) Q x (Fin.append (Fin.append u m) w) =
        groundSpaceMap A M (boundaryFamilyEquiv (Fin Q → α) x w * P u) m := by
    change leftBoundaryMap A (K + M) Q (boundaryFamilyEquiv (Fin Q → α) x) _ = _
    rw [leftBoundaryMap_append]
    simp only [groundSpaceMap_apply, List.ofFn_fin_append, Kraus.evalWord_append, P]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hGround (Z : Mat) (u : Fin K → α) (m : Fin M → α) (w : Fin Q → α) :
      groundSpaceMap A (K + M + Q) Z (Fin.append (Fin.append u m) w) =
        groundSpaceMap A M (R w * Z * P u) m := by
    simp only [groundSpaceMap_apply, List.ofFn_fin_append, Kraus.evalWord_append, P, R]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  refine Submodule.norm_starProjection_comp_sub_starProjection_le_of_relative_overlap _ _ _
    ?_ ?_ (by positivity) ?_
  · rw [← range_groundSpaceMapES, ← reassocTailBoundaryMapES_comp_tailVirtualMapES]
    exact LinearMap.range_comp_le_range _ _
  · rw [← range_groundSpaceMapES, ← leftBoundaryMapES_comp_leftVirtualMapES]
    exact LinearMap.range_comp_le_range _ _
  rintro _ ⟨x, rfl⟩ hxW _ ⟨y, rfl⟩ -
  let X := boundaryFamilyEquiv (D := D) (Fin K → α) x
  let Y := boundaryFamilyEquiv (D := D) (Fin Q → α) y
  -- Subtract from the first vector its form-orthogonal projection onto the ground space.
  let Ψ : Mat →ₗ[ℂ] PiLp 2 (fun _ : (Fin Q → α) × (Fin K → α) ↦ F) :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ LinearMap.pi fun p ↦
      J ∘ₗ LinearMap.mulRight ℂ (P p.2) ∘ₗ LinearMap.mulLeft ℂ (R p.1)
  have hΨ (Z : Mat) (p) : Ψ Z p = J (R p.1 * Z * P p.2) := rfl
  let s : PiLp 2 (fun _ : (Fin Q → α) × (Fin K → α) ↦ F) :=
    WithLp.toLp 2 fun p ↦ J (R p.1 * X p.2)
  let t : PiLp 2 (fun _ : (Fin Q → α) × (Fin K → α) ↦ F) :=
    WithLp.toLp 2 fun p ↦ J (Y p.1 * P p.2)
  obtain ⟨Z, hZ⟩ := (LinearMap.range Ψ).starProjection_apply_mem t
  let t' := t - Ψ Z
  have ht' (p) : t' p = J ((Y p.1 - R p.1 * Z) * P p.2) := by
    change J (Y p.1 * P p.2) - J (R p.1 * Z * P p.2) = _
    rw [← map_sub, Matrix.sub_mul]
  have hperp (Z' : Mat) : ⟪Ψ Z', t'⟫_ℂ = 0 := by
    have h := (LinearMap.range Ψ).sub_starProjection_mem_orthogonal t
    rw [← hZ] at h
    exact h _ ⟨Z', rfl⟩
  have hst : ⟪s, t'⟫_ℂ = 0 := by
    have h := sum_sector_form_eq_zero V hV hVV hρ P β hβ R (fun w ↦ Y w - R w * Z)
      (fun Z' ↦ by simpa only [PiLp.inner_apply, hΨ, ht', hJ] using hperp Z') X
    simpa only [PiLp.inner_apply, s, ht', hJ] using h
  have ht'_le : ‖t'‖ ≤ ‖t‖ := by
    have : t' = (LinearMap.range Ψ)ᗮ.starProjection t := by
      rw [Submodule.starProjection_orthogonal_val, ← hZ]
    exact this ▸ Submodule.norm_starProjection_apply_le _ _
  -- The first vector is orthogonal to the ground space, so the subtraction is free.
  let g : EuclideanSpace ℂ (Fin (K + M + Q) → α) := WithLp.toLp 2 (groundSpaceMap A (K + M + Q) Z)
  have hg : ⟪reassocTailBoundaryMapES A K M Q x, g⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).1 hxW g ⟨_, ⟨Z, rfl⟩, rfl⟩
  have hinner : ⟪reassocTailBoundaryMapES A K M Q x, leftBoundaryMapES A (K + M) Q y⟫_ℂ =
      ∑ p : (Fin Q → α) × (Fin K → α),
        ⟪(WithLp.toLp 2 (groundSpaceMap A M (R p.1 * X p.2)) : EuclideanSpace ℂ (Fin M → α)),
          WithLp.toLp 2 (groundSpaceMap A M ((Y p.1 - R p.1 * Z) * P p.2))⟫_ℂ := by
    rw [← sub_zero ⟪_, _⟫_ℂ, ← hg, ← inner_sub_right]
    refine inner_eq_sum_middle A K M Q (hTail x) fun u m w ↦ ?_
    change leftBoundaryMapES A (K + M) Q y _ - groundSpaceMap A (K + M + Q) Z _ = _
    rw [hLeft, hGround, Matrix.sub_mul, map_sub]
    rfl
  have hbound : ‖⟪reassocTailBoundaryMapES A K M Q x, leftBoundaryMapES A (K + M) Q y⟫_ℂ‖ ≤
      a * (‖s‖ * ‖t‖) := by
    rw [hinner, ← sub_zero (∑ _, _), ← hst, PiLp.inner_apply, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ p, a * (‖s p‖ * ‖t' p‖) := by
        refine norm_sum_le_of_le _ fun p _ ↦ ?_
        rw [ht', ← mul_assoc]
        exact hGram _ _
      _ ≤ a * (‖s‖ * ‖t'‖) := by
        rw [← Finset.mul_sum, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) ha
      _ ≤ _ := by gcongr
  have hnorm {v : EuclideanSpace ℂ (Fin (K + M + Q) → α)}
      {C : (Fin Q → α) × (Fin K → α) → Mat}
      (hv : ∀ u m w, v (Fin.append (Fin.append u m) w) = groundSpaceMap A M (C (w, u)) m) :
      c * ‖(WithLp.toLp 2 fun p ↦ J (C p) : PiLp 2 fun _ : (Fin Q → α) × (Fin K → α) ↦ F)‖ ^ 2 ≤
        ‖v‖ ^ 2 := by
    have h := inner_eq_sum_middle A K M Q hv hv
    simp only [inner_self_eq_norm_sq_to_K] at h
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, show ‖v‖ ^ 2 = _ from mod_cast h]
    exact Finset.sum_le_sum fun p _ ↦ hLow _
  have hs := hnorm (C := fun p ↦ R p.1 * X p.2) (hTail x)
  have ht := hnorm (C := fun p ↦ Y p.1 * P p.2) (hLeft y)
  have hfinal : c * (‖s‖ * ‖t‖) ≤
      ‖reassocTailBoundaryMapES A K M Q x‖ * ‖leftBoundaryMapES A (K + M) Q y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc
      _ = (c * ‖s‖ ^ 2) * (c * ‖t‖ ^ 2) := by ring
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul hs ht (by positivity) (by positivity)
  refine hbound.trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    _ = a * (c * (‖s‖ * ‖t‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal ha
    _ = _ := (mul_assoc _ _ _).symm

end MPSTensor
