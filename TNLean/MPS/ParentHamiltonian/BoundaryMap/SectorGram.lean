/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import QICLean.Kraus.Blocking
public import QICLean.Kraus.BlockedConfiguration
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceGram
public import QICLean.Kraus.PrimitiveFixedPoint
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GramConvergence
import QICLean.Channel.FixedPoint.MeanErgodic.LimitingGramMetric
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockGroundSpaceOverlap

/-!
# The boundary map of a tensor with primitive sectors

Let the bond space split orthogonally into sectors, with isometries \(V_j\), and let the words of
\(A\) on an interval act on the sectors as words of length \(N\) of pairwise inequivalent
normalized primitive tensors \(B_j\) with faithful fixed points \(\rho_j\). The boundary map of the
interval is then \(X\mapsto\sum_j\Gamma_N^{B_j}(V_j^\dagger XV_j)\).

Its Gram operator converges to the form
\(\sum_j\operatorname{tr}(Y_j\rho_jX_j^\dagger)/\operatorname{tr}\rho_j\): the diagonal terms
because the transfer maps converge to their fixed-point projections, the mixed terms because the
mixed transfer maps have spectral radius less than one. In particular every vector in the range has
a preimage of comparable norm, also when further sites follow the interval.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, proof of Lemma `disjoint`, equations
`C1C2` and `limP12`, and Lemma `commutation`.
-/

@[expose] public section

open Filter MPTensor
open scoped Matrix InnerProductSpace ComplexOrder Topology

namespace MPSTensor

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem exists_eq_conjTranspose_mul_self {n : Type*} [Fintype n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : ∃ S : Matrix n n ℂ, ρ = Sᴴ * S := by
  classical
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hρ)

open scoped Matrix.Norms.Frobenius

variable {ι γ : Type*} [Fintype ι] [Fintype γ] {dim : ι → ℕ} [∀ j, NeZero (dim j)]

omit [Fintype γ] [∀ j, NeZero (dim j)] in
/-- Direct sum of the boundary spaces of the sectors. -/
abbrev SectorBoundarySpace (dim : ι → ℕ) :=
  PiLp 2 fun j : ι ↦ EuclideanSpace ℂ (Fin (dim j) × Fin (dim j))

/-- For pairwise inequivalent primitive tensors, the sum of the boundary maps on the direct sum
of the boundary spaces becomes isometric, up to a relative error, for the form
\(\sum_j\operatorname{tr}(Y_j\sigma_jX_j^\dagger)\), where \(\sigma_j\) is the fixed point of
unit trace. This form is positive definite. -/
theorem exists_sector_form
    (B : ∀ j, MPTensor γ (Fin (dim j))) (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B) :
    ∃ J : (∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ) →ₗ[ℂ] SectorBoundarySpace dim,
      Function.Injective J ∧
      (∀ X Y, ⟪J X, J Y⟫_ℂ =
        ∑ j, Matrix.trace (Y j * ((Matrix.trace (ρ j))⁻¹ • ρ j) * (X j)ᴴ)) ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ N in atTop, ∀ X Y,
        ‖⟪(WithLp.toLp 2 (∑ j, groundSpaceMap (B j) N (X j)) : EuclideanSpace ℂ (Fin N → γ)),
            WithLp.toLp 2 (∑ j, groundSpaceMap (B j) N (Y j))⟫_ℂ - ⟪J X, J Y⟫_ℂ‖ ≤
          a * ‖J X‖ * ‖J Y‖ := by
  classical
  let E := SectorBoundarySpace dim
  let p (j : ι) : E →L[ℂ] EuclideanSpace ℂ (Fin (dim j) × Fin (dim j)) := PiLp.proj 2 _ j
  let Γ (N : ℕ) : E →L[ℂ] EuclideanSpace ℂ (Fin N → γ) :=
    ∑ j, (groundSpaceMapES (B j) N).comp (p j)
  let G (j : ι) := Matrix.gramReshuffle (fixedPointProj (ρ j) (ne_of_gt (hρ j).trace_pos))
  let Ginf : E →L[ℂ] E := ∑ i, (p i).adjoint.comp ((G i).comp (p i))
  -- Convergence of the Gram operator.
  have hΓ : Tendsto (fun N ↦ (Γ N).adjoint.comp (Γ N)) atTop (𝓝 Ginf) := by
    have hterm (i j : ι) : Tendsto (fun N ↦ (p i).adjoint.comp
        (((groundSpaceMapES (B i) N).adjoint.comp (groundSpaceMapES (B j) N)).comp (p j)))
        atTop (𝓝 (if i = j then (p i).adjoint.comp ((G i).comp (p i)) else 0)) := by
      have hcont {F₁ F₂ : Type} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
          [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] (P : F₂ →L[ℂ] E) (R : E →L[ℂ] F₁) :
          Continuous fun T : F₁ →L[ℂ] F₂ ↦ P.comp (T.comp R) := by fun_prop
      split_ifs with hij
      · subst hij
        exact ((hcont (p i).adjoint (p i)).tendsto (G i)).comp
          (hP i).groundSpaceGram_tendsto_gramReshuffle_fixedPointProj
      · have h := ((hcont (p i).adjoint (p j)).tendsto 0).comp
          ((hP i).adjoint_groundSpaceMapES_comp_tendsto_zero_of_inequivalent (hP j) (hρ i) (hρ j)
            (hDistinct.forall_ne_transport i j hij))
        simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
          Function.comp_def] using h
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
    refine hsum.congr fun N ↦ ?_
    simp only [Γ, map_sum, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.finsetSum_comp,
      ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_assoc]
    exact Finset.sum_comm
  -- The limiting form through a square root of the fixed points.
  have hσ (j : ι) : ((Matrix.trace (ρ j))⁻¹ • ρ j).PosDef :=
    (hρ j).smul (inv_pos.mpr (hρ j).trace_pos)
  choose S hS using fun j ↦ exists_eq_conjTranspose_mul_self (hσ j).posSemidef
  let v : (∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ) →ₗ[ℂ] E :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ LinearMap.pi fun j ↦
      (Matrix.frobeniusEquivEuclidean (Fin (dim j)) (Fin (dim j))).toLinearEquiv.toLinearMap ∘ₗ
        LinearMap.proj j
  let J := v ∘ₗ LinearMap.pi fun j ↦ LinearMap.mulRight ℂ (S j)ᴴ ∘ₗ LinearMap.proj j
  have hvinj : Function.Surjective v := fun x ↦
    ⟨fun j ↦ (Matrix.frobeniusEquivEuclidean _ _).symm (x j), by
      apply PiLp.ext; intro j; exact (Matrix.frobeniusEquivEuclidean _ _).apply_symm_apply _⟩
  have hJ (X Y) : ⟪J X, J Y⟫_ℂ =
      ∑ j, Matrix.trace (Y j * ((Matrix.trace (ρ j))⁻¹ • ρ j) * (X j)ᴴ) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪Matrix.frobeniusEquivEuclidean _ _ (X j * (S j)ᴴ),
      Matrix.frobeniusEquivEuclidean _ _ (Y j * (S j)ᴴ)⟫_ℂ = _
    rw [Matrix.inner_frobeniusEquivEuclidean, hS, Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hG (X Y) : ⟪v X, Ginf (v Y)⟫_ℂ = ⟪J X, J Y⟫_ℂ := by
    simp only [Ginf, _root_.sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
      ContinuousLinearMap.adjoint_inner_right, hJ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪Matrix.frobeniusEquivEuclidean _ _ (X j),
      G j (Matrix.frobeniusEquivEuclidean _ _ (Y j))⟫_ℂ = _
    rw [Matrix.gramReshuffle_fixedPointProj_frobeniusEquivEuclidean_apply,
      Matrix.inner_frobeniusEquivEuclidean, Matrix.trace_mul_comm, Matrix.mul_smul]
  have hΓv (N : ℕ) (X) : Γ N (v X) = WithLp.toLp 2 (∑ j, groundSpaceMap (B j) N (X j)) := by
    simp only [Γ, _root_.sum_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_sum]
    exact Finset.sum_congr rfl fun j _ ↦ groundSpaceMapES_frobeniusEquivEuclidean_apply _ _ _
  -- The coordinates are bounded by the form.
  have hJinj : Function.Injective J := by
    intro X Y hXY
    funext j
    have h : X j * (S j)ᴴ = Y j * (S j)ᴴ := (Matrix.frobeniusEquivEuclidean _ _).injective
      (congrArg (fun x : E ↦ x j) hXY)
    refine (hσ j).isUnit.mul_right_cancel ?_
    rw [hS, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  obtain ⟨κ, hκ, hv⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ X, ‖v X‖ ≤ κ * ‖J X‖ := by
    obtain ⟨T, hT⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hJinj)
    let T' : E →L[ℂ] E := LinearMap.toContinuousLinearMap (v ∘ₗ T)
    refine ⟨‖T'‖ + 1, by positivity, fun X ↦ ?_⟩
    have : v X = T' (J X) := by
      change _ = v ((T ∘ₗ J) X); rw [hT]; rfl
    rw [this]
    exact (T'.le_opNorm _).trans (by gcongr; linarith)
  refine ⟨J, hJinj, hJ, fun a ha ↦ ?_⟩
  have hdiff := (tendsto_iff_norm_sub_tendsto_zero.1 hΓ).eventually
    (gt_mem_nhds (show 0 < a / κ ^ 2 by positivity))
  filter_upwards [hdiff] with N hN X Y
  rw [← hΓv, ← hΓv, ← hG, ← ContinuousLinearMap.adjoint_inner_right, ← inner_sub_right]
  calc
    _ ≤ ‖v X‖ * (‖(Γ N).adjoint.comp (Γ N) - Ginf‖ * ‖v Y‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((Γ N).adjoint.comp (Γ N) - Ginf).le_opNorm (v Y)) (norm_nonneg _))
    _ ≤ κ * ‖J X‖ * (a / κ ^ 2 * (κ * ‖J Y‖)) := by
      gcongr
      · exact hv X
      · exact hv Y
    _ = _ := by field_simp

omit [Fintype γ] [∀ j, NeZero (dim j)] in
/-- The boundary map in the coordinates of the sectors: a word of \(A\) that acts on each sector as
a word of \(B_j\) pairs with \(X\) through the diagonal blocks \(V_j^\dagger XV_j\). -/
theorem groundSpaceMap_eq_sum_sectors {α : Type*} {D M N : ℕ} {A : MPTensor α (Fin D)}
    {B : ∀ j, MPTensor γ (Fin (dim j))} {V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ}
    (hSum : ∑ j, V j * (V j)ᴴ = 1) {m : Fin M → α} {m' : Fin N → γ}
    (hm : ∀ j, Kraus.evalWord A (List.ofFn m) * V j = V j * Kraus.evalWord (B j) (List.ofFn m'))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    groundSpaceMap A M X m = (∑ j, groundSpaceMap (B j) N ((V j)ᴴ * X * V j)) m' := by
  rw [Finset.sum_apply]
  simp only [groundSpaceMap_apply]
  calc
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn m) * (∑ j, V j * (V j)ᴴ) * X) := by
      rw [hSum, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.mul_assoc, hm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]

/-- If a sector isometry intertwines the \(L\)-fold blocking of \(A\) with \(B\), it intertwines the
words of \(A\) of length \(NL\) with the words of \(B\) of length \(N\). -/
theorem evalWord_mul_eq_of_block_intertwine {α : Type*} {D E L : ℕ} {A : MPTensor α (Fin D)}
    {B : MPTensor (Fin L → α) (Fin E)} {V : Matrix (Fin D) (Fin E) ℂ}
    (hInt : ∀ i, Kraus.block A L i * V = V * B i) (N : ℕ) (m : Fin (N * L) → α) :
    Kraus.evalWord A (List.ofFn m) * V =
      V * Kraus.evalWord B (List.ofFn ((Kraus.blockConfigEquiv α N L).symm m)) := by
  obtain ⟨σ, rfl⟩ := (Kraus.blockConfigEquiv α N L).surjective m
  rw [Equiv.symm_apply_apply, Kraus.ofFn_blockConfigEquiv, ← Kraus.evalWord_block]
  exact Kraus.evalWord_intertwine _ _ _ hInt _

/-- For sufficiently long intervals, every ground-space vector has a boundary matrix of comparable
norm, although the boundary map need not be injective. The first \(M\) sites act on the sectors as
words of length \(N\), and any number \(r\) of sites may follow. The coordinates that the boundary
map sees are the diagonal blocks of the matrices \(A^wX\), for \(w\) a word on the last sites, and
they do not depend on \(N\).

This is the boundary normalization of Nachtergaele, arXiv:cond-mat/9410110, proof of Lemma
`disjoint`, equation `C1C2`. -/
theorem exists_eventually_boundary_lift_of_primitive_sectors {α : Type*} [Fintype α] {D : ℕ}
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor γ (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B) (hSum : ∑ j, V j * (V j)ᴴ = 1) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ (M : ℕ) (e : (Fin M → α) ≃ (Fin N → γ)),
      (∀ j m, Kraus.evalWord A (List.ofFn m) * V j =
        V j * Kraus.evalWord (B j) (List.ofFn (e m))) →
      ∀ x ∈ (groundSpace A (M + r)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap,
        ∃ u, groundSpaceMapES A (M + r) u = x ∧ ‖u‖ ≤ C * ‖x‖ := by
  classical
  obtain ⟨J, hinj, -, hGram⟩ := exists_sector_form B ρ hP hρ hDistinct
  -- The coordinates seen by the boundary map, and a bounded choice of preimage for them.
  let blocks : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ :=
    LinearMap.pi fun j ↦ mulRightLinearMap _ ℂ (V j) ∘ₗ mulLeftLinearMap _ ℂ (V j)ᴴ
  let word (w : Fin r → α) := Kraus.evalWord A (List.ofFn w)
  let T : EuclideanSpace ℂ (Fin D × Fin D) →ₗ[ℂ]
      PiLp 2 fun _ : Fin r → α ↦ SectorBoundarySpace dim :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
      (LinearMap.pi fun w ↦ J ∘ₗ blocks ∘ₗ mulLeftLinearMap _ ℂ (word w)) ∘ₗ
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm.toLinearEquiv.toLinearMap
  obtain ⟨R, hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  refine ⟨2 * ‖LinearMap.toContinuousLinearMap R‖ + 1, by positivity, ?_⟩
  filter_upwards [hGram (1 / 2) (by norm_num)] with N hN M e hMid x hx
  have hslice (X : Matrix (Fin D) (Fin D) ℂ) (m : Fin M → α) (w : Fin r → α) :
      groundSpaceMap A (M + r) X (Fin.append m w) =
        (∑ j, groundSpaceMap (B j) N (blocks (word w * X) j)) (e m) := by
    refine Eq.trans ?_ (groundSpaceMap_eq_sum_sectors hSum (fun j ↦ hMid j m) (word w * X))
    simp only [groundSpaceMap_apply, List.ofFn_fin_append, Kraus.evalWord_append, word,
      Matrix.mul_assoc]
  obtain ⟨X, rfl⟩ : ∃ X, x = WithLp.toLp 2 (groundSpaceMap A (M + r) X) := by
    obtain ⟨_, ⟨X, rfl⟩, rfl⟩ := hx
    exact ⟨X, rfl⟩
  set x : EuclideanSpace ℂ (Fin (M + r) → α) := WithLp.toLp 2 (groundSpaceMap A (M + r) X)
  have hTv (Z) (w) : T (Matrix.frobeniusEquivEuclidean _ _ Z) w = J (blocks (word w * Z)) :=
    congrArg (fun Z ↦ J (blocks (word w * Z)))
      ((Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm_apply_apply Z)
  let v := Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X
  have hnorm : ‖x‖ ^ 2 = ∑ w : Fin r → α, ‖(WithLp.toLp 2
      (∑ j, groundSpaceMap (B j) N (blocks (word w * X) j)) :
        EuclideanSpace ℂ (Fin N → γ))‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← (Fin.appendEquiv M r).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (‖·‖ ^ 2) (hslice X m w)
  have hT : ‖T v‖ ≤ 2 * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hnorm, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have h := hN (blocks (word w * X)) (blocks (word w * X))
    simp only [inner_self_eq_norm_sq_to_K] at h
    norm_cast at h
    rw [hTv]
    nlinarith [(abs_le.1 h).1, sq_nonneg ‖J (blocks (word w * X))‖]
  let u := R (T.rangeRestrict v)
  have hu : T u = T v := congrArg Subtype.val (LinearMap.congr_fun hR (T.rangeRestrict v))
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨Y, hY⟩ := (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).surjective u
    rw [← hY, groundSpaceMapES_frobeniusEquivEuclidean_apply]
    refine congrArg (WithLp.toLp 2) (funext fun σ ↦ ?_)
    obtain ⟨⟨m, w⟩, rfl⟩ := (Fin.appendEquiv M r).surjective σ
    have hw : blocks (word w * Y) = blocks (word w * X) := hinj <| by
      rw [← hTv, ← hTv, hY, hu]
    exact (hslice Y m w).trans (hw ▸ (hslice X m w).symm)
  · have h := (LinearMap.toContinuousLinearMap R).le_opNorm (T.rangeRestrict v)
    refine h.trans ?_
    change _ * ‖T v‖ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hT (norm_nonneg (LinearMap.toContinuousLinearMap R)),
      norm_nonneg x]

end MPSTensor
