/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.TwoProjectionCompression
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# A criterion on the boundary of the overlap alone

Write the virtual boundary of the middle region as `L E R`. The left and
right regions attach along `L` and `R` respectively, leaving `E` free. An
approximation of the Gram matrix of the middle region by `A B`, with `A`
acting on `L E` and `B` on `E R`, controls the product of the
two physical ground-space projections. The factors need not commute.
The approximation error is measured relative to the Gram matrix itself.

Compare Kastoryano, Lucia and Pérez-García, arXiv:1709.07691, Theorem 10,
which uses compatible approximations for four regions.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS

section Angle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

private lemma norm_projection_le_of_inner_le (V : Submodule ℂ H) {x : H} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ y ∈ V, ‖⟪y, x⟫_ℂ‖ ≤ ‖y‖ * a) :
    ‖V.starProjection x‖ ≤ a := by
  have h1 := h _ (V.starProjection_apply_mem x)
  have h2 : ⟪V.starProjection x, x⟫_ℂ = ⟪V.starProjection x, V.starProjection x⟫_ℂ := by
    rw [← V.inner_starProjection_left_eq_right (V.starProjection x),
      V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)]
  rw [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), pow_two] at h1
  rcases (norm_nonneg (V.starProjection x)).eq_or_lt with he | hp
  · exact he.symm.trans_le ha
  · exact le_of_mul_le_mul_left h1 hp

/-- Each vector in `U` may first be corrected by any element of `W`.
A relative bound on the resulting projection onto `V` controls the
orthogonal overlap above `W`, with the same constant. -/
theorem overlap_of_corrections (U V W : Submodule ℂ H) (hU : W ≤ U) (hV : W ≤ V)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (h : ∀ x ∈ U, ∃ z ∈ W, ∀ y ∈ V, ‖⟪y, x - z⟫_ℂ‖ ≤ ‖y‖ * (ε * ‖x - z‖)) :
    W = U ⊓ V ∧ ‖U.starProjection ∘L V.starProjection - W.starProjection‖ ≤ ε := by
  have hnorm (x) (hx : x ∈ U) : ∃ z ∈ W, ‖V.starProjection (x - z)‖ ≤ ε * ‖x - z‖ := by
    obtain ⟨z, hz, he⟩ := h x hx
    exact ⟨z, hz, norm_projection_le_of_inner_le V (mul_nonneg hε (norm_nonneg _)) he⟩
  constructor
  · refine le_antisymm (le_inf hU hV) fun x hx ↦ ?_
    obtain ⟨z, hz, he⟩ := hnorm x hx.1
    rw [V.starProjection_eq_self_iff.mpr (V.sub_mem hx.2 (hV hz))] at he
    have hzero : x - z = 0 := by
      by_contra hn
      exact (mul_lt_mul_of_pos_right hε1 (norm_pos_iff.mpr hn)).not_ge
        ((one_mul _).trans_le he)
    exact (sub_eq_zero.mp hzero).symm ▸ hz
  refine Submodule.norm_starProjection_comp_sub_starProjection_le_of_relative_overlap
    U V W hU hV hε ?_
  intro x hx hxW y hy _
  obtain ⟨z, hz, he⟩ := hnorm x hx
  rw [Submodule.mem_orthogonal'] at hxW
  have hxz := hxW z hz
  have hpxz : ⟪V.starProjection x, z⟫_ℂ = 0 := by
    rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr (hV hz), hxz]
  have hp : ‖V.starProjection x‖ ≤ ε * ‖x‖ := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [map_sub, V.starProjection_eq_self_iff.mpr (hV hz), norm_sub_sq (𝕜 := ℂ),
      mul_pow, norm_sub_sq (𝕜 := ℂ), hxz, hpxz, map_zero] at hs
    apply le_of_sq_le_sq _ (mul_nonneg hε (norm_nonneg _))
    rw [mul_pow]
    have ht := mul_le_mul_of_nonneg_right (pow_le_one₀ hε hε1.le (n := 2)) (sq_nonneg ‖z‖)
    linarith only [hs, ht]
  calc
    ‖⟪x, y⟫_ℂ‖ = ‖⟪V.starProjection x, y⟫_ℂ‖ := by
      rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hy]
    _ ≤ _ := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

end Angle

namespace Overlap

variable {L E R α γ a c H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Open virtual amplitudes with the two spectator physical indices. -/
abbrev Amplitude (α L E R γ : Type*) := α → L → E → R → γ → ℂ

/-- Leave the right side free after imposing the left tensor. -/
def left (A : a → α → L → ℂ) : Submodule ℂ (Amplitude α L E R γ) :=
  Submodule.span ℂ (Set.range fun t : a × (E → R → γ → ℂ) ↦
    fun p l e r q ↦ A t.1 p l * t.2 e r q)

/-- Leave the left side free after imposing the right tensor. -/
def right (C : c → R → γ → ℂ) : Submodule ℂ (Amplitude α L E R γ) :=
  Submodule.span ℂ (Set.range fun t : c × (α → L → E → ℂ) ↦
    fun p l e r q ↦ t.2 p l e * C t.1 r q)

/-- Impose both tensors, leaving the exposed boundary of the middle region free. -/
def both (A : a → α → L → ℂ) (C : c → R → γ → ℂ) :
    Submodule ℂ (Amplitude α L E R γ) :=
  Submodule.span ℂ (Set.range fun t : a × c × (E → ℂ) ↦
    fun p l e r q ↦ A t.1 p l * (t.2.2 e * C t.2.1 r q))

/-- Imposing both tensors includes the left constraint. -/
lemma both_le_left (A : a → α → L → ℂ) (C : c → R → γ → ℂ) :
    both (E := E) A C ≤ left A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, j, f⟩, rfl⟩
  exact Submodule.subset_span ⟨(i, fun e r q ↦ f e * C j r q), rfl⟩

/-- Imposing both tensors includes the right constraint. -/
lemma both_le_right (A : a → α → L → ℂ) (C : c → R → γ → ℂ) :
    both (E := E) A C ≤ right C := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, j, f⟩, rfl⟩
  exact Submodule.subset_span ⟨(j, fun p l e ↦ A i p l * f e), by simp only [mul_assoc]⟩

/-- The action on the first two legs, leaving the third one untouched. -/
def onLeft (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)) (x : L → E → R → ℂ) :
    L → E → R → ℂ := fun l e r ↦ S (fun i j ↦ x i j r) l e

/-- A relative approximation of the middle boundary Gram form by `Sᴴ Tᴴ B`.
Here `S` acts on `L E` and `T`, `B` act on `E R`. The right factor `Tᴴ B`
may be arbitrary if the middle tensor is injective. For singular tensors
we allow `B = T` or a test map `T` supported on the right marginal.
All inequalities are on the original space, with no spectral cutoff. -/
structure IsFactorization [Fintype L] (M : (L → E → R → ℂ) →ₗ[ℂ] H)
    (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)) (T B : (E → R → ℂ) →ₗ[ℂ] K) (ε : ℝ) : Prop where
  /-- Relative error of the proposed product on the middle tensor. -/
  bound : ∀ x y, ‖⟪M x, M y⟫_ℂ - ∑ l, ⟪T (onLeft S x l), B (y l)⟫_ℂ‖ ≤
    ‖M x‖ * (ε * ‖M y‖)
  /-- Either the right factor is a Gram form, or its test map kills the
  kernel of the right marginal. -/
  support : B = T ∨ ∀ z, (∀ f : L → ℂ, M (fun l ↦ f l • z) = 0) → T z = 0

/-- For an injective middle tensor with a nonempty left basis, the two factors
may be arbitrary, including non-Hermitian operators. -/
theorem IsFactorization.of_injective [Fintype L] [Nonempty L]
    {M : (L → E → R → ℂ) →ₗ[ℂ] H} {S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)}
    {T B : (E → R → ℂ) →ₗ[ℂ] K} {ε : ℝ} (hinj : Function.Injective M)
    (h : ∀ x y, ‖⟪M x, M y⟫_ℂ - ∑ l, ⟪T (onLeft S x l), B (y l)⟫_ℂ‖ ≤
      ‖M x‖ * (ε * ‖M y‖)) :
    IsFactorization M S T B ε := by
  refine ⟨h, .inr fun z hz ↦ ?_⟩
  obtain ⟨l⟩ := ‹Nonempty L›
  have h0 : (fun _ : L ↦ (1 : ℂ) • z) = 0 := hinj ((hz fun _ ↦ 1).trans (map_zero M).symm)
  rw [show z = 0 by simpa using congrFun h0 l, map_zero]

/-- The single-boundary criterion with existentially quantified factors. -/
def HasFactorization [Fintype L] [Fintype E] [Fintype R]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H) (ε : ℝ) : Prop :=
  ∃ (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ))
    (T B : (E → R → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (E × R)), IsFactorization M S T B ε

/-- The virtual boundary at fixed spectator indices. -/
def slice (x : Amplitude α L E R γ) (i : α × γ) : L → E → R → ℂ :=
  fun l e r ↦ x i.1 l e r i.2

/-- Apply the open tensor of the middle region, retaining both physical spectators. -/
def contract (M : (L → E → R → ℂ) →ₗ[ℂ] H) :
    Amplitude α L E R γ →ₗ[ℂ] PiLp 2 (fun _ : α × γ ↦ H) where
  toFun x := WithLp.toLp 2 fun i ↦ M (slice x i)
  map_add' x y := by
    ext i
    exact M.map_add (slice x i) (slice y i)
  map_smul' z x := by
    ext i
    exact M.map_smul z (slice x i)

private def alongRight (T : (E → R → ℂ) →ₗ[ℂ] K) :
    (E → R → γ → ℂ) →ₗ[ℂ] PiLp 2 (fun _ : γ ↦ K) where
  toFun x := WithLp.toLp 2 fun q ↦ T (fun e r ↦ x e r q)
  map_add' x y := by
    ext q
    exact T.map_add (fun e r ↦ x e r q) (fun e r ↦ y e r q)
  map_smul' z x := by
    ext q
    exact T.map_smul z (fun e r ↦ x e r q)

/-- Right virtual constraint including the free exposed leg. -/
def rightSpace (C : c → R → γ → ℂ) : Submodule ℂ (E → R → γ → ℂ) :=
  Submodule.span ℂ (Set.range fun t : c × (E → ℂ) ↦
    fun e r q ↦ t.2 e * C t.1 r q)

private def actSlice (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)) (p : α) (l : L) :
    Amplitude α L E R γ →ₗ[ℂ] (E → R → γ → ℂ) where
  toFun x e r q := onLeft S (slice x (p, q)) l e r
  map_add' x y := by
    funext e r q
    exact congrFun (congrFun (S.map_add (fun i j ↦ x p i j r q) (fun i j ↦ y p i j r q)) l) e
  map_smul' z x := by
    funext e r q
    exact congrFun (congrFun (S.map_smul z (fun i j ↦ x p i j r q)) l) e

private lemma actSlice_mem (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)) (C : c → R → γ → ℂ)
    (p : α) (l : L) {y : Amplitude α L E R γ} (hy : y ∈ right C) :
    actSlice S p l y ∈ rightSpace C := by
  suffices right C ≤ (rightSpace C).comap (actSlice S p l) from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, w⟩, rfl⟩
  refine Submodule.subset_span ⟨(j, S (w p) l), ?_⟩
  funext e r q
  change S (w p) l e * C j r q = S (fun i k ↦ w p i k * C j r q) l e
  simp_rw [mul_comm _ (C j r q)]
  exact (congrFun (congrFun (S.map_smul (C j r q) (w p)) l) e).symm

/-- Tensor a left generator with any vector satisfying the right constraint. -/
lemma left_mul_mem_both (A : a → α → L → ℂ) (C : c → R → γ → ℂ) (i : a)
    {z : E → R → γ → ℂ} (hz : z ∈ rightSpace C) :
    (fun p l ↦ A i p l • z) ∈ both A C := by
  let f : (E → R → γ → ℂ) →ₗ[ℂ] Amplitude α L E R γ :=
    { toFun z := fun p l ↦ A i p l • z
      map_add' x y := by funext p l; exact smul_add _ _ _
      map_smul' w x := by funext p l; exact smul_comm _ _ _ }
  suffices rightSpace C ≤ (both A C).comap f from this hz
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, w⟩, rfl⟩
  exact Submodule.subset_span ⟨(i, j, w), rfl⟩

private lemma tensor_mem_right (C : c → R → γ → ℂ) (f : α → L → ℂ)
    {z : E → R → γ → ℂ} (hz : z ∈ rightSpace C) :
    (fun p l ↦ f p l • z) ∈ right C := by
  let g : (E → R → γ → ℂ) →ₗ[ℂ] Amplitude α L E R γ :=
    { toFun z := fun p l ↦ f p l • z
      map_add' x y := by funext p l; exact smul_add _ _ _
      map_smul' w x := by funext p l; exact smul_comm _ _ _ }
  suffices rightSpace C ≤ (right C).comap g from this hz
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, w⟩, rfl⟩
  refine Submodule.subset_span ⟨(j, fun p l e ↦ f p l * w e), ?_⟩
  funext p l e r q
  exact mul_assoc _ _ _

/-- A right constraint on the full virtual array acts separately on
every pair of left labels. -/
theorem mem_right_iff [Finite α] [Finite L] (C : c → R → γ → ℂ)
    {x : Amplitude α L E R γ} : x ∈ right C ↔ ∀ p l, x p l ∈ rightSpace C := by
  classical
  constructor
  · exact fun h p l ↦ actSlice_mem LinearMap.id C p l h
  · intro h
    let := Fintype.ofFinite α
    let := Fintype.ofFinite L
    have ht (p : α) (l : L) := tensor_mem_right C
      (fun i j ↦ if p = i ∧ l = j then 1 else 0) (h p l)
    have he : x = ∑ p, ∑ l, fun i j ↦ (if p = i ∧ l = j then (1 : ℂ) else 0) • x p l := by
      funext i j
      simp [Finset.sum_apply, ite_smul, ite_and, Finset.sum_ite_irrel]
    rw [he]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun l _ ↦ ht p l

private lemma exists_residual {D : Type*} [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] (Y : Submodule ℂ D) (T B : D →ₗ[ℂ] K)
    (h : ∀ z ∈ Y, B z ∈ (Y.map T)ᗮ → T z = 0) (f : D) :
    ∃ z ∈ Y, B (f - z) ∈ (Y.map T)ᗮ := by
  let P := (Y.map T).orthogonalProjectionOnto.toLinearMap.comp (B.comp Y.subtype)
  let R := T.comp Y.subtype
  have hker : LinearMap.ker P ≤ LinearMap.ker R := fun z hz ↦
    h z z.property (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz)
  have hdim := Submodule.finrank_mono hker
  have hp := P.finrank_range_add_finrank_ker
  have hr := R.finrank_range_add_finrank_ker
  have hrange : LinearMap.range R = Y.map T := by
    simp only [R, LinearMap.range_comp, Y.range_subtype]
  rw [hrange] at hr
  have hs : Function.Surjective P := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (by omega)
  obtain ⟨z, hz⟩ := hs ((Y.map T).orthogonalProjectionOnto (B f))
  refine ⟨z, z.property, Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ?_⟩
  rw [map_sub, map_sub, sub_eq_zero]
  exact hz.symm

variable [Fintype γ]

private lemma exists_correction [Finite E] [Finite R] (A : a → α → L → ℂ) (C : c → R → γ → ℂ)
    (T B : (E → R → ℂ) →ₗ[ℂ] K)
    (h : ∀ z ∈ rightSpace C, alongRight B z ∈ ((rightSpace C).map (alongRight T))ᗮ →
      alongRight T z = 0) (x : Amplitude α L E R γ) (hx : x ∈ left A) :
    ∃ w ∈ both (E := E) A C, ∀ p l, alongRight B ((x - w) p l) ∈
      ((rightSpace C).map (alongRight T))ᗮ := by
  let Y := (rightSpace (E := E) C).map (alongRight T)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, f⟩, rfl⟩ := hx
    obtain ⟨z, hz, hz'⟩ := exists_residual (rightSpace C) (alongRight T) (alongRight B) h f
    refine ⟨_, left_mul_mem_both A C i hz, fun p l ↦ ?_⟩
    change alongRight B (A i p l • f - A i p l • z) ∈ Yᗮ
    rw [← smul_sub, map_smul]
    exact Yᗮ.smul_mem _ hz'
  | zero =>
    exact ⟨0, (both A C).zero_mem, fun p l ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, he⟩ := hx
    obtain ⟨t, ht, hf⟩ := hy
    refine ⟨z + t, (both A C).add_mem hz ht, fun p l ↦ ?_⟩
    rw [add_sub_add_comm, Pi.add_apply, Pi.add_apply, map_add]
    exact Yᗮ.add_mem (he p l) (hf p l)
  | smul k x _ hx =>
    obtain ⟨z, hz, he⟩ := hx
    refine ⟨k • z, (both A C).smul_mem k hz, fun p l ↦ ?_⟩
    rw [← smul_sub, Pi.smul_apply, Pi.smul_apply, map_smul]
    exact Yᗮ.smul_mem _ (he p l)

variable [Fintype α] [Fintype L]

private lemma inner_sum_zero (C : c → R → γ → ℂ)
    (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)) (T B : (E → R → ℂ) →ₗ[ℂ] K)
    {x y : Amplitude α L E R γ} (hy : y ∈ right C)
    (hx : ∀ p l, alongRight B (x p l) ∈ ((rightSpace C).map (alongRight T))ᗮ) :
    ∑ i : α × γ, ∑ l, ⟪T (onLeft S (slice y i) l), B (slice x i l)⟫_ℂ = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have h := hx p l
  rw [Submodule.mem_orthogonal] at h
  have he := h _ (Submodule.mem_map_of_mem (actSlice_mem S C p l hy))
  rw [PiLp.inner_apply] at he
  exact he

private lemma IsFactorization.inner_le {M : (L → E → R → ℂ) →ₗ[ℂ] H}
    {S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)} {T B : (E → R → ℂ) →ₗ[ℂ] K}
    {ε : ℝ} (hf : IsFactorization M S T B ε) (hε : 0 ≤ ε)
    {C : c → R → γ → ℂ} {x y : Amplitude α L E R γ} (hy : y ∈ right C)
    (hx : ∀ p l, alongRight B (x p l) ∈ ((rightSpace C).map (alongRight T))ᗮ) :
    ‖⟪contract M y, contract M x⟫_ℂ‖ ≤ ‖contract M y‖ * (ε * ‖contract M x‖) := by
  rw [PiLp.inner_apply, ← sub_zero (∑ i, ⟪contract M y i, contract M x i⟫_ℂ),
    ← inner_sum_zero C S T B hy hx, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ hf.bound (slice y i) (slice x i)).trans ?_
  simp only [← mul_assoc, mul_right_comm _ ε, ← Finset.sum_mul]
  have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i ↦ ‖M (slice y i)‖) (fun i ↦ ‖M (slice x i)‖)
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact mul_le_mul_of_nonneg_right hs hε

private lemma IsFactorization.compatible {M : (L → E → R → ℂ) →ₗ[ℂ] H}
    {S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)} {T B : (E → R → ℂ) →ₗ[ℂ] K}
    {ε : ℝ} (hf : IsFactorization M S T B ε) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (C : c → R → γ → ℂ) (z : E → R → γ → ℂ) (hz : z ∈ rightSpace C)
    (hb : alongRight B z ∈ ((rightSpace C).map (alongRight T))ᗮ) :
    alongRight T z = 0 := by
  rcases hf.support with rfl | hs
  · exact inner_self_eq_zero.mp <|
      (Submodule.mem_orthogonal _ _).mp hb _ (Submodule.mem_map_of_mem hz)
  ext q
  apply hs (fun e r ↦ z e r q)
  intro f
  let x : Amplitude Unit L E R γ := fun _ l ↦ f l • z
  have h := hf.inner_le hε (tensor_mem_right C (fun _ ↦ f) hz) (x := x) (fun _ l ↦ by
    change alongRight B (f l • z) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ hb)
  have he : contract M x = 0 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at h
    change ‖contract M x‖ ^ 2 ≤ ‖contract M x‖ * (ε * ‖contract M x‖) at h
    by_contra hn
    nlinarith [mul_pos (sub_pos.mpr hε1) (sq_pos_of_pos (norm_pos_iff.mpr hn))]
  exact congrArg (fun t ↦ t ((), q)) he

/-- **One boundary Gram matrix suffices.** The three regions are blocked into
the arbitrary open tensors `A`, `M` and `C`. Only `M` must satisfy the relative
factorization bound. All tensors may have a kernel. For error below one the
intersection equals the image of the full contraction, and the defect of the
two physical projections is at most the same error. Compare arXiv:1709.07691,
Theorem 10, for a criterion using four compatible approximations. -/
theorem IsFactorization.overlap [Finite E] [Finite R] [FiniteDimensional ℂ H]
    {M : (L → E → R → ℂ) →ₗ[ℂ] H} {S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)}
    {T B : (E → R → ℂ) →ₗ[ℂ] K}
    {ε : ℝ} (hf : IsFactorization M S T B ε) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (A : a → α → L → ℂ) (C : c → R → γ → ℂ) :
    let U := (left (γ := γ) A).map (contract M)
    let V := (right (α := α) C).map (contract M)
    let W := (both A C).map (contract M)
    W = U ⊓ V ∧ ‖U.starProjection ∘L V.starProjection - W.starProjection‖ ≤ ε := by
  refine overlap_of_corrections _ _ _ (Submodule.map_mono (both_le_left A C))
    (Submodule.map_mono (both_le_right A C)) hε hε1 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨w, hw, hw'⟩ := exists_correction A C T B (hf.compatible hε hε1 C) x hx
  refine ⟨_, Submodule.mem_map_of_mem hw, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← map_sub]
  exact hf.inner_le hε hy hw'

end Overlap

end TNLean.PEPS
