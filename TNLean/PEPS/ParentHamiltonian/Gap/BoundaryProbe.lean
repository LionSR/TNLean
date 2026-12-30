/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryFactorization
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
# An exact converse using two identity attachments

Take the open tensor `M` of an overlap on virtual factors `L E R`. Attach
the identity on `L` and `R`, with no further exposed legs on either side.
The projection identity for this one pair tests exact gluing and commutation
for *every* pair of outer tensors. The result includes singular tensors.

The proof recovers the Gram form by a product through its right marginal.
The familiar matrix formula for the product, on the support of the exposed
marginal, is the Belavkin–Staszewski Markov condition. Compare
arXiv:2501.09708, Theorem 3.3. We work with a linear lift of an orthogonal
projection, so no inverse or rank assumption is needed.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.Overlap

variable {L E R H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- An identity attachment with no remaining virtual legs on its exterior. -/
def identityEnd (I : Type*) [DecidableEq I] (_ : Unit) (i j : I) : ℂ :=
  if i = j then 1 else 0

variable [DecidableEq L] [DecidableEq R]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H)

namespace Probe

/-- Insert an amplitude with a prescribed left coordinate. -/
def pinLeft (p : L) : (E → R → ℂ) →ₗ[ℂ] (L → E → R → ℂ) where
  toFun y l e r := if p = l then y e r else 0
  map_add' x y := by funext l e r; split <;> simp [*]
  map_smul' z x := by funext l e r; split <;> simp [*]

/-- Insert an amplitude with a prescribed right coordinate. -/
def pinRight (q : R) : (L → E → ℂ) →ₗ[ℂ] (L → E → R → ℂ) where
  toFun x l e r := if r = q then x l e else 0
  map_add' x y := by funext l e r; split <;> simp [*]
  map_smul' z x := by funext l e r; split <;> simp [*]

private def row (p : L) :
    (L → E → ℂ) →ₗ[ℂ] PiLp 2 (fun _ : L × R ↦ H) where
  toFun x := WithLp.toLp 2 fun i ↦ if i.1 = p then M (pinRight i.2 x) else 0
  map_add' x y := by ext i; by_cases h : i.1 = p <;> simp [h]
  map_smul' z x := by ext i; by_cases h : i.1 = p <;> simp [h]

private def column (q : R) (y : E → R → ℂ) : PiLp 2 (fun _ : L × R ↦ H) :=
  WithLp.toLp 2 fun i ↦ if i.2 = q then M (pinLeft i.1 y) else 0

/-- The exposed input of the middle tensor after contracting both identities.
Its Gram operator is the twice-traced marginal on `E`. -/
def joint : (E → ℂ) →ₗ[ℂ] PiLp 2 (fun _ : L × R ↦ H) where
  toFun z := WithLp.toLp 2 fun i ↦ M (pinLeft i.1 (fun e r ↦ if r = i.2 then z e else 0))
  map_add' x y := by
    ext i
    rw [PiLp.add_apply]
    simp only [← map_add]
    congr 2
    funext e r
    split <;> simp [*]
  map_smul' z x := by
    ext i
    rw [PiLp.smul_apply]
    simp only [RingHom.id_apply, ← map_smul]
    congr 2
    funext e r
    split <;> simp [*]

/-- A Gram factor of the marginal obtained by tracing out the left leg. -/
def marginal : (E → R → ℂ) →ₗ[ℂ] PiLp 2 (fun _ : L ↦ H) where
  toFun y := WithLp.toLp 2 fun p ↦ M (pinLeft p y)
  map_add' x y := by ext i; simp
  map_smul' z x := by ext i; simp

/-- The physical space with only the left identity attached. -/
def U : Submodule ℂ (PiLp 2 (fun _ : L × R ↦ H)) :=
  (left (identityEnd L)).map (contract M)

/-- The physical space with only the right identity attached. -/
def V : Submodule ℂ (PiLp 2 (fun _ : L × R ↦ H)) :=
  (right (identityEnd R)).map (contract M)

/-- The space with both identities attached and only `E` still free. -/
def W : Submodule ℂ (PiLp 2 (fun _ : L × R ↦ H)) :=
  (both (identityEnd L) (identityEnd R)).map (contract M)

private lemma row_mem (p : L) (x : L → E → ℂ) : row M p x ∈ V M := by
  let f := fun (i : L) l e ↦ if i = p then x l e else 0
  refine ⟨_, Submodule.subset_span ⟨((), f), rfl⟩, ?_⟩
  ext ⟨i, j⟩
  change M (fun l e r ↦ f i l e * identityEnd R () r j) =
    if i = p then M (pinRight j x) else 0
  split
  · rename_i h
    congr 1
    funext l e r
    by_cases h' : r = j <;> simp [pinRight, identityEnd, h, h', f]
  · rename_i h
    simpa [f, h, -map_zero] using! M.map_zero

private lemma column_mem (q : R) (y : E → R → ℂ) : column M q y ∈ U M := by
  let f := fun e r (j : R) ↦ if j = q then y e r else 0
  refine ⟨_, Submodule.subset_span ⟨((), f), rfl⟩, ?_⟩
  ext ⟨i, j⟩
  change M (fun l e r ↦ identityEnd L () i l * f e r j) =
    if j = q then M (pinLeft i y) else 0
  split
  · rename_i h
    congr 1
    funext l e r
    by_cases h' : i = l <;> simp [pinLeft, identityEnd, h, h', f]
  · rename_i h
    simpa [f, h, -map_zero] using! M.map_zero

private lemma joint_eq (z : E → ℂ) :
    contract M (fun p l e r q ↦ identityEnd L () p l * (z e * identityEnd R () r q)) =
      joint M z := by
  ext ⟨p, q⟩
  change M (fun l e r ↦ identityEnd L () p l * (z e * identityEnd R () r q)) =
    M (pinLeft p (fun e r ↦ if r = q then z e else 0))
  congr 1
  funext l e r
  by_cases h : p = l <;> by_cases h' : r = q <;> simp [pinLeft, identityEnd, h, h']

private lemma range_joint : (joint M).range = W M := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [← joint_eq]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨((), (), z), rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨i, j, z⟩, rfl⟩ := hm
      exact ⟨z, (joint_eq M z).symm⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul z _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ z hx

variable [Fintype L] [Fintype R]

private lemma inner_row_column (p : L) (q : R) (x : L → E → ℂ) (y : E → R → ℂ) :
    ⟪row M p x, column M q y⟫_ℂ = ⟪M (pinRight q x), M (pinLeft p y)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · simp [row, column, apply_ite]
  · intro i _ hi
    simp [row, hi]
  · simp

private lemma inner_joint_column (q : R) (z : E → ℂ) (y : E → R → ℂ) :
    ⟪joint M z, column M q y⟫_ℂ =
      ⟪marginal M (fun e r ↦ if r = q then z e else 0), marginal M y⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, PiLp.inner_apply]
  simp [joint, column, marginal, apply_ite]

variable [FiniteDimensional ℂ H]

-- Avoid a search through properness over the reals for each composite space.
private theorem projectable (S : Submodule ℂ H) : S.HasOrthogonalProjection := by
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  exact .ofCompleteSpace S

attribute [local instance] projectable

private lemma exists_lift :
    ∃ C : PiLp 2 (fun _ : L × R ↦ H) →ₗ[ℂ] (E → ℂ),
      ∀ x, joint M (C x) = (W M).starProjection x := by
  rw [← range_joint]
  let F := joint M
  obtain ⟨j, hj⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  refine ⟨j ∘ₗ F.range.orthogonalProjectionOnto.toLinearMap, fun x ↦ ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hj (F.range.orthogonalProjectionOnto x))

/-- Exactly contracting both identity attachments equals successively
projecting onto the two one-sided images. -/
def Exact : Prop := (U M).starProjection ∘L (V M).starProjection = (W M).starProjection

/-- The normal equations for recovering from the right marginal. With identity
extensions implicit, they read `G_E S = G_LE`. The solution need not be unique
outside the support of the exposed marginal. -/
def IsRecovery (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)) : Prop :=
  ∀ p x z, ⟪joint M (S x p), joint M z⟫_ℂ =
    ∑ q, ⟪M (pinRight q x), M (pinLeft p (fun e r ↦ if r = q then z e else 0))⟫_ℂ

private lemma recovery_iff (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)) :
    IsRecovery M S ↔ ∀ p x, joint M (S x p) = (W M).starProjection (row M p x) := by
  have hw (z) : joint M z ∈ W M := (range_joint M) ▸ LinearMap.mem_range_self _ _
  have hid (p) (x) (z) :
      ⟪(W M).starProjection (row M p x), joint M z⟫_ℂ =
        ∑ q, ⟪M (pinRight q x), M (pinLeft p (fun e r ↦ if r = q then z e else 0))⟫_ℂ := by
    rw [(W M).inner_starProjection_left_eq_right, (W M).starProjection_eq_self_iff.mpr (hw _),
      PiLp.inner_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · simp [row, joint]
    · intro i _ hi
      simp [row, hi]
    · simp
  constructor
  · intro h p x
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hm := (W M).sub_mem (hw (S x p)) ((W M).starProjection_apply_mem (row M p x))
    obtain ⟨z, hz⟩ := (le_of_eq (range_joint M).symm) hm
    rw [inner_sub_left, ← hz, hid, h p x z]
    exact sub_self _
  · intro h p x z
    rw [h, hid]

/-- Recovery operators always exist, including for singular boundary tensors. -/
theorem exists_recovery : ∃ S, IsRecovery M S := by
  obtain ⟨C, hC⟩ := exists_lift M
  refine ⟨LinearMap.pi (fun p ↦ C ∘ₗ row M p), (recovery_iff _ _).mpr ?_⟩
  exact fun p x ↦ hC _

omit [FiniteDimensional ℂ H] in
private lemma sum_rows (x y : L → E → R → ℂ) :
    (∑ p, ∑ q, ⟪row M p (fun l e ↦ x l e q), column M q (y p)⟫_ℂ) =
      ⟪M x, M y⟫_ℂ := by
  have hx : (∑ q, pinRight q (fun l e ↦ x l e q)) = x := by
    funext l e r
    simp [Finset.sum_apply, pinRight]
  have hy : (∑ p, pinLeft p (y p)) = y := by
    funext l e r
    simp [Finset.sum_apply, pinLeft]
  simp_rw [inner_row_column, ← sum_inner, ← map_sum, hx]
  rw [← inner_sum, ← map_sum, hy]

omit [FiniteDimensional ℂ H] in
private lemma sum_joint (S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ))
    (x y : L → E → R → ℂ) (p : L) :
    (∑ q, ⟪joint M (S (fun l e ↦ x l e q) p), column M q (y p)⟫_ℂ) =
      ⟪marginal M (onLeft S x p), marginal M (y p)⟫_ℂ := by
  simp_rw [inner_joint_column]
  rw [← sum_inner, ← map_sum]
  congr 2
  funext e r
  simp [Finset.sum_apply, onLeft]

variable {M}

/-- The recovered product is canonical even when the normal equations
have multiple solutions. -/
theorem IsRecovery.product_eq {S S' : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)}
    (h : IsRecovery M S) (h' : IsRecovery M S') (x y : L → E → R → ℂ) :
    ∑ p, ⟪marginal M (onLeft S x p), marginal M (y p)⟫_ℂ =
      ∑ p, ⟪marginal M (onLeft S' x p), marginal M (y p)⟫_ℂ := by
  apply Finset.sum_congr rfl
  intro p _
  rw [← sum_joint, ← sum_joint]
  simp_rw [(recovery_iff _ _).mp h, (recovery_iff _ _).mp h']

/-- The projection identity forces an exact product through **the actual
right marginal**. In particular the right factor can be positive. -/
theorem Exact.recovery (h : Exact M) :
    ∃ S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ), ∀ x y,
      ⟪M x, M y⟫_ℂ = ∑ p, ⟪marginal M (onLeft S x p), marginal M (y p)⟫_ℂ := by
  obtain ⟨S, hS⟩ := exists_recovery M
  have hs := (recovery_iff _ _).mp hS
  refine ⟨S, fun x y ↦ ?_⟩
  rw [← sum_rows]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← sum_joint]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  unfold Exact at h
  rw [hs, ← h, ContinuousLinearMap.comp_apply,
    (V M).starProjection_eq_self_iff.mpr (row_mem _ _ _),
    (U M).inner_starProjection_left_eq_right,
    (U M).starProjection_eq_self_iff.mpr (column_mem _ _ _)]

private lemma square_aux (T : H →ₗ[ℂ] K) :
    ∃ B : H →ₗ[ℂ] H, ∀ x y, ⟪B x, B y⟫_ℂ = ⟪T x, T y⟫_ℂ := by
  have hd : Module.finrank ℂ T.kerᗮ = Module.finrank ℂ T.range := by
    have h := T.finrank_range_add_finrank_ker
    have h' := T.ker.finrank_add_finrank_orthogonal
    omega
  let e : T.range ≃ₗᵢ[ℂ] T.kerᗮ :=
    (stdOrthonormalBasis ℂ T.range).repr.trans
      ((stdOrthonormalBasis ℂ T.kerᗮ).reindex (finCongr hd)).repr.symm
  let i := T.kerᗮ.subtypeₗᵢ.comp e.toLinearIsometry
  exact ⟨i.toLinearMap ∘ₗ T.rangeRestrict, fun x y ↦
    i.inner_map_map (T.rangeRestrict x) (T.rangeRestrict y)⟩

variable [Fintype E]

omit [DecidableEq R] in
private lemma square (T : (E → R → ℂ) →ₗ[ℂ] K) :
    ∃ B : (E → R → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (E × R),
      ∀ x y, ⟪B x, B y⟫_ℂ = ⟪T x, T y⟫_ℂ := by
  let pack : (E → R → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (E × R) :=
    { toFun x := WithLp.toLp 2 fun i ↦ x i.1 i.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let unpack : EuclideanSpace ℂ (E × R) →ₗ[ℂ] (E → R → ℂ) :=
    { toFun x e r := x (e, r)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨B, hB⟩ := square_aux (T ∘ₗ unpack)
  exact ⟨B ∘ₗ pack, fun x y ↦ hB (pack x) (pack y)⟩

/-- **A single probe is complete.** No condition on the rank of `M` is
required. The right factor can be chosen as a Gram factor of the right
marginal, even if the original product was non-Hermitian. -/
theorem exact_iff_factorization : Exact M ↔ HasFactorization M 0 := by
  constructor
  · intro h
    obtain ⟨S, hs⟩ := h.recovery
    obtain ⟨T, ht⟩ := square (marginal M)
    refine ⟨S, T, T, ⟨fun x y ↦ ?_, .inl rfl⟩⟩
    simp only [ht, hs, sub_self, norm_zero, zero_mul, mul_zero, le_refl]
  · rintro ⟨S, T, B, h⟩
    have hb := (h.overlap le_rfl zero_lt_one (identityEnd L) (identityEnd R)).2
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

omit [Fintype E] in
/-- Testing identity attachments proves exact gluing with arbitrary
spectator systems and arbitrary outer tensors. -/
theorem Exact.all_attachments [Finite E] {a c α γ : Type*} [Fintype α] [Fintype γ]
    (h : Exact M) (A : a → α → L → ℂ) (C : c → R → γ → ℂ) :
    let U' := (left (γ := γ) A).map (contract M)
    let V' := (right (α := α) C).map (contract M)
    let W' := (both A C).map (contract M)
    W' = U' ⊓ V' ∧ U'.starProjection ∘L V'.starProjection = W'.starProjection := by
  let _ := Fintype.ofFinite E
  obtain ⟨S, T, B, h'⟩ := exact_iff_factorization.mp h
  obtain ⟨hi, he⟩ := h'.overlap le_rfl zero_lt_one A C
  exact ⟨hi, sub_eq_zero.mp (norm_le_zero_iff.mp he)⟩

noncomputable section Quantitative

/-- The measured error, with the projector onto the joint image subtracted.
Extra intersection vectors count as error one. -/
def defect (M : (L → E → R → ℂ) →ₗ[ℂ] H) : ℝ :=
  ‖(U M).starProjection ∘L (V M).starProjection - (W M).starProjection‖

/-- The squared Euclidean norm before applying the open map. -/
def mass (x : L → E → R → ℂ) : ℝ := ∑ p, ∑ e, ∑ q, ‖x p e q‖ ^ 2

/-- Upper bounds for the two partial traces of the Gram matrix, normalized
by the dimension traced out. The same pair of bounds controls every probe
input. No lower bound or invertibility is required here. -/
structure MarginalsLE (M : (L → E → R → ℂ) →ₗ[ℂ] H) (a b : ℝ) : Prop where
  /-- Bound on the marginal on `L E`. -/
  left : ∀ x, ∑ j, ‖M (pinRight j x)‖ ^ 2 ≤
    Fintype.card R * a * ∑ l, ∑ e, ‖x l e‖ ^ 2
  /-- Bound on the marginal on `E R`. -/
  right : ∀ y, ∑ i, ‖M (pinLeft i y)‖ ^ 2 ≤
    Fintype.card L * b * ∑ r, ∑ e, ‖y e r‖ ^ 2

variable {I : Type*} [Fintype I] [DecidableEq I]

-- Subtracting the part along the maximally entangled vector before the
-- Cauchy–Schwarz step replaces d² by d² - 1. Work at scale d to avoid division.
private def centered (p i : I) (x : I → E → ℂ) (l : I) (e : E) : ℂ :=
  (if i = p then (Fintype.card I : ℂ) * x l e else 0) -
    if i = l then x p e else 0

omit [Fintype E] in
private lemma centered_sq (p i l : I) (x : I → E → ℂ) (e : E) :
    let d : ℝ := Fintype.card I
    ‖centered p i x l e‖ ^ 2 =
      (if i = p then d ^ 2 * ‖x l e‖ ^ 2 else 0) +
      (if i = l then ‖x p e‖ ^ 2 else 0) -
      if i = p then (if l = p then 2 * d * ‖x p e‖ ^ 2 else 0) else 0 := by
  dsimp only [centered]
  by_cases hi : i = p
  · subst i
    by_cases hl : l = p
    · subst l
      simp only [ite_true, ← sub_one_mul, norm_mul, mul_pow]
      rw [show (Fintype.card I : ℂ) - 1 = ((Fintype.card I : ℝ) - 1 : ℝ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    · simp [hl, Ne.symm hl, mul_pow]
  · simp only [ite_eq_right hi]
    by_cases hl : i = l <;> simp [hl]

private lemma sum_centered (x : I → E → ℂ) :
    let d : ℝ := Fintype.card I
    ∑ p, ∑ i, ∑ l, ∑ e, ‖centered p i x l e‖ ^ 2 =
      d * (d ^ 2 - 1) * ∑ l, ∑ e, ‖x l e‖ ^ 2 := by
  dsimp only
  simp_rw [centered_sq]
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    ← Finset.mul_sum]
  ring

variable (M)

private def centeredRow (p : L) (x : L → E → ℂ) :=
  (Fintype.card L : ℂ) • row M p x - joint M (x p)

private def centeredColumn (q : R) (y : E → R → ℂ) :=
  (Fintype.card R : ℂ) • column M q y - joint M (fun e ↦ y e q)

omit [Fintype R] [Fintype E] [FiniteDimensional ℂ H] in
private lemma centeredRow_apply (p i : L) (x : L → E → ℂ) (j : R) :
    centeredRow M p x (i, j) = M (pinRight j (centered p i x)) := by
  change (Fintype.card L : ℂ) • (if i = p then M (pinRight j x) else 0) -
    M (pinLeft i (fun e r ↦ if r = j then x p e else 0)) = _
  rw [← map_zero M, ← apply_ite M, ← map_smul, ← map_sub]
  congr 1
  funext l e r
  simp only [pinLeft, pinRight, centered, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Pi.smul_apply, ite_apply, Pi.zero_apply]
  split_ifs <;> simp

omit [Fintype L] [Fintype E] [FiniteDimensional ℂ H] in
private lemma centeredColumn_apply (q j : R) (y : E → R → ℂ) (i : L) :
    centeredColumn M q y (i, j) =
      M (pinLeft i fun e r ↦ centered q j (fun l f ↦ y f l) r e) := by
  change (Fintype.card R : ℂ) • (if j = q then M (pinLeft i y) else 0) -
    M (pinLeft i (fun e r ↦ if r = j then y e q else 0)) = _
  rw [← map_zero M, ← apply_ite M, ← map_smul, ← map_sub]
  congr 1
  funext l e r
  simp only [pinLeft, centered, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Pi.smul_apply, ite_apply, Pi.zero_apply]
  rw [show (if j = r then y e q else 0) = (if r = j then y e q else 0) by simp [eq_comm]]
  split_ifs <;> simp

variable {M} {a b : ℝ}

omit [FiniteDimensional ℂ H] in
private lemma MarginalsLE.rows (h : MarginalsLE M a b) (x : L → E → ℂ) :
    let d : ℝ := Fintype.card L
    ∑ p, ‖centeredRow M p x‖ ^ 2 ≤
      Fintype.card R * a * (d * (d ^ 2 - 1) * ∑ l, ∑ e, ‖x l e‖ ^ 2) := by
  dsimp only
  rw [← sum_centered x]
  simp_rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, centeredRow_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ h.left _

omit [FiniteDimensional ℂ H] in
private lemma MarginalsLE.columns (h : MarginalsLE M a b) (y : E → R → ℂ) :
    let d : ℝ := Fintype.card R
    ∑ q, ‖centeredColumn M q y‖ ^ 2 ≤
      Fintype.card L * b * (d * (d ^ 2 - 1) * ∑ r, ∑ e, ‖y e r‖ ^ 2) := by
  dsimp only
  rw [← sum_centered (fun l f ↦ y f l)]
  simp_rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, centeredColumn_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ h.right _

omit [FiniteDimensional ℂ H] in
private lemma MarginalsLE.row_sum (h : MarginalsLE M a b) (x : L → E → R → ℂ) :
    let d : ℝ := Fintype.card L
    ∑ i : L × R, ‖centeredRow M i.1 (fun l e ↦ x l e i.2)‖ ^ 2 ≤
      d * Fintype.card R * ((d ^ 2 - 1) * a * mass x) := by
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum fun q _ ↦ h.rows (fun l e ↦ x l e q)).trans ?_
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm (γ := R), show (∑ l, ∑ q, ∑ e, ‖x l e q‖ ^ 2) = mass x by
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm]
  exact le_of_eq (by ring)

omit [FiniteDimensional ℂ H] in
private lemma MarginalsLE.column_sum (h : MarginalsLE M a b) (y : L → E → R → ℂ) :
    let d : ℝ := Fintype.card R
    ∑ i : L × R, ‖centeredColumn M i.2 (y i.1)‖ ^ 2 ≤
      Fintype.card L * d * ((d ^ 2 - 1) * b * mass y) := by
  dsimp only
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun p _ ↦ h.columns (y p)).trans ?_
  simp only [← Finset.mul_sum]
  rw [show (∑ l, ∑ q, ∑ e, ‖y l e q‖ ^ 2) = mass y by
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm]
  exact le_of_eq (by ring)

variable (M)

omit [Fintype E] in
private lemma centered_inner (p : L) (q : R) (x : L → E → ℂ) (y : E → R → ℂ) :
    let D := (U M).starProjection ∘L (V M).starProjection - (W M).starProjection
    ⟪D (centeredRow M p x), centeredColumn M q y⟫_ℂ =
      (Fintype.card L : ℂ) * Fintype.card R *
        (⟪row M p x, column M q y⟫_ℂ - ⟪(W M).starProjection (row M p x), column M q y⟫_ℂ) := by
  have hU : W M ≤ U M := Submodule.map_mono (both_le_left _ _)
  have hV : W M ≤ V M := Submodule.map_mono (both_le_right _ _)
  have hw (z) : joint M z ∈ W M := (range_joint M) ▸ LinearMap.mem_range_self _ _
  have hu := (U M).sub_mem ((U M).smul_mem (Fintype.card R : ℂ) (column_mem M q y))
    (hU (hw (fun e ↦ y e q)))
  have hv := (V M).sub_mem ((V M).smul_mem (Fintype.card L : ℂ) (row_mem M p x))
    (hV (hw (x p)))
  change ⟪(U M).starProjection ((V M).starProjection (centeredRow M p x)) -
    (W M).starProjection (centeredRow M p x), centeredColumn M q y⟫_ℂ = _
  unfold centeredRow centeredColumn
  rw [(V M).starProjection_eq_self_iff.mpr hv, inner_sub_left,
    (U M).inner_starProjection_left_eq_right, (U M).starProjection_eq_self_iff.mpr hu]
  rw [map_sub, map_smul, (W M).starProjection_eq_self_iff.mpr (hw _)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  rw [(W M).inner_starProjection_left_eq_right _ (joint M _),
    (W M).starProjection_eq_self_iff.mpr (hw _), map_natCast]
  ring

omit [FiniteDimensional ℂ H] [DecidableEq I] in
private lemma norm_sum_inner_le (D : H →L[ℂ] H) (x y : I → H) {s t : ℝ}
    (hx : ∑ i, ‖x i‖ ^ 2 ≤ s) (hy : ∑ i, ‖y i‖ ^ 2 ≤ t) :
    ‖∑ i, ⟪D (x i), y i⟫_ℂ‖ ≤ ‖D‖ * (√s * √t) := by
  refine (norm_sum_le _ _).trans ?_
  have h (i) : ‖⟪D (x i), y i⟫_ℂ‖ ≤ ‖D‖ * (‖x i‖ * ‖y i‖) := by
    rw [← mul_assoc]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _))
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖)).trans
    (mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

variable {M} [Nonempty L] [Nonempty R]

/-- **Sharp absolute recovery bound.** The right factor is the actual right marginal.
The two dimension factors are `√(d² - 1)`. The joint component cancels before
the norm estimate. In particular the estimate is valid for noninjective tensors. -/
theorem MarginalsLE.recovery (h : MarginalsLE M a b)
    {S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ)} (hS : IsRecovery M S) (x y : L → E → R → ℂ) :
      ‖⟪M x, M y⟫_ℂ - ∑ p, ⟪marginal M (onLeft S x p), marginal M (y p)⟫_ℂ‖ ≤
        defect M * (√(((Fintype.card L : ℝ) ^ 2 - 1) * a * mass x) *
                    √(((Fintype.card R : ℝ) ^ 2 - 1) * b * mass y)) := by
  have hs := (recovery_iff _ _).mp hS
  let D := (U M).starProjection ∘L (V M).starProjection - (W M).starProjection
  have he := norm_sum_inner_le D
    (fun i : L × R ↦ centeredRow M i.1 fun l e ↦ x l e i.2)
    (fun i ↦ centeredColumn M i.2 (y i.1)) (h.row_sum x) (h.column_sum y)
  let k := (Fintype.card L : ℝ) * Fintype.card R
  have hk : 0 < k :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum : (∑ i : L × R, ⟪D (centeredRow M i.1 fun l e ↦ x l e i.2),
      centeredColumn M i.2 (y i.1)⟫_ℂ) = (k : ℂ) *
        (⟪M x, M y⟫_ℂ - ∑ p, ⟪marginal M (onLeft S x p), marginal M (y p)⟫_ℂ) := by
    rw [Fintype.sum_prod_type, ← sum_rows, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← sum_joint, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hs]
    simpa only [k, Complex.ofReal_mul, Complex.ofReal_natCast]
      using centered_inner M p q (fun l e ↦ x l e q) (y p)
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
    Real.sqrt_mul hk.le, Real.sqrt_mul hk.le,
    mul_mul_mul_comm (√k) _ (√k), Real.mul_self_sqrt hk.le, mul_left_comm] at he
  exact le_of_mul_le_mul_left he hk

omit [FiniteDimensional ℂ H] [Nonempty L] [Nonempty R] in
/-- A common upper bound on the full Gram matrix suffices for both marginals. -/
theorem MarginalsLE.of_upper (h : ∀ x, ‖M x‖ ^ 2 ≤ a * mass x) : MarginalsLE M a a := by
  constructor
  · intro x
    have he (j : R) : mass (pinRight j x) = ∑ l, ∑ e, ‖x l e‖ ^ 2 := by
      simp [mass, pinRight, apply_ite]
    refine (Finset.sum_le_sum fun j _ ↦ h (pinRight j x)).trans ?_
    simp [he, mul_assoc]
  · intro y
    have he (i : L) : mass (pinLeft i y) = ∑ r, ∑ e, ‖y e r‖ ^ 2 := by
      unfold mass
      rw [Finset.sum_eq_single i, Finset.sum_comm]
      · simp [pinLeft]
      · intro j _ hj
        simp [pinLeft, Ne.symm hj]
      · simp
    refine (Finset.sum_le_sum fun i _ ↦ h (pinLeft i y)).trans ?_
    simp [he, mul_assoc]

omit [FiniteDimensional ℂ H] [Nonempty L] [Nonempty R] [DecidableEq L] [DecidableEq R] in
private lemma relative_sqrt {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (x : L → E → R → ℂ) (hx : s * mass x ≤ ‖M x‖ ^ 2) :
    √(t * mass x) ≤ √(t / s) * ‖M x‖ := by
  have hp := div_nonneg ht hs.le
  rw [← Real.sqrt_sq (norm_nonneg (M x)), ← Real.sqrt_mul hp]
  apply Real.sqrt_le_sqrt
  simpa only [← mul_assoc, div_mul_cancel₀ t hs.ne'] using mul_le_mul_of_nonneg_left hx hp

/-- The error for *every* attachment, given a lower bound for the Gram matrix.
It can be passed directly to the single-boundary projection and gap theorems. -/
theorem MarginalsLE.factorization (h : MarginalsLE M a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {s : ℝ} (hs : 0 < s) (hl : ∀ x, s * mass x ≤ ‖M x‖ ^ 2) :
    HasFactorization M (defect M * √(((Fintype.card L : ℝ) ^ 2 - 1) * a / s) *
      √(((Fintype.card R : ℝ) ^ 2 - 1) * b / s)) := by
  obtain ⟨S, hS⟩ := exists_recovery M
  obtain ⟨T, hT⟩ := square (marginal M)
  refine ⟨S, T, T, ⟨fun x y ↦ ?_, .inl rfl⟩⟩
  simp only [hT]
  have hd {d : ℕ} (hd : 0 < d) : 0 ≤ (d : ℝ) ^ 2 - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (Nat.one_le_cast.mpr hd))
  have hx := relative_sqrt hs (mul_nonneg (hd (Fintype.card_pos (α := L))) ha) x (hl x)
  have hy := relative_sqrt hs (mul_nonneg (hd (Fintype.card_pos (α := R))) hb) y (hl y)
  have hd' : 0 ≤ defect M := norm_nonneg _
  refine (h.recovery hS x y).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hd').trans ?_
  exact le_of_eq (by ring)

end Quantitative

end Probe

end TNLean.PEPS.Overlap
