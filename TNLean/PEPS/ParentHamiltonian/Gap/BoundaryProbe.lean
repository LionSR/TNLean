/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryFactorization
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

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

private def joint : (E → ℂ) →ₗ[ℂ] PiLp 2 (fun _ : L × R ↦ H) where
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

private lemma exists_recovery :
    ∃ S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ),
      ∀ p x, joint M (S x p) = (W M).starProjection (row M p x) := by
  obtain ⟨C, hC⟩ := exists_lift M
  exact ⟨LinearMap.pi (fun p ↦ C ∘ₗ row M p), fun p x ↦ hC _⟩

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

/-- The projection identity forces an exact product through **the actual
right marginal**. In particular the right factor can be positive. -/
theorem Exact.recovery (h : Exact M) :
    ∃ S : (L → E → ℂ) →ₗ[ℂ] (L → E → ℂ), ∀ x y,
      ⟪M x, M y⟫_ℂ = ∑ p, ⟪marginal M (onLeft S x p), marginal M (y p)⟫_ℂ := by
  obtain ⟨S, hs⟩ := exists_recovery M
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
set_option synthInstance.maxSize 256 in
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

end Probe

end TNLean.PEPS.Overlap
