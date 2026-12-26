/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import QICLean.Kraus.Blocking
public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
import QICLean.ManyBody.Sites.Placement.PlaceAlongProduct
import TNLean.MPS.Tensor.Physical.Blocking
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# Edge operators of a symmetric normal matrix product state

Applying an on-site symmetry to the sites of an arc of a ring changes the periodic state of a
symmetric tensor `A` only at the two ends of the arc: the virtual matrices `V g` and `(V g)⁻¹` are
inserted on the two bonds at the ends. If the tensor blocked over `S` sites is injective, the
insertion of a matrix on a bond is the action of an operator on the `S` sites next to it. Hence the
symmetry on the arc `[a, b]` acts on the state as the product `L g R g` of an operator on the first
`S` sites and an operator on the last `S` sites of the arc, which do not depend on the length of the
ring or of the arc, up to the character of the symmetry. The operators at the left end multiply with
the factor system of the virtual representation.

These identities are exact at every length of the ring.

## Main definitions

* `MPSTensor.siteMpv`: the periodic state of tensors that depend on the site.
* `MPSTensor.regionOp`: the product of a one-site operator over the sites of a region.
* `MPSTensor.IsLeftEdgeOp`, `MPSTensor.IsRightEdgeOp`: the physical operators that insert a
  matrix on the bond to the left or to the right of a tensor.

## Main results

* `MPSTensor.placeAlong_chainWindow_mulVec_siteMpv`: the action of an operator on a window.
* `MPSTensor.exists_isLeftEdgeOp`, `MPSTensor.exists_isRightEdgeOp`: edge operators exist for
  injective tensors.
* `MPSTensor.regionOp_Icc_mulVec_mpv`: the symmetry on an arc acts by its two edge operators.
* `MPSTensor.regionOp_conj_placeAlong_mul_mulVec_mpv`: the multiplication law of the edge operators.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.F.2, for the virtual projective
  representation of a symmetric matrix product state.
* Ogata, arXiv:1810.01045, for the operators at the end of a half-line of a split state.
-/

@[expose] public section

open scoped Matrix
open MPTensor Matrix ManyBody

namespace MPSTensor

variable {d D N : ℕ}

/-! ### Periodic states of site-dependent tensors -/

/-- The periodic state of a family of tensors `C v`, one for each site `v` of the ring. -/
noncomputable def siteMpv (C : Fin N → MPSTensor d D) (σ : Fin N → Fin d) : ℂ :=
  Matrix.trace (List.ofFn fun v ↦ C v (σ v)).prod

/-- For a constant family the state is the periodic state of the tensor. -/
theorem siteMpv_const (A : MPSTensor d D) : siteMpv (fun _ : Fin N ↦ A) = mpv A := by
  funext σ
  rw [siteMpv, mpv_eq, coeff_eq, evalWord_ofFn_eq_prod]

/-- A product operator acts on the periodic state by rotating the tensor of every site. -/
theorem piKronecker_mulVec_siteMpv (m : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (C : Fin N → MPSTensor d D) :
    piKronecker m *ᵥ siteMpv C = siteMpv fun v ↦ rotatePhysical (m v) (C v) := by
  funext σ
  have h := MultilinearMap.map_sum
    (MultilinearMap.mkPiAlgebraFin ℂ N (Matrix (Fin D) (Fin D) ℂ))
    (fun v (j : Fin d) ↦ m v (σ v) j • C v j)
  simp only [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply] at h
  simp only [siteMpv, rotatePhysical_apply, h, Matrix.trace_sum, Matrix.trace_smul, mulVec,
    dotProduct, piKronecker_apply, smul_eq_mul, RingHom.id_apply]

/-- Rescaling the tensor of every site rescales the state by the product of the scalars. -/
theorem siteMpv_smul (c : Fin N → ℂ) (C : Fin N → MPSTensor d D) :
    siteMpv (fun v i ↦ c v • C v i) = (∏ v, c v) • siteMpv C := by
  funext σ
  have h := MultilinearMap.map_smul_univ
    (MultilinearMap.mkPiAlgebraFin ℂ N (Matrix (Fin D) (Fin D) ℂ)) c (fun v ↦ C v (σ v))
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h
  simp only [siteMpv, h, Matrix.trace_smul, Pi.smul_apply, RingHom.id_apply]

/-- Invertible matrices on the bonds cancel in a product of consecutive matrices. -/
theorem prod_ofFn_gauge (X : ℕ → GL (Fin D) ℂ) :
    ∀ {N : ℕ} (C : Fin N → Matrix (Fin D) (Fin D) ℂ),
      (List.ofFn fun v : Fin N ↦ (X v : Matrix (Fin D) (Fin D) ℂ) * C v * invMat (X (v + 1))).prod =
        (X 0 : Matrix (Fin D) (Fin D) ℂ) * (List.ofFn C).prod * invMat (X N)
  | 0, C => by simp
  | N + 1, C => by
    have hX : invMat (X N) * (X N : Matrix (Fin D) (Fin D) ℂ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have ih := prod_ofFn_gauge X fun v : Fin N ↦ C v.castSucc
    rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
      List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [ih]
    calc _ = (X 0 : Matrix (Fin D) (Fin D) ℂ) * (List.ofFn fun v : Fin N ↦ C v.castSucc).prod *
          (invMat (X N) * X N) * C (Fin.last N) * invMat (X (N + 1)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hX]; simp only [Matrix.mul_assoc, Matrix.one_mul]

/-- Invertible matrices on the bonds of the ring do not change the state. -/
theorem siteMpv_gauge (X : ℕ → GL (Fin D) ℂ) (hX : X 0 = X N) (C : Fin N → MPSTensor d D) :
    siteMpv (fun v i ↦ (X v : Matrix (Fin D) (Fin D) ℂ) * C v i * invMat (X (v + 1))) =
      siteMpv C := by
  funext σ
  rw [siteMpv, prod_ofFn_gauge X fun v ↦ C v (σ v), hX, Matrix.trace_mul_cycle,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, siteMpv]

/-! ### Products of a one-site operator over a region -/

/-- The product of the one-site operator `u` over the sites of the region `I`. -/
noncomputable def regionOp (u : Matrix (Fin d) (Fin d) ℂ) (I : Finset (Fin N)) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  piKronecker fun v ↦ if v ∈ I then u else 1

theorem regionOp_mem_supportedOperators (u : Matrix (Fin d) (Fin d) ℂ) (I : Finset (Fin N)) :
    regionOp u I ∈ supportedOperators (fun _ : Fin N ↦ Fin d) I :=
  piKronecker_mem_supportedOperators (X := fun _ ↦ Fin d) fun _ hv ↦ ite_eq_right hv

theorem regionOp_mem_unitaryGroup {u : Matrix (Fin d) (Fin d) ℂ} (hu : u ∈ unitaryGroup (Fin d) ℂ)
    (I : Finset (Fin N)) : regionOp u I ∈ unitaryGroup (Fin N → Fin d) ℂ :=
  piKronecker_mem_unitaryGroup fun v ↦ by
    by_cases hv : v ∈ I
    · simpa only [hv, ite_true] using hu
    · simp only [hv, ite_false]; exact one_mem _

/-- The product over all sites is the product over a region times the product over its
complement. -/
theorem regionOp_mul_regionOp_compl (u : Matrix (Fin d) (Fin d) ℂ) (I : Finset (Fin N)) :
    regionOp u I * regionOp u Iᶜ = piKronecker fun _ ↦ u := by
  rw [regionOp, regionOp, piKronecker_mul]
  congr 1
  funext v
  by_cases hv : v ∈ I <;> simp [hv]

/-- Conjugation of an operator on a window inside the region by the product operator. -/
theorem regionOp_mul_placeAlong_mul_conjTranspose {u : Matrix (Fin d) (Fin d) ℂ}
    (hu : u ∈ unitaryGroup (Fin d) ℂ) {I : Finset (Fin N)} {S : ℕ} (w : Fin S ↪ Fin N)
    (hw : ∀ k, w k ∈ I) (M : Matrix (Fin S → Fin d) (Fin S → Fin d) ℂ) :
    regionOp u I * placeAlong (X := fun _ ↦ Fin d) w M * (regionOp u I)ᴴ =
      placeAlong (X := fun _ ↦ Fin d) w
        (piKronecker (fun _ ↦ u) * M * (piKronecker fun _ ↦ u)ᴴ) := by
  have h1 : (piKronecker fun _ : Fin S ↦ u)ᴴ * piKronecker (fun _ : Fin S ↦ u) = 1 :=
    (Unitary.mem_iff.mp (piKronecker_mem_unitaryGroup fun _ : Fin S ↦ hu)).1
  have h2 : regionOp u I * (regionOp u I)ᴴ = 1 :=
    (Unitary.mem_iff.mp (regionOp_mem_unitaryGroup hu I)).2
  have h3 : (fun k ↦ if w k ∈ I then u else 1) = fun _ : Fin S ↦ u := by
    funext k; simp [hw k]
  have h := piKronecker_mul_placeAlong (X := fun _ : Fin N ↦ Fin d) (Y := fun _ : Fin N ↦ Fin d) w
    (fun v ↦ if v ∈ I then u else 1) (K' := M)
    (K := piKronecker (fun _ ↦ u) * M * (piKronecker fun _ ↦ u)ᴴ) (by
      rw [h3, mul_assoc _ _ (piKronecker fun _ ↦ u), h1, mul_one])
  rw [regionOp] at h2 ⊢
  rw [h, mul_assoc, h2, mul_one]

/-! ### Operators on a window -/

/-- The state at a configuration `σ`, as a function of the operator on a window and of the tensors
at the sites of the window: the other sites contribute two matrices that depend only on their
tensors and on `σ`. -/
private theorem exists_trace_eq_placeAlong_mulVec_siteMpv {a S : ℕ} (h : a + S ≤ N)
    (C : Fin N → MPSTensor d D) (σ : Fin N → Fin d) :
    ∃ P Q : Matrix (Fin D) (Fin D) ℂ,
      (∀ M : Matrix (Fin S → Fin d) (Fin S → Fin d) ℂ,
        (placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a h) M *ᵥ siteMpv C) σ =
          trace (P * (∑ τ, M (fun k ↦ σ (chainWindow a h k)) τ •
            (List.ofFn fun k ↦ C (chainWindow a h k) (τ k)).prod) * Q)) ∧
      ∀ C' : Fin N → MPSTensor d D, (∀ v, (∀ k, chainWindow a h k ≠ v) → C' v = C v) →
        siteMpv C' σ =
          trace (P * (List.ofFn fun k ↦ C' (chainWindow a h k) (σ (chainWindow a h k))).prod *
            Q) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  set w := chainWindow a h
  set P := (List.ofFn fun i : Fin a ↦
    C (Fin.castAdd t (Fin.castAdd S i)) (σ (Fin.castAdd t (Fin.castAdd S i)))).prod
  set Q := (List.ofFn fun i : Fin t ↦ C (Fin.natAdd (a + S) i) (σ (Fin.natAdd (a + S) i))).prod
  have key : ∀ (C' : Fin (a + S + t) → MPSTensor d D) (ρ : Fin (a + S + t) → Fin d),
      (∀ v, (∀ k, w k ≠ v) → C' v (ρ v) = C v (σ v)) →
        siteMpv C' ρ = trace (P * (List.ofFn fun k ↦ C' (w k) (ρ (w k))).prod * Q) := by
    intro C' ρ hC
    rw [siteMpv, List.ofFn_add, List.ofFn_add, List.prod_append, List.prod_append]
    refine congrArg trace (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) ?_) <;>
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ hC _ fun k hk ↦ ?_))
      have := congrArg Fin.val hk
      simp [w] at this
      omega
  refine ⟨P, Q, fun M ↦ ?_, fun C' hC' ↦ key C' σ fun v hv ↦ by rw [hC' v hv]⟩
  rw [placeAlong_mulVec_apply_of w M (siteMpv C) σ
    (fun τ ↦ Function.extend w τ σ) (fun τ k ↦ w.injective.extend_apply τ σ k)
    (fun τ v hv ↦ Function.extend_apply' τ σ v fun ⟨k, hk⟩ ↦ hv k hk)]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  rw [key C _ fun v hv ↦ by rw [Function.extend_apply' τ σ v fun ⟨k, hk⟩ ↦ hv k hk]]
  simp only [w.injective.extend_apply]

/-- An operator on a window acts on the state by changing the tensors at the sites of the window,
as soon as it does so on the products of the matrices along the window. -/
theorem placeAlong_chainWindow_mulVec_siteMpv {a S : ℕ} (h : a + S ≤ N)
    {M : Matrix (Fin S → Fin d) (Fin S → Fin d) ℂ} {C C' : Fin N → MPSTensor d D}
    (hC : ∀ v, (∀ k, chainWindow a h k ≠ v) → C' v = C v)
    (hM : ∀ σ : Fin S → Fin d, ∑ τ, M σ τ • (List.ofFn fun k ↦ C (chainWindow a h k) (τ k)).prod =
      (List.ofFn fun k ↦ C' (chainWindow a h k) (σ k)).prod) :
    placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a h) M *ᵥ siteMpv C = siteMpv C' := by
  funext σ
  obtain ⟨P, Q, h1, h2⟩ := exists_trace_eq_placeAlong_mulVec_siteMpv h C σ
  rw [h1, h2 C' hC, hM]

/-- Operators on a window that act in the same way on the blocked tensor act in the same way on
the periodic state. -/
theorem placeAlong_chainWindow_mulVec_mpv_congr {a S : ℕ} (h : a + S ≤ N) {A : MPSTensor d D}
    {M M' : Matrix (Fin S → Fin d) (Fin S → Fin d) ℂ}
    (hM : rotatePhysical M (Kraus.block A S) = rotatePhysical M' (Kraus.block A S)) :
    placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a h) M *ᵥ mpv A =
      placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a h) M' *ᵥ mpv A := by
  funext σ
  obtain ⟨P, Q, h1, -⟩ := exists_trace_eq_placeAlong_mulVec_siteMpv h (fun _ ↦ A) σ
  rw [← siteMpv_const, h1, h1]
  have h2 := congrFun hM fun k ↦ σ (chainWindow a h k)
  simp only [rotatePhysical_apply, Kraus.block_apply, evalWord_ofFn_eq_prod] at h2
  rw [h2]

/-! ### Edge operators -/

section EdgeOperators

variable {α : Type*} [Fintype α]

/-- The physical operator `M` inserts the matrix `V` on the bond to the left of the tensor:
`∑ j, M i j • A j = V * A i`. -/
def IsLeftEdgeOp (A : MPTensor α (Fin D)) (V : Matrix (Fin D) (Fin D) ℂ) (M : Matrix α α ℂ) :
    Prop :=
  rotatePhysical M A = fun i ↦ V * A i

/-- The physical operator `M` inserts the matrix `V` on the bond to the right of the tensor:
`∑ j, M i j • A j = A i * V`. -/
def IsRightEdgeOp (A : MPTensor α (Fin D)) (V : Matrix (Fin D) (Fin D) ℂ) (M : Matrix α α ℂ) :
    Prop :=
  rotatePhysical M A = fun i ↦ A i * V

/-- Every tensor is a physical rotation of an injective one. -/
theorem exists_rotatePhysical_eq_of_isInjective {A : MPTensor α (Fin D)}
    (hA : Kraus.IsInjective A) (B : MPTensor α (Fin D)) :
    ∃ M : Matrix α α ℂ, rotatePhysical M A = B := by
  have h : ∀ i, ∃ c : α → ℂ, ∑ j, c j • A j = B i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by
      rw [show Submodule.span ℂ (Set.range A) = ⊤ from hA]; trivial)
  choose M hM using h
  exact ⟨M, funext hM⟩

/-- For an injective tensor the insertion of a matrix on the bond to the left is the action of a
physical operator. -/
theorem exists_isLeftEdgeOp {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    (V : Matrix (Fin D) (Fin D) ℂ) : ∃ M, IsLeftEdgeOp A V M :=
  exists_rotatePhysical_eq_of_isInjective hA _

/-- For an injective tensor the insertion of a matrix on the bond to the right is the action of a
physical operator. -/
theorem exists_isRightEdgeOp {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    (V : Matrix (Fin D) (Fin D) ℂ) : ∃ M, IsRightEdgeOp A V M :=
  exists_rotatePhysical_eq_of_isInjective hA _

/-- **The multiplication law of the edge operators of one tensor.** If the tensor rotated by the
isometry `u` is `χ V_g A V_g⁻¹`, the operators `L_g` and `L_h` insert `V_g` and `V_h` to the left,
and `V_h V_g = ω V_gh`, then `u L_h uᴴ L_g` inserts `ω V_gh` to the left. -/
theorem IsLeftEdgeOp.conj_mul [DecidableEq α] {A : MPTensor α (Fin D)} {u Lg Lh : Matrix α α ℂ}
    (hu' : uᴴ * u = 1) {χ ω : ℂ} {Vg : GL (Fin D) ℂ} {Vh Vgh : Matrix (Fin D) (Fin D) ℂ}
    (hu : rotatePhysical u A = fun i ↦ χ • ((Vg : Matrix (Fin D) (Fin D) ℂ) * A i * invMat Vg))
    (hLg : IsLeftEdgeOp A Vg Lg) (hLh : IsLeftEdgeOp A Vh Lh)
    (hω : Vh * (Vg : Matrix (Fin D) (Fin D) ℂ) = ω • Vgh) :
    IsLeftEdgeOp A (ω • Vgh) (u * Lh * uᴴ * Lg) := by
  have hVV : invMat Vg * (Vg : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  -- the operators act on the tensor from the physical side, so they commute with virtual matrices
  have hvirt : ∀ (M : Matrix α α ℂ) (Y Z : Matrix (Fin D) (Fin D) ℂ)
      (B : MPTensor α (Fin D)), rotatePhysical M (fun i ↦ Y * B i * Z) =
        fun i ↦ Y * rotatePhysical M B i * Z := fun M Y Z B ↦ by
    funext i
    simp only [rotatePhysical_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  -- `uᴴ (V_g A) = Vg * (uᴴ A)`, and `u (uᴴ A V_g) = A V_g`
  have e1 : rotatePhysical (uᴴ * Lg) A = fun i ↦ (Vg : Matrix (Fin D) (Fin D) ℂ) *
      rotatePhysical uᴴ A i := by
    rw [← rotatePhysical_rotatePhysical, hLg]
    simpa using hvirt uᴴ Vg 1 A
  -- the rotation by `uᴴ` of `A V_g`
  have e2 : ∀ i, χ • ((Vg : Matrix (Fin D) (Fin D) ℂ) * rotatePhysical uᴴ A i) =
      A i * Vg := by
    intro i
    have h := congrArg (rotatePhysical uᴴ) hu
    rw [rotatePhysical_rotatePhysical, hu', rotatePhysical_one] at h
    have h' := congrFun h i
    have h'' : rotatePhysical uᴴ (fun i ↦ χ • ((Vg : Matrix (Fin D) (Fin D) ℂ) * A i *
        invMat Vg)) i = χ • ((Vg : Matrix (Fin D) (Fin D) ℂ) * rotatePhysical uᴴ A i *
          invMat Vg) := by
      rw [← congrFun (hvirt uᴴ Vg (invMat Vg) A) i]
      simp only [rotatePhysical_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    rw [h''] at h'
    rw [h', Matrix.smul_mul, Matrix.mul_assoc _ (invMat Vg), hVV, Matrix.mul_one]
  have hχ : χ = 0 → ∀ i, A i = 0 := fun h i ↦ by
    have h1 := e2 i
    rw [h, zero_smul] at h1
    calc A i = A i * Vg * invMat Vg := by
          rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = 0 := by rw [← h1, Matrix.zero_mul]
  rw [IsLeftEdgeOp]
  by_cases hχ0 : χ = 0
  · funext i
    simp [rotatePhysical_apply, hχ hχ0]
  have e3 : rotatePhysical (uᴴ * Lg) A = fun i ↦ χ⁻¹ • (1 * A i * Vg) := by
    rw [e1]
    funext i
    rw [Matrix.one_mul, ← e2 i, smul_smul, inv_mul_cancel₀ hχ0, one_smul]
  have hsm : ∀ (M : Matrix α α ℂ) (c : ℂ) (B : MPTensor α (Fin D)),
      rotatePhysical M (fun i ↦ c • B i) = fun i ↦ c • rotatePhysical M B i := fun M c B ↦ by
    funext i
    simp only [rotatePhysical_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  rw [Matrix.mul_assoc, ← rotatePhysical_rotatePhysical, e3, hsm, hvirt,
    ← rotatePhysical_rotatePhysical, hLh, show rotatePhysical u (fun i ↦ Vh * A i) =
      fun i ↦ Vh * rotatePhysical u A i by simpa using hvirt u Vh 1 A, hu]
  funext i
  calc χ⁻¹ • (1 * (Vh * χ • ((Vg : Matrix (Fin D) (Fin D) ℂ) * A i * invMat Vg)) * Vg) =
        (χ⁻¹ * χ) • (Vh * Vg * A i * (invMat Vg * Vg)) := by
        simp only [Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          Matrix.mul_assoc]
    _ = ω • Vgh * A i := by
        rw [inv_mul_cancel₀ hχ0, hVV, hω, one_smul, Matrix.mul_one, Matrix.smul_mul]

end EdgeOperators

/-- **The symmetry on an arc acts by edge operators.** Let the tensor rotated by `u` be
`χ V A V⁻¹`, and let the operators `L`, `R` on `S` consecutive sites insert `V` to the left and
`V⁻¹` to the right of the blocked tensor. Then the product of `u` over the sites `a, …, b` acts on
the periodic state as the product of `L` on the first `S` sites and `R` on the last `S` sites of the
arc, up to the scalar `χ` to the power of the number of sites. -/
theorem regionOp_Icc_mulVec_mpv {A : MPSTensor d D} {u : Matrix (Fin d) (Fin d) ℂ} {S : ℕ}
    (hS : 0 < S) {L R : Matrix (Fin S → Fin d) (Fin S → Fin d) ℂ} {χ : ℂ} {V : GL (Fin D) ℂ}
    (hu : rotatePhysical u A = fun i ↦ χ • ((V : Matrix (Fin D) (Fin D) ℂ) * A i * invMat V))
    (hL : IsLeftEdgeOp (Kraus.block A S) V L) (hR : IsRightEdgeOp (Kraus.block A S) (invMat V) R)
    {a b : Fin N} {c : ℕ} (ha : a.val + S ≤ c) (hc : c + S = b.val + 1) :
    regionOp u (Finset.Icc a b) *ᵥ mpv A =
      χ ^ (Finset.Icc a b).card •
        ((placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a.val (by omega)) L *
          placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow c (by omega)) R) *ᵥ mpv A) := by
  have hab : a < b := Fin.lt_def.mpr (by omega)
  -- the tensors of the state with the two edge operators
  set C : Fin N → MPSTensor d D := fun v i ↦
    if v = a then (V : Matrix (Fin D) (Fin D) ℂ) * A i else if v = b then A i * invMat V else A i
  -- the matrices on the bonds
  set X : ℕ → GL (Fin D) ℂ := fun k ↦ if a.val < k ∧ k ≤ b.val then V else 1
  have hX : X 0 = X N := by
    have := b.isLt
    simp [X, this]
  have h1 : regionOp u (Finset.Icc a b) *ᵥ mpv A = siteMpv fun v i ↦
      (if v ∈ Finset.Icc a b then χ else 1) •
        ((X v : Matrix (Fin D) (Fin D) ℂ) * C v i * invMat (X (v + 1))) := by
    rw [regionOp, ← siteMpv_const, piKronecker_mulVec_siteMpv]
    congr 1
    funext v i
    have hab' : a.val < b.val := hab
    rcases lt_trichotomy v a with hva | rfl | hva
    · have h2 : v ∉ Finset.Icc a b := by simp [hva]
      have h3 : v ≠ a := hva.ne
      have h4 : v ≠ b := (hva.trans hab).ne
      have h5 : ¬ (a.val < v.val) := by omega
      have h6 : ¬ (a.val < v.val + 1) := by have : v.val < a.val := hva; omega
      simp [h2, h3, h4, h5, h6, X, C, -rotatePhysical_apply]
    · have h2 : v ∈ Finset.Icc v b := by simp [hab.le]
      have h3 : v.val + 1 ≤ b.val := hab'
      simp only [h2, ite_true, hu, X, C, lt_irrefl, false_and, ite_false, Nat.lt_succ_self,
        h3, and_self, Units.val_one, Matrix.one_mul]
    · have hva' : a.val < v.val := hva
      rcases lt_trichotomy v b with hvb | rfl | hvb
      · have h2 : v ∈ Finset.Icc a b := by simp [hva.le, hvb.le]
        have h3 : v.val + 1 ≤ b.val := hvb
        have h4 : v.val ≤ b.val := by omega
        have h5 : a.val < v.val + 1 := by omega
        simp only [h2, ite_true, hu, X, C, hva.ne', hvb.ne, ite_false, hva', h3, h4, h5,
          and_self]
      · have h2 : v ∈ Finset.Icc a v := by simp [hva.le]
        have h3 : ¬ (v.val + 1 ≤ v.val) := by omega
        simp only [h2, ite_true, hu, X, C, hva.ne', ite_false, hva', h3, le_refl, and_true,
          and_false, Matrix.mul_assoc]
        rw [invMat, invMat, inv_one, Units.val_one, Matrix.mul_one]
      · have h2 : v ∉ Finset.Icc a b := by simp [hvb]
        have h3 : ¬ (v.val ≤ b.val) := by have : b.val < v.val := hvb; omega
        have h4 : ¬ (v.val + 1 ≤ b.val) := by omega
        simp [h2, h3, h4, X, C, hva.ne', hvb.ne', -rotatePhysical_apply]
  have h2 : (placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a.val (by omega)) L *
      placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow c (by omega)) R) *ᵥ mpv A =
        siteMpv C := by
    obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
    rw [← mulVec_mulVec, ← siteMpv_const]
    -- the operator at the right end
    rw [placeAlong_chainWindow_mulVec_siteMpv _
      (C' := fun v i ↦ if v = b then A i * invMat V else A i) (fun v hv ↦ ?_) fun σ ↦ ?_]
    -- the operator at the left end
    · refine placeAlong_chainWindow_mulVec_siteMpv _ (fun v hv ↦ ?_) fun σ ↦ ?_
      · have : v ≠ a := fun h ↦ hv 0 (Fin.ext (by simp [h]))
        simp [C, this]
      · have h3 : ∀ k : Fin (S + 1), chainWindow a.val (by omega : a.val + (S + 1) ≤ N) k ≠ b :=
          fun k hk ↦ by have := congrArg Fin.val hk; simp at this; omega
        have h4 : ∀ k : Fin S, chainWindow a.val (by omega : a.val + (S + 1) ≤ N) k.succ ≠ a :=
          fun k hk ↦ by have := congrArg Fin.val hk; simp at this
        have h5 : chainWindow a.val (by omega : a.val + (S + 1) ≤ N) 0 = a := Fin.ext (by simp)
        have h6 := congrFun hL σ
        simp only [rotatePhysical_apply, Kraus.block_apply, evalWord_ofFn_eq_prod] at h6
        simp only [h3, ite_false, h6, C]
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
        simp only [h4, h5, ite_true, ite_false, Matrix.mul_assoc]
    · have : v ≠ b := fun h ↦ hv (Fin.last S) (Fin.ext (by simp [h]; omega))
      simp [this]
    · have h4 : ∀ k : Fin S, chainWindow c (by omega : c + (S + 1) ≤ N) k.castSucc ≠ b :=
        fun k hk ↦ by have := congrArg Fin.val hk; simp at this; omega
      have h5 : chainWindow c (by omega : c + (S + 1) ≤ N) (Fin.last S) = b :=
        Fin.ext (by simp; omega)
      have h6 := congrFun hR σ
      simp only [rotatePhysical_apply, Kraus.block_apply, evalWord_ofFn_eq_prod] at h6
      rw [h6, List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
        List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
      simp only [h4, h5, ite_true, ite_false, Matrix.mul_assoc]
  rw [h1, siteMpv_smul, siteMpv_gauge X hX, h2]
  congr 1
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- A gauge transformation up to a scalar of the tensor is one of the blocked tensor. -/
theorem rotatePhysical_piKronecker_block {A : MPSTensor d D} {u : Matrix (Fin d) (Fin d) ℂ} {χ : ℂ}
    {V : GL (Fin D) ℂ}
    (hu : rotatePhysical u A = fun i ↦ χ • ((V : Matrix (Fin D) (Fin D) ℂ) * A i * invMat V))
    (S : ℕ) :
    rotatePhysical (piKronecker fun _ : Fin S ↦ u) (Kraus.block A S) = fun σ ↦
      χ ^ S • ((V : Matrix (Fin D) (Fin D) ℂ) * Kraus.block A S σ * invMat V) := by
  rw [← block_rotatePhysical, hu]
  funext σ
  rw [Kraus.block_apply, Kraus.evalWord_smul, List.length_ofFn, evalWord_ofFn_eq_prod,
    prod_ofFn_gauge (fun _ ↦ V) fun k ↦ A (σ k), Kraus.block_apply, evalWord_ofFn_eq_prod]

/-- **The multiplication law of the edge operators.** If `u` and `V_g` are as in
`regionOp_Icc_mulVec_mpv`, the operators `L_g`, `L_h`, `L_gh` on `S` consecutive sites insert `V_g`,
`V_h` and `V_gh` to the left of the blocked tensor, and `V_h V_g = ω V_gh`, then conjugating `L_h`
on a window by the symmetry on a region that contains the window and multiplying by `L_g` gives
`ω L_gh` on the periodic state. -/
theorem regionOp_conj_placeAlong_mul_mulVec_mpv {A : MPSTensor d D} {u : Matrix (Fin d) (Fin d) ℂ}
    {S : ℕ} {Lg Lh Lgh : Matrix (Fin S → Fin d) (Fin S → Fin d) ℂ}
    (huu : u ∈ unitaryGroup (Fin d) ℂ) {χ ω : ℂ} {Vg : GL (Fin D) ℂ}
    {Vh Vgh : Matrix (Fin D) (Fin D) ℂ}
    (hu : rotatePhysical u A = fun i ↦ χ • ((Vg : Matrix (Fin D) (Fin D) ℂ) * A i * invMat Vg))
    (hLg : IsLeftEdgeOp (Kraus.block A S) Vg Lg) (hLh : IsLeftEdgeOp (Kraus.block A S) Vh Lh)
    (hLgh : IsLeftEdgeOp (Kraus.block A S) Vgh Lgh)
    (hω : Vh * (Vg : Matrix (Fin D) (Fin D) ℂ) = ω • Vgh) {I : Finset (Fin N)} {a : ℕ}
    (ha : a + S ≤ N) (hI : ∀ k, chainWindow a ha k ∈ I) :
    (regionOp u I * placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a ha) Lh *
        (regionOp u I)ᴴ * placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a ha) Lg) *ᵥ mpv A =
      ω • (placeAlong (X := fun _ : Fin N ↦ Fin d) (chainWindow a ha) Lgh *ᵥ mpv A) := by
  have hu' : (piKronecker fun _ : Fin S ↦ u)ᴴ * piKronecker (fun _ : Fin S ↦ u) = 1 :=
    (Unitary.mem_iff.mp (piKronecker_mem_unitaryGroup fun _ : Fin S ↦ huu)).1
  rw [regionOp_mul_placeAlong_mul_conjTranspose huu _ hI, ← placeAlong_mul,
    placeAlong_chainWindow_mulVec_mpv_congr ha (M' := ω • Lgh), placeAlong_smul,
    Matrix.smul_mulVec]
  rw [hLg.conj_mul hu' (rotatePhysical_piKronecker_block hu S) hLh hω]
  funext σ
  have h := congrFun hLgh σ
  simp only [rotatePhysical_apply] at h
  simp only [rotatePhysical_apply, Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, h,
    Matrix.smul_mul]

end MPSTensor
