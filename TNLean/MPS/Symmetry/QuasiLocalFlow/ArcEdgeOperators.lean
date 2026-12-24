/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import TNLean.MPS.Symmetry.OnSite.OnSiteSymmetry
public import TNLean.MPS.Symmetry.OnSite.VirtualRepresentation
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
import TNLean.MPS.Tensor.Words.CyclicTrace

/-!
# Edge operators of a symmetric injective matrix product state

Applying an on-site symmetry to the sites of an arc of a ring changes the periodic state of a
symmetric tensor `A` only at the two ends of the arc: the virtual matrices `V g` and `(V g)⁻¹` are
inserted on the two bonds at the ends. For an injective tensor, the insertion of a matrix on a bond
is the action of an operator on the site next to it. Hence the symmetry on the arc `[a, b]` acts
on the state as the product `L g R g` of an operator at the site `a` and an operator at the site
`b`, which do not depend on the length of the ring or of the arc, up to the character of the
symmetry. The operators at the site `a` multiply with the factor system of the virtual
representation.

These identities are exact at every length of the ring.

## Main definitions

* `MPSTensor.siteMpv`: the periodic state of tensors that depend on the site.
* `MPSTensor.regionOp`: the product of a one-site operator over the sites of a region.
* `MPSTensor.IsLeftEdgeOp`, `MPSTensor.IsRightEdgeOp`: the one-site operators that insert a
  matrix on the bond to the left or to the right of the site.

## Main results

* `MPSTensor.exists_isLeftEdgeOp`, `MPSTensor.exists_isRightEdgeOp`: edge operators exist for
  injective tensors.
* `MPSTensor.regionOp_Icc_mulVec_mpv`: the symmetry on an arc acts by its two edge operators.
* `MPSTensor.regionOp_conj_placeAt_mul_mulVec_mpv`: the multiplication law of the edge operators.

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

/-- Conjugation of a one-site operator inside the region by the product operator. -/
theorem regionOp_mul_placeAt_mul_conjTranspose {u : Matrix (Fin d) (Fin d) ℂ}
    (hu : u ∈ unitaryGroup (Fin d) ℂ) {I : Finset (Fin N)} {a : Fin N} (ha : a ∈ I)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    regionOp u I * placeAt (X := fun _ ↦ Fin d) a M * (regionOp u I)ᴴ =
      placeAt (X := fun _ ↦ Fin d) a (u * M * uᴴ) := by
  have hu' : u * uᴴ = 1 := (Unitary.mem_iff.mp hu).2
  rw [regionOp, conjTranspose_piKronecker, placeAt_eq_piKronecker, placeAt_eq_piKronecker,
    piKronecker_mul, piKronecker_mul]
  congr 1
  funext v
  rcases eq_or_ne v a with rfl | hv
  · simp [ha]
  · by_cases hI : v ∈ I
    · simp [hI, Function.update_of_ne hv, hu']
    · simp [hI, Function.update_of_ne hv]

/-! ### Edge operators -/

/-- The one-site operator `M` inserts the matrix `V` on the bond to the left of the site:
`∑ j, M i j • A j = V * A i`. -/
def IsLeftEdgeOp (A : MPSTensor d D) (V : Matrix (Fin D) (Fin D) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  rotatePhysical M A = fun i ↦ V * A i

/-- The one-site operator `M` inserts the matrix `V` on the bond to the right of the site:
`∑ j, M i j • A j = A i * V`. -/
def IsRightEdgeOp (A : MPSTensor d D) (V : Matrix (Fin D) (Fin D) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  rotatePhysical M A = fun i ↦ A i * V

/-- Every tensor is a physical rotation of an injective one. -/
theorem exists_rotatePhysical_eq_of_isInjective {A : MPSTensor d D} (hA : Kraus.IsInjective A)
    (B : MPSTensor d D) : ∃ M : Matrix (Fin d) (Fin d) ℂ, rotatePhysical M A = B := by
  have h : ∀ i, ∃ c : Fin d → ℂ, ∑ j, c j • A j = B i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by
      rw [show Submodule.span ℂ (Set.range A) = ⊤ from hA]; trivial)
  choose M hM using h
  exact ⟨M, funext hM⟩

/-- For an injective tensor the insertion of a matrix on the bond to the left of a site is the
action of a one-site operator. -/
theorem exists_isLeftEdgeOp {A : MPSTensor d D} (hA : Kraus.IsInjective A)
    (V : Matrix (Fin D) (Fin D) ℂ) : ∃ M, IsLeftEdgeOp A V M :=
  exists_rotatePhysical_eq_of_isInjective hA _

/-- For an injective tensor the insertion of a matrix on the bond to the right of a site is the
action of a one-site operator. -/
theorem exists_isRightEdgeOp {A : MPSTensor d D} (hA : Kraus.IsInjective A)
    (V : Matrix (Fin D) (Fin D) ℂ) : ∃ M, IsRightEdgeOp A V M :=
  exists_rotatePhysical_eq_of_isInjective hA _

/-- A one-site operator acts on the periodic state by rotating the tensor of its site. -/
theorem placeAt_mulVec_mpv (A : MPSTensor d D) (a : Fin N) (M : Matrix (Fin d) (Fin d) ℂ) :
    placeAt (X := fun _ : Fin N ↦ Fin d) a M *ᵥ mpv A =
      siteMpv (Function.update (fun _ ↦ A) a (rotatePhysical M A)) := by
  rw [placeAt_eq_piKronecker, ← siteMpv_const, piKronecker_mulVec_siteMpv]
  congr 1
  funext v
  rcases eq_or_ne v a with rfl | hv
  · simp only [Function.update_self]
  · simp only [Function.update_of_ne hv, rotatePhysical_one]

/-- **The symmetry on an arc acts by edge operators.** Let the tensor rotated by `u` be
`χ V A V⁻¹`, and let `L`, `R` insert `V` to the left and `V⁻¹` to the right of a site. Then the
product of `u` over the sites `a, …, b` with `a < b` acts on the periodic state as the product
of `L` at `a` and `R` at `b`, up to the scalar `χ` to the power of the number of sites. -/
theorem regionOp_Icc_mulVec_mpv {A : MPSTensor d D} {u L R : Matrix (Fin d) (Fin d) ℂ} {χ : ℂ}
    {V : GL (Fin D) ℂ}
    (hu : rotatePhysical u A = fun i ↦ χ • ((V : Matrix (Fin D) (Fin D) ℂ) * A i * invMat V))
    (hL : IsLeftEdgeOp A V L) (hR : IsRightEdgeOp A (invMat V) R) {a b : Fin N} (hab : a < b) :
    regionOp u (Finset.Icc a b) *ᵥ mpv A =
      χ ^ (Finset.Icc a b).card • ((placeAt (X := fun _ : Fin N ↦ Fin d) a L *
        placeAt (X := fun _ : Fin N ↦ Fin d) b R) *ᵥ mpv A) := by
  have hV : (V : Matrix (Fin D) (Fin D) ℂ) * invMat V = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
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
  have h2 : (placeAt (X := fun _ : Fin N ↦ Fin d) a L *
      placeAt (X := fun _ : Fin N ↦ Fin d) b R) *ᵥ mpv A = siteMpv C := by
    rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker, piKronecker_mul, ← siteMpv_const,
      piKronecker_mulVec_siteMpv]
    congr 1
    funext v
    rcases eq_or_ne v a with rfl | hva
    · simp only [Function.update_self, Function.update_of_ne hab.ne, mul_one]
      rw [hL]
      simp [C]
    · rcases eq_or_ne v b with rfl | hvb
      · simp only [Function.update_self, Function.update_of_ne hva, one_mul]
        rw [hR]
        simp [C, hva]
      · simp only [Function.update_of_ne hva, Function.update_of_ne hvb, one_mul,
          rotatePhysical_one]
        simp [C, hva, hvb]
  rw [h1, siteMpv_smul, siteMpv_gauge X hX, h2]
  congr 1
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **The multiplication law of the edge operators.** If `u` and `V_g` are as in
`regionOp_Icc_mulVec_mpv`, the operators `L_g`, `L_h`, `L_gh` insert `V_g`, `V_h` and `V_gh` to
the left of a site, and `V_h V_g = ω V_gh`, then conjugating `L_h` by the symmetry on a region that
contains the site and multiplying by `L_g` gives `ω L_gh` on the periodic state. -/
theorem regionOp_conj_placeAt_mul_mulVec_mpv {A : MPSTensor d D}
    {u Lg Lh Lgh : Matrix (Fin d) (Fin d) ℂ} (huu : u ∈ unitaryGroup (Fin d) ℂ) {χ ω : ℂ}
    {Vg : GL (Fin D) ℂ} {Vh Vgh : Matrix (Fin D) (Fin D) ℂ}
    (hu : rotatePhysical u A = fun i ↦ χ • ((Vg : Matrix (Fin D) (Fin D) ℂ) * A i * invMat Vg))
    (hLg : IsLeftEdgeOp A Vg Lg) (hLh : IsLeftEdgeOp A Vh Lh) (hLgh : IsLeftEdgeOp A Vgh Lgh)
    (hω : Vh * (Vg : Matrix (Fin D) (Fin D) ℂ) = ω • Vgh) {I : Finset (Fin N)} {a : Fin N}
    (ha : a ∈ I) :
    (regionOp u I * placeAt (X := fun _ : Fin N ↦ Fin d) a Lh * (regionOp u I)ᴴ *
        placeAt (X := fun _ : Fin N ↦ Fin d) a Lg) *ᵥ mpv A =
      ω • (placeAt (X := fun _ : Fin N ↦ Fin d) a Lgh *ᵥ mpv A) := by
  have hVV : invMat Vg * (Vg : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu' : uᴴ * u = 1 := (Unitary.mem_iff.mp huu).1
  -- the operators act on the tensor from the physical side, so they commute with virtual matrices
  have hvirt : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (Y Z : Matrix (Fin D) (Fin D) ℂ)
      (B : MPSTensor d D), rotatePhysical M (fun i ↦ Y * B i * Z) =
        fun i ↦ Y * rotatePhysical M B i * Z := fun M Y Z B ↦ by
    funext i
    simp only [rotatePhysical_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have key : rotatePhysical (u * Lh * uᴴ * Lg) A = fun i ↦ ω • (Vgh * A i) := by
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
    by_cases hχ0 : χ = 0
    · funext i
      simp [rotatePhysical_apply, hχ hχ0]
    have e3 : rotatePhysical (uᴴ * Lg) A = fun i ↦ χ⁻¹ • (1 * A i * Vg) := by
      rw [e1]
      funext i
      rw [Matrix.one_mul, ← e2 i, smul_smul, inv_mul_cancel₀ hχ0, one_smul]
    have hsm : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (B : MPSTensor d D),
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
      _ = ω • (Vgh * A i) := by
          rw [inv_mul_cancel₀ hχ0, hVV, hω, one_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [regionOp_mul_placeAt_mul_conjTranspose huu ha, ← placeAt_mul, placeAt_mulVec_mpv, key,
    placeAt_mulVec_mpv, hLgh]
  have h := siteMpv_smul (fun v ↦ if v = a then ω else 1)
    (Function.update (fun _ : Fin N ↦ A) a fun i ↦ Vgh * A i)
  rw [Finset.prod_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)] at h
  rw [← h]
  congr 1
  funext v i
  rcases eq_or_ne v a with rfl | hv
  · simp
  · simp [hv]

end MPSTensor
