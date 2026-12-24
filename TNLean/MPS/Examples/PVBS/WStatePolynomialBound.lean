/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockSeparation
public import TNLean.MPS.Examples.PVBS.WStatePeriodic
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.StateVectorDecomposition
import TNLean.MPS.CanonicalForm.BNT.PhaseCover
import TNLean.MPS.Examples.PVBS.WStateCanonicalBound
import Mathlib.RingTheory.PiTensorProduct
import TNLean.Algebra.InstanceShortcuts
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unconditional all-length cubic bond-dimension lower bound for the W state

Any translation-invariant matrix product state `A : MPSTensor 2 D` representing a nonzero scalar
multiple of the `N`-site W state satisfies an unconditional cubic upper bound on `N` in terms of
`D` for **every** positive length `N > 0`:
\[
  N < 2 \bigl(6 D^2 + (D - 1)(18 D^2 + D + 1)\bigr) \le 36 D^3,
\]
i.e. `D = Ω(N^{1/3})`, strictly sharper than the review's `D³ log D = Ω(N)`
(`arXiv:2011.12127`, line 2362) across all positive lengths `N > 0`.

Unlike `WStateCanonicalBound` (which requires `N` to have no divisor in `[2, D]`), this
bound holds for **every** positive integer `N` — including powers of `2` and arbitrary smooth
composite lengths — with no canonical-form, injectivity, or divisor hypothesis on `A` or `N`.

The key inputs are Shitov's quadratic quantum Wielandt bound (`s_*² + 2 s_* - 3`) applied to the
smallest cyclic sector `s_* ≤ D / m` and propagated to every sector at blocked length `k_* + 1`
(giving the quadratic cyclic word-span threshold `6 D²` in `PeriodicCyclicWordSpan`), together
with `periodic_multiblock_simultaneous_span` (`PeriodicBlockSeparation`), which separates the
surviving periodic blocks directly inside their cyclic matrix subspaces without blocking by
`lcm(m_1, ..., m_b)`. This resolves the asymptotic lower-bound gap in
`docs/paper-gaps/rmp_w_state_ti_bound.tex`.

## References

* Perez-Garcia--Verstraete--Wolf--Cirac, arXiv:quant-ph/0608197, Section "W state",
  lines 2182--2225.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:2011.12127, line 2362.
* Yaroslav Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete,
  Wolf and Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators
open MPTensor

namespace MPSTensor

/-! ### Sector-dimension lower bound on `dualCyclicMatrixSubspace` -/

/-- The subspace of `Fin D → ℂ` equal to the range of `Matrix.toLin' P`. -/
abbrev projRange {D : ℕ} (P : Matrix (Fin D) (Fin D) ℂ) : Submodule ℂ (Fin D → ℂ) :=
  LinearMap.range (Matrix.toLin' P)

private theorem finrank_projRange_pos {D : ℕ} {P : Matrix (Fin D) (Fin D) ℂ}
    (hne : P ≠ 0) : 0 < Module.finrank ℂ (projRange P) := by
  have hex : ∃ j : Fin D, P *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext i j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hall j) i
  obtain ⟨j, hj⟩ := hex
  have : Nontrivial (projRange P) :=
    ⟨⟨P *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩, 0, fun h ↦ hj (congrArg Subtype.val h)⟩
  exact Module.finrank_pos

private theorem sum_finrank_projRange_eq {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hOrtho : ∀ u v, u ≠ v → Q u * Q v = 0)
    (hSum : ∑ u : ZMod m, Q u = 1) :
    ∑ u : ZMod m, Module.finrank ℂ (projRange (Q u)) = D := by
  let φ : (∀ u : ZMod m, projRange (Q u)) →ₗ[ℂ] (Fin D → ℂ) :=
    { toFun := fun f ↦ ∑ u : ZMod m, (f u).val
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.smul_sum] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro f g hfg
      funext u
      apply Subtype.ext
      have hmul : ∀ h : ∀ v : ZMod m, projRange (Q v), Q u *ᵥ φ h = (h u).val := fun h ↦ by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_sum]
        rw [Finset.sum_eq_single u]
        · obtain ⟨x, hx⟩ := (h u).property
          rw [← hx, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
            (hProj u).right]
        · intro v _ hvu
          obtain ⟨x, hx⟩ := (h v).property
          rw [← hx, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
            hOrtho u v hvu.symm, Matrix.zero_mulVec]
        · intro hmem; exact absurd (Finset.mem_univ u) hmem
      rw [← hmul f, ← hmul g, hfg]
    · intro x
      refine ⟨fun u ↦ ⟨Q u *ᵥ x, ⟨x, rfl⟩⟩, ?_⟩
      change ∑ u : ZMod m, Q u *ᵥ x = x
      rw [← Matrix.sum_mulVec, hSum, Matrix.one_mulVec]
  have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij)
  simpa [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card] using hfin

/-- The dimension of `dualCyclicMatrixSubspace Q R` is at least the sum of the products
`dim(im Q_u) * dim(im Q_{u + R})` across all cyclic sectors `u : ZMod m`. -/
theorem sum_mul_finrank_projRange_le_dualCyclic {D m : ℕ} [NeZero m]
    {Q : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u)) (hOrtho : ∀ u v, u ≠ v → Q u * Q v = 0)
    (R : ℕ) :
    ∑ u : ZMod m, Module.finrank ℂ (projRange (Q u)) *
        Module.finrank ℂ (projRange (Q (u + (R : ZMod m)))) ≤
      Module.finrank ℂ (dualCyclicMatrixSubspace Q R) := by
  let projMap (u : ZMod m) : (Fin D → ℂ) →ₗ[ℂ] projRange (Q u) :=
    { toFun := fun x ↦ ⟨Q u *ᵥ x, ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c x ↦ Subtype.ext (by simp [Matrix.mulVec_smul]) }
  let emb (f : ∀ u : ZMod m, projRange (Q u) →ₗ[ℂ] projRange (Q (u + (R : ZMod m)))) :
      Matrix (Fin D) (Fin D) ℂ :=
    ∑ u : ZMod m, Matrix.toLin'.symm
      (((projRange (Q (u + (R : ZMod m)))).subtype.comp (f u)).comp (projMap u))
  have hmul : ∀ A B : Matrix (Fin D) (Fin D) ℂ,
      Matrix.toLin' (A * B) = Matrix.toLin' A ∘ₗ Matrix.toLin' B := fun A B ↦ by
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul]
  have hemb_mem : ∀ f, emb f ∈ dualCyclicMatrixSubspace Q R := by
    intro f v
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    simp only [emb, hmul, LinearMap.comp_apply, map_sum, LinearMap.sum_apply,
      LinearEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single v, Finset.sum_eq_single v]
    · simp only [Submodule.coe_subtype, projMap, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      obtain ⟨y, hy⟩ := (f v ⟨Q v *ᵥ x, ⟨x, rfl⟩⟩).property
      have h1 : Q (v + (R : ZMod m)) *ᵥ (f v ⟨Q v *ᵥ x, ⟨x, rfl⟩⟩).val =
          (f v ⟨Q v *ᵥ x, ⟨x, rfl⟩⟩).val := by
        rw [← hy, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          (hProj _).right]
      have h2 : (⟨Q v *ᵥ (Q v *ᵥ x), ⟨Q v *ᵥ x, rfl⟩⟩ : projRange (Q v)) =
          ⟨Q v *ᵥ x, ⟨x, rfl⟩⟩ :=
        Subtype.ext (by
          change Q v *ᵥ (Q v *ᵥ x) = Q v *ᵥ x
          rw [Matrix.mulVec_mulVec, (hProj v).right])
      rw [h1, h2]
    · intro u _ huv
      simp only [Submodule.coe_subtype, projMap, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      have h0 : (⟨Q u *ᵥ (Q v *ᵥ x), ⟨Q v *ᵥ x, rfl⟩⟩ : projRange (Q u)) = 0 :=
        Subtype.ext (by
          change Q u *ᵥ (Q v *ᵥ x) = 0
          rw [Matrix.mulVec_mulVec, hOrtho u v huv, Matrix.zero_mulVec])
      rw [h0, map_zero, Submodule.coe_zero]
    · intro h; exact absurd (Finset.mem_univ v) h
    · intro u _ huv
      simp only [Submodule.coe_subtype, projMap, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
      obtain ⟨y, hy⟩ := (f u ⟨Q u *ᵥ x, ⟨x, rfl⟩⟩).property
      have hne : v + (R : ZMod m) ≠ u + (R : ZMod m) := fun h ↦ huv (add_right_cancel h).symm
      rw [← hy, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hOrtho _ _ hne,
        Matrix.zero_mulVec]
    · intro h; exact absurd (Finset.mem_univ v) h
  let Φ : (∀ u : ZMod m, projRange (Q u) →ₗ[ℂ] projRange (Q (u + (R : ZMod m)))) →ₗ[ℂ]
      dualCyclicMatrixSubspace Q R :=
    { toFun := fun f ↦ ⟨emb f, hemb_mem f⟩
      map_add' := fun f g ↦ Subtype.ext (by
        simp only [emb, Submodule.coe_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← map_add]; rfl)
      map_smul' := fun c f ↦ Subtype.ext (by
        simp only [emb, RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← map_smul]; rfl) }
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    have hmat : emb f = emb g := congrArg Subtype.val hfg
    funext u
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    have heval : ∀ h : ∀ v : ZMod m, projRange (Q v) →ₗ[ℂ] projRange (Q (v + (R : ZMod m))),
        Matrix.toLin' (emb h) y.val = (h u y).val := fun h ↦ by
      simp only [emb, map_sum, LinearMap.sum_apply, LinearEquiv.apply_symm_apply]
      rw [Finset.sum_eq_single u]
      · simp only [LinearMap.comp_apply, Submodule.coe_subtype, projMap, LinearMap.coe_mk,
          AddHom.coe_mk]
        obtain ⟨z, hz⟩ := y.property
        have hy : (⟨Q u *ᵥ y.val, ⟨y.val, rfl⟩⟩ : projRange (Q u)) = y :=
          Subtype.ext (by
            change Q u *ᵥ y.val = y.val
            rw [← hz, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
              (hProj u).right])
        rw [hy]
      · intro v _ hvu
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, projMap, LinearMap.coe_mk,
          AddHom.coe_mk]
        obtain ⟨z, hz⟩ := y.property
        have h0 : (⟨Q v *ᵥ y.val, ⟨y.val, rfl⟩⟩ : projRange (Q v)) = 0 :=
          Subtype.ext (by
            change Q v *ᵥ y.val = 0
            rw [← hz, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
              hOrtho v u hvu, Matrix.zero_mulVec])
        rw [h0, map_zero, Submodule.coe_zero]
      · intro hmem; exact absurd (Finset.mem_univ u) hmem
    rw [← heval f, ← heval g, hmat]
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_pi_fintype] at hle
  simpa [Module.finrank_linearMap] using hle

/-! ### Period-two single-block contradiction -/

/-- A matrix commuting with an orthogonal projection of rank one acts on its range as a scalar. -/
private theorem exists_mul_mul_eq_smul_of_finrank_projRange_eq_one {D : ℕ}
    {P : Matrix (Fin D) (Fin D) ℂ} (hP : IsOrthogonalProjection P)
    (hRank : Module.finrank ℂ (projRange P) = 1) (M : Matrix (Fin D) (Fin D) ℂ)
    (hcomm : P * M = M * P) : ∃ lam : ℂ, P * M * P = lam • P := by
  have : Nontrivial (projRange P) :=
    (Module.finrank_pos_iff (R := ℂ)).mp (by rw [hRank]; exact Nat.one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : projRange P)
  have hMv_mem : M *ᵥ v.val ∈ projRange P := by
    obtain ⟨x, hx⟩ := v.property
    refine ⟨M *ᵥ x, ?_⟩
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hcomm,
      ← Matrix.mulVec_mulVec, ← hx]
    rfl
  have hspan : Submodule.span ℂ ({v} : Set (projRange P)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hRank])
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp
    (hspan.symm ▸ Submodule.mem_top (x := (⟨M *ᵥ v.val, hMv_mem⟩ : projRange P)))
  refine ⟨lam, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have hQx : (⟨P *ᵥ x, ⟨x, rfl⟩⟩ : projRange P) ∈
      Submodule.span ℂ ({v} : Set (projRange P)) := hspan.symm ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hQx
  have htx : P *ᵥ x = t • v.val := (congrArg Subtype.val ht).symm
  have hQv : P *ᵥ v.val = v.val := by
    obtain ⟨y, hy⟩ := v.property
    rw [← hy, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP.right]
  have hMtv : M *ᵥ v.val = lam • v.val := (congrArg Subtype.val hlam).symm
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, htx, Matrix.mulVec_smul, hMtv, hQv, smul_smul, mul_comm]

/-- An orthogonal projection of rank one has trace one. -/
private theorem trace_eq_one_of_finrank_projRange_eq_one {D : ℕ}
    {P : Matrix (Fin D) (Fin D) ℂ} (hP : IsOrthogonalProjection P)
    (hRank : Module.finrank ℂ (projRange P) = 1) : Matrix.trace P = 1 := by
  have : Nontrivial (projRange P) :=
    (Module.finrank_pos_iff (R := ℂ)).mp (by rw [hRank]; exact Nat.one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : projRange P)
  have hspan : Submodule.span ℂ ({v} : Set (projRange P)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hRank])
  have hv_ne : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hQv : P *ᵥ v.val = v.val := by
    obtain ⟨z, hz⟩ := v.property
    rw [← hz, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP.right]
  have hnorm_pos : 0 < (star v.val ⬝ᵥ v.val).re := by
    have hre : (star v.val ⬝ᵥ v.val).re = ∑ i : Fin D, ‖v.val i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    obtain ⟨i, hi⟩ : ∃ i : Fin D, v.val i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hreal : star v.val ⬝ᵥ v.val = ((star v.val ⬝ᵥ v.val).re : ℂ) :=
    Complex.ext rfl (by simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero])
  let r : ℝ := Real.sqrt (star v.val ⬝ᵥ v.val).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  let e : Fin D → ℂ := ((r⁻¹ : ℝ) : ℂ) • v.val
  have hQe : P *ᵥ e = e := by simp only [e, Matrix.mulVec_smul, hQv]
  have he_norm : star e ⬝ᵥ e = 1 := by
    simp only [e, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
    rw [hreal]
    have hsq : r * r = (star v.val ⬝ᵥ v.val).re := Real.mul_self_sqrt hnorm_pos.le
    exact_mod_cast (by rw [← hsq]; field_simp [hr_pos.ne'])
  have hQeq : P = Matrix.vecMulVec e (star e) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro z
    have hQz : (⟨P *ᵥ z, ⟨z, rfl⟩⟩ : projRange P) ∈
        Submodule.span ℂ ({v} : Set (projRange P)) := hspan.symm ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hQz
    have htz : P *ᵥ z = (t * (r : ℂ)) • e := by
      have h1 : P *ᵥ z = t • v.val := (congrArg Subtype.val ht).symm
      simp only [h1, e, smul_smul]
      congr 1
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      rw [Complex.ofReal_inv, mul_assoc, mul_inv_cancel₀ hrC, mul_one]
    have hcoef : star e ⬝ᵥ z = t * (r : ℂ) := by
      calc star e ⬝ᵥ z = star (P *ᵥ e) ⬝ᵥ z := by rw [hQe]
        _ = star e ⬝ᵥ (P *ᵥ z) := by
            rw [Matrix.star_mulVec, hP.left.eq, ← Matrix.dotProduct_mulVec]
        _ = star e ⬝ᵥ ((t * (r : ℂ)) • e) := by rw [htz]
        _ = (t * (r : ℂ)) * (star e ⬝ᵥ e) := dotProduct_smul _ _ _
        _ = t * (r : ℂ) := by rw [he_norm, mul_one]
    ext i
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    rw [htz, ← hcoef]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hQeq]
  calc Matrix.trace (Matrix.vecMulVec e (star e))
      = ∑ i : Fin D, e i * star (e i) := by simp [Matrix.trace, Matrix.vecMulVec_apply]
    _ = star e ⬝ᵥ e := by
        simp only [dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = 1 := he_norm

/-- A single period-2 block with two 1D cyclic sectors cannot represent `c * wIndicator N`
at even length `N = 2 * k ≥ 6`. -/
private theorem not_single_period_two_wIndicator {D N : ℕ} (A : MPSTensor 2 D)
    {Q : ZMod 2 → Matrix (Fin D) (Fin D) ℂ}
    (hProj : ∀ u, IsOrthogonalProjection (Q u))
    (hSum : ∑ u : ZMod 2, Q u = 1) (hShift : ∀ u i, Q u * A i = A i * Q (u + 1))
    (hRank : ∀ u : ZMod 2, Module.finrank ℂ (projRange (Q u)) = 1)
    {k : ℕ} (hk : 3 ≤ k) (hN : N = 2 * k)
    {γ c : ℂ} (hγ : γ ≠ 0) (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, γ * mpv A σ = c * wIndicator N σ) : False := by
  -- Every matrix commuting with `Q u` acts as a scalar on the 1D sector `projRange (Q u)`.
  have hscalar : ∀ (u : ZMod 2) (M : Matrix (Fin D) (Fin D) ℂ),
      Q u * M = M * Q u → ∃ lam : ℂ, Q u * M * Q u = lam • Q u := fun u ↦
    exists_mul_mul_eq_smul_of_finrank_projRange_eq_one (hProj u) (hRank u)
  have hcomm2 : ∀ (i j : Fin 2) (u : ZMod 2), Q u * (A i * A j) = (A i * A j) * Q u := by
    intro i j u
    rw [← Matrix.mul_assoc, hShift u i, Matrix.mul_assoc, hShift (u + 1) j, ← Matrix.mul_assoc]
    have h2 : u + 1 + 1 = u := by
      have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, this, add_zero]
    rw [h2]
  choose x hx using fun u : ZMod 2 ↦ hscalar u (A 0 * A 0) (hcomm2 0 0 u)
  choose y hy using fun u : ZMod 2 ↦ hscalar u (A 1 * A 0) (hcomm2 1 0 u)
  have htrQ : ∀ u : ZMod 2, Matrix.trace (Q u) = 1 := fun u ↦
    trace_eq_one_of_finrank_projRange_eq_one (hProj u) (hRank u)
  -- Apply `not_sum_pow_mul_pow_eq` to `(x 0, x 1)` and `(y 0, y 1)` at length `k ≥ 3`.
  refine not_sum_pow_mul_pow_eq (r := 2) le_rfl (by omega : 2 ≤ k) (fun _ ↦ hk)
    (fun i : Fin 2 ↦ x (i : ZMod 2)) (fun i : Fin 2 ↦ y (i : ZMod 2))
    (div_ne_zero hc hγ) (fun m hm1 hm3 hmk ↦ ?_)
  let w : List (Fin 2) :=
    (List.replicate m ([1, 0] : List (Fin 2)) ++
      List.replicate (k - m) ([0, 0] : List (Fin 2))).flatten
  have hw_len : w.length = N := by
    have h1 : ∀ (t : ℕ) (a b : Fin 2),
        (List.replicate t ([a, b] : List (Fin 2))).flatten.length = 2 * t := fun t a b ↦ by
      induction t with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; simp; omega
    rw [show w.length = (List.replicate m ([1, 0] : List (Fin 2))).flatten.length +
        (List.replicate (k - m) ([0, 0] : List (Fin 2))).flatten.length by
      simp [w], h1 m 1 0, h1 (k - m) 0 0, hN]
    omega
  have hw_count : w.count 1 = m := by
    have h1 : ∀ t : ℕ, (List.replicate t ([1, 0] : List (Fin 2))).flatten.count 1 = t := fun t ↦ by
      induction t with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]; simp; omega
    have h2 : ∀ t : ℕ, (List.replicate t ([0, 0] : List (Fin 2))).flatten.count 1 = 0 := fun t ↦ by
      induction t with
      | zero => simp
      | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]; simp
    rw [show w.count 1 = (List.replicate m ([1, 0] : List (Fin 2))).flatten.count 1 +
        (List.replicate (k - m) ([0, 0] : List (Fin 2))).flatten.count 1 by
      simp [w], h1 m, h2 (k - m), add_zero]
  have heval_w : Kraus.evalWord A w = (A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m) := by
    have hrep : ∀ (t : ℕ) (a b : Fin 2),
        Kraus.evalWord A (List.replicate t ([a, b] : List (Fin 2))).flatten =
          (A a * A b) ^ t := fun t a b ↦ by
      induction t with
      | zero => simp
      | succ n ih =>
        simp only [List.replicate_succ, List.flatten_cons, Kraus.evalWord_append,
          Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, ih, pow_succ', Matrix.mul_assoc]
    simp only [w, List.flatten_append, Kraus.evalWord_append, hrep]
  have hproj_mul : ∀ (u : ZMod 2) (X Y : Matrix (Fin D) (Fin D) ℂ),
      Q u * X = X * Q u → Q u * Y = Y * Q u →
      Q u * (X * Y) * Q u = (Q u * X * Q u) * (Q u * Y * Q u) := fun u X Y hX hY ↦ by
    have h1 : Q u * X * Q u = Q u * X := by
      rw [Matrix.mul_assoc, ← hX, ← Matrix.mul_assoc, (hProj u).right]
    have h2 : Q u * Y * Q u = Q u * Y := by
      rw [Matrix.mul_assoc, ← hY, ← Matrix.mul_assoc, (hProj u).right]
    have h3 : Q u * (X * Y) * Q u = Q u * (X * Y) := by
      rw [Matrix.mul_assoc, ← (Commute.mul_right hX hY).eq, ← Matrix.mul_assoc, (hProj u).right]
    calc Q u * (X * Y) * Q u
        = Q u * (X * Y) := h3
      _ = (Q u * Q u) * (X * Y) := by rw [(hProj u).right]
      _ = Q u * (Q u * X) * Y := by simp only [Matrix.mul_assoc]
      _ = Q u * (X * Q u) * Y := by rw [hX]
      _ = (Q u * X) * (Q u * Y) := by simp only [Matrix.mul_assoc]
      _ = (Q u * X * Q u) * (Q u * Y * Q u) := by rw [h1, h2]
  have hQpow : ∀ (u : ZMod 2) (M : Matrix (Fin D) (Fin D) ℂ) (lam : ℂ),
      Q u * M = M * Q u → Q u * M * Q u = lam • Q u → ∀ t : ℕ,
      Q u * M ^ t * Q u = lam ^ t • Q u := fun u M lam hcm hsc t ↦ by
    induction t with
    | zero => simp [(hProj u).right]
    | succ n ih =>
      calc Q u * M ^ (n + 1) * Q u
          = Q u * (M ^ n * M) * Q u := by rw [pow_succ]
        _ = (Q u * M ^ n * Q u) * (Q u * M * Q u) :=
            hproj_mul u (M ^ n) M (Commute.pow_right hcm n).eq hcm
        _ = (lam ^ n • Q u) * (lam • Q u) := by rw [ih, hsc]
        _ = lam ^ (n + 1) • Q u := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hProj u).right, ← pow_succ]
  have htrace_w : Matrix.trace (Kraus.evalWord A w) =
      ∑ i : Fin 2, y (i : ZMod 2) ^ m * x (i : ZMod 2) ^ (k - m) := by
    rw [heval_w]
    calc Matrix.trace ((A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m))
        = ∑ u : ZMod 2, Matrix.trace (Q u * ((A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m)) * Q u) := by
          rw [← Matrix.trace_sum]
          have hsum_q : ∑ u : ZMod 2, Q u * ((A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m)) * Q u =
              (A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m) := by
            have hcm_prod : ∀ u : ZMod 2,
                Q u * ((A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m)) =
                  ((A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m)) * Q u := fun u ↦
              ((Commute.pow_right (hcomm2 1 0 u) m).mul_right
                (Commute.pow_right (hcomm2 0 0 u) (k - m))).eq
            calc ∑ u : ZMod 2, Q u * ((A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m)) * Q u
                = ∑ u : ZMod 2, Q u * ((A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m)) := by
                  refine Finset.sum_congr rfl fun u _ ↦ ?_
                  rw [Matrix.mul_assoc, ← hcm_prod u, ← Matrix.mul_assoc, (hProj u).right]
              _ = (∑ u : ZMod 2, Q u) * ((A 1 * A 0) ^ m * (A 0 * A 0) ^ (k - m)) :=
                  (Matrix.sum_mul _ _ _).symm
              _ = _ := by rw [hSum, Matrix.one_mul]
          rw [hsum_q]
      _ = ∑ u : ZMod 2, y u ^ m * x u ^ (k - m) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hproj_mul u _ _ (Commute.pow_right (hcomm2 1 0 u) m).eq
              (Commute.pow_right (hcomm2 0 0 u) (k - m)).eq,
            hQpow u _ _ (hcomm2 1 0 u) (hy u) m,
            hQpow u _ _ (hcomm2 0 0 u) (hx u) (k - m),
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, (hProj u).right, Matrix.trace_smul,
            htrQ u, smul_eq_mul, mul_one]
      _ = ∑ i : Fin 2, y (i : ZMod 2) ^ m * x (i : ZMod 2) ^ (k - m) := by
          have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [huniv, Finset.sum_pair (by decide), Fin.sum_univ_two]
          rfl
  let σ : Cfg 2 N := fun i ↦ w[i.val]'(by omega)
  have hσ_list : List.ofFn σ = w := by
    apply List.ext_getElem
    · simp [hw_len]
    · intro n hn₁ hn₂; simp [σ]
  have hWσ := hW σ
  rw [mpv, coeff, hσ_list, wIndicator_apply, hσ_list, hw_count, htrace_w] at hWσ
  have hdiv := congrArg (fun z : ℂ ↦ z / γ) hWσ
  simp only [mul_div_cancel_left₀ _ hγ, mul_ite, mul_one, mul_zero, ite_div, zero_div] at hdiv
  exact hdiv

/-! ### Main unconditional all-length polynomial W-state lower bound -/

private theorem wIndicator_single_zero {N : ℕ} (hN : 0 < N) :
    wIndicator N (Pi.single (M := fun _ : Fin N ↦ Fin 2) ⟨0, hN⟩ (1 : Fin 2)) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [wIndicator_apply, List.ofFn_succ]
  have h0 : Pi.single (M := fun _ : Fin (k + 1) ↦ Fin 2) ⟨0, Nat.succ_pos k⟩ (1 : Fin 2) 0 = 1 := by
    simp
  have htail : (fun i : Fin k ↦
      Pi.single (M := fun _ : Fin (k + 1) ↦ Fin 2) ⟨0, Nat.succ_pos k⟩ (1 : Fin 2) i.succ) =
      fun _ ↦ (0 : Fin 2) := funext fun i ↦ by
    simp [Fin.succ_ne_zero]
  rw [h0, htail, List.ofFn_const, List.count_cons_self]
  have hrep : ∀ t : ℕ, (List.replicate t (0 : Fin 2)).count 1 = 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.count_cons, ih]; simp
  simp [hrep k]

private def zmodRingEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b :=
  h ▸ RingEquiv.refl (ZMod a)

private theorem mpvPhaseClassData_repr_inj {α : Type*} {r : ℕ} {dim : Fin r → ℕ}
    {blocks : (k : Fin r) → MPTensor α (Fin (dim k))}
    (C : MPVPhaseClassData blocks)
    (h0 : ∀ j, C.enum j ⟨0, C.copies_pos j⟩ = C.repr j) : Function.Injective C.repr := by
  intro j₁ j₂ h
  have heq : C.enumEquiv ⟨j₁, ⟨0, C.copies_pos j₁⟩⟩ = C.enumEquiv ⟨j₂, ⟨0, C.copies_pos j₂⟩⟩ := by
    simp only [MPVPhaseClassData.enumEquiv_apply, h0, h]
  exact congrArg Sigma.fst (C.enumEquiv.injective heq)

/-- Step 3 of `not_ge_two_mul_periodicMultiBlockSpanLength_of_blocks`: cutting the chain at
`R = periodicMultiBlockSpanLength D b` bounds the total sector-pair dimension by `2`. -/
private theorem sum_mul_finrank_projRange_le_two_of_blocks
    {D N b : ℕ} {d m : Fin b → ℕ} [∀ j, NeZero (m j)]
    (B : (j : Fin b) → MPSTensor 2 (d j)) (coef : Fin b → ℂ) {c : ℂ}
    (hN_ge : 2 * periodicMultiBlockSpanLength D D ≤ N)
    (hb_le : b ≤ D) (hd_le : ∀ j, d j ≤ D) (hm_le_d : ∀ j, m j ≤ d j)
    (hPerB : ∀ j, IsPeriodic (m j) (B j)) (hm_dvd : ∀ j, m j ∣ N)
    (hcoef_ne : ∀ j, coef j ≠ 0) (hDistinct : BlocksNotGaugePhaseEquiv B)
    (C : ∀ j, PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound D))
    (hWB : ∀ σ : Cfg 2 N, ∑ j : Fin b, coef j * mpv (B j) σ = c * wIndicator N σ) :
    ∑ j : Fin b, ∑ u : ZMod (m j),
      Module.finrank ℂ (projRange ((C j).Q u)) *
        Module.finrank ℂ (projRange ((C j).Q
          (u + (periodicMultiBlockSpanLength D b : ZMod (m j))))) ≤ 2 := by
  classical
  -- Step 3: Cut `N = R + R'` with `R = L_sep ≤ R'` and bound total dual-cyclic finrank by `2`.
  let R := periodicMultiBlockSpanLength D b
  have hR_le : R ≤ periodicMultiBlockSpanLength D D := by
    dsimp only [R, periodicMultiBlockSpanLength]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hb_le 1)) _
  have h2R_le : 2 * R ≤ N := (Nat.mul_le_mul_left 2 hR_le).trans hN_ge
  let R' := N - R
  have hRR' : R + R' = N := Nat.add_sub_cancel' (by omega)
  have hR'_ge : R ≤ R' := by omega
  have hdual_eq_R' : ∀ j : Fin b,
      dualCyclicMatrixSubspace (C j).Q R = cyclicMatrixSubspace (C j).Q R' := fun j ↦ by
    have hN0 : (N : ZMod (m j)) = 0 := (ZMod.natCast_eq_zero_iff N (m j)).mpr (hm_dvd j)
    have hR'neg : (R' : ZMod (m j)) = -(R : ZMod (m j)) := by
      have h : (R : ZMod (m j)) + (R' : ZMod (m j)) = 0 := by rw [← Nat.cast_add, hRR', hN0]
      exact eq_neg_of_add_eq_zero_right h
    ext X
    constructor
    · intro hX u
      have := hX (u - (R : ZMod (m j)))
      simpa [hR'neg, sub_add_cancel, sub_eq_add_neg] using this
    · intro hX u
      have := hX (u + (R : ZMod (m j)))
      simpa [hR'neg, add_assoc] using this
  let Ψ : (∀ j : Fin b, dualCyclicMatrixSubspace (C j).Q R) →ₗ[ℂ] Cfg 2 R → ℂ :=
    { toFun := fun Y σ ↦
        ∑ j : Fin b, coef j * Matrix.trace ((Y j).val * Kraus.evalWord (B j) (List.ofFn σ))
      map_add' := fun Y₁ Y₂ ↦ by
        funext σ
        simp [Matrix.add_mul, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s Y ↦ by
        funext σ
        simp [Matrix.trace_smul, Finset.mul_sum, mul_left_comm] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro Y hY0
    funext j
    apply Subtype.ext
    let φ : (∀ k : Fin b, Matrix (Fin (d k)) (Fin (d k)) ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun Z ↦ ∑ k : Fin b, coef k * Matrix.trace ((Y k).val * Z k)
        map_add' := fun Z₁ Z₂ ↦ by
          simp [Matrix.trace_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun s Z ↦ by
          simp [Matrix.trace_smul, Finset.mul_sum, mul_left_comm] }
    have hmem : Pi.single j ((Y j).valᴴ) ∈ Submodule.span ℂ (Set.range fun σ : Cfg 2 R ↦
        fun k : Fin b ↦ Kraus.evalWord (B k) (List.ofFn σ)) := by
      refine periodic_multiblock_simultaneous_span B hPerB hd_le hm_le_d C hDistinct le_rfl _ ?_
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [Pi.single_eq_same]
        exact (conjTranspose_mem_cyclicMatrixSubspace_iff (fun u ↦ ((C k).proj u).left)).mpr
          (Y k).property
      · rw [Pi.single_eq_of_ne hkj]; exact Submodule.zero_mem _
    have hker : Submodule.span ℂ (Set.range fun σ : Cfg 2 R ↦
        fun k : Fin b ↦ Kraus.evalWord (B k) (List.ofFn σ)) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨σ, rfl⟩
      exact congrFun hY0 σ
    have htr0 : coef j * Matrix.trace ((Y j).val * (Y j).valᴴ) = 0 := by
      have h : φ (Pi.single j ((Y j).valᴴ)) = 0 := LinearMap.mem_ker.mp (hker hmem)
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h
      rw [Finset.sum_eq_single j] at h
      · simpa using h
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have htr_zero : Matrix.trace ((Y j).val * (Y j).valᴴ) = 0 :=
      (mul_eq_zero.mp htr0).resolve_left (hcoef_ne j)
    have hsum : ∑ p : Fin (d j), ∑ q : Fin (d j), ‖(Y j).val p q‖ ^ 2 = 0 := by
      have hre : (Matrix.trace ((Y j).val * (Y j).valᴴ)).re =
          ∑ p : Fin (d j), ∑ q : Fin (d j), ‖(Y j).val p q‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← hre, htr_zero, Complex.zero_re]
    ext p q
    have hp := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum p (Finset.mem_univ p)
    have hq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ sq_nonneg _)).mp hp q (Finset.mem_univ q)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
  let W₂ : Submodule ℂ (Cfg 2 R → ℂ) :=
    Submodule.span ℂ (Set.range ![weightIndicator R 1, weightIndicator R 0])
  have hΨ_range : LinearMap.range Ψ ≤ W₂ := by
    rintro _ ⟨Y, rfl⟩
    have hmem : (fun j : Fin b ↦ (Y j).val) ∈ Submodule.span ℂ (Set.range fun τ : Cfg 2 R' ↦
        fun j : Fin b ↦ Kraus.evalWord (B j) (List.ofFn τ)) :=
      periodic_multiblock_simultaneous_span B hPerB hd_le hm_le_d C hDistinct hR'_ge _
        (fun j ↦ (hdual_eq_R' j) ▸ (Y j).property)
    suffices key : ∀ Z ∈ Submodule.span ℂ (Set.range fun τ : Cfg 2 R' ↦
        fun j : Fin b ↦ Kraus.evalWord (B j) (List.ofFn τ)),
        (fun σ : Cfg 2 R ↦
          ∑ j : Fin b, coef j * Matrix.trace (Z j * Kraus.evalWord (B j) (List.ofFn σ))) ∈ W₂ from
      key _ hmem
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem x hx => ?_
    | zero => ?_
    | add Z₁ Z₂ _ _ h₁ h₂ => ?_
    | smul s Z₁ _ h₁ => ?_
    · obtain ⟨τ, rfl⟩ := hx
      have hfun : (fun σ : Cfg 2 R ↦ ∑ j : Fin b, coef j *
          Matrix.trace (Kraus.evalWord (B j) (List.ofFn τ) *
            Kraus.evalWord (B j) (List.ofFn σ))) =
          c • fun σ : Cfg 2 R ↦ wIndicator (R + R') (Fin.append σ τ) := by
        funext σ
        rw [Pi.smul_apply, smul_eq_mul]
        have hWσ := hWB ((Fin.append σ τ) ∘ finCongr hRR'.symm)
        have hlist : List.ofFn ((Fin.append σ τ) ∘ finCongr hRR'.symm) =
            List.ofFn σ ++ List.ofFn τ := by
          have h1 : List.ofFn ((Fin.append σ τ) ∘ finCongr hRR'.symm) =
              List.ofFn (Fin.append σ τ) := by
            apply List.ext_getElem
            · simp [hRR']
            · intro n hn₁ hn₂
              simp only [List.getElem_ofFn, Function.comp_apply, finCongr_apply, Fin.cast_mk]
          exact h1.trans (List.ofFn_fin_append σ τ)
        have hW_eq : wIndicator N ((Fin.append σ τ) ∘ finCongr hRR'.symm) =
            wIndicator (R + R') (Fin.append σ τ) := by
          simp only [wIndicator_apply, hlist, List.ofFn_fin_append]
        rw [← hW_eq, ← hWσ]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (coef j * ·) ?_
        simp only [mpv, coeff, hlist, Kraus.evalWord_append]
        exact Matrix.trace_mul_comm _ _
      rw [hfun]
      exact Submodule.smul_mem _ _ (wIndicator_append_mem_span τ)
    · have hzero : (fun σ : Cfg 2 R ↦ ∑ j : Fin b, coef j *
          Matrix.trace ((0 : ∀ j : Fin b, Matrix (Fin (d j)) (Fin (d j)) ℂ) j *
            Kraus.evalWord (B j) (List.ofFn σ))) = 0 := funext fun _ ↦ by simp
      rw [hzero]; exact Submodule.zero_mem W₂
    · have hadd : (fun σ : Cfg 2 R ↦ ∑ j : Fin b, coef j *
          Matrix.trace ((Z₁ + Z₂) j * Kraus.evalWord (B j) (List.ofFn σ))) =
          (fun σ ↦ ∑ j : Fin b, coef j *
            Matrix.trace (Z₁ j * Kraus.evalWord (B j) (List.ofFn σ))) +
          (fun σ ↦ ∑ j : Fin b, coef j *
            Matrix.trace (Z₂ j * Kraus.evalWord (B j) (List.ofFn σ))) := by
        funext σ; simp [Matrix.add_mul, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
      rw [hadd]; exact Submodule.add_mem _ h₁ h₂
    · have hsmul : (fun σ : Cfg 2 R ↦ ∑ j : Fin b, coef j *
          Matrix.trace ((s • Z₁) j * Kraus.evalWord (B j) (List.ofFn σ))) =
          s • (fun σ ↦ ∑ j : Fin b, coef j *
            Matrix.trace (Z₁ j * Kraus.evalWord (B j) (List.ofFn σ))) := by
        funext σ; simp [Matrix.trace_smul, Finset.mul_sum, mul_left_comm]
      rw [hsmul]; exact Submodule.smul_mem _ s h₁
  have hfin_tot : ∑ j : Fin b, ∑ u : ZMod (m j),
      Module.finrank ℂ (projRange ((C j).Q u)) *
        Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j))))) ≤ 2 := by
    calc ∑ j : Fin b, ∑ u : ZMod (m j),
          Module.finrank ℂ (projRange ((C j).Q u)) *
            Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j)))))
        ≤ ∑ j : Fin b, Module.finrank ℂ (dualCyclicMatrixSubspace (C j).Q R) :=
          Finset.sum_le_sum fun j _ ↦
            sum_mul_finrank_projRange_le_dualCyclic (C j).proj (C j).ortho R
      _ = Module.finrank ℂ (∀ j : Fin b, dualCyclicMatrixSubspace (C j).Q R) :=
          (Module.finrank_pi_fintype ℂ).symm
      _ = Module.finrank ℂ (LinearMap.range Ψ) := (LinearMap.finrank_range_of_inj hΨ_inj).symm
      _ ≤ Module.finrank ℂ W₂ := Submodule.finrank_mono hΨ_range
      _ ≤ 2 := finrank_span_wIndicator_append_le_two R
  exact hfin_tot

private theorem not_ge_two_mul_periodicMultiBlockSpanLength_of_blocks
    {D N b : ℕ} {d m : Fin b → ℕ} [∀ j, NeZero (m j)]
    (B : (j : Fin b) → MPSTensor 2 (d j)) (coef : Fin b → ℂ) {c : ℂ}
    (hD_pos : 0 < D) (hN : 0 < N) (hN_ge : 2 * periodicMultiBlockSpanLength D D ≤ N)
    (hb_le : b ≤ D) (hd_le : ∀ j, d j ≤ D) (hm_le_d : ∀ j, m j ≤ d j)
    (hPerB : ∀ j, IsPeriodic (m j) (B j)) (hm_dvd : ∀ j, m j ∣ N)
    (hcoef_ne : ∀ j, coef j ≠ 0) (hc : c ≠ 0)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    (C : ∀ j, PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound D))
    (hWB : ∀ σ : Cfg 2 N, ∑ j : Fin b, coef j * mpv (B j) σ = c * wIndicator N σ) :
    False := by
  classical
  let R := periodicMultiBlockSpanLength D b
  have hfin_tot : ∑ j : Fin b, ∑ u : ZMod (m j),
      Module.finrank ℂ (projRange ((C j).Q u)) *
        Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j))))) ≤ 2 :=
    sum_mul_finrank_projRange_le_two_of_blocks B coef hN_ge hb_le hd_le hm_le_d hPerB hm_dvd
      hcoef_ne hDistinct C hWB
  -- Step 4: Force `∑ j, m j ≤ 2` and every sector dimension `= 1`, hence `d j = m j`.
  have hrank_pos : ∀ j (u : ZMod (m j)), 1 ≤ Module.finrank ℂ (projRange ((C j).Q u)) :=
    fun j u ↦ finrank_projRange_pos ((C j).ne_zero u)
  have hsum_m : ∑ j : Fin b, m j ≤ 2 := by
    calc ∑ j : Fin b, m j
        = ∑ j : Fin b, ∑ _ : ZMod (m j), 1 := by simp [ZMod.card]
      _ ≤ ∑ j : Fin b, ∑ u : ZMod (m j),
            Module.finrank ℂ (projRange ((C j).Q u)) *
              Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j))))) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
            Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by have := hrank_pos j u; omega)
              (by have := hrank_pos j (u + (R : ZMod (m j))); omega))
      _ ≤ 2 := hfin_tot
  have hrank_one : ∀ j (u : ZMod (m j)), Module.finrank ℂ (projRange ((C j).Q u)) = 1 := by
    intro j u
    have hge1 := hrank_pos j u
    by_contra hne1
    have hge2 : 2 ≤ Module.finrank ℂ (projRange ((C j).Q u)) := by omega
    have hterm_j : ∑ v : ZMod (m j),
        Module.finrank ℂ (projRange ((C j).Q v)) *
          Module.finrank ℂ (projRange ((C j).Q (v + (R : ZMod (m j))))) ≤ 2 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hfin_tot
    by_cases hR0 : (R : ZMod (m j)) = 0
    · have h4 : 4 ≤ Module.finrank ℂ (projRange ((C j).Q u)) *
          Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j))))) := by
        rw [hR0, add_zero]; nlinarith only [hge2]
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)).trans hterm_j
      omega
    · have hne_uv : u ≠ u - (R : ZMod (m j)) := fun h ↦ hR0 (sub_eq_self.mp h.symm)
      have hpair : Module.finrank ℂ (projRange ((C j).Q u)) *
            Module.finrank ℂ (projRange ((C j).Q (u + (R : ZMod (m j))))) +
          Module.finrank ℂ (projRange ((C j).Q (u - (R : ZMod (m j))))) *
            Module.finrank ℂ
              (projRange ((C j).Q ((u - (R : ZMod (m j))) + (R : ZMod (m j))))) ≤ 2 := by
        have hsub := Finset.sum_le_sum_of_subset (f := fun v : ZMod (m j) ↦
            Module.finrank ℂ (projRange ((C j).Q v)) *
              Module.finrank ℂ (projRange ((C j).Q (v + (R : ZMod (m j))))))
          (Finset.subset_univ ({u, u - (R : ZMod (m j))} : Finset (ZMod (m j))))
        rw [Finset.sum_pair hne_uv] at hsub
        exact hsub.trans hterm_j
      rw [sub_add_cancel] at hpair
      have ha := hrank_pos j (u + (R : ZMod (m j)))
      have hb := hrank_pos j (u - (R : ZMod (m j)))
      nlinarith only [hge2, hpair, ha, hb]
  have hd_eq_m : ∀ j : Fin b, d j = m j := fun j ↦ by
    have hsum := sum_finrank_projRange_eq (C j).proj (C j).ortho (C j).sum_eq_one
    simpa [hrank_one, ZMod.card] using hsum.symm
  -- Step 5: Exhaust the remaining cases (`∑ m j ≤ 2`).
  have hb_le2 : b ≤ 2 := by
    calc b = ∑ _ : Fin b, 1 := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ j : Fin b, m j := Finset.sum_le_sum fun j _ ↦ (hPerB j).period_pos
      _ ≤ 2 := hsum_m
  have hN_ge6 : 6 ≤ N := by
    have h1 : 3 ≤ periodicWordSpanBound D := by
      dsimp only [periodicWordSpanBound]
      have : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD_pos
      omega
    have h2 : periodicWordSpanBound D ≤ periodicMultiBlockSpanLength D D := Nat.le_add_right _ _
    omega
  by_cases hm_all_one : ∀ j : Fin b, m j = 1
  · -- At most two `1 × 1` blocks: immediate contradiction via `not_sum_pow_mul_pow_eq`.
    have hd1 : ∀ j : Fin b, d j = 1 := fun j ↦ (hd_eq_m j).trans (hm_all_one j)
    choose z hz using fun j : Fin b ↦ IsAlgClosed.exists_pow_nat_eq (coef j) hN
    let i0 : (j : Fin b) → Fin (d j) := fun j ↦ ⟨0, by rw [hd1 j]; omega⟩
    refine not_sum_pow_mul_pow_eq hb_le2 (by omega : 2 ≤ N) (fun _ ↦ by omega)
      (fun j ↦ z j * B j 0 (i0 j) (i0 j)) (fun j ↦ z j * B j 1 (i0 j) (i0 j)) hc
      (fun t _ _ htN ↦ ?_)
    let w : List (Fin 2) := List.replicate t 1 ++ List.replicate (N - t) 0
    have hw_len : w.length = N := by simp [w]; omega
    have hw_cnt : w.count 1 = t := by simp [w, List.count_replicate]
    let σ : Cfg 2 N := fun i ↦ w[i.val]'(by omega)
    have hσ : List.ofFn σ = w := by
      apply List.ext_getElem
      · simp [hw_len]
      · intro n hn₁ hn₂; simp [σ]
    have hkey := hWB σ
    rw [wIndicator_apply, hσ, hw_cnt] at hkey
    rw [show (if t = 1 then c else 0) = c * if t = 1 then 1 else 0 by split_ifs <;> simp, ← hkey]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : Subsingleton (Fin (d j)) := Fin.subsingleton_iff_le_one.mpr (hd1 j).le
    have htr1 : Matrix.trace (Kraus.evalWord (B j) w) =
        B j 1 (i0 j) (i0 j) ^ t * B j 0 (i0 j) (i0 j) ^ (N - t) := by
      have hmul : ∀ P Q : Matrix (Fin (d j)) (Fin (d j)) ℂ,
          (P * Q) (i0 j) (i0 j) = P (i0 j) (i0 j) * Q (i0 j) (i0 j) := fun P Q ↦ by
        rw [Matrix.mul_apply, Fintype.sum_subsingleton _ (i0 j)]
      have hpow : ∀ (P : Matrix (Fin (d j)) (Fin (d j)) ℂ) (n : ℕ),
          (P ^ n) (i0 j) (i0 j) = P (i0 j) (i0 j) ^ n := fun P n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
      rw [show w = List.replicate t 1 ++ List.replicate (N - t) 0 from rfl, Kraus.evalWord_append,
        Kraus.evalWord_replicate, Kraus.evalWord_replicate, Matrix.trace,
        Fintype.sum_subsingleton _ (i0 j), Matrix.diag_apply, hmul, hpow, hpow]
    rw [mpv, coeff, hσ, htr1, mul_pow, mul_pow, ← hz j,
      show z j ^ N = z j ^ t * z j ^ (N - t) by rw [← pow_add, Nat.add_sub_cancel' htN]]
    ring
  · -- Remaining case: `b = 1` and `m 0 = 2`, `d 0 = 2`.
    push Not at hm_all_one
    obtain ⟨j₀, hj₀⟩ := hm_all_one
    have hm_ge2 : 2 ≤ m j₀ := by have := (hPerB j₀).period_pos; omega
    have hb1 : b = 1 := by
      by_contra hne1
      have hb2 : b = 2 := by
        have hbpos : 0 < b := Fin.pos j₀
        omega
      have hex : ∃ j₁ : Fin b, j₁ ≠ j₀ := by
        by_contra hall; push Not at hall
        have : Fintype.card (Fin b) ≤ 1 := Fintype.card_le_one_iff.mpr fun x y ↦ by
          rw [hall x, hall y]
        rw [Fintype.card_fin] at this; omega
      obtain ⟨j₁, hj₁⟩ := hex
      have hge3 : 3 ≤ ∑ j : Fin b, m j := by
        have hsub := Finset.sum_le_sum_of_subset (f := m)
          (Finset.subset_univ ({j₀, j₁} : Finset (Fin b)))
        rw [Finset.sum_pair hj₁.symm] at hsub
        have := (hPerB j₁).period_pos
        omega
      omega
    have hm0 : m j₀ = 2 := by
      have hle : m j₀ ≤ 2 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)).trans hsum_m
      omega
    obtain ⟨k, hkN⟩ : ∃ k, N = 2 * k := by
      have hdvd : 2 ∣ N := hm0 ▸ hm_dvd j₀
      exact hdvd
    have hW0 : ∀ σ : Cfg 2 N, coef j₀ * mpv (B j₀) σ = c * wIndicator N σ := fun σ ↦ by
      have h := hWB σ
      have huniq : ∀ j : Fin b, j = j₀ := fun j ↦ Fin.ext (by omega)
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (huniq j) hj)
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)] at h
      exact h
    let e2 : ZMod 2 ≃+* ZMod (m j₀) := zmodRingEquiv hm0.symm
    exact not_single_period_two_wIndicator (B j₀)
      (fun u ↦ (C j₀).proj (e2 u))
      (by exact (Equiv.sum_comp e2.toEquiv (C j₀).Q).trans (C j₀).sum_eq_one)
      (fun u i ↦ by
        have h1 : e2 (u + 1) = e2 u + 1 := by rw [map_add, map_one]
        simpa only [h1] using (C j₀).shift (e2 u) i)
      (fun u ↦ hrank_one j₀ (e2 u))
      (by omega : 3 ≤ k) hkN (hcoef_ne j₀) hc hW0

private theorem bondDim_pos_of_wIndicator {D N : ℕ} (A : MPSTensor 2 D) (hN : 0 < N)
    {c : ℂ} (hc : c ≠ 0) (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) : 0 < D := by
  by_contra hD0
  have hD : D = 0 := by omega
  subst hD
  have h0 := hW (Pi.single ⟨0, hN⟩ 1)
  rw [wIndicator_single_zero hN, mul_one] at h0
  exact hc (h0.symm.trans (by simp [mpv, coeff, Matrix.trace]))

/-- **Unconditional all-length cubic W-state lower bound:**
for **every** positive length `N > 0` and **any** `A : MPSTensor 2 D` representing a nonzero
multiple of the `N`-site W state,
\[
  N < 2 \bigl(6 D^2 + (D - 1)(18 D^2 + D + 1)\bigr).
\]
No canonical-form, injectivity, primitivity, or squarefree hypothesis is assumed.
Source context: arXiv:2011.12127, line 2362; arXiv:quant-ph/0608197, lines 2182--2225;
`docs/paper-gaps/rmp_w_state_ti_bound.tex`. -/
theorem lt_periodic_wState_poly_bound {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 2 * periodicMultiBlockSpanLength D D := by
  classical
  have hD_pos : 0 < D := bondDim_pos_of_wIndicator A hN hc hW
  by_contra hN_ge
  push Not at hN_ge
  obtain ⟨r, dim, μ, blocks, period, hPer, hμ, hDim, hSame, hSumDim⟩ :=
    exists_periodic_blockDecomposition A
  let classes := mpvPhaseClassData blocks
  choose phase hphase_ne hphase_mpv using fun j q ↦ classes.enum_phase j q
  let rawCoef : Fin classes.g → ℂ := fun j ↦
    ∑ q : Fin (classes.copies j), (μ (classes.enum j q) * phase j q) ^ N
  have hmpv_regroup : ∀ σ : Cfg 2 N,
      mpv A σ = ∑ j : Fin classes.g, rawCoef j * mpv (blocks (classes.repr j)) σ := by
    intro σ
    have hsameN := hSame N hN σ
    rw [hsameN, mpv_toTensorFromBlocks_eq_sum]
    simp only [smul_eq_mul]
    rw [← classes.regroup (fun k ↦ μ k ^ N * mpv (blocks k) σ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rawCoef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hphase_mpv j q N hN σ, mul_pow]
    ring
  let S : Finset (Fin classes.g) :=
    Finset.univ.filter fun j ↦ rawCoef j ≠ 0 ∧ period (classes.repr j) ∣ N
  have hmpv_S : ∀ σ : Cfg 2 N,
      mpv A σ = ∑ j ∈ S, rawCoef j * mpv (blocks (classes.repr j)) σ := by
    intro σ
    rw [hmpv_regroup σ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : rawCoef j ≠ 0 ∧ period (classes.repr j) ∣ N
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : rawCoef j = 0
      · simp [h2]
      · have hndvd : ¬ period (classes.repr j) ∣ N := fun hd ↦ h1 ⟨h2, hd⟩
        rw [pgvwc07_stateVector_eq_zero_of_not_dvd (blocks (classes.repr j))
          (hPer (classes.repr j)) hndvd σ, mul_zero]
  let b := Fintype.card S
  let eS : Fin b ≃ S := (Fintype.equivFin S).symm
  let idx : Fin b → Fin r := fun j ↦ classes.repr (eS j).val
  let d : Fin b → ℕ := fun j ↦ dim (idx j)
  let m : Fin b → ℕ := fun j ↦ period (idx j)
  let B : (j : Fin b) → MPSTensor 2 (d j) := fun j ↦ blocks (idx j)
  let coef : Fin b → ℂ := fun j ↦ rawCoef (eS j).val
  have hcoef_ne : ∀ j : Fin b, coef j ≠ 0 :=
    fun j ↦ (Finset.mem_filter.mp (eS j).property).right.left
  have hm_dvd : ∀ j : Fin b, m j ∣ N :=
    fun j ↦ (Finset.mem_filter.mp (eS j).property).right.right
  have hPerB : ∀ j : Fin b, IsPeriodic (m j) (B j) := fun j ↦ hPer (idx j)
  have : ∀ j : Fin b, NeZero (m j) := fun j ↦ ⟨(hPerB j).period_pos.ne'⟩
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
    eS.injective (Subtype.ext
      (mpvPhaseClassData_repr_inj classes (mpvPhaseClassData_enum_zero_eq_repr blocks) h))
  have hSum_d : ∑ j : Fin b, d j ≤ D := by
    have h1 : ∑ j : Fin b, dim (idx j) ≤ ∑ k : Fin r, dim k := by
      have hmap : ∑ j : Fin b, dim (idx j) = ∑ k ∈ Finset.univ.image idx, dim k :=
        (Finset.sum_image fun x _ y _ hxy ↦ hidx_inj hxy).symm
      rw [hmap]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    exact h1.trans hSumDim
  have hd_le : ∀ j : Fin b, d j ≤ D := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hSum_d
  have hb_le : b ≤ D := by
    calc b = ∑ _ : Fin b, 1 := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ j : Fin b, d j := Finset.sum_le_sum fun j _ ↦ hDim (idx j)
      _ ≤ D := hSum_d
  have hDistinct : BlocksNotGaugePhaseEquiv B := fun j₁ j₂ hne hdim hGP ↦
    classes.blocks_not_equiv (eS j₁).val (eS j₂).val
      (fun heq ↦ hne (eS.injective (Subtype.ext heq))) hdim hGP
  have hWB : ∀ σ : Cfg 2 N, ∑ j : Fin b, coef j * mpv (B j) σ = c * wIndicator N σ := by
    intro σ
    rw [← hW σ, hmpv_S σ, ← Finset.sum_coe_sort S]
    exact eS.sum_comp (fun x : S ↦ rawCoef x.val * mpv (blocks (classes.repr x.val)) σ)
  have hC_ex : ∀ j : Fin b, m j ≤ d j ∧
      Nonempty (PeriodicCyclicSpanData (B j) (m j) (periodicWordSpanBound D)) :=
    fun j ↦ exists_cyclic_wordSpan_eq_of_isPeriodic (B j) (hPerB j) (hd_le j)
  exact not_ge_two_mul_periodicMultiBlockSpanLength_of_blocks B coef hD_pos hN hN_ge hb_le hd_le
    (fun j ↦ (hC_ex j).left) hPerB hm_dvd hcoef_ne hc hDistinct
    (fun j ↦ Classical.choice (hC_ex j).right) hWB

/-- **Unconditional all-length cubic W-state bound `N < 36 * D ^ 3`:**
every translation-invariant MPS representation of a nonzero multiple of the `N`-site W state at
**any** positive length `N > 0` satisfies `N < 36 * D ^ 3`, i.e. `D = Ω(N^{1/3})`, strictly
sharper than the review's `D³ log D = Ω(N)` (`arXiv:2011.12127`, line 2362). -/
theorem lt_thirtySix_mul_pow_three_of_mpv_eq_smul_wIndicator {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) {c : ℂ} (hc : c ≠ 0)
    (hW : ∀ σ : Cfg 2 N, mpv A σ = c * wIndicator N σ) :
    N < 36 * D ^ 3 := by
  have hD : 0 < D := bondDim_pos_of_wIndicator A hN hc hW
  have hlt := lt_periodic_wState_poly_bound A hN hc hW
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  have hle : 2 * periodicMultiBlockSpanLength (k + 1) (k + 1) ≤ 36 * (k + 1) ^ 3 := by
    dsimp only [periodicMultiBlockSpanLength, periodicPairSeparationLength, periodicWordSpanBound]
    rw [Nat.add_sub_cancel]
    have hquad : 2 * k * (k + 2) ≤ 24 * (k + 1) ^ 2 := by nlinarith only
    have h3 : 36 * (k + 1) ^ 3 = 36 * k * (k + 1) ^ 2 + 36 * (k + 1) ^ 2 := by ring
    have hlhs : 2 * (6 * (k + 1) ^ 2 + k * (3 * (6 * (k + 1) ^ 2) + (k + 1) + 1)) =
        36 * k * (k + 1) ^ 2 + 12 * (k + 1) ^ 2 + 2 * k * (k + 2) := by ring
    omega
  exact lt_of_lt_of_le hlt hle

/-- **Unconditional all-length cubic bound for exact periodic W-state representations:**
every `IsPeriodicWState A N` at any positive length `N > 0` satisfies `N < 36 * D ^ 3`. -/
theorem lt_thirtySix_mul_pow_three_of_isPeriodicWState {D N : ℕ}
    (A : MPSTensor 2 D) (hN : 0 < N) (hW : IsPeriodicWState A N) :
    N < 36 * D ^ 3 :=
  lt_thirtySix_mul_pow_three_of_mpv_eq_smul_wIndicator A hN one_ne_zero
    (fun σ ↦ by simpa using hW σ)

end MPSTensor
