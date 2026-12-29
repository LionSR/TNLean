/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryRobust
public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryProbe
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Exact gluing after an invertible physical filter

Robust gluing is a property of the virtual kernel. We construct a
compatible inner product from the semisimple sector algebra, and
show how to realize it on the physical output of the given tensor.
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped InnerProductSpace

namespace TNLean.PEPS.Overlap.Robust

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def isometryOfEquiv [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]
    (e : V ≃ₗ[ℂ] H) : V ≃ₗᵢ[ℂ] H :=
  (stdOrthonormalBasis ℂ V).equiv (stdOrthonormalBasis ℂ H) (finCongr e.finrank_eq)

section MatrixUnits

private abbrev BlocksOf {n : ℕ} (d : Fin n → ℕ) :=
  (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ

variable {n : ℕ} {d : Fin n → ℕ}

private def unitAt (i : Fin n) (j k : Fin (d i)) : BlocksOf d :=
  Pi.single i (Matrix.single j k 1)

private lemma unitAt_sum (d : Fin n → ℕ) :
    ∑ i, ∑ j, unitAt (d := d) i j j = 1 := by
  have h (i) : ∑ j, unitAt (d := d) i j j = Pi.single i 1 := by
    funext r
    rw [Finset.sum_apply]
    by_cases hr : r = i
    · subst r
      simp [unitAt, Matrix.sum_single_one]
    · simp [unitAt, hr]
  simp only [h]
  exact univ_sum_single (1 : BlocksOf d)

private lemma unitAt_mul (x : BlocksOf d) (i : Fin n) (j k : Fin (d i)) :
    unitAt i j k * x = ∑ r, x i k r • unitAt i j r := by
  funext l
  rw [Pi.mul_apply, Finset.sum_apply]
  by_cases hl : l = i
  · subst l
    ext a b
    by_cases hj : j = a <;>
      simp [unitAt, Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, hj, ite_mul]
  · simp [unitAt, hl]

variable (F : ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] End ℂ V)

private lemma read_mul (x : BlocksOf d) (v : V) (i : Fin n) (j k : Fin (d i)) :
    F (unitAt i j k) (F x v) = ∑ r, x i k r • F (unitAt i j r) v := by
  rw [← mul_apply_eq_comp, ← map_mul, unitAt_mul, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]

private def readUnits :
    V →ₗ[ℂ] PiLp 2 (fun _ : Σ i, Fin (d i) × Fin (d i) ↦ V) where
  toFun v := WithLp.toLp 2 fun i ↦ F (unitAt i.1 i.2.1 i.2.2) v
  map_add' x y := by
    ext i
    exact (F _).map_add _ _
  map_smul' c x := by
    ext i
    exact (F _).map_smul _ _

private lemma readUnits_injective : Function.Injective (readUnits F) := by
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  rw [Submodule.mem_bot]
  have hz (i) (j : Fin (d i)) : F (unitAt i j j) v = 0 :=
    congrArg (fun y ↦ y ⟨i, j, j⟩) (LinearMap.mem_ker.mp hv)
  have he := LinearMap.congr_fun (congrArg F (unitAt_sum d)) v
  simpa only [map_sum, map_one, one_apply_eq_self, LinearMap.sum_apply, hz, sum_const_zero]
    using he.symm

private lemma readUnits_inner (x : BlocksOf d) (v w : V) :
    ⟪readUnits F (F x v), readUnits F w⟫_ℂ =
      ⟪readUnits F v, readUnits F (F (star x) w)⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  change ∑ k, ⟪F (unitAt i j k) (F x v), F (unitAt i j k) w⟫_ℂ =
    ∑ k, ⟪F (unitAt i j k) v, F (unitAt i j k) (F (star x) w)⟫_ℂ
  simp only [read_mul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [sum_comm]
  rfl

end MatrixUnits

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]

/-- A compatible inner product for a semisimple complex matrix algebra.
Sum the original form over all matrix units in a Wedderburn decomposition. -/
theorem compatible_metric (S : Subalgebra ℂ (End ℂ V)) (hs : IsSemisimpleRing S) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ a ∈ S, ∃ b ∈ S, ∀ v w, ⟪e (a v), e w⟫_ℂ = ⟪e v, e (b w)⟫_ℂ := by
  obtain ⟨n, d, _, ⟨g⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ S
  let F := S.val.comp g.symm.toAlgHom
  let u := LinearEquiv.ofInjective (readUnits F) (readUnits_injective F)
  let j := isometryOfEquiv u.symm
  refine ⟨u.trans j.toLinearEquiv, fun a ha ↦ ?_⟩
  let x := g ⟨a, ha⟩
  have h : F x = a := congrArg Subtype.val (g.symm_apply_apply ⟨a, ha⟩)
  refine ⟨F (star x), (g.symm _).property, fun v w ↦ ?_⟩
  change ⟪j (u (a v)), j (u w)⟫_ℂ = ⟪j (u v), j (u (F (star x) w))⟫_ℂ
  rw [j.inner_map_map, j.inner_map_map]
  exact (show ⟪readUnits F (a v), readUnits F w⟫_ℂ =
    ⟪readUnits F v, readUnits F (F (star x) w)⟫_ℂ from by
      have h' := readUnits_inner F x v w
      rwa [h] at h')

omit [FiniteDimensional ℂ H] in
private lemma restrict_projection (N : V →ₗ[ℂ] H) (x : V) :
    N (N.kerᗮ.starProjection x) = N x := by
  rw [Submodule.starProjection_orthogonal_val, map_sub,
    LinearMap.mem_ker.mp (N.ker.starProjection_apply_mem x), sub_zero]

omit [FiniteDimensional ℂ H] in
private lemma whiten (N : V →ₗ[ℂ] H) :
    ∃ f : H ≃ₗ[ℂ] H, ∀ x, ‖f (N x)‖ = ‖N.kerᗮ.starProjection x‖ := by
  let T := N.rangeRestrict.comp N.kerᗮ.subtype
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hk : x.val ∈ N.ker := LinearMap.mem_ker.mpr
      (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
    exact Submodule.disjoint_def.mp N.ker.isCompl_orthogonal.disjoint _ hk x.property
  have ht (x) : T (N.kerᗮ.orthogonalProjectionOnto x) = N.rangeRestrict x :=
    Subtype.ext (restrict_projection N x)
  have hs : Function.Surjective T := by
    rintro ⟨_, x, rfl⟩
    exact ⟨_, ht x⟩
  let e := LinearEquiv.ofBijective T ⟨hi, hs⟩
  let j := isometryOfEquiv e
  let g := e.symm.trans j.toLinearEquiv
  let u := N.range.prodEquivOfIsCompl N.rangeᗮ N.range.isCompl_orthogonal
  let f := u.symm.trans ((g.prodCongr (LinearEquiv.refl ℂ _)).trans u)
  have hfy (y : N.range) : f y.val = (g y).val := by
    change u ((g.prodCongr _) (u.symm y.val)) = _
    rw [show u.symm y.val = (y, 0) from
      Submodule.prodEquivOfIsCompl_symm_apply_left _ _ _ y]
    exact add_zero _
  refine ⟨f, fun x ↦ ?_⟩
  have hu : e.symm (N.rangeRestrict x) = N.kerᗮ.orthogonalProjectionOnto x :=
    e.symm_apply_eq.mpr (ht x).symm
  rw [show f (N x) = _ from hfy (N.rangeRestrict x)]
  change ‖j (e.symm (N.rangeRestrict x))‖ = _
  rw [j.norm_map, hu]
  rfl

variable {L E R γ c : Type*}

omit [FiniteDimensional ℂ H] in
/-- By an invertible output filter the reduced middle map becomes an
isometry on the orthogonal complement of its kernel. -/
theorem exists_distortion_one [Fintype L] (m : (L → V) →ₗ[ℂ] H) :
    ∃ f : H ≃ₗ[ℂ] H, Distortion (f.toLinearMap.comp m) 1 := by
  let e : PiLp 2 (fun _ : L ↦ V) ≃ₗ[ℂ] (L → V) := WithLp.linearEquiv 2 ℂ _
  let N := m.comp e.toLinearMap
  obtain ⟨f, hf⟩ := whiten N
  refine ⟨f, 1, 1, one_pos.le, one_pos.le, one_mul _, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := pow_le_pow_left₀ (norm_nonneg _) (N.kerᗮ.norm_starProjection_apply_le (e.symm x)) 2
    rw [← hf] at h
    conv_rhs at h => rw [PiLp.norm_sq_eq_of_L2]
    rw [one_mul]
    exact h
  · let z := N.kerᗮ.starProjection (e.symm x)
    refine ⟨e z, congrArg f (restrict_projection N (e.symm x)), ?_⟩
    have h : ‖f (m x)‖ ^ 2 = ‖z‖ ^ 2 := congrArg (· ^ 2) (hf (e.symm x))
    rw [PiLp.norm_sq_eq_of_L2] at h
    rw [one_mul]
    exact h.ge

variable {M : (L → E → R → ℂ) →ₗ[ℂ] H}

/-- A compatible semisimple algebra supplies a single invertible filter
for all attachments at once. -/
theorem Reduction.exact_of_sectors [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (D : Reduction M V)
    {S : Subalgebra ℂ (End ℂ V)} (hs : IsSemisimpleRing S)
    (hp : S ≤ pencil D.π) (hk : commutant S ≤ keep D.m.ker) :
    ∃ f : H ≃ₗ[ℂ] H, Probe.Exact (f.toLinearMap.comp M) := by
  obtain ⟨e, he⟩ := compatible_metric S hs
  let g := e.conjAlgEquiv ℂ
  let m := D.m.comp (e.symm.toLinearMap.compLeft L)
  obtain ⟨f, hf⟩ := exists_distortion_one m
  let N := f.toLinearMap.comp M
  let A : Reduction N V :=
    { π := e.toLinearMap.comp D.π
      m := f.toLinearMap.comp m
      onto := e.surjective.comp D.onto
      eval x := by
        change f (D.m (e.symm ∘ e ∘ D.π ∘ x)) = f (M x)
        rw [show e.symm ∘ e ∘ D.π ∘ x = D.π ∘ x from
          funext fun _ ↦ e.symm_apply_apply _, D.eval] }
  have hP (a) (ha : a ∈ S) : g a ∈ pencil A.π := by
    obtain ⟨u, hu⟩ := hp ha
    refine ⟨u, fun x ↦ ?_⟩
    change e (a (e.symm (e (D.π x)))) = e (D.π _)
    rw [e.symm_apply_apply, hu]
  have hK (b : End ℂ V) (hb : ∀ a ∈ S, g a * b = b * g a) : b ∈ keep A.m.ker := by
    have hb' : g.symm b ∈ commutant S := by
      intro a ha
      apply g.injective
      rw [map_mul, map_mul, g.apply_symm_apply, hb _ ha]
    have hker (x) : x ∈ A.m.ker ↔ e.symm ∘ x ∈ D.m.ker := by
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      change f (D.m (e.symm ∘ x)) = 0 ↔ _
      exact f.map_eq_zero_iff
    intro x hx
    apply (hker _).mpr
    have hy := hk hb' _ ((hker _).mp hx)
    have hxy : g.symm b ∘ e.symm ∘ x = e.symm ∘ b ∘ x := by
      funext l
      change e.symm (b (e (e.symm (x l)))) = _
      rw [e.apply_symm_apply]
      rfl
    rwa [hxy] at hy
  let C := identityEnd R
  refine ⟨f, sub_eq_zero.mp (norm_le_zero_iff.mp ?_)⟩
  apply HasCorrection.angle N C (identityEnd L) le_rfl zero_lt_one
  apply (A.correction_iff C).mpr
  have hd : Distortion A.m 1 := hf
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  apply hd.residual (t := 1) zero_le_one zero_le_one (by simp)
  obtain ⟨P, hY, hz, hn, hc⟩ := orthogonal_residual (effective A.π C)
  refine ⟨P, fun z j ↦ hK _ (fun a ha ↦ ?_), hY, hz, fun x ↦ by rw [one_mul]; exact hn x⟩
  obtain ⟨b, hb, hadj⟩ := he a ha
  exact hc (g a) (g b) (fun v w ↦ by
    change ⟪e (a (e.symm v)), w⟫_ℂ = ⟪v, e (b (e.symm w))⟫_ℂ
    simpa only [e.apply_symm_apply] using hadj (e.symm v) (e.symm w))
    (fun _ hy ↦ effective_invariant A.π C (hP _ ha) hy)
    (fun _ hy ↦ effective_invariant A.π C (hP _ hb) hy) z j

variable [Finite L] [Finite E] [Finite R]

/-- Uniformity transfers between any two realizations of the same virtual
kernel. The physical dimensions need not agree. -/
theorem uniform_of_same_kernel {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [FiniteDimensional ℂ H'] (N : (L → E → R → ℂ) →ₗ[ℂ] H') (h : M.ker = N.ker)
    (hM : ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform N ε := by
  classical
  let := Fintype.ofFinite L
  let D := canonical M
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.π
    (LinearMap.range_eq_top.mpr D.onto)
  have he (x) : M (s ∘ x) = D.m x := by
    rw [← D.eval]
    exact congrArg D.m (funext fun l ↦ LinearMap.congr_fun hs (x l))
  let A : Reduction N (readRow M).range :=
    { π := D.π
      m := N.comp (s.compLeft L)
      onto := D.onto
      eval x := by
        change N (s ∘ D.π ∘ x) = N x
        rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ← h, LinearMap.mem_ker, map_sub,
          he, D.eval, sub_self] }
  have hk : A.m.ker = D.m.ker := by
    ext1 x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← he]
    change N (s ∘ x) = 0 ↔ _
    rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, h]
  apply A.uniform_of_average
  rw [hk]
  exact (robust_iff M).mp hM

omit [Finite L] [Finite R] in
/-- **One identity probe after filtering** characterizes strict uniformity
over arbitrary exterior pairs before filtering. -/
theorem robust_iff_exact_filter [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔
      ∃ f : H ≃ₗ[ℂ] H, Probe.Exact (f.toLinearMap.comp M) := by
  constructor
  · intro h
    obtain ⟨S, hS, hs, hd⟩ := (robust_iff_sectors M).mp h
    exact (canonical M).exact_of_sectors hs hS hd
  · rintro ⟨f, hf⟩
    have h : (f.toLinearMap.comp M).ker = M.ker := by
      ext1 x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      exact f.map_eq_zero_iff
    refine uniform_of_same_kernel M h ⟨0, le_rfl, zero_lt_one, fun _ _ _ _ C X ↦ ?_⟩
    exact norm_le_zero_iff.mpr (sub_eq_zero.mpr (hf.all_attachments X C).2)

/-- **An exact representative of every robust separator.** A uniform
strict angle is equivalent to zero error after a single invertible
transformation on the original middle physical output. -/
theorem robust_iff_filter :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔
      ∃ f : H ≃ₗ[ℂ] H, Uniform (f.toLinearMap.comp M) 0 := by
  classical
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  constructor
  · intro h
    obtain ⟨f, hf⟩ := robust_iff_exact_filter.mp h
    refine ⟨f, fun _ _ _ _ C X ↦ ?_⟩
    exact norm_le_zero_iff.mpr (sub_eq_zero.mpr (hf.all_attachments X C).2)
  · rintro ⟨f, hf⟩
    have h : (f.toLinearMap.comp M).ker = M.ker := by
      ext1 x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      exact f.map_eq_zero_iff
    exact uniform_of_same_kernel M h ⟨0, le_rfl, zero_lt_one, hf⟩

private lemma deviation (F : H →ₗ[ℂ] H) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hl : ∀ x, a * ‖x‖ ^ 2 ≤ ‖F x‖ ^ 2) (hu : ∀ x, ‖F x‖ ^ 2 ≤ b * ‖x‖ ^ 2)
    (x y : H) :
    ‖⟪x, y⟫_ℂ - ((2 / (a + b) : ℝ) : ℂ) * ⟪F x, F y⟫_ℂ‖ ≤
      ‖x‖ * ((b - a) / (a + b) * ‖y‖) := by
  have hp := add_pos ha (ha.trans_le hab)
  let c : ℂ := ((2 / (a + b) : ℝ) : ℂ)
  let A := LinearMap.toContinuousLinearMap
    (LinearMap.id - c • (LinearMap.adjoint F).comp F)
  have he (u v) : ⟪A u, v⟫_ℂ = ⟪u, v⟫_ℂ - c * ⟪F u, F v⟫_ℂ := by
    change ⟪u - c • LinearMap.adjoint F (F u), v⟫_ℂ = _
    rw [inner_sub_left, inner_smul_left, LinearMap.adjoint_inner_left]
    rw [show starRingEnd ℂ c = c from Complex.conj_ofReal _]
  have hn : ‖A‖ ≤ (b - a) / (a + b) := by
    refine ContinuousLinearMap.opNorm_le_of_re_inner_le
      (div_nonneg (sub_nonneg.mpr hab) hp.le) fun u v h1 h2 ↦ ?_
    have h3 := hl (u + v)
    have h4 := hu (u - v)
    rw [map_add, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), h1, h2] at h3
    rw [map_sub, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), h1, h2] at h4
    rw [he, map_sub, show RCLike.re (c * ⟪F u, F v⟫_ℂ) =
      (2 / (a + b)) * RCLike.re ⟪F u, F v⟫_ℂ from RCLike.re_ofReal_mul _ _,
      sub_le_iff_le_add, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hp]
    linarith only [h3, h4]
  rw [← show ⟪A x, y⟫_ℂ = _ from he x y]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (norm_nonneg _)).trans_eq
        (by ring))

section Quantitative

omit [Finite L] [Finite E] [Finite R]
variable [Fintype L] [Fintype E] [Fintype R]

/-- An exact filter of squared singular values in `[a,b]` gives a
one-boundary factorization with relative error `(b-a)/(b+a)`. -/
theorem factorization_of_exact [DecidableEq L] [DecidableEq R] {f : H ≃ₗ[ℂ] H}
    (hf : Probe.Exact (f.toLinearMap.comp M))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : ∀ x, a * ‖x‖ ^ 2 ≤ ‖f x‖ ^ 2)
    (hu : ∀ x, ‖f x‖ ^ 2 ≤ b * ‖x‖ ^ 2) :
    HasFactorization M ((b - a) / (a + b)) := by
  obtain ⟨S, T, B, h⟩ := Probe.exact_iff_factorization.mp hf
  let c : ℂ := ((2 / (a + b) : ℝ) : ℂ)
  refine ⟨c • S, T, B, fun x y ↦ ?_, ?_⟩
  · have hx := h.bound x y
    rw [zero_mul, mul_zero, norm_le_zero_iff, sub_eq_zero] at hx
    have hw : ∀ l, onLeft (c • S) x l = c • onLeft S x l := fun _ ↦ rfl
    simp only [hw, map_smul, inner_smul_left, ← Finset.mul_sum, ← hx]
    rw [show starRingEnd ℂ c = c from Complex.conj_ofReal _]
    exact deviation f.toLinearMap ha hab hl hu _ _
  · rcases h.support with he | hs
    · exact .inl he
    · exact .inr fun z hz ↦ hs z fun u ↦ by rw [LinearMap.comp_apply, hz, map_zero]

/-- **Converse to the one-boundary sufficient condition at strict error.**
Existence of some relative error below one is both necessary and sufficient
for a uniform strict angle over arbitrary attachments. -/
theorem robust_iff_factorization :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔
      ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ HasFactorization M ε := by
  classical
  constructor
  · intro h
    obtain ⟨f, hf⟩ := robust_iff_exact_filter.mp h
    let G := f.symm.toLinearMap.toContinuousLinearMap
    let F := f.toLinearMap.toContinuousLinearMap
    let a := (1 + ‖G‖ ^ 2)⁻¹
    let b := 1 + ‖F‖ ^ 2
    have ha : 0 < a := by unfold a; positivity
    have hb : 1 ≤ b := le_add_of_nonneg_right (sq_nonneg _)
    have hab : a ≤ b := (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (sq_nonneg _))).trans hb
    have hp := add_pos ha (ha.trans_le hab)
    refine ⟨_, div_nonneg (sub_nonneg.mpr hab) hp.le, (div_lt_iff₀ hp).mpr ?_,
      factorization_of_exact hf ha hab (fun x ↦ ?_) (fun x ↦ ?_)⟩
    · linarith only [ha]
    · have hg : ‖x‖ ≤ ‖G‖ * ‖f x‖ := (congrArg norm (f.symm_apply_apply x)).symm.le.trans
        (G.le_opNorm (f x))
      dsimp only [a]
      rw [inv_mul_le_iff₀ (by positivity : 0 < 1 + ‖G‖ ^ 2)]
      refine (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
    · have hu := pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm x) 2
      rw [mul_pow] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
  · rintro ⟨ε, hε, he, ⟨S, T, B, hf⟩⟩
    exact ⟨ε, hε, he, fun _ _ _ _ C X ↦ (hf.overlap hε he X C).2⟩

end Quantitative

end TNLean.PEPS.Overlap.Robust
