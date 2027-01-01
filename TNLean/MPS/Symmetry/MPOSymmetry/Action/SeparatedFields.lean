/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Exchanging the order of two absorbed charges

A localized field has finite-dimensional multiplicities but can act on an
infinite-dimensional Hilbert space. A distant field commutes with every fixed
local observable eventually. In an irreducible representation its weak limit
along an ultrafilter is scalar.

This can be applied to a product of two fields by first contracting one of
them with its adjoint. The finite frame of that field acts by a sum of
conjugations, which fixes scalars. Once translations preserve the field norm
and vacuum matrix elements detect all fields, the contraction is the original
field. Equality of norms then rules out any component in the other channels.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace

namespace MPOTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem limit_on_ball {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (l : Ultrafilter ℕ) {v : ℕ → E} {r : ℝ} (h : ∀ n, ‖v n‖ ≤ r) :
    ∃ z, ‖z‖ ≤ r ∧ Tendsto v l (𝓝 z) := by
  have hmem : Metric.closedBall (0 : E) r ∈ l.map v :=
    show ∀ᶠ n in (l : Filter ℕ), v n ∈ Metric.closedBall (0 : E) r from
      Eventually.of_forall fun n ↦ by simpa using h n
  obtain ⟨z, hz, ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hmem
  exact ⟨z, by simpa using hz, ht⟩

/-- Weak limits of matrix elements on a dense set of trial vectors.
The maps need not respect the kernel of `j` at finite separation.
An asymptotic bound suffices for the limit to descend to the Hilbert space. -/
theorem exists_weak_form {X K : Type*} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (j : X →ₗ[ℂ] H) (hd : DenseRange j) (A B : ℕ → X →ₗ[ℂ] K) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x y, ∃ b : ℕ → ℝ, (∀ n, ‖⟪A n x, B n y⟫_ℂ‖ ≤ b n) ∧
      Tendsto b atTop (𝓝 (C * ‖j x‖ * ‖j y‖))) :
    ∃ T : H →L[ℂ] H, ∀ x y,
      Tendsto (fun n ↦ ⟪A n x, B n y⟫_ℂ) l (𝓝 ⟪T (j x), j y⟫_ℂ) := by
  have hlim (x y : X) : ∃ z : ℂ, ‖z‖ ≤ C * ‖j x‖ * ‖j y‖ ∧
      Tendsto (fun n ↦ ⟪A n x, B n y⟫_ℂ) l (𝓝 z) := by
    obtain ⟨b, hb, ht⟩ := h x y
    obtain ⟨r, hr⟩ := ht.bddAbove_range
    obtain ⟨z, _, hz⟩ := limit_on_ball l (v := fun n ↦ ⟪A n x, B n y⟫_ℂ)
      (r := r) fun n ↦ (hb n).trans (hr ⟨n, rfl⟩)
    exact ⟨z, le_of_tendsto_of_tendsto' hz.norm (ht.mono_left hl) hb, hz⟩
  choose q hq hconv using hlim
  let φ (x : X) : X →ₗ[ℂ] ℂ :=
    { toFun := q x
      map_add' := fun u v ↦ by
        apply tendsto_nhds_unique (hconv x (u + v))
        simpa only [map_add, inner_add_right] using (hconv x u).add (hconv x v)
      map_smul' := fun c u ↦ by
        apply tendsto_nhds_unique (hconv x (c • u))
        simpa only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] using
          (hconv x u).const_mul c }
  let T (x : X) := (toDual ℂ H).symm ((φ x).extendOfNorm j)
  have hT (x y : X) : Tendsto (fun n ↦ ⟪A n x, B n y⟫_ℂ) l (𝓝 ⟪T x, j y⟫_ℂ) := by
    dsimp only [T]
    rw [toDual_symm_apply, LinearMap.extendOfNorm_eq hd ⟨_, hq x⟩]
    exact hconv x y
  have ext (u v : H) (hh : ∀ x : X, ⟪u, j x⟫_ℂ = ⟪v, j x⟫_ℂ) : u = v :=
    ext_inner_right ℂ fun w ↦ hd.induction_on w
      (isClosed_eq (by fun_prop) (by fun_prop)) hh
  let S : X →ₗ[ℂ] H :=
    { toFun := T
      map_add' := fun x y ↦ by
        refine ext _ _ fun v ↦ tendsto_nhds_unique (hT _ v) ?_
        simpa only [map_add, inner_add_left] using (hT x v).add (hT y v)
      map_smul' := fun c x ↦ by
        refine ext _ _ fun v ↦ tendsto_nhds_unique (hT _ v) ?_
        simpa only [map_smul, RingHom.id_apply, inner_smul_left] using
          (hT x v).const_mul (starRingEnd ℂ c) }
  have hS (x : X) : ‖S x‖ ≤ C * ‖j x‖ := by
    change ‖(toDual ℂ H).symm ((φ x).extendOfNorm j)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hd (mul_nonneg hc (norm_nonneg _)) (hq x)
  refine ⟨S.extendOfNorm j, fun x y ↦ ?_⟩
  rw [LinearMap.extendOfNorm_eq hd ⟨C, hS⟩]
  exact hT x y

private theorem weak_limit (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (A : ℕ → H →L[ℂ] H) {C : ℝ} (h : ∀ n, ‖A n‖ ≤ C) :
    ∃ T : H →L[ℂ] H, ∀ u v, Tendsto (fun n ↦ ⟪A n u, v⟫_ℂ) l (𝓝 ⟪T u, v⟫_ℂ) := by
  refine exists_weak_form l hl (LinearMap.id : H →ₗ[ℂ] H)
    (Function.surjective_id.denseRange) (fun n ↦ (A n).toLinearMap) (fun _ ↦ LinearMap.id)
    ((norm_nonneg _).trans (h 0)) fun u v ↦ ⟨_, fun n ↦ ?_, tendsto_const_nhds⟩
  exact (norm_inner_le_norm (A n u) v).trans (mul_le_mul_of_nonneg_right
    (((A n).le_opNorm u).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)))
      (norm_nonneg _))

/-- The weak limit along a free ultrafilter intertwines any two families
of actions that each term intertwines eventually, one observable at a time. -/
theorem exists_weak_intertwiner {τ : Type*}
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (a b : τ → H →L[ℂ] H) (A : ℕ → H →L[ℂ] H) (h : ∃ C, ∀ n, ‖A n‖ ≤ C)
    (hloc : ∀ i, ∀ᶠ n in atTop, b i * A n = A n * a i) :
    ∃ T : H →L[ℂ] H, (∀ i, b i * T = T * a i) ∧
      ∀ u v, Tendsto (fun n ↦ ⟪A n u, v⟫_ℂ) l (𝓝 ⟪T u, v⟫_ℂ) := by
  obtain ⟨_, hC⟩ := h
  obtain ⟨T, ht⟩ := weak_limit l hl A hC
  refine ⟨T, fun i ↦ ?_, ht⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  change ⟪b i (T u), v⟫_ℂ = ⟪T (a i u), v⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right]
  refine tendsto_nhds_unique_of_eventuallyEq (ht _ _) (ht _ _) ?_
  filter_upwards [(hloc i).filter_mono hl] with n hn
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (fun S : H →L[ℂ] H ↦ ⟪S u, v⟫_ℂ) hn

private theorem scalar_limit (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    {O : Set (H →L[ℂ] H)}
    (hirr : ∀ T : H →L[ℂ] H, (∀ b ∈ O, Commute b T) → ∃ c : ℂ, T = c • 1)
    (A : ℕ → H →L[ℂ] H) (h : ∃ C, ∀ n, ‖A n‖ ≤ C)
    (hloc : ∀ b ∈ O, ∀ᶠ n in atTop, Commute b (A n)) :
    ∃ c : ℂ, ∀ u v, Tendsto (fun n ↦ ⟪A n u, v⟫_ℂ) l (𝓝 ⟪c • u, v⟫_ℂ) := by
  obtain ⟨T, hT, ht⟩ := exists_weak_intertwiner l hl (fun b : O ↦ b.val) Subtype.val A h
    fun b ↦ hloc b b.property
  obtain ⟨c, rfl⟩ := hirr T fun b hb ↦ hT ⟨b, hb⟩
  exact ⟨c, ht⟩

variable {ι X F K : Type*} [Fintype ι]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

private theorem frame_limit {l : Filter ℕ} {A : ℕ → H →L[ℂ] H} {c : ℂ} (Ω : H)
    (h : ∀ u v, Tendsto (fun n ↦ ⟪A n u, v⟫_ℂ) l (𝓝 ⟪c • u, v⟫_ℂ))
    (g : ι → H →L[ℂ] H) (hg : ∀ v, ∑ j, g j ((g j).adjoint v) = v) :
    Tendsto (fun n ↦ ⟪∑ j, g j (A n ((g j).adjoint Ω)), Ω⟫_ℂ)
      l (𝓝 ⟪c • Ω, Ω⟫_ℂ) := by
  have hc : ∑ j, g j (c • ((g j).adjoint Ω)) = c • Ω := by
    simp_rw [map_smul]
    rw [← Finset.smul_sum]
    rw [hg]
  rw [← hc, sum_inner]
  simp only [sum_inner]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simpa only [ContinuousLinearMap.adjoint_inner_right] using
    h ((g j).adjoint Ω) ((g j).adjoint Ω)

/-- Field readings of a localized charge in a pure representation. The local
observables have scalar commutant. The readings of a translated field eventually
commute with each fixed observable. On the finite-dimensional space of fields,
translations preserve norms and transport the vacuum coordinates. -/
structure SeparatedFields (X F H : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- A label specifies the localized vector of the charge correspondence. -/
  read : X → F →ₗ[ℂ] (H →L[ℂ] H)
  /-- The vector used to test localized readings. -/
  vacuum : H
  /-- Vacuum coordinates of local readings separate fields. -/
  detects : ∀ f, (∀ x, ⟪read x f vacuum, vacuum⟫_ℂ = 0) → f = 0
  /-- The represented local observables. -/
  observables : Set (H →L[ℂ] H)
  /-- Purity in commutant form. -/
  irreducible : ∀ T : H →L[ℂ] H, (∀ b ∈ observables, Commute b T) → ∃ c : ℂ, T = c • 1
  /-- Translations of a label to one side. -/
  shift : ℕ → X → X
  /-- Translation preserves field norms. -/
  transport : ℕ → F →ₗᵢ[ℂ] F
  /-- Compatibility with the vacuum matrix elements. -/
  covariance : ∀ n x f, ⟪read x (transport n f) vacuum, vacuum⟫_ℂ =
    ⟪read (shift n x) f vacuum, vacuum⟫_ℂ
  /-- Moving a localized vector does not make its readings arbitrarily large. -/
  bounded : ∀ x f, ∃ C, ∀ n, ‖read (shift n x) f‖ ≤ C
  /-- Separated supports commute. -/
  separated : ∀ x f, ∀ b ∈ observables, ∀ᶠ n in atTop, Commute b (read (shift n x) f)

/-- Contracting the exchanged product with the adjoint of a normalized field
gives the original field. Only the separated frame identity is required. -/
theorem SeparatedFields.contract (D : SeparatedFields X F H)
    (g : ι → H →L[ℂ] H) (hg : ∀ v, ∑ j, g j ((g j).adjoint v) = v) {f t : F}
    (h : ∀ x, ∀ᶠ n in atTop, ∀ v,
      D.read (D.shift n x) t v = ∑ j, g j (D.read (D.shift n x) f ((g j).adjoint v))) :
    t = f := by
  let _ := FiniteDimensional.proper ℂ F
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨z, _, hz⟩ := limit_on_ball l (v := fun n ↦ D.transport n (t - f))
    (r := ‖t - f‖) fun n ↦ (D.transport n).norm_map _ |>.le
  have ht : z = 0 := by
    apply D.detects
    intro x
    obtain ⟨c, hc⟩ := scalar_limit l hl D.irreducible
      (fun n ↦ D.read (D.shift n x) f) (D.bounded x f) (D.separated x f)
    have hw : Continuous (fun u : F ↦ ⟪D.read x u D.vacuum, D.vacuum⟫_ℂ) :=
      ((D.read x).continuous_of_finiteDimensional.clm_apply continuous_const).inner
        continuous_const
    have hv := (hw.tendsto z).comp hz
    have hw' := (frame_limit D.vacuum hc g hg).sub (hc D.vacuum D.vacuum)
    rw [sub_self] at hw'
    refine tendsto_nhds_unique_of_eventuallyEq hv hw' ?_
    filter_upwards [(h x).filter_mono hl] with n hn
    rw [Function.comp_apply, D.covariance, map_sub]
    change ⟪D.read (D.shift n x) t D.vacuum - D.read (D.shift n x) f D.vacuum,
      D.vacuum⟫_ℂ = _
    rw [inner_sub_left, hn]
  have hn := hz.norm
  simp only [LinearIsometry.norm_map, ht, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hn))

/-- The two orders of absorption agree. For a fixed normalized second field,
`m` is multiplication on the right, and `t` is the product in the other order
after braiding. The norm and separated frame identity determine even the
components of `t` orthogonal to the range of `m`. -/
theorem SeparatedFields.exchange (D : SeparatedFields X F H)
    (g : ι → H →L[ℂ] H) (hg : ∀ v, ∑ j, g j ((g j).adjoint v) = v)
    (m : F →ₗᵢ[ℂ] K) {f : F} {t : K} (hn : ‖t‖ = ‖f‖)
    (h : ∀ x, ∀ᶠ n in atTop, ∀ v, D.read (D.shift n x) (m.toLinearMap.adjoint t) v =
      ∑ j, g j (D.read (D.shift n x) f ((g j).adjoint v))) :
    t = m f := by
  have he := D.contract g hg h
  have hi : ⟪t, m f⟫_ℂ = ⟪f, f⟫_ℂ := by
    exact (LinearMap.adjoint_inner_left m.toLinearMap f t).symm.trans (by rw [he])
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hzero : ‖t - m f‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hi, hn, m.norm_map, ← norm_sub_sq (𝕜 := ℂ), sub_self,
      norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact sq_eq_zero_iff.mp hzero

end MPOTensor
