/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.NormBound
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.RegularFamily
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TraceDecay
public import Mathlib.Analysis.Complex.Circle

/-!
# Matrix product operator symmetries whose fusion involves lattice translations

A noninvertible symmetry on a chain may close only up to lattice translations, as for the
Kramers–Wannier duality `D² = T (1 + η)`. The operators `O_a` of finitely many admissible tensors
satisfy
`O_a O_b = ∑_c ∑_j T^{s_{ab}^c(j)} O_c`, with `N_{ab}^c` translations for each channel `c`, and
`O_a† = T^{r_a} O_{a*}`.

The traces of the operators determine the fusion coefficients: `d ^ (-L) tr (T^k O_a)` tends to one
for `(a, k) = (e, 0)` and to zero otherwise. For every complex phase `ζ` the numbers
`∑_j ζ^{s_{ab}^c(j)}` are therefore the structure constants of an associative algebra with trace and
adjoint, whose left multiplication matrices form a regular family.

## Main definitions

* `MPOTensor.IsMPOFusionUpToTranslation`.
* `MPOTensor.phaseMatrix`.

## Main results

* `MPOTensor.IsMPOFusionUpToTranslation.tendsto_trace_div`.
* `MPOTensor.IsMPOFusionUpToTranslation.tendsto_trace_conjTranspose_mul_div`: orthogonality of the
  operators `T^k O_c`.
* `MPOTensor.IsMPOFusionUpToTranslation.sum_eq_of_forall_mpo_sum_eq`: independence.
* `MPOTensor.IsMPOFusionUpToTranslation.isRegularFamily_phaseMatrix`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology

open scoped Matrix ComplexConjugate

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A matrix product operator symmetry with fusion up to lattice translations.** The operators
`O_a` of finitely many admissible tensors with on-site dimension `d` satisfy
`O_a O_b = ∑_c ∑_{j < N_{ab}^c} T^{s_{ab}^c(j)} O_c` and `O_a† = T^{r_a} O_{a*}` at every positive
length, where `N` is a fusion ring with unit `e`, and `O_e = 1`. No translate of `O_a` with `a ≠ e`
is a family of scalars `ω ^ L`. -/
structure IsMPOFusionUpToTranslation {d : ℕ} {χ : ι → ℕ} (O : ∀ a, MPOTensor d (χ a))
    (N : ι → ι → ι → ℕ) (e : ι) (dual : ι → ι) (s : ∀ a b c, Fin (N a b c) → ℤ) (r : ι → ℤ) :
    Prop where
  /-- the multiplicities form a fusion ring -/
  isFusionRing : IsFusionRing N e dual
  /-- every tensor is admissible -/
  isAdmissible : ∀ a, (O a).IsAdmissible
  /-- `O_e = 1` -/
  mpo_unit : ∀ L, 0 < L → mpo (O e) L = 1
  /-- fusion up to translations -/
  mpo_mul_mpo : ∀ a b L, 0 < L → mpo (O a) L * mpo (O b) L =
    ∑ c, ∑ j, translation d L (s a b c j) * mpo (O c) L
  /-- adjoints up to translations -/
  conjTranspose_mpo : ∀ a L, 0 < L → (mpo (O a) L)ᴴ = translation d L (r a) * mpo (O (dual a)) L
  /-- only the unit label is a translation up to a phase -/
  eq_unit_of_scalar : ∀ a (k : ℤ) (ω : ℂ),
    (∀ L, 0 < L → translation d L k * mpo (O a) L = ω ^ L • 1) → a = e

/-- The matrix of left multiplication by `a` when translations act as the phase `ζ`: its entry
`(c, b)` is `∑_j ζ^{s_{ab}^c(j)}`. -/
noncomputable def phaseMatrix {N : ι → ι → ι → ℕ} (s : ∀ a b c, Fin (N a b c) → ℤ) (ζ : Circle)
    (a : ι) : Matrix ι ι ℂ :=
  Matrix.of fun c b => ∑ j, ((ζ ^ s a b c j : Circle) : ℂ)

/-- A translation of a nonempty chain by `k ≠ 0` sites is not a family of scalars. -/
theorem eq_zero_of_forall_translation_eq_smul_one {d : ℕ} (hd : 1 < d) {k : ℤ} {ω : ℂ}
    (h : ∀ L, 0 < L → translation d L k = ω ^ L • 1) : k = 0 := by
  -- a configuration that is one at a single site is not invariant under a translation
  have key : ∀ (m : ℕ) (ω : ℂ), (∀ L, 0 < L → translation d L m = ω ^ L • 1) → m = 0 := by
    intro m ω h
    by_contra hm
    let σ : Fin (m + 1) → Fin d := fun i => if i = 0 then ⟨1, hd⟩ else ⟨0, by lia⟩
    have hne : σ ≠ σ ∘ (finRotate (m + 1))^[m] := fun h0 => by
      have h1 := congrFun h0 0
      have h2 : (finRotate (m + 1))^[m] 0 ≠ 0 := fun h3 => by
        have := finRotate_iterate_val m (0 : Fin (m + 1))
        rw [h3] at this
        simp [Nat.mod_eq_of_lt (Nat.lt_succ_self m), Ne.symm hm] at this
      simp [σ, h2] at h1
    have h1 := translation_natCast_mul_apply m
      (1 : Matrix (Fin (m + 1) → Fin d) (Fin (m + 1) → Fin d) ℂ) σ (σ ∘ (finRotate (m + 1))^[m])
    rw [Matrix.mul_one, h _ m.succ_pos, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero] at h1
    exact zero_ne_one h1
  rcases Int.natAbs_eq k with hk | hk
  · exact Int.natAbs_eq_zero.1 (key _ ω fun L hL => by rw [← hk, h L hL])
  · refine Int.natAbs_eq_zero.1 (key _ (star ω) fun L hL => ?_)
    rw [← neg_neg (k.natAbs : ℤ), ← hk, ← conjTranspose_translation, h L hL,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_pow]

private theorem sum_comp_eq_sum_mul_count {J X : Type*} [Fintype J] [DecidableEq X] (x : J → X)
    (f : X → ℂ) {S : Finset X} (hS : ∀ j, x j ∈ S) :
    ∑ j, f (x j) = ∑ y ∈ S, f y * ∑ j, if x j = y then (1 : ℂ) else 0 := by
  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq, ite_eq_left (hS j)]

/-- Two finite families in which every value occurs equally often have equal sums of every
function. -/
theorem sum_comp_eq_of_forall_count_eq {J J' X : Type*} [Fintype J] [Fintype J'] [DecidableEq X]
    {x : J → X} {x' : J' → X}
    (h : ∀ y, ∑ j, (if x j = y then (1 : ℂ) else 0) = ∑ j, if x' j = y then 1 else 0)
    (f : X → ℂ) : ∑ j, f (x j) = ∑ j, f (x' j) := by
  rw [sum_comp_eq_sum_mul_count x f (S := Finset.univ.image x ∪ Finset.univ.image x') (by simp),
    sum_comp_eq_sum_mul_count x' f (S := Finset.univ.image x ∪ Finset.univ.image x') (by simp)]
  exact Finset.sum_congr rfl fun y _ => by rw [h y]

namespace IsMPOFusionUpToTranslation

variable {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)} {N : ι → ι → ι → ℕ} {e : ι}
  {dual : ι → ι} {s : ∀ a b c, Fin (N a b c) → ℤ} {r : ι → ℤ}

open scoped Matrix.Norms.L2Operator in
/-- The squared entries of the symmetry operator of the label `a` on a chain of length `L` sum to at
most `d_a² d ^ L`. -/
theorem sum_norm_sq_mpo_le (h : IsMPOFusionUpToTranslation O N e dual s r) (a : ι) {L : ℕ}
    (hL : 0 < L) :
    ∑ σ, ∑ τ, ‖mpo (O a) L σ τ‖ ^ 2 ≤ perronFrobeniusDim N a ^ 2 * (d : ℝ) ^ L := by
  have hT : ∀ (k : ℤ) (M : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ),
      ‖translation d L k * M‖ ≤ ‖M‖ := fun k M => by
    have h1 : ‖translation d L k * M‖ * ‖translation d L k * M‖ = ‖M‖ * ‖M‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ M, conjTranspose_translation, translation_neg_mul_self,
        Matrix.one_mul, Matrix.l2_opNorm_conjTranspose_mul_self]
    exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h1 |>.le
  have h2 := sum_norm_sq_apply_le (h.isFusionRing.le_perronFrobeniusDim_of_sq_le
    (t := fun a => ‖mpo (O a) L‖) (fun _ => norm_nonneg _) (fun a => ?_) a)
  · simpa using h2
  · rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, h.conjTranspose_mpo a L hL,
      Matrix.mul_assoc, h.mpo_mul_mpo _ _ L hL]
    refine (hT _ _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hT _ _).trans (le_of_eq ?_))
    simp

/-- **Limits of the traces.** `d ^ (-L) tr (T^k O_a)` tends to one if `a = e` and `k = 0`, and to
zero otherwise. -/
theorem tendsto_trace_div (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d) (a : ι)
    (k : ℤ) :
    Tendsto (fun L : ℕ => (translation d L k * mpo (O a) L).trace / (d : ℂ) ^ L) atTop
      (𝓝 (if a = e ∧ k = 0 then 1 else 0)) := by
  have : NeZero d := ⟨by lia⟩
  split_ifs with hak
  · obtain ⟨rfl, rfl⟩ := hak
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
    beta_reduce
    rw [translation_zero, Matrix.one_mul, h.mpo_unit L hL, Matrix.trace_one]
    simp [NeZero.ne d]
  · refine tendsto_trace_translation_mul_mpo_div (h.isAdmissible a)
      (fun L hL => h.sum_norm_sq_mpo_le a hL) k ?_
    rintro ⟨ω, hω⟩
    have ha := h.eq_unit_of_scalar a k ω hω
    subst ha
    exact hak ⟨rfl, eq_zero_of_forall_translation_eq_smul_one hd (ω := ω) fun L hL => by
      rw [← hω L hL, h.mpo_unit L hL, Matrix.mul_one]⟩

/-- The limit of `d ^ (-L) tr (T^k O_a O_b)` counts the translations `-k` in the unit channel. -/
theorem tendsto_trace_mul_div (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    (a b : ι) (k : ℤ) :
    Tendsto (fun L : ℕ => (translation d L k * (mpo (O a) L * mpo (O b) L)).trace / (d : ℂ) ^ L)
      atTop (𝓝 (∑ j, if k + s a b e j = 0 then 1 else 0)) := by
  have h1 := tendsto_finsetSum Finset.univ fun c _ => tendsto_finsetSum Finset.univ
    fun (j : Fin (N a b c)) _ => h.tendsto_trace_div hd c (k + s a b c j)
  rw [Finset.sum_eq_single e (fun c _ hc => by simp [hc]) (by simp)] at h1
  simp only [true_and] at h1
  refine h1.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
  simp only [h.mpo_mul_mpo a b L hL, Finset.mul_sum, ← Matrix.mul_assoc, ← translation_add,
    Matrix.trace_sum, Finset.sum_div]

/-- **Orthogonality of the operators `T^k O_c`**: `d ^ (-L) tr ((T^k O_c)† T^{k'} O_{c'})` tends to
one if `(c, k) = (c', k')` and to zero otherwise. -/
theorem tendsto_trace_conjTranspose_mul_div (h : IsMPOFusionUpToTranslation O N e dual s r)
    (hd : 1 < d) (c c' : ι) (k k' : ℤ) :
    Tendsto (fun L : ℕ => ((translation d L k * mpo (O c) L)ᴴ *
      (translation d L k' * mpo (O c') L)).trace / (d : ℂ) ^ L) atTop
      (𝓝 (if c = c' ∧ k = k' then 1 else 0)) := by
  -- one trace in terms of `O_{c*} O_{c'}`
  have key : ∀ c' m, Tendsto (fun L : ℕ => (translation d L m *
      ((mpo (O c) L)ᴴ * mpo (O c') L)).trace / (d : ℂ) ^ L) atTop
      (𝓝 (∑ j, if m + r c + s (dual c) c' e j = 0 then 1 else 0)) := fun c' m => by
    refine (h.tendsto_trace_mul_div hd (dual c) c' (m + r c)).congr'
      ((eventually_gt_atTop 0).mono fun L hL => ?_)
    beta_reduce
    rw [h.conjTranspose_mpo c L hL, translation_add, Matrix.mul_assoc, Matrix.mul_assoc]
  have hrew : ∀ L, ((translation d L k * mpo (O c) L)ᴴ *
      (translation d L k' * mpo (O c') L)).trace = (translation d L (k' - k) *
        ((mpo (O c) L)ᴴ * mpo (O c') L)).trace := fun L => by
    rw [Matrix.conjTranspose_mul, conjTranspose_translation, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (mpo (O c') L), ← translation_add, translation_mul_mpo_comm,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm, neg_add_eq_sub]
  simp only [hrew]
  have hNe : N (dual c) c' e = if c = c' then 1 else 0 := by
    rw [h.isFusionRing.apply_unit, h.isFusionRing.dual_dual]
    simp only [eq_comm]
  by_cases hcc : c = c'
  swap
  · rw [ite_eq_right (fun h => hcc h.1)]
    refine (key c' (k' - k)).trans (le_of_eq ?_)
    rw [ite_eq_right hcc] at hNe
    have : IsEmpty (Fin (N (dual c) c' e)) := by rw [hNe]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  subst hcc
  rw [ite_eq_left rfl] at hNe
  -- the single unit channel of `O_c† O_c` carries no translation
  have hone : ∀ f : Fin (N (dual c) c e) → ℂ, ∑ j, f j = f ⟨0, by lia⟩ := fun f =>
    Fintype.sum_eq_single _ fun j hj => absurd (Fin.ext (by lia)) hj
  set m₀ := r c + s (dual c) c e ⟨0, by lia⟩
  have key' : ∀ m, Tendsto (fun L : ℕ => (translation d L m *
      ((mpo (O c) L)ᴴ * mpo (O c) L)).trace / (d : ℂ) ^ L) atTop
      (𝓝 (if m + m₀ = 0 then 1 else 0)) := fun m => by
    have := key c m
    rwa [hone, add_assoc] at this
  have hm₀ : m₀ = 0 := by
    by_contra hne
    have h0 := (key' 0).norm
    have h1 := (key' (-m₀)).norm
    rw [zero_add, ite_eq_right hne, norm_zero] at h0
    rw [neg_add_cancel, ite_eq_left rfl, norm_one] at h1
    refine absurd (le_of_tendsto_of_tendsto' h1 h0 fun L => ?_) (by norm_num)
    rw [norm_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    rw [translation_zero, Matrix.one_mul]
    exact norm_trace_translation_mul_conjTranspose_mul_self_le _ _
  have := key' (k' - k)
  simp only [hm₀, add_zero, sub_eq_zero, eq_comm (a := k')] at this
  simpa using this

/-- The limit of `d ^ (-L) tr ((T^k O_c)† X)` for a sum `X` of the operators `T^{k'} O_{c'}` is
the multiplicity of `(c, k)` in `X`. -/
theorem tendsto_trace_conjTranspose_mul_sum_div (h : IsMPOFusionUpToTranslation O N e dual s r)
    (hd : 1 < d) {J : Type*} [Fintype J] (x : J → ι × ℤ) (y : ι × ℤ) :
    Tendsto (fun L : ℕ => ((translation d L y.2 * mpo (O y.1) L)ᴴ *
      ∑ j, translation d L (x j).2 * mpo (O (x j).1) L).trace / (d : ℂ) ^ L) atTop
      (𝓝 (∑ j, if x j = y then 1 else 0)) := by
  simp only [Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
  refine tendsto_finsetSum _ fun j _ => ?_
  simpa only [Prod.ext_iff, eq_comm] using
    h.tendsto_trace_conjTranspose_mul_div hd y.1 (x j).1 y.2 (x j).2

/-- **Independence.** If two finite sums of the operators `T^k O_c` agree at every positive length,
the two families of labels `(c, k)` agree with multiplicity. -/
theorem sum_eq_of_forall_mpo_sum_eq (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    {J J' : Type*} [Fintype J] [Fintype J'] {x : J → ι × ℤ} {x' : J' → ι × ℤ}
    (hx : ∀ L, 0 < L → ∑ j, translation d L (x j).2 * mpo (O (x j).1) L =
      ∑ j, translation d L (x' j).2 * mpo (O (x' j).1) L) (f : ι × ℤ → ℂ) :
    ∑ j, f (x j) = ∑ j, f (x' j) :=
  sum_comp_eq_of_forall_count_eq (fun y =>
    tendsto_nhds_unique (h.tendsto_trace_conjTranspose_mul_sum_div hd x y)
      ((h.tendsto_trace_conjTranspose_mul_sum_div hd x' y).congr'
        ((eventually_gt_atTop 0).mono fun L hL => by beta_reduce; rw [hx L hL]))) f

/-- **The fusion algebra at a phase.** When translations act as a complex phase `ζ`, the matrices
of left multiplication form a regular family. -/
theorem isRegularFamily_phaseMatrix (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    (ζ : Circle) :
    IsRegularFamily (phaseMatrix s ζ) e dual fun a => ((ζ ^ r a : Circle) : ℂ) := by
  let f : ι → ι × ℤ → ℂ := fun c x => if x.1 = c then ((ζ ^ x.2 : Circle) : ℂ) else 0
  have hentry : ∀ a b c, phaseMatrix s ζ a c b =
      ∑ j : Σ c, Fin (N a b c), f c (j.1, s a b j.1 j.2) := fun a b c => by
    simp only [phaseMatrix, Matrix.of_apply, Fintype.sum_sigma, f]
    rw [Finset.sum_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp
  have hshift : ∀ a b c (k : ℤ), ∑ c', ∑ j, f c (c', k + s a b c' j) =
      ((ζ ^ k : Circle) : ℂ) * phaseMatrix s ζ a c b := fun a b c k => by
    rw [Finset.sum_eq_single c (fun c' _ hc => by simp [f, hc]) (by simp)]
    simp only [f, ite_true, phaseMatrix, Matrix.of_apply, Finset.mul_sum, ← Circle.coe_mul,
      ← zpow_add]
  refine ⟨fun a c => ?_, ?_, fun a b => ?_, fun a => ?_, fun a b => ?_⟩
  · rw [hentry, h.sum_eq_of_forall_mpo_sum_eq hd (J' := Unit) (x' := fun _ => (a, 0))
      (fun L hL => ?_)]
    · simp [f, eq_comm]
    · rw [Fintype.sum_sigma, ← h.mpo_mul_mpo a e L hL, h.mpo_unit L hL]
      simp
  · ext c b
    rw [hentry, h.sum_eq_of_forall_mpo_sum_eq hd (J' := Unit) (x' := fun _ => (b, 0))
      (fun L hL => ?_)]
    · simp [f, Matrix.one_apply, eq_comm]
    · rw [Fintype.sum_sigma, ← h.mpo_mul_mpo e b L hL, h.mpo_unit L hL]
      simp
  · ext c g
    have hx := h.sum_eq_of_forall_mpo_sum_eq hd
      (J := Σ x, Fin (N a b x) × Σ c, Fin (N x g c))
      (x := fun j => (j.2.2.1, s a b j.1 j.2.1 + s j.1 g j.2.2.1 j.2.2.2))
      (J' := Σ x, Fin (N b g x) × Σ c, Fin (N a x c))
      (x' := fun j => (j.2.2.1, s b g j.1 j.2.1 + s a j.1 j.2.2.1 j.2.2.2))
      (fun L hL => ?_) (f c)
    · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, hshift] at hx
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [← Finset.sum_mul] at hx
      refine Eq.trans ?_ hx.symm
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    · have hL1 := congrArg (· * mpo (O g) L) (h.mpo_mul_mpo a b L hL)
      have hL2 := congrArg (mpo (O a) L * ·) (h.mpo_mul_mpo b g L hL)
      beta_reduce at hL1 hL2
      rw [Matrix.mul_assoc] at hL1
      conv_rhs at hL1 =>
        simp only [Finset.sum_mul, Matrix.mul_assoc, h.mpo_mul_mpo _ g L hL, Finset.mul_sum]
      conv_rhs at hL2 =>
        simp only [Finset.mul_sum, ← Matrix.mul_assoc, ← translation_mul_mpo_comm]
        simp only [Matrix.mul_assoc, h.mpo_mul_mpo a _ L hL, Finset.mul_sum]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, translation_add, Matrix.mul_assoc]
      exact hL1.symm.trans hL2
  · ext c b
    have hcount := sum_comp_eq_of_forall_count_eq (x := s a c b)
      (x' := fun j => -(r a + s (dual a) b c j)) (fun k => ?_) fun k => ((ζ ^ (-k) : Circle) : ℂ)
    · simp only [Matrix.conjTranspose_apply, phaseMatrix, Matrix.of_apply, star_sum,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Complex.star_def,
        ← Circle.coe_inv_eq_conj, ← zpow_neg, ← Circle.coe_mul, ← zpow_add]
      simpa only [neg_neg] using hcount
    · -- the coefficient of `T^k O_b` in `O_a O_c` and that of `O_c` in `T^k O_a† O_b`
      have h1 := h.tendsto_trace_conjTranspose_mul_sum_div hd
        (fun j : Σ x, Fin (N a c x) => (j.1, s a c j.1 j.2)) (b, k)
      have h2 := h.tendsto_trace_conjTranspose_mul_sum_div hd
        (fun j : Σ x, Fin (N (dual a) b x) => (j.1, k + r a + s (dual a) b j.1 j.2)) (c, 0)
      have h3 := tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp h1)
        (h2.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_))
      · simp only [Fintype.sum_sigma, Prod.mk.injEq] at h3
        rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp),
          Finset.sum_eq_single c (fun x _ hx => by simp [hx]) (by simp)] at h3
        simp only [true_and, map_sum, apply_ite conj, map_one, map_zero] at h3
        rw [h3]
        exact Finset.sum_congr rfl fun j _ => if_congr (by constructor <;> intro <;> lia) rfl rfl
      · have hac : ∑ j : Σ x, Fin (N a c x), translation d L (s a c j.1 j.2) * mpo (O j.1) L =
            mpo (O a) L * mpo (O c) L := by
          rw [Fintype.sum_sigma, h.mpo_mul_mpo a c L hL]
        have hab : ∑ j : Σ x, Fin (N (dual a) b x),
            translation d L (k + r a + s (dual a) b j.1 j.2) * mpo (O j.1) L =
              translation d L k * (mpo (O a) L)ᴴ * mpo (O b) L := by
          rw [Fintype.sum_sigma, h.conjTranspose_mpo a L hL, ← Matrix.mul_assoc,
            ← translation_add, Matrix.mul_assoc, h.mpo_mul_mpo _ b L hL]
          simp only [Finset.mul_sum, translation_add, Matrix.mul_assoc]
        rw [Function.comp_apply, hac, hab, translation_zero, Matrix.one_mul, map_div₀, map_pow,
          Complex.conj_natCast, ← Complex.star_def, ← Matrix.trace_conjTranspose]
        congr 2
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [h.conjTranspose_mpo a L hL, ← Matrix.mul_assoc (translation d L k),
          translation_mul_comm k]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (translation d L k), translation_mul_mpo_comm, Matrix.mul_assoc]
  · have hcount := sum_comp_eq_of_forall_count_eq (x := s a b e) (x' := s b a e) (fun k => ?_)
      fun k => ((ζ ^ k : Circle) : ℂ)
    · exact hcount
    · have h1 := h.tendsto_trace_mul_div hd a b (-k)
      have h2 := h.tendsto_trace_mul_div hd b a (-k)
      simp only [neg_add_eq_zero, eq_comm (a := k)] at h1 h2
      refine tendsto_nhds_unique h1 (h2.congr fun L => ?_)
      rw [← Matrix.mul_assoc, translation_mul_mpo_comm, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc]

end IsMPOFusionUpToTranslation

end MPOTensor
