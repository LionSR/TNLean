/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryRobust
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Positivity

/-!
# A single family witnessing failure of robust PEPS gluing

Take the graph on the right. On the left take quotient coordinates of
a fixed basis after rescaling the complement of the physical kernel.
The two scales turn a single angle bound into approximate linear
constraints on the graph. In adapted bases this is one pair of fixed
exterior tensors with just diagonal monomial weights, of degrees at
most four on the left and two on the right.
-/

@[expose] public section

noncomputable section

open Finset Module Filter Topology

namespace TNLean.PEPS.Overlap.Robust

section Stack

variable {U H ι : Type*} [AddCommGroup U] [Module ℂ U] [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Preserve the kernel directions and shrink the other inputs quadratically.
Here `K` will be a projection onto the kernel of the physical map. -/
def deform (K : End ℂ U) (s : ℂ) : End ℂ U :=
  s ^ 2 • 1 + (1 - s ^ 2) • K

omit [NormedSpace ℂ H] in
private lemma tendsto_zero_of_sq {z : ℕ → ℝ} {x : ℕ → H}
    (hz : Tendsto z atTop (𝓝 0)) (h : ∀ n, ‖x n‖ ^ 2 ≤ z n) :
    Tendsto x atTop (𝓝 0) := by
  have he := hz.sqrt
  rw [Real.sqrt_zero] at he
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) he)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (h n)

/-- A fixed input basis controls all linear evaluations in the limit.
No topology on the input space is needed. -/
private lemma stack_limit (b : Basis ι ℂ U) (s : ℕ → ℂ) (hs : ∀ n, s n ≠ 0)
    (r z : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hz : Tendsto z atTop (𝓝 0))
    (hb : ∀ n, ‖s n‖ ^ 2 ≤ z n * r n)
    (F : ℕ → U →ₗ[ℂ] H) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ n, r n * ∑ i, ‖F n (b i)‖ ^ 2 ≤ (‖s n‖ ^ 2) ^ 2 * c) (x : U) :
    Tendsto (fun n ↦ (s n)⁻¹ • F n x) atTop (𝓝 0) := by
  have hi (i) : Tendsto (fun n ↦ (s n)⁻¹ • F n (b i)) atTop (𝓝 0) := by
    have ht := hz.mul_const c
    rw [zero_mul] at ht
    refine tendsto_zero_of_sq ht fun n ↦ ?_
    have hp := pow_pos (norm_pos_iff.mpr (hs n)) 2
    rw [norm_smul, norm_inv, mul_pow, inv_pow, inv_mul_le_iff₀ hp]
    apply (mul_le_mul_iff_right₀ (hr n)).mp
    refine (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j ↦ ‖F n (b j)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ i)) (hr n).le).trans ((h n).trans ?_)
    rw [sq (‖s n‖ ^ 2), mul_left_comm (r n) _, ← mul_assoc (r n), mul_comm (r n),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb n) hc) hp.le
  have he := tendsto_finsetSum univ fun i _ ↦ (hi i).const_smul (b.repr x i)
  simp only [smul_zero, sum_const_zero] at he
  refine he.congr' (Eventually.of_forall fun n ↦ ?_)
  simp_rw [smul_comm _ ((s n)⁻¹), ← smul_sum, ← map_smul, ← map_sum, b.sum_repr]
  rw [map_smul]

private lemma deform_eq {K : End ℂ U} {P : U →ₗ[ℂ] H}
    (hk : ∀ x, P (K x) = 0) (x : U) (s : ℂ) :
    P (deform K s x) = s ^ 2 • P x := by
  simp [deform, hk]

/-- The same test controls ordinary entries at one scale, and kernel
violations at its reciprocal. -/
private lemma two_limits (P : U →ₗ[ℂ] H) (K : End ℂ U)
    (hk : ∀ x, P (K x) = 0) (hf : ∀ x, P x = 0 → K x = x)
    (b : Basis ι ℂ U) (s : ℕ → ℂ) (hs : ∀ n, s n ≠ 0)
    (r z : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hz : Tendsto z atTop (𝓝 0))
    (hb : ∀ n, ‖s n‖ ^ 2 ≤ z n * r n) (ht : Tendsto s atTop (𝓝 0))
    (F : ℕ → U →ₗ[ℂ] H)
    (h : ∀ n, r n * ∑ i, ‖F n (deform K (s n) (b i))‖ ^ 2 ≤
        ∑ i, ‖P (deform K (s n) (b i))‖ ^ 2) :
    (∀ x, Tendsto (fun n ↦ s n • F n x) atTop (𝓝 0)) ∧
    (∀ x, P x = 0 → Tendsto (fun n ↦ (s n)⁻¹ • F n x) atTop (𝓝 0)) := by
  have he (x) : Tendsto (fun n ↦ (s n)⁻¹ • F n (deform K (s n) x)) atTop (𝓝 0) := by
    refine stack_limit b s hs r z hr hz hb (fun n ↦ (F n).comp (deform K (s n)))
      (∑ i, ‖P (b i)‖ ^ 2) (sum_nonneg fun _ _ ↦ sq_nonneg _) (fun n ↦ ?_) x
    simpa only [LinearMap.comp_apply, deform_eq hk, norm_smul, norm_pow, mul_pow,
      ← mul_sum] using h n
  have hy (x) (hx : P x = 0) :
      Tendsto (fun n ↦ (s n)⁻¹ • F n x) atTop (𝓝 0) := by
    refine (he x).congr' (Eventually.of_forall fun n ↦ ?_)
    simp [deform, hf x hx, ← add_smul]
  refine ⟨fun x ↦ ?_, hy⟩
  have hl := (he x).sub ((tendsto_const_nhds (x := (1 : ℂ)) |>.sub (ht.pow 2)).smul
    (hy _ (hk x)))
  rw [smul_zero, sub_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [deform, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    map_add,
    map_smul, smul_add, smul_smul, sq, inv_mul_cancel_left₀ (hs n)]
  rw [mul_comm (1 - _), add_sub_cancel_right]

omit [Fintype ι] in
/-- Obtain the weak constraints on the operators from the physical
evaluations. This also applies when some operators are invisible. -/
private lemma dual_limit [Finite ι] {L W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ H] (P : (L → W) →ₗ[ℂ] H)
    (b : Basis ι ℂ (L → W)) (K : End ℂ (L → W))
    (T : ℕ → End ℂ W)
    (h : ∀ x, Tendsto (fun n ↦ P (T n ∘ K x)) atTop (𝓝 0))
    (f : Dual ℂ (End ℂ W))
    (hf : ∀ S : End ℂ W, (∀ x, P (S ∘ K x) = 0) → f S = 0) :
    Tendsto (fun n ↦ f (T n)) atTop (𝓝 0) := by
  let A : End ℂ W →ₗ[ℂ] ι → H :=
    { toFun S i := P (S ∘ K (b i))
      map_add' S R := funext fun i ↦ P.map_add (S ∘ K (b i)) (R ∘ K (b i))
      map_smul' c S := funext fun i ↦ P.map_smul c (S ∘ K (b i)) }
  obtain ⟨g, hg⟩ := factor_dual A f fun S hS ↦ hf S (by
    have he : P.comp ((S.compLeft L).comp K) = 0 :=
      b.ext fun i ↦ congrFun hS i
    exact fun x ↦ LinearMap.congr_fun he x)
  have ha : Tendsto (fun n ↦ A (T n)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ h (b i)
  have ht := (g.toContinuousLinearMap.continuous.tendsto 0).comp ha
  rw [map_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n ↦ hg _)

end Stack

section Graph

variable {L E R V H ι γ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {M : (L → E → R → ℂ) →ₗ[ℂ] H} (D : Reduction M V)
    [Fintype L] [DecidableEq L] [Fintype γ]

omit [Fintype γ] in
private lemma zero_of_columns [Finite γ] (hn : D.Normalized) {T : End ℂ (γ → V)}
    (ht : ∀ x, columns γ D.m (T ∘ x) = 0) : T = 0 := by
  let := Fintype.ofFinite γ
  ext y j
  have hy : ∑ i, ‖T y i‖ ^ 2 = 0 := by
    rw [← D.energy_rows hn]
    refine sum_eq_zero fun l _ ↦ ?_
    have he : (Pi.single l (T y) : L → γ → V) = T ∘ Pi.single l y := by
      funext i
      by_cases hi : i = l <;> simp [hi]
    rw [he, ← norm_columns, ht, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hy j (mem_univ _)))

private def packedCross {N : Type*} [AddCommGroup N] [Module ℂ N]
    (b : Basis γ ℂ (V × V × N)) : End ℂ (γ → V) →ₗ[ℂ] End ℂ (End ℂ V) where
  toFun T := cross ((pack b).symm.conj T)
  map_add' T S := by
    rw [map_add]
    rfl
  map_smul' z T := by
    rw [map_smul]
    rfl

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ V]
    (σ : V →ₗ[ℂ] E → R → ℂ) (b : Basis γ ℂ (V × V × D.π.ker))
    (K : End ℂ (L → γ → V)) (a : Basis ι ℂ (L → γ → V))

/-- A right tensor representing the graph of the effective row pencil. -/
def Reduction.GraphAt {c : Type*} (s : ℂ) (C : c → R → γ → ℂ) : Prop :=
  ∀ w, pack b w ∈ effective D.π C ↔
    InGraph (pencil D.π) (afterLift D.π σ) (afterLift D.π D.π.ker.subtype) s w

include K a in
omit [Fintype γ] in
private lemma average_of_limits [Finite ι] [Finite γ]
    (hn : D.Normalized) (hσ : ∀ v, D.π (σ v) = v)
    (hf : ∀ x, columns γ D.m x = 0 → K x = x)
    (s : ℕ → ℂ) (hs : ∀ n, s n ≠ 0) (ht : Tendsto s atTop (𝓝 0))
    {k : ℕ → ℕ} (C : ∀ n, Fin (k n) → R → γ → ℂ)
    (hC : ∀ n, D.GraphAt σ b (s n) (C n))
    (T : ℕ → End ℂ (γ → V))
    (hp : ∀ n x, x - T n x ∈ effective D.π (C n))
    (hq : ∀ n x, x ∈ effective D.π (C n) → T n x = 0)
    (h₁ : ∀ x, Tendsto (fun n ↦ s n • columns γ D.m (T n ∘ x)) atTop (𝓝 0))
    (h₂ : ∀ x, columns γ D.m x = 0 →
      Tendsto (fun n ↦ (s n)⁻¹ • columns γ D.m (T n ∘ x)) atTop (𝓝 0))
    (hk : ∀ x, columns γ D.m (K x) = 0) :
    HasAverage (pencil D.π) (keep D.m.ker) := by
  let := Fintype.ofFinite γ
  refine hasAverage_of_graph_limit _ _ (mem_pencil D.π σ hσ) s hs
    (fun n ↦ (pack b).symm.conj (1 - T n)) ?_ ?_ ?_ ?_
  · intro f h
    have hd := dual_limit (columns γ D.m) a K (fun n ↦ (s n)⁻¹ • T n)
      (fun x ↦ (h₂ _ (hk x)).congr' (Eventually.of_forall fun n ↦
        ((columns γ D.m).map_smul _ (T n ∘ K x)).symm))
      (f.comp (packedCross b)) (fun S hS ↦ h _ (hasEntries_cross b
        (D.blocks_of_kernel fun x hx ↦ by simpa only [hf x hx] using hS x)))
    have hz : packedCross b 1 = 0 := by
      ext1 X
      change (((pack b).symm.conj 1) (0, X, 0)).1 = 0
      rw [LinearEquiv.conj_apply_apply, one_apply_eq_self, LinearEquiv.apply_symm_apply]
    have he := hd.neg
    rw [neg_zero] at he
    refine he.congr' (Eventually.of_forall fun n ↦ ?_)
    change -f (packedCross b ((s n)⁻¹ • T n)) = f ((s n)⁻¹ • packedCross b (1 - T n))
    rw [map_smul, map_sub, hz, zero_sub, smul_neg, map_neg]
  · intro n x
    rw [← hC n, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply]
    exact hp n _
  · intro n x hx
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearMap.sub_apply,
      hq n _ ((hC n x).mpr hx), sub_zero, one_apply_eq_self,
      LinearEquiv.symm_apply_apply]
  · intro x f
    let g := f.comp (pack b).symm.toLinearMap
    have hd := dual_limit (columns γ D.m) a 1 (fun n ↦ s n • T n)
      (fun x ↦ (h₁ x).congr' (Eventually.of_forall fun n ↦
        ((columns γ D.m).map_smul _ (T n ∘ x)).symm))
      (g.comp (LinearMap.applyₗ (pack b x))) fun S hS ↦ by
        rw [zero_of_columns D hn (T := S) hS, map_zero]
    have he := (ht.mul_const (g (pack b x))).sub hd
    rw [zero_mul, sub_zero] at he
    refine he.congr' (Eventually.of_forall fun n ↦ ?_)
    change s n * g (pack b x) - g (s n • T n (pack b x)) = _
    rw [map_smul, smul_eq_mul, ← mul_sub, ← map_sub]
    rfl

/-- Left tensor testing the right attachment at scale `s`. Choose a
fixed basis `a` of the input and a projection `K` onto the kernel. -/
def Reduction.witnessLeft {c : Type*} (s : ℂ) (C : c → R → γ → ℂ) :
    Fin (finrank ℂ ((γ → V) ⧸ effective D.π C)) → ι → L → ℂ :=
  let Y := effective D.π C
  leftCoordinates Y fun i ↦ Y.mkQ ∘ (deform K s (a i))

variable [Fintype ι] (hn : D.Normalized) (hσ : ∀ v, D.π (σ v) = v)
    (hk : ∀ x, columns γ D.m (K x) = 0)
    (hf : ∀ x, columns γ D.m x = 0 → K x = x)

include hn hσ hk hf in
/-- **A single sequence detects robustness.** It suffices that along
this sequence, |s|² divided by the squared sine of the angle goes to
zero. The angle need not be bounded away from the obstruction. -/
theorem Reduction.average_of_sequence (s : ℕ → ℂ) (hs : ∀ n, s n ≠ 0)
    {k : ℕ → ℕ} (C : ∀ n, Fin (k n) → R → γ → ℂ)
    (hC : ∀ n, D.GraphAt σ b (s n) (C n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (he : ∀ n, ε n < 1)
    (h : ∀ n, Angle M (C n) (D.witnessLeft K a (s n) (C n)) (ε n))
    (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 0))
    (hb : ∀ n, ‖s n‖ ^ 2 ≤ z n * (1 - ε n ^ 2)) :
    HasAverage (pencil D.π) (keep D.m.ker) := by
  let P := columns γ D.m
  let r (n) := 1 - ε n ^ 2
  have hr (n) : 0 < r n := sub_pos.mpr (pow_lt_one₀ (hε n) (he n) (by decide))
  have ht : Tendsto s atTop (𝓝 0) := by
    refine tendsto_zero_of_sq hz fun n ↦ (hb n).trans ?_
    have hp := pos_of_mul_pos_left
      ((pow_pos (norm_pos_iff.mpr (hs n)) 2).trans_le (hb n)) (hr n).le
    exact mul_le_of_le_one_right hp.le (sub_le_self _ (sq_nonneg _))
  have hP (x) : ‖P (D.project γ ∘ x)‖ ^ 2 = ‖column M γ x‖ ^ 2 := by
    unfold P
    rw [norm_columns, D.energy_eq]
  choose T hp hq hT using fun n ↦
    residual_for_stack M (C n) (D.project γ) (D.project_onto γ) _ (D.project_image (C n))
      P hP (hε n) (he n) (fun i ↦ deform K (s n) (a i)) (h n)
  obtain ⟨h₁, h₂⟩ := two_limits P K hk hf a s hs r z hr hz hb ht
    (fun n ↦ P.comp ((T n).compLeft L)) (fun n ↦ by
      simpa only [Pi.zero_apply, sub_zero] using!
        hT n 0 (fun _ _ ↦ Submodule.zero_mem _))
  exact average_of_limits D σ b K a hn hσ hf s hs ht C hC T hp hq h₁ h₂ hk

include hn hσ hk hf in
/-- **Quadratic failure witness.** If the linear test fails, this
specific left tensor and any right realization of the graph already
have squared defect at least `1 - d * ‖s‖ ^ 2` for a fixed `d`. -/
theorem Reduction.failure (h : ¬HasAverage (pencil D.π) (keep D.m.ker)) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ s : ℂ, s ≠ 0 → ∀ k : ℕ, ∀ C : Fin k → R → γ → ℂ,
      D.GraphAt σ b s C → ∀ ε, Angle M C (D.witnessLeft K a s C) ε →
        1 - d * ‖s‖ ^ 2 ≤ ε ^ 2 := by
  by_contra! ht
  choose s hs k C hC ε ha he using fun n : ℕ ↦ ht (n + 1) (by positivity)
  have hε (n) : 0 ≤ ε n := (norm_nonneg _).trans (ha n)
  have hl (n) : ε n < 1 := by
    have hp : ε n ^ 2 < 1 := (he n).trans_le (sub_le_self _ (by positivity))
    by_contra! hn
    exact hp.not_ge (by simpa using pow_le_pow_left₀ zero_le_one hn 2)
  apply h
  refine D.average_of_sequence σ b K a hn hσ hk hf s hs C hC ε hε hl ha
    (fun n ↦ 1 / (n + 1 : ℝ)) tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ ?_)
  rw [one_div, le_inv_mul_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  exact (lt_sub_comm.mp (he n)).le

include hn hσ hk hf in
/-- **One prescribed pair per scale.** For any sequence of nonzero
scales tending to zero, test the graph and the associated left tensor.
This determines existence of a strict bound over both exteriors. -/
theorem Reduction.witness_iff [Finite E] [Finite R]
    (s : ℕ → ℂ) (hs : ∀ n, s n ≠ 0) (ht : Tendsto s atTop (𝓝 0))
    {k : ℕ → ℕ} (C : ∀ n, Fin (k n) → R → γ → ℂ)
    (hC : ∀ n, D.GraphAt σ b (s n) (C n)) :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ n, Angle M (C n) (D.witnessLeft K a (s n) (C n)) ε) ↔
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε := by
  rw [← D.criterion hn]
  constructor
  · rintro ⟨ε, hε, he, h⟩
    have hr : 0 < 1 - ε ^ 2 := sub_pos.mpr (pow_lt_one₀ hε he (by decide))
    have hz := (ht.norm.pow 2).div_const (1 - ε ^ 2)
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hz
    exact D.average_of_sequence σ b K a hn hσ hk hf s hs C hC (fun _ ↦ ε)
      (fun _ ↦ hε) (fun _ ↦ he) h _ hz (fun n ↦ (div_mul_cancel₀ _ hr.ne').symm.le)
  · intro ha
    obtain ⟨ε, hε, he, h⟩ := D.corrections_of_average ha
    exact ⟨ε, hε, he, fun n ↦ (h _ _ (C n)).angle M (C n) _ hε he⟩

end Graph

section Scaling

variable {L E R V H α γ J c : Type*}

section Coordinates

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
    (Y : Submodule ℂ W) (Z : Submodule ℂ W')
    (u : α → L → W ⧸ Y) (v : α → L → W' ⧸ Z)
    (C : c → R → γ → ℂ)

private lemma coordinates_le (e : (W ⧸ Y) →ₗ[ℂ] (W' ⧸ Z))
    (he : ∀ i l, e (u i l) = v i l) :
    left (E := E) (R := R) (γ := γ) (leftCoordinates Z v) ≤ left (leftCoordinates Y u) ∧
      both (E := E) (leftCoordinates Z v) C ≤ both (leftCoordinates Y u) C := by
  have hm (j) (x : E → R → γ → ℂ) :
      (fun p l ↦ leftCoordinates Z v j p l • x) ∈ left (leftCoordinates Y u) := by
    let f := ((finBasis ℂ (W' ⧸ Z)).coord j).comp e
    simpa only [LinearMap.smulRight_apply, f, LinearMap.comp_apply, he, leftCoordinates]
      using lift_mem_leftCoordinates Y u (f.smulRight x)
  constructor
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, x⟩, rfl⟩
    exact hm j x
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, i, t⟩, rfl⟩
    let x := fun a r q ↦ t a * C i r q
    have hx : x ∈ rightSpace C := Submodule.subset_span ⟨(i, t), rfl⟩
    obtain ⟨S, hs⟩ := (rightSpace (E := E) C).exists_isCompl
    let T := (rightSpace C).projection S hs
    have hg := act_mem_both C _ T (Submodule.projection_apply_mem hs) (hm j x)
    have ht : T x = x := Submodule.projection_apply_left hs ⟨x, hx⟩
    simpa only [Function.comp_def, map_smul, ht] using! hg

private lemma angle_coordinates [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype γ] [Fintype α] (M : (L → E → R → ℂ) →ₗ[ℂ] H)
    (e : (W ⧸ Y) ≃ₗ[ℂ] (W' ⧸ Z)) (he : ∀ i l, e (u i l) = v i l) (ε : ℝ) :
    Angle M C (leftCoordinates Y u) ε ↔ Angle M C (leftCoordinates Z v) ε := by
  obtain ⟨h₁, h₂⟩ := coordinates_le (E := E) Y Z u v C e.toLinearMap he
  obtain ⟨h₃, h₄⟩ := coordinates_le (E := E) Z Y v u C e.symm.toLinearMap
    (fun i l ↦ e.symm_apply_eq.mpr (he i l).symm)
  simp only [Angle, le_antisymm h₃ h₁, le_antisymm h₄ h₂]

end Coordinates

/-- Multiply physical coordinates by powers of the same parameter. -/
def scaleLeft (p : α → ℕ) (s : ℂ) (A : J → α → L → ℂ) :
    J → α → L → ℂ := fun j i l ↦ s ^ p i * A j i l

/-- Multiply right physical coordinates by powers of the parameter. -/
def scaleRight (q : γ → ℕ) (s : ℂ) (C : c → R → γ → ℂ) :
    c → R → γ → ℂ := fun j r i ↦ s ^ q i * C j r i

section Physical

variable [AddCommGroup V] [Module ℂ V]

private def diag (V : Type*) [AddCommGroup V] [Module ℂ V]
    (q : γ → ℕ) (s : ℂ) (hs : s ≠ 0) : (γ → V) ≃ₗ[ℂ] (γ → V) :=
  LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ V _ (pow_ne_zero (q i) hs)

private lemma effective_scaleRight (π : (E → R → ℂ) →ₗ[ℂ] V)
    (q : γ → ℕ) (s : ℂ) (hs : s ≠ 0) (C : c → R → γ → ℂ) :
    (effective π C).map (diag V q s hs).toLinearMap =
      effective π (scaleRight q s C) := by
  simp only [effective, rawRight, rightSpace, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext ⟨j, t⟩ i
  change s ^ q i • π (fun e r ↦ t e * C j r i) =
    π (fun e r ↦ t e * (s ^ q i * C j r i))
  rw [← map_smul]
  exact congrArg π (funext fun e ↦ funext fun r ↦ mul_left_comm _ _ _)

private lemma right_weights {N : Type*} [AddCommGroup N] [Module ℂ N]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ N] :
    ∃ (b : Basis (Fin (finrank ℂ (V × V × N))) ℂ (V × V × N))
      (q : Fin (finrank ℂ (V × V × N)) → ℕ), (∀ i, q i ≤ 2) ∧
      ∀ (s : ℂ) (z : ProbeSpace V (N →ₗ[ℂ] V)) i, s ^ q i • pack b z i =
        pack b (s ^ 2 • z.1, s • z.2.1, z.2.2) i := by
  let a := finBasis ℂ V
  let b := a.prod (a.prod (finBasis ℂ N))
  let e := b.indexEquiv (finBasis ℂ (V × V × N))
  let w : _ → ℕ := Sum.elim (fun _ : Fin (finrank ℂ V) ↦ 2)
    (Sum.elim (fun _ : Fin (finrank ℂ V) ↦ 1) (fun _ : Fin (finrank ℂ N) ↦ 0))
  refine ⟨b.reindex e, w ∘ e.symm, fun i ↦ ?_, fun s z i ↦ ?_⟩
  · rcases h : e.symm i with _ | _ | _ <;> simp [h, w]
  · simp only [pack_apply, Basis.reindex_apply, Function.comp_apply]
    rcases e.symm i with _ | _ | _ <;> simp [b, w]

private lemma graph_scale {U K : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ V] (B : Subalgebra ℂ (End ℂ V))
    (r : U →ₗ[ℂ] End ℂ V) (g : U →ₗ[ℂ] K) (s : ℂ) (hs : s ≠ 0) (z : ProbeSpace V K) :
    InGraph B r g 1 z ↔ InGraph B r g s (s ^ 2 • z.1, s • z.2.1, z.2.2) := by
  simp only [InGraph, one_smul]
  constructor
  · rintro ⟨u, hu, hd, hg⟩
    refine ⟨s • u, ?_, ?_, ?_⟩
    · rw [hu, map_smul, smul_smul, sq]
    · rw [map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ hd
    · rw [map_smul, hg]
  · rintro ⟨u, hu, hd, hg⟩
    refine ⟨s⁻¹ • u, ?_, ?_, ?_⟩
    · rw [map_smul]
      have h := congrArg (fun w ↦ s⁻¹ • w) hu
      rw [sq, mul_smul, inv_smul_smul₀ hs, inv_smul_smul₀ hs] at h
      rw [← h, inv_smul_smul₀ hs]
    · have h := (polar B.toSubmodule).smul_mem s⁻¹ hd
      rwa [map_smul, ← inv_smul_smul₀ hs z.2.1, ← smul_sub]
    · rw [map_smul, hg, inv_smul_smul₀ hs]

private lemma kernel_weights {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] (m : U →ₗ[ℂ] W) :
    ∃ (T : End ℂ U) (a : Basis (Fin (finrank ℂ U)) ℂ U)
      (w : Fin (finrank ℂ U) → ℕ), (∀ i, w i ≤ 2) ∧ (∀ x, m (T x) = 0) ∧
      (∀ x, m x = 0 → T x = x) ∧ ∀ i s, deform T s (a i) = s ^ w i • a i := by
  obtain ⟨S, hs⟩ := m.ker.exists_isCompl
  let T := m.ker.projection S hs
  let P := m.ker.prodEquivOfIsCompl S hs
  let b := ((finBasis ℂ m.ker).prod (finBasis ℂ S)).map P
  let e := b.indexEquiv (finBasis ℂ U)
  let v : _ → ℕ := Sum.elim (fun _ : Fin (finrank ℂ m.ker) ↦ 0)
    (fun _ : Fin (finrank ℂ S) ↦ 2)
  refine ⟨T, b.reindex e, v ∘ e.symm, fun i ↦ ?_,
    fun x ↦ LinearMap.mem_ker.mp (Submodule.projection_apply_mem hs x),
    fun x hx ↦ Submodule.projection_apply_left hs ⟨x, hx⟩, fun i s ↦ ?_⟩
  · rcases h : e.symm i with _ | _ <;> simp [v, h]
  · simp only [Basis.reindex_apply, Function.comp_apply]
    rcases e.symm i with j | j
    · have hb : b (.inl j) = (finBasis ℂ m.ker j).val := by
        unfold b
        rw [Basis.map_apply]
        change (_ : m.ker).val + (_ : S).val = _
        simp
      rw [hb]
      have he : T _ = _ := Submodule.projection_apply_left hs (finBasis ℂ m.ker j)
      simp [deform, he, v, ← add_smul]
    · have hb : b (.inr j) = (finBasis ℂ S j).val := by
        unfold b
        rw [Basis.map_apply]
        change (_ : m.ker).val + (_ : S).val = _
        simp
      rw [hb]
      have he : T _ = _ := Submodule.projection_apply_right hs (finBasis ℂ S j)
      simp [deform, he, v]

end Physical

section Fixed

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {M : (L → E → R → ℂ) →ₗ[ℂ] H} (D : Reduction M V)

private lemma right_scaling [Finite E] [Finite R] (σ : V →ₗ[ℂ] E → R → ℂ)
    (hσ : ∀ v, D.π (σ v) = v) :
    ∃ (b : Basis (Fin D.rightSize) ℂ (V × V × D.π.ker))
      (q : Fin D.rightSize → ℕ) (k : ℕ) (C : Fin k → R → Fin D.rightSize → ℂ),
      (∀ j, q j ≤ 2) ∧ k ≤ finrank ℂ (R → Fin D.rightSize → ℂ) ∧
      ∀ s : ℂ, s ≠ 0 → D.GraphAt σ b s (scaleRight q s C) := by
  unfold Reduction.rightSize
  obtain ⟨b, q, hq, hb⟩ := right_weights (V := V) (N := D.π.ker)
  obtain ⟨k, C, hk, hC⟩ := graph_attachment D.π σ b 1 hσ one_ne_zero
  refine ⟨b, q, k, C, hq, hk, fun s hs x ↦ ?_⟩
  let T := diag V q s hs
  obtain ⟨z, hz⟩ := ((pack b).trans T).surjective (pack b x)
  have hz' : T (pack b z) = pack b x := hz
  have he : (s ^ 2 • z.1, s • z.2.1, z.2.2) = x :=
    (pack b).injective ((funext (hb s z)).symm.trans hz')
  rw [← effective_scaleRight D.π q s hs C, Submodule.mem_map_equiv, ← hz',
    show (diag V q s hs).symm (T (pack b z)) = pack b z from T.symm_apply_apply _,
    hC, ← he]
  exact graph_scale _ _ _ s hs z

private lemma left_weights [Finite L] [Finite γ] (q : γ → ℕ) (hq : ∀ j, q j ≤ 2) :
    ∃ (K : End ℂ (L → γ → V)) (a : Basis (Fin (finrank ℂ (L → γ → V))) ℂ (L → γ → V))
      (p : Fin (finrank ℂ (L → γ → V)) → ℕ), (∀ i, p i ≤ 4) ∧
      (∀ x, columns γ D.m (K x) = 0) ∧ (∀ x, columns γ D.m x = 0 → K x = x) ∧
      ∀ (s : ℂ) i l j, s ^ p i • s ^ q j • a i l j =
        s ^ 2 • deform K s (a i) l j := by
  classical
  let := Fintype.ofFinite γ
  obtain ⟨T, b, w, hw, ht, hf, hb⟩ := kernel_weights D.m
  let τ : (γ → L → V) ≃ₗ[ℂ] (L → γ → V) :=
    { toFun x l i := x i l
      invFun x i l := x l i
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let K := τ.conj (T.compLeft γ)
  let a := (Pi.basis (fun _ : γ ↦ b)).map τ
  let e := a.indexEquiv (finBasis ℂ (L → γ → V))
  let p := fun i ↦ w (e.symm i).2 + (2 - q (e.symm i).1)
  refine ⟨K, a.reindex e, p, fun i ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun s i l j ↦ ?_⟩
  · exact Nat.add_le_add (hw _) (Nat.sub_le _ _)
  · ext j
    exact ht (fun l ↦ x l j)
  · funext l j
    exact congrFun (hf (fun l ↦ x l j) (congrArg (fun z ↦ z j) hx)) l
  · suffices he : ∀ (t : γ) (k : Fin (finrank ℂ (L → V))),
        s ^ (w k + (2 - q t)) • s ^ q j • (Pi.single t (b k) : γ → L → V) j =
        s ^ 2 • deform T s ((Pi.single t (b k) : γ → L → V) j) by
      rw [Basis.reindex_apply, show a = (Pi.basis fun _ : γ ↦ b).map τ from rfl,
        Basis.map_apply, Pi.basis_apply]
      exact congrFun (he (e.symm i).1 (e.symm i).2) l
    intro t k
    by_cases hj : j = t
    · subst j
      rw [Pi.single_eq_same, hb, smul_smul, smul_smul, ← pow_add, ← pow_add,
        Nat.add_assoc, Nat.sub_add_cancel (hq _), Nat.add_comm]
    · rw [Pi.single_eq_of_ne hj, map_zero, smul_zero, smul_zero, smul_zero]

variable [FiniteDimensional ℂ H]

private lemma angle_scale [Fintype α] [Fintype γ]
    (K : End ℂ (L → γ → V)) (a : Basis α ℂ (L → γ → V))
    (p : α → ℕ) (q : γ → ℕ) (s : ℂ) (hs : s ≠ 0)
    (h : ∀ i l j, s ^ p i • s ^ q j • a i l j = s ^ 2 • deform K s (a i) l j)
    (C : c → R → γ → ℂ) (ε : ℝ) :
    let Y := effective D.π C
    let A := leftCoordinates Y (fun i ↦ Y.mkQ ∘ a i)
    let R' := scaleRight q s C
    Angle M R' (scaleLeft p s A) ε ↔ Angle M R' (D.witnessLeft K a s R') ε := by
  intro Y A R'
  let Z := effective D.π R'
  let u := fun i l ↦ s ^ p i • Y.mkQ (a i l)
  have hA : scaleLeft p s A = leftCoordinates Y u := by
    funext j i l
    simp only [scaleLeft, A, leftCoordinates, Function.comp_apply, u, map_smul, smul_eq_mul]
  let e := Submodule.Quotient.equiv Y Z (diag V q s hs)
    (effective_scaleRight D.π q s hs C)
  let g := LinearEquiv.smulOfNeZero ℂ ((γ → V) ⧸ Z) (s ^ 2) (pow_ne_zero _ hs)
  rw [hA]
  refine angle_coordinates Y Z u _ R' M (e.trans g.symm) (fun i l ↦ ?_) ε
  change g.symm (e (s ^ p i • Y.mkQ (a i l))) = Z.mkQ _
  apply g.symm_apply_eq.mpr
  rw [map_smul]
  change s ^ p i • Z.mkQ (diag V q s hs (a i l)) = s ^ 2 • Z.mkQ (deform K s (a i) l)
  rw [← Z.mkQ.map_smul, ← Z.mkQ.map_smul]
  exact congrArg Z.mkQ (funext fun j ↦ h i l j)

/-- The physical size of the left tensor in the fixed-pair test. -/
def Reduction.leftSize := finrank ℂ (L → Fin D.rightSize → V)

omit [FiniteDimensional ℂ H] in
theorem Reduction.leftSize_eq [Fintype L] :
    D.leftSize = Fintype.card L * (D.rightSize * finrank ℂ V) := by
  simp [Reduction.leftSize, finrank_pi_fintype]

/-- **One diagonal orbit detects robustness.** Fix both tensors and
scale only physical labels by monomials of degrees at most four on
the left and two on the right. The same tensors work on every
sequence tending to zero. -/
theorem Reduction.single_scaling [Fintype L] [DecidableEq L] [Finite E] [Finite R]
    (hn : D.Normalized) :
    ∃ (n k : ℕ) (A : Fin n → Fin D.leftSize → L → ℂ) (C : Fin k → R → Fin D.rightSize → ℂ)
      (p : Fin D.leftSize → ℕ) (q : Fin D.rightSize → ℕ),
      n ≤ finrank ℂ (Fin D.rightSize → V) ∧ k ≤ finrank ℂ (R → Fin D.rightSize → ℂ) ∧
      (∀ i, p i ≤ 4) ∧ (∀ j, q j ≤ 2) ∧
      (∀ s : ℕ → ℂ, (∀ m, s m ≠ 0) → Tendsto s atTop (𝓝 0) →
        ((∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ m, Angle M (scaleRight q (s m) C)
          (scaleLeft p (s m) A) ε) ↔ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε)) ∧
      (¬HasAverage (pencil D.π) (keep D.m.ker) →
        ∃ d : ℝ, 0 ≤ d ∧ ∀ s : ℂ, s ≠ 0 → ∀ ε : ℝ,
          Angle M (scaleRight q s C) (scaleLeft p s A) ε → 1 - d * ‖s‖ ^ 2 ≤ ε ^ 2) := by
  unfold Reduction.leftSize
  obtain ⟨σ, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.π
    (LinearMap.range_eq_top.mpr D.onto)
  have hσ (v) : D.π (σ v) = v := LinearMap.congr_fun hs v
  obtain ⟨b, q, k, C, hq, hk, hC⟩ := right_scaling D σ hσ
  obtain ⟨K, a, p, hp, hK, hf, h⟩ := left_weights D q hq
  let Y := effective D.π C
  let A := leftCoordinates Y (fun i ↦ Y.mkQ ∘ a i)
  refine ⟨_, k, A, C, p, q, Y.finrank_quotient_le, hk, hp, hq, fun s hs ht ↦ ?_, fun ha ↦ ?_⟩
  · rw [← D.witness_iff σ b K a hn hσ hK hf s hs ht
      (k := fun _ ↦ k) (fun m ↦ scaleRight q (s m) C) (fun m ↦ hC _ (hs m))]
    exact exists_congr fun ε ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun m ↦ angle_scale D K a p q _ (hs m) (h _) C ε
  · obtain ⟨d, hd, hd'⟩ := D.failure σ b K a hn hσ hK hf ha
    exact ⟨d, hd, fun s hs ε he ↦ hd' s hs k _ (hC s hs) ε
      ((angle_scale D K a p q s hs (h s) C ε).mp he)⟩

end Fixed

end Scaling

end TNLean.PEPS.Overlap.Robust
