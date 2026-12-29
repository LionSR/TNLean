/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryRobust
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# A single family witnessing failure of robust PEPS gluing

Take the graph on the right. On the left take quotient coordinates of
a fixed basis after rescaling the complement of the physical kernel.
The two scales turn a single angle bound into approximate linear
constraints on the graph. The spectator dimensions stay fixed.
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

end TNLean.PEPS.Overlap.Robust
