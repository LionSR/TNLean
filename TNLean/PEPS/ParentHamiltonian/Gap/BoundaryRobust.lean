/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryPencil
public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryOptimizer
public import TNLean.PEPS.ParentHamiltonian.Gap.BoundarySectors
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform gluing of a PEPS separator with both exteriors arbitrary

Remove all rows on which the middle tensor is identically zero. On
the effective row space we obtain two algebras, one from changes of
the exposed bonds and one preserving the remaining kernel. A unital
averaging map between them characterizes the existence of a uniform
angle bound strictly below one. Neither the middle nor either
exterior tensor needs to be injective.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

variable {L E R V H γ c : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The algebra preserving a kernel row by row. -/
def keep (K : Submodule ℂ (L → V)) : Subalgebra ℂ (End ℂ V) where
  carrier := {T | PreservesRows K T}
  mul_mem' {_ _} ha hb x hx := ha _ (hb x hx)
  add_mem' {_ _} ha hb x hx := K.add_mem (ha x hx) (hb x hx)
  algebraMap_mem' z _ hx := K.smul_mem z hx

/-- A presentation of the middle tensor through a row quotient. -/
structure Reduction (M : (L → E → R → ℂ) →ₗ[ℂ] H) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- Virtual row quotient. -/
  π : (E → R → ℂ) →ₗ[ℂ] V
  /-- Reduced middle map. -/
  m : (L → V) →ₗ[ℂ] H
  /-- No extraneous rows in the quotient. -/
  onto : Function.Surjective π
  /-- Removing dead rows does not change amplitudes. -/
  eval : ∀ x, m (π ∘ x) = M x

section Canonical

variable [Fintype L] [DecidableEq L] (M : (L → E → R → ℂ) →ₗ[ℂ] H)

/-- A virtual row read in every left coordinate. -/
def readRow : (E → R → ℂ) →ₗ[ℂ] PiLp 2 (fun _ : L ↦ H) where
  toFun w := WithLp.toLp 2 fun l ↦ M (Pi.single l w)
  map_add' w z := by
    ext l
    exact congrArg M (Pi.single_add l w z) |>.trans (M.map_add _ _)
  map_smul' z w := by
    ext l
    exact congrArg M (Pi.single_smul l z w) |>.trans (M.map_smul _ _)

/-- Quotient by exactly the invisible rows, with the induced Hilbert norm. -/
def canonical : Reduction M (readRow M).range where
  π := (readRow M).rangeRestrict
  m :=
    { toFun x := ∑ l, (x l).val l
      map_add' x y := by
        change ∑ l, ((x l).val l + (y l).val l) = _
        rw [Finset.sum_add_distrib]
      map_smul' z x := by
        change ∑ l, z • (x l).val l = _
        rw [← Finset.smul_sum]
        rfl }
  onto := LinearMap.range_eq_top.mp (readRow M).range_rangeRestrict
  eval x := by
    change ∑ l, M (Pi.single l (x l)) = M x
    rw [← map_sum, univ_sum_single]

/-- In this metric, testing all single rows measures exactly the virtual norm. -/
def Reduction.Normalized {M : (L → E → R → ℂ) →ₗ[ℂ] H} (D : Reduction M V) : Prop :=
  ∀ v, ∑ l : L, ‖D.m (Pi.single l v)‖ ^ 2 = ‖v‖ ^ 2

theorem canonical_normalized : (canonical M).Normalized := by
  intro v
  change ∑ l : L, ‖∑ i : L, ((Pi.single l v : L → (readRow M).range) i).val i‖ ^ 2 = ‖v.val‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_eq_single l]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    rfl
  · simp

end Canonical

section Transport

variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {p : W →ₗ[ℂ] U} (hp : Function.Surjective p) (Y : Submodule ℂ W)

include hp in
/-- A section taking the image of a constraint back into that constraint. -/
lemma adapted_section :
    ∃ s : U →ₗ[ℂ] W, (∀ u, p (s u) = u) ∧ ∀ u ∈ Y.map p, s u ∈ Y := by
  let f := p.comp Y.subtype
  obtain ⟨a, ha⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    f.range_rangeRestrict
  obtain ⟨b, hb⟩ := LinearMap.exists_extend (Y.subtype.comp a)
  obtain ⟨c, hc⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.mpr hp)
  have hpc (x) : p (c x) = x := LinearMap.congr_fun hc x
  refine ⟨b + c.comp (LinearMap.id - p.comp b), fun x ↦ ?_, fun x hx ↦ ?_⟩
  · change p (b x + c (x - p (b x))) = x
    rw [map_add, hpc, add_sub_cancel]
  · have hx' : x ∈ f.range := by
      dsimp only [f]
      rwa [LinearMap.range_comp, Y.range_subtype]
    let u : f.range := ⟨x, hx'⟩
    have hbu : b x = (a u).val := LinearMap.congr_fun hb u
    have hpu : p (b x) = x := (congrArg p hbu).trans
      (congrArg Subtype.val (LinearMap.congr_fun ha u))
    change b x + c (x - p (b x)) ∈ Y
    rw [hpu, sub_self, map_zero, add_zero, hbu]
    exact (a u).property

include hp in
/-- Lift a prescribed residual across a quotient to a projection
fixing the original constraint. -/
lemma lift_residual (T : End ℂ U)
    (ht : ∀ x, x - T x ∈ Y.map p) (hz : ∀ x ∈ Y.map p, T x = 0) :
    ∃ P : End ℂ W, (∀ x, P x ∈ Y) ∧ (∀ x ∈ Y, P x = x) ∧
      ∀ x, p (x - P x) = T (p x) := by
  obtain ⟨s, hs, hy⟩ := adapted_section hp Y
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (LinearMap.id : End ℂ Y)
  let F := Y.subtype.comp q
  let G := (1 : End ℂ W) - F
  let P := F + s.comp ((1 - T).comp (p.comp G))
  have he (x) : P x = F x + s (p (G x) - T (p (G x))) := rfl
  refine ⟨P, fun x ↦ Y.add_mem (q x).property (hy _ (ht _)), fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hf : F x = x := congrArg Subtype.val (LinearMap.congr_fun hq ⟨x, hx⟩)
    rw [he, show G x = x - F x from rfl, hf, sub_self, map_zero, map_zero, sub_zero, map_zero,
      add_zero]
  · rw [he, ← sub_sub, map_sub, hs]
    change p (G x) - (p (G x) - T (p (G x))) = _
    rw [sub_sub_cancel, show G x = x - F x from rfl, map_sub, map_sub,
      hz (p (F x)) (Submodule.mem_map_of_mem (q x).property), sub_zero]

end Transport

variable [Fintype γ]

/-- Squared contraction norm after grouping by the right physical index. -/
def energy (m : (L → V) →ₗ[ℂ] H) (x : L → γ → V) : ℝ :=
  ∑ j, ‖m (fun l ↦ x l j)‖ ^ 2

/-- Apply the reduced tensor with a right physical spectator. -/
def columns (γ : Type*) (m : (L → V) →ₗ[ℂ] H) :
    (L → γ → V) →ₗ[ℂ] PiLp 2 (fun _ : γ ↦ H) where
  toFun x := WithLp.toLp 2 fun i ↦ m (fun l ↦ x l i)
  map_add' x y := by ext i; exact m.map_add (fun l ↦ x l i) (fun l ↦ y l i)
  map_smul' z x := by ext i; exact m.map_smul z (fun l ↦ x l i)

theorem norm_columns (m : (L → V) →ₗ[ℂ] H) (x : L → γ → V) :
    ‖columns γ m x‖ ^ 2 = energy m x :=
  PiLp.norm_sq_eq_of_L2 _ _

/-- A residual on effective rows measured in the physical seminorm. -/
def Residual (m : (L → V) →ₗ[ℂ] H) (Y : Submodule ℂ (γ → V)) (r : ℝ) : Prop :=
  ∃ T : End ℂ (γ → V), (∀ x, x - T x ∈ Y) ∧ (∀ x ∈ Y, T x = 0) ∧
    ∀ x, r * energy m (T ∘ x) ≤ energy m x

section Distortion

variable [Fintype L]

/-- An upper bound on the square of the condition number on the quotient
by the kernel. Bounds are on the map and on minimum-norm representatives. -/
def Distortion (m : (L → V) →ₗ[ℂ] H) (d : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u * v = d ∧
    (∀ x, ‖m x‖ ^ 2 ≤ u * ∑ l, ‖x l‖ ^ 2) ∧
    ∀ x, ∃ y, m y = m x ∧ ∑ l, ‖y l‖ ^ 2 ≤ v * ‖m x‖ ^ 2

theorem exists_distortion [FiniteDimensional ℂ V] (m : (L → V) →ₗ[ℂ] H) :
    ∃ d, 0 ≤ d ∧ Distortion m d := by
  let e : PiLp 2 (fun _ : L ↦ V) ≃ₗ[ℂ] (L → V) := WithLp.linearEquiv 2 ℂ _
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective m.rangeRestrict
    m.range_rangeRestrict
  let U := LinearMap.toContinuousLinearMap (m.comp e.toLinearMap)
  let W := LinearMap.toContinuousLinearMap (e.symm.toLinearMap.comp s)
  refine ⟨_, mul_nonneg (sq_nonneg ‖U‖) (sq_nonneg ‖W‖), _, _, sq_nonneg _, sq_nonneg _,
    rfl, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm (e.symm x)) 2
    rw [mul_pow, PiLp.norm_sq_eq_of_L2] at h
    exact h
  · refine ⟨s (m.rangeRestrict x), congrArg Subtype.val (LinearMap.congr_fun hs _), ?_⟩
    have h := pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm (m.rangeRestrict x)) 2
    rw [mul_pow, PiLp.norm_sq_eq_of_L2] at h
    exact h

omit [Fintype L] in
private lemma energy_eq_of_blocks {m : (L → V) →ₗ[ℂ] H} {T : End ℂ (γ → V)}
    (ht : Blocks (keep m.ker) T) (x y : L → γ → V)
    (he : ∀ j, m (fun l ↦ x l j) = m (fun l ↦ y l j)) :
    energy m (T ∘ x) = energy m (T ∘ y) := by
  classical
  let z := x - y
  have hz (i) : (fun l ↦ z l i) ∈ m.ker := by
    rw [LinearMap.mem_ker]
    change m ((fun l ↦ x l i) - (fun l ↦ y l i)) = 0
    rw [map_sub, he, sub_self]
  refine sum_congr rfl fun j _ ↦ congrArg (fun h ↦ ‖h‖ ^ 2) ?_
  rw [← sub_eq_zero, ← map_sub]
  change m (fun l ↦ T (x l) j - T (y l) j) = 0
  have hj : (fun l ↦ T (x l) j - T (y l) j) =
      ∑ i : γ, block T (Pi.single i 1) j ∘ (fun l ↦ z l i) := by
    funext l
    have hf (i) : block T (Pi.single i 1) j (z l i) = T (Pi.single i (z l i)) j := by
      change T (fun k ↦ (Pi.single i 1 : γ → ℂ) k • z l i) j = _
      have hk : (fun k ↦ (Pi.single i 1 : γ → ℂ) k • z l i) = Pi.single i (z l i) := by
        funext k
        by_cases h : k = i <;> simp [h]
      rw [hk]
    rw [Finset.sum_apply]
    simp only [Function.comp_apply, hf, ← Finset.sum_apply, ← map_sum, univ_sum_single]
    change _ = T (x l - y l) j
    rw [map_sub, Pi.sub_apply]
  rw [hj]
  exact LinearMap.mem_ker.mp (m.ker.sum_mem fun i _ ↦ (ht _ j) _ (hz i))

/-- Return to the physical norm with a loss given by the reduced condition
number. No dimension or conditioning of the exterior tensor enters. -/
theorem Distortion.residual {m : (L → V) →ₗ[ℂ] H} {d t r : ℝ}
    (hd : Distortion m d) (ht : 0 ≤ t) (hr : 0 ≤ r) (hb : r * (d * t) ≤ 1)
    {Y : Submodule ℂ (γ → V)} (h : BoundedResidual (keep m.ker) Y t) : Residual m Y r := by
  obtain ⟨u, v, hu, _, rfl, ha, hs⟩ := hd
  obtain ⟨T, hT, hY, hz, hN⟩ := h
  refine ⟨T, hY, hz, fun x ↦ ?_⟩
  choose y hy hy' using fun j ↦ hs (fun l ↦ x l j)
  let z : L → γ → V := fun l j ↦ y j l
  have h1 : ∑ l, ∑ j, ‖z l j‖ ^ 2 ≤ v * energy m x := by
    unfold energy
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun j _ ↦ hy' j
  have h2 : ∑ j, ∑ l, ‖T (z l) j‖ ^ 2 ≤ t * (v * energy m x) := by
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 ht)
    rw [mul_sum]
    exact sum_le_sum fun l _ ↦ hN _
  have h3 : energy m (T ∘ x) ≤ u * (t * (v * energy m x)) := by
    rw [energy_eq_of_blocks hT x z (fun j ↦ (hy j).symm)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hu)
    rw [mul_sum]
    exact sum_le_sum fun j _ ↦ ha (fun l ↦ T (z l) j)
  refine (mul_le_mul_of_nonneg_left h3 hr).trans ?_
  rw [mul_left_comm t v, ← mul_assoc u, ← mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by rwa [mul_assoc r])

end Distortion

/-- A single angle bound for all tensors of arbitrary finite exterior sizes. -/
def Uniform [FiniteDimensional ℂ H] (M : (L → E → R → ℂ) →ₗ[ℂ] H) (ε : ℝ) : Prop :=
  ∀ k g n h : ℕ, ∀ (C : Fin k → R → Fin g → ℂ) (A : Fin n → Fin h → L → ℂ), Angle M C A ε

namespace Reduction

variable {M : (L → E → R → ℂ) →ₗ[ℂ] H} (D : Reduction M V) (C : c → R → γ → ℂ)

/-- Quotient acting on a right attachment. -/
def project (γ : Type*) : (E → R → γ → ℂ) →ₗ[ℂ] (γ → V) :=
  (D.π.compLeft γ).comp (regroup γ E R).toLinearMap

theorem project_onto (γ : Type*) : Function.Surjective (D.project γ) := by
  intro y
  choose x hx using fun j ↦ D.onto (y j)
  exact ⟨(regroup γ E R).symm x, funext hx⟩

omit [Fintype γ] in
theorem project_image : (rightSpace C).map (D.project γ) = effective D.π C :=
  Submodule.map_comp _ _ _

theorem energy_eq (x : L → E → R → γ → ℂ) :
    energy D.m (D.project γ ∘ x) = ‖column M γ x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl fun j _ ↦ congrArg (fun z ↦ ‖z‖ ^ 2)
    (D.eval (fun l e r ↦ x l e r j))

/-- **Exact compression.** Quotienting out invisible rows preserves the
optimal correction bound, even when the remaining kernel is nontrivial. -/
theorem correction_iff {ε : ℝ} :
    HasCorrection M C ε ↔ Residual D.m (effective D.π C) (1 - ε ^ 2) := by
  rw [← D.project_image]
  let p := D.project γ
  constructor
  · rintro ⟨P, hp, hf, he⟩
    obtain ⟨s, hs, hy⟩ := adapted_section (D.project_onto γ) (rightSpace C)
    let T := p.comp ((LinearMap.id - P).comp s)
    have hT (x) : T x = x - p (P (s x)) := by
      change p (s x - P (s x)) = _
      rw [map_sub, show p (s x) = x from hs x]
    refine ⟨T, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · rw [hT, sub_sub_cancel]
      exact Submodule.mem_map_of_mem (hp _)
    · rw [hT, hf _ (hy _ hx), show p (s x) = x from hs x, sub_self]
    · have h := he (s ∘ x)
      rw [← D.energy_eq, ← D.energy_eq, show D.project γ ∘ s ∘ x = x from
        funext fun i ↦ hs (x i)] at h
      exact h
  · rintro ⟨T, ht, hz, hb⟩
    obtain ⟨P, hp, hf, he⟩ := lift_residual (D.project_onto γ) _ T ht hz
    refine ⟨P, hp, hf, fun x ↦ ?_⟩
    rw [← D.energy_eq, ← D.energy_eq, show D.project γ ∘ (x - P ∘ x) =
      T ∘ D.project γ ∘ x from funext fun l ↦ he (x l)]
    exact hb _

theorem energy_rows [Fintype L] [DecidableEq L] (hn : D.Normalized)
    (y : γ → V) :
    ∑ l : L, energy D.m (Pi.single l y) = ∑ j, ‖y j‖ ^ 2 := by
  unfold energy
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← hn]
  refine sum_congr rfl fun l _ ↦ ?_
  have he : (fun i ↦ (Pi.single l y : L → γ → V) i j) = Pi.single l (y j) := by
    funext i
    by_cases h : i = l <;> simp [h]
  rw [he]

omit [Fintype γ] in
/-- A row residual preserving the spectator kernel has blocks in the
kernel algebra. No bound on the residual norm is needed here. -/
theorem blocks_of_kernel {T : End ℂ (γ → V)}
    (h : ∀ x, columns γ D.m x = 0 → columns γ D.m (T ∘ x) = 0) :
    Blocks (keep D.m.ker) T := by
  intro f j x hx
  let y : L → γ → V := fun l i ↦ f i • x l
  have hy : columns γ D.m y = 0 := by
    ext i
    change D.m (f i • x) = 0
    rw [map_smul, LinearMap.mem_ker.mp hx, smul_zero]
  exact LinearMap.mem_ker.mpr (congrArg (fun w ↦ w j) (h y hy))

private lemma blocks_of_energy {T : End ℂ (γ → V)} {r : ℝ} (hr : 0 < r)
    (he : ∀ x, r * energy D.m (T ∘ x) ≤ energy D.m x) :
    Blocks (keep D.m.ker) T := by
  refine D.blocks_of_kernel fun x hx ↦ ?_
  have h := he x
  rw [← norm_columns, ← norm_columns, hx, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  by_contra hn
  exact (mul_pos hr (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge h

/-- An angle bound gives a bounded projection on the effective rows.
There is no dependence on the right physical dimension. -/
theorem bounded_of_correction [Fintype L] [DecidableEq L] (hn : D.Normalized)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1) (hc : HasCorrection M C ε) :
    BoundedResidual (keep D.m.ker) (effective D.π C) (1 - ε ^ 2)⁻¹ := by
  have hr : 0 < 1 - ε ^ 2 := sub_pos.mpr (pow_lt_one₀ hε he (by decide))
  obtain ⟨T, ht, hz, hb⟩ := (D.correction_iff C).mp hc
  refine ⟨T, D.blocks_of_energy hr hb, ht, hz, fun x ↦ ?_⟩
  rw [le_inv_mul_iff₀ hr, ← D.energy_rows hn, ← D.energy_rows hn, mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  have heq : (Pi.single l (T x) : L → γ → V) = T ∘ Pi.single l x := by
    funext i
    by_cases h : i = l <;> simp [h]
  rw [heq]
  exact hb _

/-- The quantitative sufficient condition for arbitrary exterior dimensions. -/
theorem correction_of_average [Fintype L] [FiniteDimensional ℂ V]
    {d t ε : ℝ} (hd : Distortion D.m d) (ht : 0 ≤ t)
    (ha : BoundedAverage (pencil D.π) (keep D.m.ker) t)
    (hr : 0 ≤ 1 - ε ^ 2) (hb : (1 - ε ^ 2) * (d * t) ≤ 1) :
    HasCorrection M C ε := by
  apply (D.correction_iff C).mpr
  exact hd.residual ht hr hb
    (ha.residual _ (fun _ hc _ hy ↦ effective_invariant D.π C hc hy))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]

/-- The exact, fixed-right test only needs the left dimensions computed
on the effective rows. Invisible directions contribute to neither size. -/
theorem correction_iff_test [Finite L] {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1) :
    HasCorrection M C ε ↔
      ∀ A : Fin (finrank ℂ ((γ → V) ⧸ effective D.π C)) →
          Fin (testHeight L (effective D.π C)) → L → ℂ, Angle M C A ε := by
  refine ⟨fun h A ↦ h.angle M C A hε he, fun h ↦ (D.correction_iff C).mpr ?_⟩
  have hP (x) : ‖columns γ D.m (D.project γ ∘ x)‖ ^ 2 = ‖column M γ x‖ ^ 2 := by
    rw [norm_columns, D.energy_eq]
  obtain ⟨U, hu, hf, hb⟩ := projection_of_test M C (D.project γ) (D.project_onto γ) _
    (D.project_image C) _ hP hε he h
  refine ⟨LinearMap.id - U, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · simpa only [LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel] using! hu x
  · exact sub_eq_zero.mpr (hf x hx).symm
  · rw [← norm_columns, ← norm_columns]
    exact hb x

omit [FiniteDimensional ℂ H] in
/-- An average supplies corrections uniformly for arbitrary spectator types. -/
theorem corrections_of_average [Finite L] (ha : HasAverage (pencil D.π) (keep D.m.ker)) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ (F : Type*) [Fintype F] (J : Type*) (C : J → R → F → ℂ),
      HasCorrection M C ε := by
  let := Fintype.ofFinite L
  obtain ⟨d, _, hd⟩ := exists_distortion D.m
  obtain ⟨t, ht, havg⟩ := ha.bounded
  let c := max 1 (d * t)
  have hc : 1 ≤ c := le_max_left _ _
  have hp : 0 < c := one_pos.trans_le hc
  have hn := sub_nonneg.mpr (inv_le_one_of_one_le₀ hc)
  let ε := Real.sqrt (1 - c⁻¹)
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have he : ε < 1 := (Real.sqrt_lt' one_pos).mpr (by
    rw [one_pow]
    exact sub_lt_self _ (inv_pos.mpr hp))
  refine ⟨ε, hε, he, fun _ _ _ C ↦ ?_⟩
  apply D.correction_of_average C hd ht havg
  · rw [show ε ^ 2 = _ from Real.sq_sqrt hn, sub_sub_cancel]
    exact (inv_pos.mpr hp).le
  · rw [show ε ^ 2 = _ from Real.sq_sqrt hn, sub_sub_cancel, inv_mul_le_iff₀ hp, mul_one]
    exact le_max_right _ _

/-- Every average gives an angle strictly below one uniformly in both exteriors. -/
theorem uniform_of_average [Finite L] (ha : HasAverage (pencil D.π) (keep D.m.ker)) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε := by
  obtain ⟨ε, hε, he, h⟩ := D.corrections_of_average ha
  exact ⟨ε, hε, he, fun _ _ _ _ C A ↦ (h _ _ C).angle M C A hε he⟩

/-- A sufficient test size for the right physical spectator. -/
def rightSize := finrank ℂ (V × V × D.π.ker)

omit [FiniteDimensional ℂ H] in
theorem rightSize_eq [Fintype E] [Fintype R] :
    D.rightSize = finrank ℂ V + Fintype.card E * Fintype.card R := by
  have h := D.π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr D.onto, finrank_top] at h
  rw [rightSize, finrank_prod, finrank_prod, h, finrank_pi_fintype]
  simp

variable [Fintype L] [Finite E] [Finite R]

/-- Both exterior dimensions restricted. All entries still vary freely. -/
def Test (ε : ℝ) : Prop :=
  ∀ k ≤ finrank ℂ (R → Fin D.rightSize → ℂ),
    ∀ (C : Fin k → R → Fin D.rightSize → ℂ)
      (A : Fin (finrank ℂ ((Fin D.rightSize → V) ⧸ effective D.π C)) →
        Fin (testHeight L (effective D.π C)) → L → ℂ), Angle M C A ε

theorem average_of_test [DecidableEq L] (hn : D.Normalized)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1) (h : D.Test ε) :
    HasAverage (pencil D.π) (keep D.m.ker) := by
  obtain ⟨σ, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.π
    (LinearMap.range_eq_top.mpr D.onto)
  exact hasAverage_of_bounded D.π σ (fun v ↦ LinearMap.congr_fun hs v)
    (finBasis ℂ (V × V × D.π.ker)) fun k hk C ↦
      D.bounded_of_correction C hn hε he ((D.correction_iff_test C hε he).mpr (h k hk C))

/-- **Linear criterion for robust gluing.** The two subalgebras can be
computed from the reduced row presentation, independently of the exteriors. -/
theorem criterion [DecidableEq L] (hn : D.Normalized) :
    HasAverage (pencil D.π) (keep D.m.ker) ↔ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε := by
  refine ⟨D.uniform_of_average, ?_⟩
  rintro ⟨ε, hε, he, h⟩
  exact D.average_of_test hn hε he fun _ _ C A ↦ h _ _ _ _ C A

/-- **Finite exterior dimensions suffice** for the existence of a uniform
angle. The two angle constants are not required to coincide. -/
theorem test_iff [DecidableEq L] (hn : D.Normalized) :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ D.Test ε) ↔ ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε := by
  constructor
  · rintro ⟨ε, hε, he, h⟩
    exact D.uniform_of_average (D.average_of_test hn hε he h)
  · rintro ⟨ε, hε, he, h⟩
    exact ⟨ε, hε, he, fun _ _ C A ↦ h _ _ _ _ C A⟩

end Reduction

/-- The criterion without extra data. All spaces come from the given tensor. -/
theorem robust_iff [Fintype L] [DecidableEq L] [Finite E] [Finite R] [FiniteDimensional ℂ H]
    (M : (L → E → R → ℂ) →ₗ[ℂ] H) :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔
      HasAverage (pencil (canonical M).π) (keep (canonical M).m.ker) :=
  ((canonical M).criterion (canonical_normalized M)).symm

/-- **Sector characterization of robust gluing.** On the effective row space
there is a semisimple algebra of changes of the exposed leg whose commutant
preserves the reduced kernel row by row. -/
theorem robust_iff_sectors [Fintype L] [DecidableEq L] [Finite E] [Finite R]
    [FiniteDimensional ℂ H] (M : (L → E → R → ℂ) →ₗ[ℂ] H) :
    (∃ ε, 0 ≤ ε ∧ ε < 1 ∧ Uniform M ε) ↔
      ∃ S : Subalgebra ℂ (End ℂ (readRow M).range), S ≤ pencil (canonical M).π ∧
        IsSemisimpleRing S ∧ commutant S ≤ keep (canonical M).m.ker :=
  (robust_iff M).trans hasAverage_iff_semisimple

end TNLean.PEPS.Overlap.Robust
