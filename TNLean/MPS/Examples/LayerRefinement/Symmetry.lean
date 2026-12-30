/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Marked
public import Mathlib.Algebra.Group.AddChar
import QICLean.Channel.KrausMap.KrausMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Unitary symmetries of the reflection and shift stack

Independence of the clocks forces any symmetry to be a monomial
matrix. The reflection fixes the origin of each clock and the shift
forces its phase ratios to be a character. This applies to all
unitary symmetries of the transfer map, including at singular weights.
-/
@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι]

local notation "Cfg" => (ι → Fin 4)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat
local notation "code" => layerEquiv ι 4

/-- A reordering of the virtual coordinates followed by independent clock rotations. -/
def affine (σ : Equiv.Perm ι) (d : Cfg) : Equiv.Perm Cfg where
  toFun x i := x (σ i) + d i
  invFun y i := y (σ.symm i) - d (σ.symm i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

omit [Fintype ι] in
theorem affine_apply (σ : Equiv.Perm ι) (d x : Cfg) (i : ι) :
    affine σ d x i = x (σ i) + d i := rfl

variable [DecidableEq ι] {t : ι → ℝ}

omit [DecidableEq ι] in
private theorem affine_zero (ht : ∀ i, t i ∈ Set.Ioo 0 1) (σ : Equiv.Perm ι) (d : Cfg)
    (he : ∀ x x' : Cfg, entry (Kraus.mapLM (stack t)) x x' x x' =
      entry (Kraus.mapLM (stack t)) (affine σ d x) (affine σ d x')
        (affine σ d x) (affine σ d x')) : d = 0 := by
  classical
  funext i
  by_contra hn
  change d i ≠ 0 at hn
  obtain ⟨u, hu, hd⟩ : ∃ u : Fin 4, sign u = 1 ∧ sign (u + d i) = sign (d i) := by
    generalize d i = k at hn ⊢
    fin_cases k
    · exact (hn rfl).elim
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
  let w : Cfg := Pi.single (σ i) u
  have hs (j : ι) : sign (affine σ d w j) = sign (affine σ d 0 j) := by
    by_cases hj : j = i
    · subst j
      simpa [affine_apply, w] using hd
    · simp [affine_apply, w, hj]
  have heq : entry (Kraus.mapLM (stack t)) 0 w 0 w = entry (Kraus.mapLM (stack t)) 0 0 0 0 := by
    rw [he 0 w, he 0 0, entry_stack ht, entry_stack ht]
    simp only [localEntry_stay, hs]
  rw [entry_stack ht, entry_stack ht] at heq
  let f (j : ι) := localEntry (t j) 0 0 0 0
  let g (j : ι) := localEntry (t j) 0 (w j) 0 (w j)
  have hm : ∏ j ∈ univ.erase (σ i), g j = ∏ j ∈ univ.erase (σ i), f j := by
    refine prod_congr rfl fun j hj ↦ ?_
    simp [f, g, w, Pi.single_apply, (mem_erase.mp hj).1]
  have hg : g (σ i) = -f (σ i) := by
    simp only [f, g, localEntry_stay, w, Pi.single_eq_same, hu, show sign 0 = -1 from rfl]
    ring
  change ∏ j, g j = ∏ j, f j at heq
  rw [← mul_prod_erase _ g (mem_univ (σ i)), ← mul_prod_erase _ f (mem_univ (σ i)),
    hm, hg, neg_mul, mul_prod_erase _ f (mem_univ (σ i))] at heq
  have hne : ∏ j, f j ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ localEntry_stay_ne_zero (ht j) _ _
  exact hne (neg_eq_self.mp heq)

/-- Relabelling layers acts on configurations by precomposition. -/
def reorder (σ : Equiv.Perm ι) : Equiv.Perm Cfg :=
  Equiv.arrowCongr σ.symm (Equiv.refl _)

omit [Fintype ι] [DecidableEq ι] in
theorem reorder_apply (σ : Equiv.Perm ι) (x : Cfg) (i : ι) : reorder σ x i = x (σ i) := rfl

omit [DecidableEq ι] in
theorem entry_stack_reorder (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    {σ : Equiv.Perm ι} (hs : ∀ i, t (σ i) = t i) (x x' z z' : Cfg) :
    entry (Kraus.mapLM (stack t)) (reorder σ x) (reorder σ x') (reorder σ z) (reorder σ z') =
      entry (Kraus.mapLM (stack t)) x x' z z' := by
  rw [entry_stack ht, entry_stack ht]
  exact Fintype.prod_equiv σ _ _ fun i ↦ by simp only [reorder_apply, hs]

omit [Fintype ι] in
private theorem translation_invariant [Finite ι] {L : Cfg → Cfg → ℂ}
    (h : ∀ (x y : Cfg) (i : ι), L (x + Pi.single i 1) (y + Pi.single i 1) = L x y)
    (x y z : Cfg) : L (x + z) (y + z) = L x y := by
  let := Fintype.ofFinite ι
  have hk (i : ι) (k : ℕ) (u w : Cfg) :
      L (u + k • Pi.single i 1) (w + k • Pi.single i 1) = L u w := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ← add_assoc, ← add_assoc, h, ih]
  have hz (i : ι) : (z i).val • (Pi.single i 1 : Cfg) = Pi.single i (z i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.smul_apply, Pi.single_eq_same]
      exact (show ∀ k : Fin 4, k.val • (1 : Fin 4) = k by decide) _
    · simp [hj]
  have hs (s : Finset ι) :
      L (x + ∑ i ∈ s, Pi.single i (z i)) (y + ∑ i ∈ s, Pi.single i (z i)) = L x y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, add_comm (Pi.single _ _), ← add_assoc, ← add_assoc, ← hz, hk, ih]
  have hu : ∑ i, Pi.single i (z i) = z := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  simpa only [hu] using hs univ

omit [DecidableEq ι] in
private theorem symmetry_clocks (ht : ∀ i, t i ∈ Set.Ioo 0 1) {U : Mat} (hu : U * Uᴴ = 1)
    (hs : ∀ X, U * Kraus.mapLM (stack t) X * Uᴴ = Kraus.mapLM (stack t) (U * X * Uᴴ)) :
    ∃ (σ : Equiv.Perm ι) (a : ι → ℂ),
      (∀ i, U * Z i * Uᴴ = a i • Z (σ i)) ∧ ∀ i, t (σ i) = t i := by
  let F := Kraus.mapLM (fun _ : Fin 1 ↦ U)
  let G := Kraus.mapLM (fun _ : Fin 1 ↦ Uᴴ) * Kraus.mapLM (stack t)
  have hf (X : Mat) : F X = U * X * Uᴴ := by simp [F]
  have hg (X : Mat) : G X = Uᴴ * Kraus.mapLM (stack t) X * U := by
    change Kraus.mapLM (fun _ : Fin 1 ↦ Uᴴ) (Kraus.mapLM (stack t) X) = _
    rw [Kraus.transferMap_apply]
    simp only [Fin.sum_univ_one, Matrix.conjTranspose_conjTranspose]
  have hu' := mul_eq_one_comm.mp hu
  have hfg : F * G = Kraus.mapLM (stack t) := by
    ext X : 1
    rw [mul_apply_eq_comp, hf, hg]
    simp only [Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hgf : G * F = Kraus.mapLM (stack t) := by
    ext X : 1
    rw [mul_apply_eq_comp, hg, hf, ← hs]
    simp only [Matrix.mul_assoc, hu', Matrix.mul_one]
    rw [← Matrix.mul_assoc, hu', Matrix.one_mul]
  have hG : IsPositiveMap G :=
    (Kraus.isPositiveMap_mapLM _).comp (isChannel_stack ht).pos
  have hc (u : ι → Fin 4) : ∃ x, ∀ i, coord i x = u i :=
    ⟨code u, fun i ↦ by simp [coord]⟩
  obtain ⟨σ, a, _, he, hσ⟩ := exists_perm_of_clock_modes
    (show IsPositiveMap F from Kraus.isPositiveMap_mapLM _) (by rw [hf, Matrix.mul_one, hu])
    hG (by rw [hg, stack_one ht, Matrix.mul_one, hu']) hfg hgf hc Z (fun _ ↦ rfl)
    (fun i ↦ coordNorm_clockRate (ht i)) (stack_Z ht)
    (fun i X h ↦ Submodule.span_mono (Set.image_subset_range Z _) (mem_clock_span ht (ht i) h))
  exact ⟨σ, a, fun i ↦ (hf _).symm.trans (he i), fun i ↦ clockRate_injective (hσ i)⟩

omit [DecidableEq ι] in
private theorem monomial {U : Mat} (hu : U * Uᴴ = 1)
    {σ : Equiv.Perm ι} {a : ι → ℂ} (h : ∀ i, U * Z i * Uᴴ = a i • Z (σ i)) :
    ∃ (d : Cfg) (u : Cfg → ℂ), (∀ x, u x * star (u x) = 1) ∧
      ∀ (X : Mat) x y, (U * X * Uᴴ) (code x) (code y) =
        u x * star (u y) * X (code (affine σ d x)) (code (affine σ d y)) := by
  have he (x y : Cfg) (hn : U (code x) (code y) ≠ 0) (i : ι) :
      clock (y i) = clock (x (σ i)) * a i := by
    have hz : U * Z i = (a i • Z (σ i)) * U := by
      rw [← h i, Matrix.mul_assoc _ Uᴴ U, mul_eq_one_comm.mp hu, Matrix.mul_one]
    have hl := congrArg (fun M ↦ M (code x) (code y)) hz
    simp only [Z, Matrix.mul_diagonal, Function.comp_apply, coord, Equiv.symm_apply_apply,
      Matrix.smul_mul, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul] at hl
    apply mul_left_cancel₀ hn
    rw [hl]
    ring
  have hz : ∑ j, U (code 0) j * star (U (code 0) j) = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M ↦ M (code 0) (code 0)) hu
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (hz.trans_ne one_ne_zero)
  obtain ⟨d, rfl⟩ := (code).surjective j
  have hd (i : ι) : clock (d i) = a i := by
    simpa only [Pi.zero_apply, show clock 0 = 1 from rfl, one_mul] using
      he 0 d (left_ne_zero_of_mul hj) i
  have hs (x : Cfg) (j : Bond) (hne : j ≠ code (affine σ d x)) : U (code x) j = 0 := by
    obtain ⟨y, rfl⟩ := (code).surjective j
    by_contra hn
    apply hne
    apply congrArg (code)
    funext i
    apply clock_injective
    rw [he x y hn, affine_apply, clock_add, hd]
  let u (x : Cfg) := U (code x) (code (affine σ d x))
  have hact (X : Mat) (x y : Cfg) : (U * X * Uᴴ) (code x) (code y) =
      u x * star (u y) * X (code (affine σ d x)) (code (affine σ d y)) := by
    rw [Matrix.mul_apply, sum_eq_single (code (affine σ d y))]
    · rw [Matrix.mul_apply, sum_eq_single (code (affine σ d x))]
      · rw [Matrix.conjTranspose_apply, mul_right_comm]
      · exact fun j _ hj ↦ by rw [hs x j hj, zero_mul]
      · simp
    · exact fun j _ hj ↦ by rw [Matrix.conjTranspose_apply, hs y j hj, star_zero, mul_zero]
    · simp
  refine ⟨d, u, fun x ↦ ?_, hact⟩
  simpa only [Matrix.mul_one, hu, Matrix.one_apply_eq, mul_one] using (hact 1 x x).symm

omit [DecidableEq ι] in
theorem conjugate_single {U : Mat} {T : Equiv.Perm Cfg} {c : Cfg → Cfg → ℂ}
    (h : ∀ (X : Mat) x y, (U * X * Uᴴ) (code x) (code y) =
      c x y * X (code (T x)) (code (T y))) (x y : Cfg) :
    U * single (code (T x)) (code (T y)) 1 * Uᴴ = c x y • single (code x) (code y) 1 := by
  classical
  ext i j
  obtain ⟨z, rfl⟩ := (code).surjective i
  obtain ⟨w, rfl⟩ := (code).surjective j
  rw [h, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq]
  split <;> simp_all only [mul_one, mul_zero]

omit [DecidableEq ι] in
private theorem commute_entry {U : Mat} {T : Equiv.Perm Cfg} {c : Cfg → Cfg → ℂ}
    (h : ∀ (X : Mat) x y, (U * X * Uᴴ) (code x) (code y) =
      c x y * X (code (T x)) (code (T y)))
    {E : End} (he : ∀ X, U * E X * Uᴴ = E (U * X * Uᴴ)) (x x' y y' : Cfg) :
    c x x' * entry E (T x) (T x') (T y) (T y') = c y y' * entry E x x' y y' := by
  rw [entry, ← h, he, conjugate_single h, map_smul, Matrix.smul_apply, smul_eq_mul, entry]

omit [Fintype ι] in
private theorem character_of_phase [Finite ι] {u : Cfg → ℂ} (h₁ : ∀ x, u x * star (u x) = 1)
    (hs : ∀ (x y : Cfg) (i : ι),
      u (x + Pi.single i 1) * star (u (y + Pi.single i 1)) = u x * star (u y)) :
    ∃ χ : AddChar Cfg ℂ, ∀ x y, u x * star (u y) = χ (x - y) := by
  let c x y := u x * star (u y)
  have ht := translation_invariant (L := c) hs
  have hadd (x y : Cfg) : c (x + y) 0 = c x 0 * c y 0 := by
    rw [show c x 0 = c (x + y) y by simpa only [zero_add] using (ht x 0 y).symm]
    unfold c
    rw [mul_assoc, ← mul_assoc (star _), mul_comm (star (u y)), h₁, one_mul]
  refine ⟨⟨fun x ↦ c x 0, h₁ 0, hadd⟩, fun x y ↦ ?_⟩
  simpa only [AddChar.coe_mk, sub_add_cancel, zero_add] using ht (x - y) 0 y

omit [DecidableEq ι] in
/-- Every unitary symmetry acts by permuting equal layers and multiplying
by a character on the difference of the two configuration indices. -/
theorem unitary_symmetry (ht : ∀ i, t i ∈ Set.Ioo 0 1) {U : Mat} (hu : U * Uᴴ = 1)
    (hs : ∀ X, U * Kraus.mapLM (stack t) X * Uᴴ = Kraus.mapLM (stack t) (U * X * Uᴴ)) :
    ∃ (σ : Equiv.Perm ι) (χ : AddChar Cfg ℂ), (∀ i, t (σ i) = t i) ∧
      ∀ (X : Mat) x y, (U * X * Uᴴ) (code x) (code y) =
        χ (x - y) * X (code (reorder σ x)) (code (reorder σ y)) := by
  classical
  obtain ⟨σ, a, he, hσ⟩ := symmetry_clocks ht hu hs
  obtain ⟨d, u, h₁, h⟩ := monomial hu he
  have hc := commute_entry (c := fun x y ↦ u x * star (u y)) (T := affine σ d) h hs
  have hd := affine_zero ht σ d fun x y ↦ by
    have hx (w : Cfg) : u w ≠ 0 := left_ne_zero_of_mul ((h₁ w).trans_ne one_ne_zero)
    exact mul_left_cancel₀ (mul_ne_zero (hx x) (star_ne_zero.mpr (hx y))) (hc x y x y).symm
  subst d
  have htσ : affine σ 0 = reorder σ := by ext x i; simp [affine_apply, reorder_apply]
  rw [htσ] at hc h
  have hstep (x y : Cfg) (i : ι) :
      u (x + Pi.single i 1) * star (u (y + Pi.single i 1)) = u x * star (u y) := by
    specialize hc x y (x + Pi.single i 1) (y + Pi.single i 1)
    rw [entry_stack_reorder ht hσ] at hc
    exact mul_right_cancel₀ (entry_stack_shift_ne ht x y i) hc.symm
  obtain ⟨χ, hχ⟩ := character_of_phase h₁ hstep
  exact ⟨σ, χ, hσ, fun X x y ↦ by rw [h, hχ]⟩

end MPSTensor.ReflectionShift
