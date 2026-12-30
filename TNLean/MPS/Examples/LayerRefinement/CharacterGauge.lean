/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.CycleTensor
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Removing the character by a product of diagonal basis changes

A phase accumulated over a cycle must vanish on all configurations constant
along that cycle. Such characters are precisely the characters of the
differences across unmarked edges. Dropping the marked edge in every cycle
makes this description unique.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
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

variable [DecidableEq ι] {σ : Equiv.Perm ι} {A : Finset ι} {p : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem reorder_pow_apply (σ : Equiv.Perm ι) (r : ℕ) (x : Cfg) (i : ι) :
    (reorder σ ^ r) x i = x ((σ ^ r) i) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, reorder_apply, ih, pow_succ, Equiv.Perm.mul_apply]

/-- Differences on the unmarked edges of the permutation cycles. -/
def differences (σ : Equiv.Perm ι) (A : Finset ι) : Cfg →+ ({i // i ∉ A} → Fin 4) where
  toFun x i := x i - x (σ i)
  map_zero' := by ext; simp
  map_add' x y := by
    funext i
    exact add_sub_add_comm (x i) (y i) (x (σ i)) (y (σ i))

private def orbitSum (σ : Equiv.Perm ι) (p : ℕ) (x : Cfg) : Cfg :=
  ∑ r ∈ range p, (reorder σ ^ r) x

omit [Fintype ι] [DecidableEq ι] in
private theorem character_orbitSum (χ : AddChar Cfg ℂ) (σ : Equiv.Perm ι) (x : Cfg) (p : ℕ) :
    χ (orbitSum σ p x) = ∏ r ∈ range p, χ ((reorder σ ^ r) x) := by
  unfold orbitSum
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, prod_range_succ, AddChar.map_add_eq_mul, ih]

omit [Fintype ι] [DecidableEq ι] in
private theorem differences_orbitSum (hc : σ ^ p = 1) (A : Finset ι) (x : Cfg) :
    differences σ A (orbitSum σ p x) = 0 := by
  funext j
  change orbitSum σ p x j - orbitSum σ p x (σ j) = 0
  rw [sub_eq_zero]
  simp only [orbitSum, Finset.sum_apply, reorder_pow_apply]
  let f (r : ℕ) := x ((σ ^ r) j)
  have h := (sum_range_succ f p).symm.trans (sum_range_succ' f p)
  simp only [f, pow_succ, Equiv.Perm.mul_apply, hc, pow_zero, Equiv.Perm.one_apply] at h
  exact add_right_cancel h

omit [Fintype ι] in
private theorem eq_zero_of_differences
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1)
    {x : Cfg} (hx : differences σ A x = 0) (hm : ∀ i ∈ A, x i = 0) : x = 0 := by
  funext i
  obtain ⟨r, hrange, hr⟩ := exists_ne_zero_of_sum_ne_zero ((hw i).trans_ne one_ne_zero)
  have h : (σ ^ r) i ∈ A := by_contra fun hn ↦ hr (ite_eq_right hn)
  clear hr hrange
  change x i = 0
  induction r generalizing i with
  | zero => exact hm i (by simpa using h)
  | succ r ih =>
    by_cases hi : i ∈ A
    · exact hm i hi
    have he : x i - x (σ i) = 0 := congrFun hx ⟨i, hi⟩
    rw [sub_eq_zero.mp he]
    exact ih _ (by simpa only [pow_succ, Equiv.Perm.mul_apply] using h)

omit [Fintype ι] in
private theorem orbitSum_marked (hp : 0 < p)
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1)
    (x : Cfg) (i : ι) (hi : i ∈ A) :
    orbitSum σ p (fun j ↦ if j ∈ A then x j else 0) i = x i := by
  simp only [orbitSum, Finset.sum_apply, reorder_pow_apply]
  have hc : ((range p).filter fun r ↦ (σ ^ r) i ∈ A).card = 1 := by
    simpa only [sum_boole, Nat.cast_id] using hw i
  rw [sum_eq_single 0]
  · simp [hi]
  · intro r hr hn
    refine ite_eq_right fun hm ↦ ?_
    exact hn (card_le_one.mp hc.le _ (mem_filter.mpr ⟨hr, hm⟩) _
      (mem_filter.mpr ⟨mem_range.mpr hp, by simpa using hi⟩))
  · exact fun h ↦ (h (mem_range.mpr hp)).elim

omit [Fintype ι] in
private theorem differences_rightInverse [Finite ι]
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1) :
    ∃ J : ({i // i ∉ A} → Fin 4) →+ Cfg, Function.RightInverse J (differences σ A) := by
  let := Fintype.ofFinite ι
  let I : ({i // i ∉ A} → Fin 4) →+ Cfg :=
    { toFun := fun y i ↦ if h : i ∈ A then 0 else y ⟨i, h⟩
      map_zero' := by funext i; simp
      map_add' := by intro y z; funext i; by_cases hi : i ∈ A <;> simp [hi] }
  let L := (differences σ A).comp I
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun y hy ↦ ?_
    have h : I y = 0 := eq_zero_of_differences hw hy (fun i hi ↦ by simp [I, hi])
    funext i
    simpa [I, i.property] using congrFun h i
  let e := AddEquiv.ofBijective L (Finite.injective_iff_bijective.mp hinj)
  exact ⟨I.comp e.symm.toAddMonoidHom, fun y ↦ e.apply_symm_apply y⟩

/-- Each admissible phase has a unique expression as a character of the
differences on the unmarked edges. -/
@[no_expose] noncomputable def characterEquiv (hp : 0 < p) (hc : σ ^ p = 1)
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1) :
    AddChar ({i // i ∉ A} → Fin 4) ℂ ≃
      {χ : AddChar Cfg ℂ // ∀ x, ∏ r ∈ range p, χ ((reorder σ ^ r) x) = 1} := by
  refine Equiv.ofBijective
    (fun ψ ↦ ⟨ψ.compAddMonoidHom (differences σ A), fun x ↦ ?_⟩) ?_
  · rw [← character_orbitSum, AddChar.compAddMonoidHom_apply, differences_orbitSum hc,
      AddChar.map_zero_eq_one]
  obtain ⟨J, hJ⟩ := differences_rightInverse hw
  refine ⟨fun ψ φ he ↦ AddChar.compAddMonoidHom_injective_left _ hJ.surjective
    (congrArg Subtype.val he), fun χ ↦ ⟨χ.val.compAddMonoidHom J, ?_⟩⟩
  apply Subtype.ext
  apply AddChar.ext
  intro x
  let z := x - J (differences σ A x)
  let y (i : ι) := if i ∈ A then z i else 0
  have hz : differences σ A z = 0 := by simp [z, hJ _]
  have he : z - orbitSum σ p y = 0 := by
    refine eq_zero_of_differences hw ?_ (fun i hi ↦ ?_)
    · rw [map_sub, hz, differences_orbitSum hc, sub_zero]
    · rw [Pi.sub_apply, show orbitSum σ p y i = z i from orbitSum_marked hp hw z i hi, sub_self]
  change χ.val (J (differences σ A x)) = χ.val x
  have hχ : χ.val z = 1 := by rw [sub_eq_zero.mp he, character_orbitSum, χ.property]
  conv_rhs =>
    rw [show x = z + J (differences σ A x) from (sub_add_cancel _ _).symm,
      AddChar.map_add_eq_mul, hχ, one_mul]

theorem characterEquiv_apply (hp : 0 < p) (hc : σ ^ p = 1)
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1)
    (ψ : AddChar ({i // i ∉ A} → Fin 4) ℂ) (x : Cfg) :
    (characterEquiv hp hc hw ψ).val x = ψ (differences σ A x) := by
  unfold characterEquiv
  exact AddChar.compAddMonoidHom_apply ψ (differences σ A) x

/-- Each unmarked layer admits four choices of phase. -/
theorem card_characters (hp : 0 < p) (hc : σ ^ p = 1)
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1) :
    Nat.card {χ : AddChar Cfg ℂ // ∀ x, ∏ r ∈ range p, χ ((reorder σ ^ r) x) = 1} =
      4 ^ (Fintype.card ι - A.card) := by
  classical
  rw [← Nat.card_congr (characterEquiv hp hc hw), Nat.card_eq_fintype_card, AddChar.card_eq,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl]
  simp

/-- The diagonal gauge specified by a character of the unmarked coordinates. -/
noncomputable def gaugeMatrix (A : Finset ι) (ψ : AddChar ({i // i ∉ A} → Fin 4) ℂ) : Mat :=
  diagonal fun i ↦ ψ (fun j ↦ (code).symm i j.val)

omit [DecidableEq ι] in
theorem gaugeMatrix_unitary (A : Finset ι) (ψ : AddChar ({i // i ∉ A} → Fin 4) ℂ) :
    (gaugeMatrix A ψ)ᴴ * gaugeMatrix A ψ = 1 := by
  have h (u : {i // i ∉ A} → Fin 4) : star (ψ u) * ψ u = 1 := by
    rw [mul_comm, ← character_sub, sub_self, AddChar.map_zero_eq_one]
  rw [gaugeMatrix, diagonal_conjTranspose, diagonal_mul_diagonal]
  simp only [Pi.star_apply, h, diagonal_one]

omit [DecidableEq ι] in
theorem gaugeMatrix_conjugate_apply (A : Finset ι) (ψ : AddChar ({i // i ∉ A} → Fin 4) ℂ)
    (X : Mat) (x x' : Cfg) :
    (gaugeMatrix A ψ * X * (gaugeMatrix A ψ)ᴴ) (code x) (code x') =
      ψ (fun i ↦ x i.val - x' i.val) * X (code x) (code x') := by
  change _ = ψ ((fun i ↦ x i.val) - (fun i ↦ x' i.val)) * _
  rw [character_sub, gaugeMatrix, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [Equiv.symm_apply_apply, Pi.star_apply]
  ring

omit [DecidableEq ι] in
private theorem inverse_conjugate_apply (A : Finset ι)
    (ψ : AddChar ({i // i ∉ A} → Fin 4) ℂ) (X : Mat) (x x' : Cfg) :
    ((gaugeMatrix A ψ)ᴴ * X * gaugeMatrix A ψ) (code x) (code x') =
      star (ψ (fun i ↦ x i.val - x' i.val)) * X (code x) (code x') := by
  change _ = star (ψ ((fun i ↦ x i.val) - (fun i ↦ x' i.val))) * _
  rw [character_sub, gaugeMatrix, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [Equiv.symm_apply_apply, Pi.star_apply, star_mul, star_star]
  ring

/-- Every phase that cancels on full cycles amounts to a unitary change
of basis on the unmarked layers. The gauge is normalized to be trivial on
the marked layers. -/
theorem cycleTensor_gauge {t : ι → ℝ} (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (hp : 0 < p) (hc : σ ^ p = 1)
    (hw : ∀ i, ∑ r ∈ range p, (if (σ ^ r) i ∈ A then 1 else 0 : ℕ) = 1)
    {χ : AddChar Cfg ℂ} (hχ : ∀ x, ∏ r ∈ range p, χ ((reorder σ ^ r) x) = 1) :
    ∃ ψ : AddChar ({i // i ∉ A} → Fin 4) ℂ, ∀ X : Mat,
      Kraus.mapLM (cycleTensor t σ A χ) X = gaugeMatrix A ψ *
        Kraus.mapLM (cycleTensor t σ A 1) ((gaugeMatrix A ψ)ᴴ * X * gaugeMatrix A ψ) *
          (gaugeMatrix A ψ)ᴴ := by
  obtain ⟨ψ, he⟩ := (characterEquiv hp hc hw).surjective ⟨χ, hχ⟩
  have hv (x : Cfg) : χ x =
      ψ (fun i ↦ x i.val) * star (ψ (fun i ↦ x (σ i.val))) := by
    have h := characterEquiv_apply hp hc hw ψ x
    rw [he] at h
    exact h.trans (character_sub ψ (fun i ↦ x i.val) (fun i ↦ x (σ i.val)))
  refine ⟨ψ, fun X ↦ ?_⟩
  ext i j
  obtain ⟨x, rfl⟩ := (code).surjective i
  obtain ⟨x', rfl⟩ := (code).surjective j
  rw [gaugeMatrix_conjugate_apply, apply_eq_sum_entry,
    apply_eq_sum_entry (Kraus.mapLM (cycleTensor t σ A 1)), mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨y, rfl⟩ := (reorder σ).surjective i
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  obtain ⟨y', rfl⟩ := (reorder σ).surjective j
  rw [entry_cycleTensor ht, entry_cycleTensor ht, inverse_conjugate_apply, hv]
  by_cases h : partialEntry t A x x' y y' = 0
  · simp [h]
  · have hsub (i : {i // i ∉ A}) :
        reorder σ y i.val - reorder σ y' i.val = (x - x') (σ i.val) :=
      congrFun (partialEntry_sub h) (σ i.val)
    simp only [hsub, _root_.one_apply, Pi.sub_apply]
    ring

end MPSTensor.ReflectionShift
