/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.IntervalReadout
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# A fixed energy window for an open symmetry sector

An operator that passes the stacking test preserves the range of every boundary
reading. Suppose its restriction to one such sector is realized on a common
constraint space. A state violating constraints might lower the interaction
energy. It suffices to bound the total strength of terms that must be discarded
to repair it. The bound is per violation and the interaction may be frustrated.

`IsStackCoproduct.eigenspace_eq_map_of_repair` identifies the entire eigenspace
at each energy in the prescribed window. The repair condition concerns the
individual interaction terms, before the penalty is added.
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace TensorProduct

namespace MPOTensor.Rectangle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A violation costs `J`. Each `Q i` projects onto the violating subspace. -/
def penalizedBoundary (K : κ → End ℂ F) (Q : ι → End ℂ F) (J : ℝ) : End ℂ F :=
  (∑ a, K a) + (J : ℂ) • ∑ i, Q i

/-- A unit vector with violation set `s` can be replaced by a legal unit vector
with no larger energy in the retained terms. Discarded terms have total strength
at most `C` times the number of violations. -/
def HasBoundaryRepair (K : κ → End ℂ F) (Q : ι → End ℂ F) (b : κ → ℝ) (C : ℝ) : Prop :=
  ∀ (s : Finset ι), s.Nonempty → ∀ x : F, ‖x‖ = 1 →
    (∀ i, Q i x = if i ∈ s then x else 0) →
    ∃ (y : F) (t : Finset κ), ‖y‖ = 1 ∧ (∀ i, Q i y = 0) ∧
      (∑ a ∈ t, b a) ≤ C * s.card ∧
      (∑ a ∈ tᶜ, (⟪y, K a y⟫_ℂ).re) ≤ ∑ a ∈ tᶜ, (⟪x, K a x⟫_ℂ).re

omit [Fintype ι] in
private theorem joint_violation [Finite ι] {Q : ι → End ℂ F} {T : End ℂ F} {z : ℂ}
    (hq : ∀ i, IsIdempotentElem (Q i)) (hc : ∀ i j, Commute (Q i) (Q j))
    (ht : ∀ i, Commute (Q i) T) {x : F} (he : T x = z • x) (a : ι) (ha : Q a x ≠ 0) :
    ∃ s : Finset ι, s.Nonempty ∧ ∃ y : F, ‖y‖ = 1 ∧ T y = z • y ∧
      ∀ i, Q i y = if i ∈ s then y else 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have idem (i : ι) (y : F) : Q i (Q i y) = Q i y :=
    LinearMap.congr_fun (hq i).eq y
  have step (i : ι) (y : F) (hy : T y = z • y) : T (Q i y) = z • Q i y := by
    rw [← mul_apply_eq_comp, (ht i).symm.eq, mul_apply_eq_comp, hy, map_smul]
  have aux (t : Finset ι) : ∃ y : F, y ≠ 0 ∧ T y = z • y ∧ Q a y = y ∧
      ∀ j ∈ t, Q j y = y ∨ Q j y = 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨Q a x, ha, step a x he, idem a x, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨y, hy, heig, hay, hall⟩ := ih
      by_cases hi : Q i y = 0
      · exact ⟨y, hy, heig, hay, (Finset.forall_mem_insert _ _ _).mpr ⟨Or.inr hi, hall⟩⟩
      refine ⟨Q i y, hi, step i y heig, ?_, (Finset.forall_mem_insert _ _ _).mpr
        ⟨Or.inl (idem i y), ?_⟩⟩
      · rw [← mul_apply_eq_comp, (hc a i).eq, mul_apply_eq_comp, hay]
      · intro j hj
        rw [← mul_apply_eq_comp, (hc j i).eq, mul_apply_eq_comp]
        rcases hall j hj with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h, map_zero])
  obtain ⟨y, hy, heig, hay, hall⟩ := aux Finset.univ
  let s := Finset.univ.filter fun i ↦ Q i y = y
  let r := (‖y‖ : ℂ)⁻¹
  refine ⟨s, ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hay⟩⟩, r • y, ?_, ?_, ?_⟩
  · simp [r, norm_smul, hy]
  · rw [map_smul, heig, smul_comm]
  · intro i
    rw [map_smul]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    split
    · next h => rw [h]
    · next h => rw [(hall i (Finset.mem_univ i)).resolve_left h, smul_zero]

variable {K : κ → End ℂ F} {Q : ι → End ℂ F} {b : κ → ℝ} {C J E₀ W μ : ℝ}

/-- Any eigenspace below the cost of one repaired defect is legal. No commutation
between the boundary interaction terms is needed. -/
private theorem HasBoundaryRepair.legal (hr : HasBoundaryRepair K Q b C)
    (hq : ∀ i, IsIdempotentElem (Q i)) (hc : ∀ i j, Commute (Q i) (Q j))
    (hk : ∀ i a, Commute (Q i) (K a))
    (hb : ∀ a x, ‖x‖ = 1 → |(⟪x, K a x⟫_ℂ).re| ≤ b a)
    (hf : ∀ y, ‖y‖ = 1 → (∀ i, Q i y = 0) → E₀ ≤ (⟪y, (∑ a, K a) y⟫_ℂ).re)
    (hw : 0 ≤ W) (hj : 2 * C + W < J) (hm : μ ≤ E₀ + W)
    {x} (he : penalizedBoundary K Q J x = (μ : ℂ) • x) (i : ι) : Q i x = 0 := by
  by_contra hi
  have com (l : ι) : Commute (Q l) (penalizedBoundary K Q J) :=
    (Commute.sum_right _ _ _ fun a _ ↦ hk l a).add_right
      ((Commute.sum_right _ _ _ fun j _ ↦ hc l j).smul_right _)
  obtain ⟨s, hs, v, hv, heig, hall⟩ := joint_violation hq hc com he i hi
  obtain ⟨y, t, hy, hyq, hcost, hkeep⟩ := hr s hs v hv hall
  have upper : ∑ a ∈ t, (⟪y, K a y⟫_ℂ).re ≤ ∑ a ∈ t, b a :=
    Finset.sum_le_sum fun a _ ↦ (abs_le.mp (hb a y hy)).2
  have lower : -(∑ a ∈ t, b a) ≤ ∑ a ∈ t, (⟪v, K a v⟫_ℂ).re := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun a _ ↦ (abs_le.mp (hb a v hv)).1
  have legal := hf y hy hyq
  rw [LinearMap.sum_apply, inner_sum, Complex.re_sum, ← Finset.sum_compl_add_sum t] at legal
  have energy : (∑ a, (⟪v, K a v⟫_ℂ).re) + J * s.card = μ := by
    have h := congrArg (fun z : F ↦ (⟪v, z⟫_ℂ).re) heig
    have hqv : (∑ j, Q j) v = (s.card : ℂ) • v := by
      simp only [LinearMap.sum_apply, hall, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Nat.cast_smul_eq_nsmul]
    simp only [penalizedBoundary, LinearMap.add_apply, LinearMap.smul_apply, hqv,
      inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at h
    simpa [LinearMap.sum_apply, inner_sum, Complex.re_sum] using h
  rw [← Finset.sum_compl_add_sum t] at energy
  have one : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have gap : W < (J - 2 * C) * s.card :=
    lt_of_lt_of_le (by linarith) (le_mul_of_one_le_right (by linarith) one)
  linarith only [hm, upper, lower, legal, hcost, hkeep, energy, gap]

/-- A fixed energy window for any marked boundary space. The map only needs to
intertwine the unpenalized total interaction on the selected subspace. In
particular the individual terms may act across a seam or on multiplicity indices. -/
theorem HasBoundaryRepair.eigenspace_eq_map (hr : HasBoundaryRepair K Q b C)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (S : Submodule ℂ E) (T : End ℂ E)
    (V : E →ₗ[ℂ] F) (hs : ∀ y ∈ S, T y ∈ S) (hv : Set.InjOn V S)
    (hcode : ∀ x, x ∈ S.map V ↔ ∀ i, Q i x = 0)
    (ht : ∀ y ∈ S, (∑ a, K a) (V y) = V (T y))
    (hq : ∀ i, IsIdempotentElem (Q i)) (hc : ∀ i j, Commute (Q i) (Q j))
    (hk : ∀ i a, Commute (Q i) (K a))
    (hb : ∀ a x, ‖x‖ = 1 → |(⟪x, K a x⟫_ℂ).re| ≤ b a)
    (hf : ∀ y, ‖y‖ = 1 → (∀ i, Q i y = 0) → E₀ ≤ (⟪y, (∑ a, K a) y⟫_ℂ).re)
    (hw : 0 ≤ W) (hj : 2 * C + W < J) (hm : μ ≤ E₀ + W) :
    (penalizedBoundary K Q J).eigenspace (μ : ℂ) = (S ⊓ T.eigenspace (μ : ℂ)).map V := by
  have intertwine {y : E} (hy : y ∈ S) : penalizedBoundary K Q J (V y) = V (T y) := by
    have hz := (hcode (V y)).mp ⟨y, hy, rfl⟩
    rw [penalizedBoundary, LinearMap.add_apply, ht y hy, LinearMap.smul_apply,
      LinearMap.sum_apply]
    simp only [hz, Finset.sum_const_zero, smul_zero, add_zero]
  ext x
  constructor
  · intro he
    rw [End.mem_eigenspace_iff] at he
    obtain ⟨y, hy, rfl⟩ := (hcode x).mpr (hr.legal hq hc hk hb hf hw hj hm he)
    refine ⟨y, ⟨hy, End.mem_eigenspace_iff.mpr ?_⟩, rfl⟩
    apply hv (hs y hy) (S.smul_mem _ hy)
    rw [← intertwine hy, he, map_smul]
  · rintro ⟨y, ⟨hy, he⟩, rfl⟩
    rw [End.mem_eigenspace_iff, intertwine hy, End.mem_eigenspace_iff.mp he, map_smul]

variable {d n : ℕ} {B : Type} [AddCommGroup B] [Module ℂ B]
  {u : ∀ i, Site d i → B} {δ : B →ₗ[ℂ] B ⊗[ℂ] B} {ε : Dual ℂ B}

/-- The sector selected by an open boundary label. A projection in the reading
algebra is allowed, but only the range matters. -/
def readoutSector (u : ∀ i, Site d i → B) (n : ℕ) (f : Dual ℂ B) :=
  LinearMap.range (Matrix.toEuclideanLin (readout u n f))

local notation "Spin" => EuclideanSpace ℂ (Fin (n + 1) → Fin d)
local notation "Op" => Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ

/-- Restrict a physical operation to the support of the boundary unit. -/
def supportedTerm (u : ∀ i, Site d i → B) (n : ℕ) (ε : Dual ℂ B)
    (A : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) :
    End ℂ (EuclideanSpace ℂ (Fin (n + 1) → Fin d)) :=
  Matrix.toEuclideanLin (readout u n ε * A * readout u n ε)

/-- Factorization through the fused label preserves each open sector. -/
theorem IsStackCoproduct.supportedTerm_mem_sector (hδ : IsStackCoproduct u δ)
    (hε : IsStackUnit δ ε) (f : Dual ℂ B) {A : Op}
    (ha : ∀ σ τ, inserted u n A σ τ ∈ LinearMap.range δ)
    {x : Spin} (hx : x ∈ readoutSector u n f) :
    supportedTerm u n ε A x ∈ readoutSector u n f := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨supportedTerm u n ε A y, ?_⟩
  have h := ((hδ.inserted_mem_range_iff hε n A).mp ha f).eq.symm
  have he := congrArg Matrix.toEuclideanLin h
  simpa only [supportedTerm, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply] using LinearMap.congr_fun he y

/-- Suppose a code realizes the supported terms on one open sector. A repair
of cost `C` per violation protects the full eigenspace at each energy up to
`E₀ + W` for every penalty strength above `2 * C + W`. The threshold is independent
of the number of terms and constraints. -/
theorem IsStackCoproduct.eigenspace_eq_map_of_repair (hδ : IsStackCoproduct u δ)
    (hε : IsStackUnit δ ε) (f : Dual ℂ B) (X : κ → Op) (V : Spin →ₗ[ℂ] F)
    (hx : ∀ a σ τ, inserted u n (X a) σ τ ∈ LinearMap.range δ)
    (hv : Set.InjOn V (readoutSector u n f))
    (hcode : ∀ x, x ∈ (readoutSector u n f).map V ↔ ∀ i, Q i x = 0)
    (hterm : ∀ a, ∀ x ∈ readoutSector u n f, K a (V x) = V (supportedTerm u n ε (X a) x))
    (hq : ∀ i, IsIdempotentElem (Q i)) (hc : ∀ i j, Commute (Q i) (Q j))
    (hk : ∀ i a, Commute (Q i) (K a))
    (hb : ∀ a x, ‖x‖ = 1 → |(⟪x, K a x⟫_ℂ).re| ≤ b a)
    (hr : HasBoundaryRepair K Q b C)
    (hf : ∀ y, ‖y‖ = 1 → (∀ i, Q i y = 0) → E₀ ≤ (⟪y, (∑ a, K a) y⟫_ℂ).re)
    (hw : 0 ≤ W) (hj : 2 * C + W < J) (hm : μ ≤ E₀ + W) :
    (penalizedBoundary K Q J).eigenspace (μ : ℂ) =
      (readoutSector u n f ⊓ (∑ a, supportedTerm u n ε (X a)).eigenspace (μ : ℂ)).map V := by
  refine hr.eigenspace_eq_map _ _ V ?_ hv hcode ?_ hq hc hk hb hf hw hj hm
  · intro y hy
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun a _ ↦ hδ.supportedTerm_mem_sector hε f (hx a) hy
  · intro y hy
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hterm a y hy

end MPOTensor.Rectangle
