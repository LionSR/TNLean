/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.AreaLaw
public import TNLean.MPS.AreaLaw.FilteredWires.Moment
import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Uniform surface bound using only the full input gap

The interaction and ground vector may vary with the wire and the size of the
box. The constant depends only on the physical dimension, full gap, crossing
gate budget and total activity budget per unit area at the marks.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real ManyBody
open scoped Matrix ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {L q : ℕ} {Ω : EuclideanSpace ℂ (Fin L → Fin q)} {g : ℝ}

/-- The exact one-dimensional hypotheses. The unit norm is already part of
the definition of a wire. The gap is taken above a single vector. -/
def Gapped (g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)) : Prop :=
  ∃ Φ : BondInteraction L q, (∀ j, 0 ≤ Φ.term j) ∧ (∀ j, Φ.term j ≤ 1) ∧
    Ω ∈ Φ.zeroSpace ∧
    (Φ.hamiltonian - (g : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef

/-- Labels use the Schmidt probabilities with their multiplicities. Zero
eigenvalues can be omitted. For the upper cut use the prefix spectrum as
well, even though the near projector acts on the suffix. -/
def CutSpectrum {ι : Type*} (p : ι → Pin Ω) : Prop :=
  ∃ k : ℕ, k ≤ L ∧ ∃ f : ι ↪ Fin (Fintype.card
    (RegionConfig (fun _ ↦ Fin q) (interval L 0 k))),
      ∀ i, (p i).prob = (regionState_isHermitian (X := fun _ ↦ Fin q)
        (interval L 0 k) Ω).eigenvalues₀ (f i)

theorem CutSpectrum.sum_le {ι : Type*} [Fintype ι] {p : ι → Pin Ω} (h : CutSpectrum p)
    {C : ℝ} (hb : ∀ k : ℕ, k ≤ L → ∑ i, (regionState_isHermitian (X := fun _ ↦ Fin q)
      (interval L 0 k) Ω).eigenvalues₀ i ^ (1 / 8 : ℝ) ≤ C) :
    ∑ i, (p i).prob ^ (1 / 8 : ℝ) ≤ C := by
  obtain ⟨k, hk, f, hf⟩ := h
  simp_rw [hf]
  refine le_trans ?_ (hb k hk)
  rw [← sum_image (f := fun i ↦ (regionState_isHermitian (X := fun _ ↦ Fin q)
    (interval L 0 k) Ω).eigenvalues₀ i ^ (1 / 8 : ℝ)) f.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦
    rpow_nonneg ((regionState_posSemidef (X := fun _ ↦ Fin q)
      (interval L 0 k) Ω).eigenvalues₀_nonneg i) _

/-- Surface cost of an ordered circuit. Gates entirely on one side contribute
zero to the sum since they have operator Schmidt rank at most one. -/
theorem rank_circuit_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {ι : Type*} (l : List ι) (G : ι → Matrix (m × n) (m × n) ℂ) (b : ι → ℝ)
    (h : ∀ i ∈ l, √(operatorSchmidtRank (G i) : ℝ) ≤ exp (b i)) :
    √(operatorSchmidtRank (l.map G).prod : ℝ) ≤ exp (l.map b).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, exp_zero]
    simpa using sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr
      (operatorSchmidtRank_one_le (a := m) (b := n)))
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, exp_add]
    refine le_trans (sqrt_le_sqrt (Nat.cast_le.mpr (operatorSchmidtRank_mul_le _ _))) ?_
    rw [Nat.cast_mul, sqrt_mul (by positivity)]
    exact mul_le_mul (h i (by simp)) (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
      (sqrt_nonneg _) (exp_pos _).le

/-- The order-one-half entropy of the normalized, weakly filtered array is
bounded by a constant times the surface area. The assumptions on the gate
expansion are local contraction, separation and support conditions. The
only spectral assumption here is a uniform gap on the full input wires.
In particular there is no spectral hypothesis on any open restriction or
on the filtered Hamiltonian. -/
theorem exists_area_bound (hq : 2 ≤ q) (hg : 0 < g) (hg1 : g ≤ 1) (r b : ℝ) :
    ∃ C : ℝ, ∀ {V W m n : Type*} [Fintype W] [Fintype m] [Fintype n]
      [DecidableEq m] [DecidableEq V] [Fintype V] {L R : ℕ}
      {w : W → Wire V (EuclideanSpace ℂ (Fin L → Fin q))}
      {e : m × n ≃ (W → Fin L → Fin q)}
      {K : Matrix (m × n) (m × n) ℂ} {a : V → ℂ}
      {N : V → Finset V} {B : Finset V} {I J : W → Type*}
      [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      (p : GateExpansion w a e K) (d : Cut w e I J),
      Weak N a → p.SupportsLabels (fun j ↦ (w j).free) →
      (∀ s, p.SupportsLabels (d.labels s)) →
      (∀ s, ArrayConditions w N B (d.labels s)) →
      (∀ j, Gapped g (w j).Ω) →
      (∀ j, (w j).marked = true → CutSpectrum (d.lower j) ∧ CutSpectrum (d.upper j)) →
      (univ.filter fun j ↦ (w j).marked).card ≤ R ^ 2 →
      ∑ x ∈ B, ‖a x‖ ≤ b * R ^ 2 →
      √(operatorSchmidtRank K : ℝ) ≤ exp (r * R ^ 2) →
      let A := normalized (filtered K (regroup e fun j ↦ (w j).Ω))
      renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
        C * R ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_schmidt_moment_bound hq hg hg1
    (α := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨2 * r + 4 * log C + 8 * b, ?_⟩
  intro V W m n _ _ _ _ _ _ L R w e K a N B I J _ _ p d ha h0 hs hw hgap hspec hc hb hr
  have hm (j : W) (hj : (w j).marked = true) : d.moment j ≤ C ^ 2 := by
    obtain ⟨Φ, hΦ0, hΦ1, hzero, hg'⟩ := hgap j
    have hu := h Φ (w j).Ω hΦ0 hΦ1 (w j).unit hzero hg'
    rw [Cut.moment, sq]
    exact mul_le_mul ((hspec j hj).1.sum_le hu) ((hspec j hj).2.sum_le hu)
      (sum_nonneg fun i _ ↦ rpow_nonneg (d.upper j i).prob_nonneg _) (zero_le_one.trans hC)
  refine (renyiEntropy_le p d ha h0 hs hw hC hm hr).trans ?_
  have hcard : ((univ.filter fun j ↦ (w j).marked).card : ℝ) ≤ R ^ 2 := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_right hcard (log_nonneg hC), hb]

end TNLean.MPS.AreaLaw.FilteredWires

end
