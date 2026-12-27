/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.LightCone
public import TNLean.MPS.AreaLaw.FilteredWires.Entropy
public import QICLean.ManyBody.Sites.Product.ProductVector

/-!
# From a physical filter to the marked partition sum

A gate expansion is an equality for the matrix `Kᴴ * K` in the physical
basis. The change of coordinates `e` regroups the sites on the two sides
of the cut into wires. The coefficients of the product terms may be complex.
The squared norm identities are conclusions, for every pin assignment.
-/

@[expose] public section

noncomputable section

open Finset Matrix QuantumCircuit
open scoped Matrix InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V W H m n : Type*} [Fintype W] [Fintype H]
local notation "𝓗" => EuclideanSpace ℂ H

/-- Write a product of wire vectors in the coordinates of the cut. -/
def regroup (e : m × n ≃ (W → H)) (v : W → 𝓗) : m × n → ℂ :=
  (productVector (X := fun _ ↦ H) fun j ↦ (v j).ofLp) ∘ e

/-- The selected physical sector of the product input. -/
def input (e : m × n ≃ (W → H)) {w : W → Wire V 𝓗} (i : ∀ j, (w j).Labels) : m × n → ℂ :=
  regroup e fun j ↦ Wire.sector (i j)

variable [DecidableEq H]

/-- Regroup a product of wire operators into cut coordinates. -/
def onWires (e : m × n ≃ (W → H)) (X : W → 𝓗 →L[ℂ] 𝓗) : Matrix (m × n) (m × n) ℂ :=
  (Matrix.piKronecker (ι := fun _ : W ↦ H) (κ := fun _ : W ↦ H)
    (fun j ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := H)).symm (X j))).submatrix e e

variable [Fintype m] [Fintype n]

theorem regroup_expectation (e : m × n ≃ (W → H)) (v : W → 𝓗) (X : W → 𝓗 →L[ℂ] 𝓗) :
    star (regroup e v) ⬝ᵥ (onWires e X *ᵥ regroup e v) = ∏ j, ⟪v j, X j (v j)⟫_ℂ := by
  classical
  let z : W → H → ℂ := fun j ↦ (v j).ofLp
  let M : W → Matrix H H ℂ := fun j ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := H)).symm (X j)
  let p := productVector (X := fun _ ↦ H) z
  rw [onWires, submatrix_mulVec_equiv]
  have he : regroup e v ∘ e.symm = p := by
    funext a
    change p (e (e.symm a)) = p a
    rw [e.apply_symm_apply]
  rw [he]
  change (star p) ∘ e ⬝ᵥ (piKronecker (ι := fun _ : W ↦ H)
    (κ := fun _ : W ↦ H) M *ᵥ p) ∘ e = _
  rw [comp_equiv_dotProduct_comp_equiv, star_productVector_dotProduct_piKronecker_mulVec]
  refine prod_congr rfl fun j _ ↦ ?_
  have hM : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := H)) (M j) = X j :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := H)).apply_symm_apply _
  rw [← hM, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

omit [DecidableEq H] in
theorem filtered_norm_sq (K : Matrix (m × n) (m × n) ℂ) (v : m × n → ℂ) :
    (↑(‖(filtered K v).toEuclid‖ ^ 2) : ℂ) = star v ⬝ᵥ ((Kᴴ * K) *ᵥ v) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (filtered K v).toEuclid
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct_comm]
  exact_mod_cast h.symm

variable [DecidableEq V] [Fintype V] {w : W → Wire V (EuclideanSpace ℂ H)}
  {e : m × n ≃ (W → H)}
  {K : Matrix (m × n) (m × n) ℂ} {a : V → ℂ}

/-- A physical product-operator expansion, before inserting any sweeps or
vacuum projectors. `G` lists the gate events. The complementary events
are the private clean-cell choices. -/
structure GateExpansion (w : W → Wire V 𝓗) (a : V → ℂ)
    (e : m × n ≃ (W → H)) (K : Matrix (m × n) (m × n) ℂ) where
  G : Finset V
  key : W → Block V 𝓗 → V
  physical : Finset V → W → Block V 𝓗 → 𝓗 →L[ℂ] 𝓗
  privateCells : Private w G key
  gram : Kᴴ * K = ∑ A ∈ G.powerset,
    (∏ x ∈ A, a x) • onWires e (fun j ↦ (w j).physical (physical A j))

namespace GateExpansion

/-- Light-cone and disjointness checks for one pin assignment. -/
def SupportsLabels (p : GateExpansion w a e K) (i : ∀ j, (w j).Labels) : Prop :=
  ∀ (A : Finset V), A ⊆ p.G → ∀ (j : W),
    Wire.Supports (i j) (recombine w p.key a (p.G)ᶜ A j) (p.physical A j)

/-- Exact equality of the complex partition sum and the squared physical norm. -/
theorem partition_eq_norm_sq (p : GateExpansion w a e K) {i : ∀ j, (w j).Labels}
    (hi : p.SupportsLabels i) :
    partition (weight w a i) univ = (↑(‖(filtered K (input e i)).toEuclid‖ ^ 2) : ℂ) := by
  rw [partition_eq_gate_sum p.privateCells, filtered_norm_sq, p.gram, sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, input, regroup_expectation]
  exact congrArg (_ * ·) (prod_congr rfl fun j _ ↦
    Wire.evaluate_eq_physical (hi A (mem_powerset.mp hA) j))

/-- The actual denominator. This specialization uses the original wire vectors. -/
theorem ordinary_eq_norm_sq (p : GateExpansion w a e K)
    (h : p.SupportsLabels fun j ↦ (w j).free) :
    partition (ordinary w a) univ =
      (↑(‖(filtered K (regroup e fun j ↦ (w j).Ω)).toEuclid‖ ^ 2) : ℂ) := by
  simpa only [ordinary, input, Wire.sector_free] using p.partition_eq_norm_sq h

end GateExpansion

end TNLean.MPS.AreaLaw.FilteredWires

end
