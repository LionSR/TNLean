/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoAncillaHamiltonian
public import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoDisorderRemoval
public import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Excited-spectrum operator analysis for `2 × 2` regular PEPS renormalization

This file completes the excited-spectrum operator analysis for disordered-to-fixed-point `2 × 2`
regular `G`-isometric PEPS renormalization on periodic `(2w) × (2h)` tori (`w, h ≥ 2`), building
on:

- `RegularTwoByTwoPlaquetteNoGo`: sharp refutation of literal canonical plaquette-projector
  operator equality `M H_f^{plaq} M† = H_c^{plaq} ⊗ 1 + 1 ⊗ H_anc` (both for arbitrary circuit
  depth at `w = h = 2`, `d ≥ 3` and for every depth-1 blockwise unitary at all `w, h ≥ 2`,
  `d ≥ 2`).
- `RegularTwoByTwoDisorderRemoval`: exact depth-0 disorder removal via on-site unitaries
  `W_f = ⨂_v W_a(v)` on literal `2 × 2` plaquette parent Hamiltonians `H^{plaq}(a)`.
- `RegularTwoByTwoAncillaHamiltonian`: the local commuting-projector ancilla Hamiltonian
  `H_anc^{loc}` (supports `≤ 2`, uniform unit spectral gap) and global projector `H_anc^{proj}`.

Here we establish:
1. **Depth-1 support lifting** (`mem_supportedOperators_fineBlockLift`, `_left`, `_right`):
   conjugating `A ⊗ B` (supported on coarse region `D`) back through the depth-1 renormalization
   unitary `M` produces a fine operator supported on `fineBlockLift tile D` of cardinality
   `4 * D.card`.
2. **Reblocked local finite-range parent Hamiltonian `H_f^{ren}(a)`**
   (`twoByTwoReblockedParentInteraction`, `twoByTwoReblockedParentHamiltonian`): a genuine local
   interaction on `(2w) × (2h)` with all support cardinalities `≤ 16` (`4 × 4` fine
   super-plaquettes, `2 × 2` blocks, and `4 × 2`/`2 × 4` block pairs).
3. **Full-spectrum conjugation**
   (`exists_regularTwoByTwoDisorderedToFixedPoint_excitedSpectrum_of_ancilla`,
   `exists_regularTwoByTwoDisorderedToFixedPoint_excitedSpectrum`): exact operator conjugation
   `M H_f^{ren}(a) M† = H_c(a₀) ⊗ 1 + 1 ⊗ H_anc^{loc}`, locality (`≤ 16`), positivity,
   frustration-freeness, exact common ground space `ker H_f^{ren}(a) = G_f(a) = ker H_f^{plaq}(a)`,
   exact characteristic-polynomial equality and Minkowski-sum `spectrum ℂ`, uniform spectral-gap
   inheritance `γ ↦ min(γ, 1)`, and finite-size two-sided Loewner comparison
   `κ H_f^{ren}(a) ≤ H_f^{plaq}(a) ≤ C H_f^{ren}(a)`.

Source: SCP10, arXiv:1001.3807, Section 5 and Observations 6.5–6.6
(`Papers/1001.3807/paper_v3.tex`, lines 1440–1525, 1859–1915); see
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder MatrixOrder
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

/-! ### Depth-1 support lifting -/

section DepthOneSupportLifting

/-- Fine-site preimage of a coarse region `D` under a `2 × 2` tiling `tile : V × Fin 4 ≃ FV`. -/
def fineBlockLift {V FV : Type*} [DecidableEq FV] (tile : V × Fin 4 ≃ FV) (D : Finset V) :
    Finset FV :=
  (D ×ˢ (Finset.univ : Finset (Fin 4))).image tile

/-- `fineBlockLift tile D` has cardinality `4 * D.card`. -/
theorem card_fineBlockLift {V FV : Type*} [DecidableEq FV] (tile : V × Fin 4 ≃ FV)
    (D : Finset V) : (fineBlockLift tile D).card = 4 * D.card := by
  rw [fineBlockLift, Finset.card_image_of_injective _ tile.injective, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, mul_comm]

private theorem mem_fineBlockLift_iff {V FV : Type*} [DecidableEq FV] (tile : V × Fin 4 ≃ FV)
    (D : Finset V) (p : FV) : p ∈ fineBlockLift tile D ↔ (tile.symm p).1 ∈ D := by
  simp only [fineBlockLift, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Prod.exists]
  exact ⟨fun ⟨v, i, hv, hvi⟩ ↦ by rw [← hvi, tile.symm_apply_apply]; exact hv,
    fun h ↦ ⟨(tile.symm p).1, (tile.symm p).2, h, tile.apply_symm_apply p⟩⟩

/-- Entries of a conjugated tensor product of two placed regional operators.
Source: SCP10, Observation 6.6. -/
private theorem twoByTwoDepthOneRenormMatrix_conj_place_apply {V FV P : Type*} [Fintype V]
    [DecidableEq V] [Fintype FV] [DecidableEq FV] [Fintype P] [DecidableEq P]
    (tile : V × Fin 4 ≃ FV) (Uloc : V → Matrix.unitaryGroup (Fin 4 → P) ℂ) (D : Finset V)
    (AD : Matrix (ManyBody.RegionConfig (fun _ : V ↦ P) D) _ ℂ)
    (BD : Matrix (ManyBody.RegionConfig (fun _ : V ↦ Fin 3 → P) D) _ ℂ) (τ₁ τ₂ : FV → P) :
    let U (v : V) : Matrix (Fin 4 → P) (Fin 4 → P) ℂ := Uloc v
    ((twoByTwoDepthOneRenormMatrix tile Uloc)ᴴ *
        Matrix.kroneckerMap (· * ·) (ManyBody.place D AD) (ManyBody.place D BD) *
        twoByTwoDepthOneRenormMatrix tile Uloc) τ₁ τ₂ =
    (if ∀ p ∉ fineBlockLift tile D, τ₁ p = τ₂ p then (1 : ℂ) else 0) *
    ∑ σ₁ : ManyBody.RegionConfig (fun _ : V ↦ P) D,
      ∑ r₁ : ManyBody.RegionConfig (fun _ : V ↦ Fin 3 → P) D,
        ∑ σ₂ : ManyBody.RegionConfig (fun _ : V ↦ P) D,
          ∑ r₂ : ManyBody.RegionConfig (fun _ : V ↦ Fin 3 → P) D,
            (∏ v : D, star (U v.val (Fin.cons (σ₁ v) (r₁ v)) (fun i ↦ τ₁ (tile (v.val, i))))) *
            AD σ₁ σ₂ * BD r₁ r₂ *
            (∏ v : D, U v.val (Fin.cons (σ₂ v) (r₂ v)) (fun i ↦ τ₂ (tile (v.val, i)))) := by
  intro U
  have hU_mul (v : V) : (U v)ᴴ * U v = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp
      (Uloc v).property
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    ManyBody.place_apply, twoByTwoDepthOneRenormMatrix_apply, Fintype.sum_prod_type,
    Finset.mul_sum, ← mul_assoc]
  let eS := ManyBody.cutEquiv (fun _ : V ↦ P) D
  let eR := ManyBody.cutEquiv (fun _ : V ↦ Fin 3 → P) D
  have hsplit (f : (V → P) → (V → Fin 3 → P) → ℂ) :
      (∑ σ, ∑ r, f σ r) =
      ∑ σD, ∑ σC, ∑ rD, ∑ rC, f (eS.symm (σD, σC)) (eR.symm (rD, rC)) := by
    rw [← eS.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σD _ ↦ Finset.sum_congr rfl fun σC _ ↦ ?_
    rw [← eR.symm.sum_comp, Fintype.sum_prod_type]
  rw [hsplit]
  have hsum_out :
      (∑ σD : ManyBody.RegionConfig (fun _ : V ↦ P) D,
        ∑ σC : ManyBody.ComplConfig (fun _ : V ↦ P) D,
          ∑ rD : ManyBody.RegionConfig (fun _ : V ↦ Fin 3 → P) D,
            ∑ rC : ManyBody.ComplConfig (fun _ : V ↦ Fin 3 → P) D,
              (∑ σ₂ : V → P, ∑ r₂ : V → Fin 3 → P,
                star (∏ v, U v (Fin.cons (eS.symm (σD, σC) v) (eR.symm (rD, rC) v))
                    (fun i ↦ τ₁ (tile (v, i)))) *
                  (if ∀ v ∉ D, eS.symm (σD, σC) v = σ₂ v then
                      AD (fun v ↦ eS.symm (σD, σC) v.val) (fun v ↦ σ₂ v.val) else 0) *
                  (if ∀ v ∉ D, eR.symm (rD, rC) v = r₂ v then
                      BD (fun v ↦ eR.symm (rD, rC) v.val) (fun v ↦ r₂ v.val) else 0) *
                (∏ v, U v (Fin.cons (σ₂ v) (r₂ v)) (fun i ↦ τ₂ (tile (v, i)))))) =
      (∏ v : {v : V // v ∉ D}, ∑ s : P, ∑ r : Fin 3 → P,
          star (U v.val (Fin.cons s r) (fun i ↦ τ₁ (tile (v.val, i)))) *
            U v.val (Fin.cons s r) (fun i ↦ τ₂ (tile (v.val, i)))) *
      ∑ σD, ∑ rD, ∑ σ₂D, ∑ r₂D,
        (∏ v : D, star (U v.val (Fin.cons (σD v) (rD v)) (fun i ↦ τ₁ (tile (v.val, i))))) *
        AD σD σ₂D * BD rD r₂D *
        (∏ v : D, U v.val (Fin.cons (σ₂D v) (r₂D v)) (fun i ↦ τ₂ (tile (v.val, i)))) := by
    have hinner (σD σC rD rC) :
        (∑ σ₂ : V → P, ∑ r₂ : V → Fin 3 → P,
          star (∏ v, U v (Fin.cons (eS.symm (σD, σC) v) (eR.symm (rD, rC) v))
              (fun i ↦ τ₁ (tile (v, i)))) *
            (if ∀ v ∉ D, eS.symm (σD, σC) v = σ₂ v then
                AD (fun v ↦ eS.symm (σD, σC) v.val) (fun v ↦ σ₂ v.val) else 0) *
            (if ∀ v ∉ D, eR.symm (rD, rC) v = r₂ v then
                BD (fun v ↦ eR.symm (rD, rC) v.val) (fun v ↦ r₂ v.val) else 0) *
          (∏ v, U v (Fin.cons (σ₂ v) (r₂ v)) (fun i ↦ τ₂ (tile (v, i))))) =
        (∏ v : {v : V // v ∉ D},
          star (U v.val (Fin.cons (σC v) (rC v)) (fun i ↦ τ₁ (tile (v.val, i)))) *
            U v.val (Fin.cons (σC v) (rC v)) (fun i ↦ τ₂ (tile (v.val, i)))) *
        ∑ σ₂D, ∑ r₂D,
          (∏ v : D, star (U v.val (Fin.cons (σD v) (rD v)) (fun i ↦ τ₁ (tile (v.val, i))))) *
          AD σD σ₂D * BD rD r₂D *
          (∏ v : D, U v.val (Fin.cons (σ₂D v) (r₂D v)) (fun i ↦ τ₂ (tile (v.val, i)))) := by
      rw [hsplit]
      have hsum_eq : ∀ (σ₂D : ManyBody.RegionConfig (fun _ : V ↦ P) D)
          (σ₂C : ManyBody.ComplConfig (fun _ : V ↦ P) D)
          (r₂D : ManyBody.RegionConfig (fun _ : V ↦ Fin 3 → P) D)
          (r₂C : ManyBody.ComplConfig (fun _ : V ↦ Fin 3 → P) D),
          ((∀ v ∉ D, eS.symm (σD, σC) v = eS.symm (σ₂D, σ₂C) v) ↔ σ₂C = σC) ∧
          ((∀ v ∉ D, eR.symm (rD, rC) v = eR.symm (r₂D, r₂C) v) ↔ r₂C = rC) := fun _ _ _ _ ↦
        ⟨⟨fun h ↦ funext fun v ↦ by
            have hv := h v.val v.property
            simpa [eS, ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property] using hv.symm,
          fun h v hv ↦ by rw [h, ManyBody.cutEquiv_symm_apply_not_mem _ _ hv,
            ManyBody.cutEquiv_symm_apply_not_mem _ _ hv]⟩,
         ⟨fun h ↦ funext fun v ↦ by
            have hv := h v.val v.property
            simpa [eR, ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property] using hv.symm,
          fun h v hv ↦ by rw [h, ManyBody.cutEquiv_symm_apply_not_mem _ _ hv,
            ManyBody.cutEquiv_symm_apply_not_mem _ _ hv]⟩⟩
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ₂D _ ↦ ?_
      rw [Finset.sum_eq_single σC (fun σ₂C _ hne ↦ Finset.sum_eq_zero fun r₂D _ ↦
        Finset.sum_eq_zero fun r₂C _ ↦ by simp [(hsum_eq σ₂D σ₂C r₂D r₂C).1.not.mpr hne])
        (by simp)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂D _ ↦ ?_
      rw [Finset.sum_eq_single rC (fun r₂C _ hne ↦ by
        simp [(hsum_eq σ₂D σC r₂D r₂C).2.not.mpr hne]) (by simp)]
      have hS_true : ∀ v ∉ D, eS.symm (σD, σC) v = eS.symm (σ₂D, σC) v :=
        (hsum_eq σ₂D σC r₂D rC).1.mpr rfl
      have hR_true : ∀ v ∉ D, eR.symm (rD, rC) v = eR.symm (r₂D, rC) v :=
        (hsum_eq σ₂D σC r₂D rC).2.mpr rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hS_true h,
        ite_eq_left_iff.mpr fun h ↦ absurd hR_true h]
      simp only [star_prod]
      have hresS (a : ManyBody.RegionConfig (fun _ : V ↦ P) D)
          (b : ManyBody.ComplConfig (fun _ : V ↦ P) D) :
          (fun v : D ↦ eS.symm (a, b) v.val) = a :=
        funext fun v ↦ ManyBody.cutEquiv_symm_apply_mem a b v.property
      have hresR (a : ManyBody.RegionConfig (fun _ : V ↦ Fin 3 → P) D)
          (b : ManyBody.ComplConfig (fun _ : V ↦ Fin 3 → P) D) :
          (fun v : D ↦ eR.symm (a, b) v.val) = a :=
        funext fun v ↦ ManyBody.cutEquiv_symm_apply_mem a b v.property
      rw [hresS, hresS, hresR, hresR]
      have hprod_split (f : V → ℂ) :
          (∏ v : V, f v) = (∏ v : D, f v.val) * (∏ v : {v : V // v ∉ D}, f v.val) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun v ↦ v ∈ D) f]
        congr 1; exact Finset.prod_congr (by ext x; simp) fun _ _ ↦ rfl
      rw [hprod_split, hprod_split, Finset.prod_mul_distrib]
      have hD1 : (∏ v : D,
            star (U v.val (Fin.cons (eS.symm (σD, σC) v.val) (eR.symm (rD, rC) v.val))
              (fun i ↦ τ₁ (tile (v.val, i))))) =
          ∏ v : D, star (U v.val (Fin.cons (σD v) (rD v)) (fun i ↦ τ₁ (tile (v.val, i)))) :=
        Finset.prod_congr rfl fun v _ ↦ by
          rw [ManyBody.cutEquiv_symm_apply_mem _ _ v.property,
            ManyBody.cutEquiv_symm_apply_mem _ _ v.property]
      have hC1 : (∏ v : {v : V // v ∉ D},
            star (U v.val (Fin.cons (eS.symm (σD, σC) v.val) (eR.symm (rD, rC) v.val))
              (fun i ↦ τ₁ (tile (v.val, i))))) =
          ∏ v : {v : V // v ∉ D},
            star (U v.val (Fin.cons (σC v) (rC v)) (fun i ↦ τ₁ (tile (v.val, i)))) :=
        Finset.prod_congr rfl fun v _ ↦ by
          rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property,
            ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property]
      have hD2 : (∏ v : D,
            U v.val (Fin.cons (eS.symm (σ₂D, σC) v.val) (eR.symm (r₂D, rC) v.val))
              (fun i ↦ τ₂ (tile (v.val, i)))) =
          ∏ v : D, U v.val (Fin.cons (σ₂D v) (r₂D v)) (fun i ↦ τ₂ (tile (v.val, i))) :=
        Finset.prod_congr rfl fun v _ ↦ by
          rw [ManyBody.cutEquiv_symm_apply_mem _ _ v.property,
            ManyBody.cutEquiv_symm_apply_mem _ _ v.property]
      have hC2 : (∏ v : {v : V // v ∉ D},
            U v.val (Fin.cons (eS.symm (σ₂D, σC) v.val) (eR.symm (r₂D, rC) v.val))
              (fun i ↦ τ₂ (tile (v.val, i)))) =
          ∏ v : {v : V // v ∉ D},
            U v.val (Fin.cons (σC v) (rC v)) (fun i ↦ τ₂ (tile (v.val, i))) :=
        Finset.prod_congr rfl fun v _ ↦ by
          rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property,
            ManyBody.cutEquiv_symm_apply_not_mem _ _ v.property]
      rw [hD1, hC1, hD2, hC2]; ring
    simp_rw [hinner]
    have hcomm :
        (∑ σD : ManyBody.RegionConfig (fun _ : V ↦ P) D,
          ∑ σC : ManyBody.ComplConfig (fun _ : V ↦ P) D,
            ∑ rD : ManyBody.RegionConfig (fun _ : V ↦ Fin 3 → P) D,
              ∑ rC : ManyBody.ComplConfig (fun _ : V ↦ Fin 3 → P) D,
          (∏ v : {v : V // v ∉ D},
            star (U v.val (Fin.cons (σC v) (rC v)) (fun i ↦ τ₁ (tile (v.val, i)))) *
              U v.val (Fin.cons (σC v) (rC v)) (fun i ↦ τ₂ (tile (v.val, i)))) *
          ∑ σ₂D, ∑ r₂D,
            (∏ v : D, star (U v.val (Fin.cons (σD v) (rD v)) (fun i ↦ τ₁ (tile (v.val, i))))) *
            AD σD σ₂D * BD rD r₂D *
            (∏ v : D, U v.val (Fin.cons (σ₂D v) (r₂D v)) (fun i ↦ τ₂ (tile (v.val, i))))) =
        (∑ σC : ManyBody.ComplConfig (fun _ : V ↦ P) D,
          ∑ rC : ManyBody.ComplConfig (fun _ : V ↦ Fin 3 → P) D, ∏ v : {v : V // v ∉ D},
          star (U v.val (Fin.cons (σC v) (rC v)) (fun i ↦ τ₁ (tile (v.val, i)))) *
            U v.val (Fin.cons (σC v) (rC v)) (fun i ↦ τ₂ (tile (v.val, i)))) *
        ∑ σD : ManyBody.RegionConfig (fun _ : V ↦ P) D,
          ∑ rD : ManyBody.RegionConfig (fun _ : V ↦ Fin 3 → P) D, ∑ σ₂D, ∑ r₂D,
          (∏ v : D, star (U v.val (Fin.cons (σD v) (rD v)) (fun i ↦ τ₁ (tile (v.val, i))))) *
          AD σD σ₂D * BD rD r₂D *
          (∏ v : D, U v.val (Fin.cons (σ₂D v) (r₂D v)) (fun i ↦ τ₂ (tile (v.val, i)))) := by
      simp_rw [← Finset.sum_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σD _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun rD _ ↦ ?_
      simp_rw [← Finset.sum_mul]
    rw [hcomm]; congr 1
    rw [Fintype.prod_sum]; simp_rw [Fintype.prod_sum]
  have hcomp :
      (∏ v : {v : V // v ∉ D}, ∑ s : P, ∑ r : Fin 3 → P,
          star (U v.val (Fin.cons s r) (fun i ↦ τ₁ (tile (v.val, i)))) *
            U v.val (Fin.cons s r) (fun i ↦ τ₂ (tile (v.val, i)))) =
      if ∀ p ∉ fineBlockLift tile D, τ₁ p = τ₂ p then (1 : ℂ) else 0 := by
    have hfac (v : {v : V // v ∉ D}) :
        (∑ s : P, ∑ r : Fin 3 → P,
          star (U v.val (Fin.cons s r) (fun i ↦ τ₁ (tile (v.val, i)))) *
            U v.val (Fin.cons s r) (fun i ↦ τ₂ (tile (v.val, i)))) =
        if (fun i : Fin 4 ↦ τ₁ (tile (v.val, i))) = (fun i : Fin 4 ↦ τ₂ (tile (v.val, i)))
        then (1 : ℂ) else 0 := by
      have h0 := congrFun (congrFun (hU_mul v.val) (fun i ↦ τ₁ (tile (v.val, i))))
        (fun i ↦ τ₂ (tile (v.val, i)))
      rw [Matrix.mul_apply, Matrix.one_apply, ← (twoByTwoBlockSplitEquiv P).symm.sum_comp,
        Fintype.sum_prod_type] at h0
      simpa only [Matrix.conjTranspose_apply, twoByTwoBlockSplitEquiv, Equiv.symm_symm,
        Fin.consEquiv_apply] using h0
    simp_rw [hfac, Fintype.prod_boole]
    refine if_congr ⟨fun h p hp ↦ ?_, fun h v ↦ funext fun i ↦ ?_⟩ rfl rfl
    · have hv : (tile.symm p).1 ∉ D := fun hd ↦ hp ((mem_fineBlockLift_iff tile D p).mpr hd)
      simpa [tile.apply_symm_apply] using congrFun (h ⟨(tile.symm p).1, hv⟩) (tile.symm p).2
    · exact h (tile (v.val, i)) fun hp ↦ v.property <| by
        simpa [tile.symm_apply_apply] using (mem_fineBlockLift_iff tile D _).mp hp
  rw [hsum_out, hcomp]; simp_rw [Finset.mul_sum, ← mul_assoc]

/-- **Depth-1 support lifting:** conjugating `A ⊗ B` (both supported on coarse region `D`) back
through `twoByTwoDepthOneRenormMatrix tile Uloc` yields a fine operator supported on
`fineBlockLift tile D`. Source: SCP10, Observation 6.6. -/
theorem mem_supportedOperators_fineBlockLift {V FV P : Type*} [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] [Fintype P] [DecidableEq P]
    (tile : V × Fin 4 ≃ FV) (Uloc : V → Matrix.unitaryGroup (Fin 4 → P) ℂ) (D : Finset V)
    {A : Matrix (V → P) (V → P) ℂ} {B : Matrix (V → Fin 3 → P) (V → Fin 3 → P) ℂ}
    (hA : A ∈ ManyBody.supportedOperators (fun _ : V ↦ P) D)
    (hB : B ∈ ManyBody.supportedOperators (fun _ : V ↦ Fin 3 → P) D) :
    let M := twoByTwoDepthOneRenormMatrix tile Uloc
    Mᴴ * Matrix.kroneckerMap (· * ·) A B * M ∈
      ManyBody.supportedOperators (fun _ : FV ↦ P) (fineBlockLift tile D) := by
  dsimp only
  obtain ⟨AD, rfl⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hA
  obtain ⟨BD, rfl⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hB
  have hentry := twoByTwoDepthOneRenormMatrix_conj_place_apply tile Uloc D AD BD
  dsimp only at hentry
  rw [ManyBody.mem_supportedOperators_iff]; refine ⟨fun τ₁ τ₂ ⟨p, hp, hne⟩ ↦ ?_, ?_⟩
  · rw [hentry]
    simp only [show ¬ ∀ q ∉ fineBlockLift tile D, τ₁ q = τ₂ q from fun h ↦ hne (h p hp),
      ↓reduceIte, zero_mul]
  · intro τ₁ τ₂ τ₁' τ₂' h1 h2 hout hout'
    rw [hentry, hentry, ite_eq_left_iff.mpr fun h ↦ absurd hout h,
      ite_eq_left_iff.mpr fun h ↦ absurd hout' h, one_mul, one_mul]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
      Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    have hD1 (v : D) : (fun i : Fin 4 ↦ τ₁ (tile (v.val, i))) = fun i ↦ τ₁' (tile (v.val, i)) :=
      funext fun i ↦ h1 _ ((mem_fineBlockLift_iff tile D _).mpr (by simp))
    have hD2 (v : D) : (fun i : Fin 4 ↦ τ₂ (tile (v.val, i))) = fun i ↦ τ₂' (tile (v.val, i)) :=
      funext fun i ↦ h2 _ ((mem_fineBlockLift_iff tile D _).mpr (by simp))
    simp_rw [hD1, hD2]

/-- Left specialization of depth-1 support lifting: `M† (A ⊗ 1) M` is supported on
`fineBlockLift tile D`. Source: SCP10, Observation 6.6. -/
theorem mem_supportedOperators_fineBlockLift_left {V FV P : Type*} [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] [Fintype P] [DecidableEq P]
    (tile : V × Fin 4 ≃ FV) (Uloc : V → Matrix.unitaryGroup (Fin 4 → P) ℂ) (D : Finset V)
    {A : Matrix (V → P) (V → P) ℂ}
    (hA : A ∈ ManyBody.supportedOperators (fun _ : V ↦ P) D) :
    let M := twoByTwoDepthOneRenormMatrix tile Uloc
    Mᴴ * Matrix.kroneckerMap (· * ·) A (1 : Matrix (V → Fin 3 → P) (V → Fin 3 → P) ℂ) * M ∈
      ManyBody.supportedOperators (fun _ : FV ↦ P) (fineBlockLift tile D) :=
  mem_supportedOperators_fineBlockLift tile Uloc D hA (Subalgebra.one_mem _)

/-- Right specialization of depth-1 support lifting: `M† (1 ⊗ B) M` is supported on
`fineBlockLift tile D`. Source: SCP10, Observation 6.6. -/
theorem mem_supportedOperators_fineBlockLift_right {V FV P : Type*} [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] [Fintype P] [DecidableEq P]
    (tile : V × Fin 4 ≃ FV) (Uloc : V → Matrix.unitaryGroup (Fin 4 → P) ℂ) (D : Finset V)
    {B : Matrix (V → Fin 3 → P) (V → Fin 3 → P) ℂ}
    (hB : B ∈ ManyBody.supportedOperators (fun _ : V ↦ Fin 3 → P) D) :
    let M := twoByTwoDepthOneRenormMatrix tile Uloc
    Mᴴ * Matrix.kroneckerMap (· * ·) (1 : Matrix (V → P) (V → P) ℂ) B * M ∈
      ManyBody.supportedOperators (fun _ : FV ↦ P) (fineBlockLift tile D) :=
  mem_supportedOperators_fineBlockLift tile Uloc D (Subalgebra.one_mem _) hB

end DepthOneSupportLifting

/-! ### Reblocked local finite-range parent Hamiltonian and its full spectrum -/

section TorusReblockedSpectrum

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

local instance : Fact (1 < width * 2) := ⟨by have := Fact.out (p := 1 < width); omega⟩
local instance : Fact (1 < height * 2) := ⟨by have := Fact.out (p := 1 < height); omega⟩

local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)
local notation "RP" => RegionPhysicalConfig (d := d)
local notation "RegIso" => fun (t : (Fin 4 → G) → Fin d → ℂ) ↦
  IsGIsometric (regularLegRepresentation (G := G) (Fin 4)) (regularSiteMap t)
local notation "Ωanc" => twoByTwoEmbeddedBellState (width := width) (height := height)

/-- Fine-lattice supports of the reblocked local parent interaction: `4 × 4` fine super-plaquettes
(`16` sites), `2 × 2` blocks (`4` sites), and `4 × 2`/`2 × 4` block pairs (`≤ 8` sites).
Source: SCP10, Observations 6.5–6.6. -/
def twoByTwoReblockedParentSupport : TV ⊕ (TV ⊕ TB) → Finset FV
  | Sum.inl q =>
      fineBlockLift (kitaevPeriodicTilingEquiv (width := width) (height := height)) (PR q)
  | Sum.inr i =>
      fineBlockLift (kitaevPeriodicTilingEquiv (width := width) (height := height))
        (twoByTwoLocalAncillaSupport (width := width) (height := height) i)

/-- Every support region of `twoByTwoReblockedParentSupport` has cardinality at most `16`. -/
theorem card_twoByTwoReblockedParentSupport_le_sixteen (j : TV ⊕ (TV ⊕ TB)) :
    (twoByTwoReblockedParentSupport (width := width) (height := height) j).card ≤ 16 := by
  cases j with
  | inl q =>
    rw [twoByTwoReblockedParentSupport, card_fineBlockLift, torusLabelledPlaquetteRegion_card]
  | inr i =>
    rw [twoByTwoReblockedParentSupport, card_fineBlockLift]
    have hle := card_twoByTwoLocalAncillaSupport_le_two (width := width) (height := height) i
    omega

/-- Reblocked local finite-range parent interaction on `(2w) × (2h)` conjugating
`H_c ⊗ 1 + 1 ⊗ H_anc^{loc}` back through the depth-1 renormalization unitary `M`.
Source: SCP10, Section 5 and Observations 6.5–6.6. -/
def twoByTwoReblockedParentInteraction
    (Uloc : TV → Matrix.unitaryGroup (Fin 4 → Fin d) ℂ)
    (Pc : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (ι : (Fin 4 → G) ↪ (Fin 3 → Fin d)) :
    ManyBody.Interaction (fun _ : FV ↦ Fin d)
      (twoByTwoReblockedParentSupport (width := width) (height := height)) where
  term
    | Sum.inl q =>
        let M := twoByTwoDepthOneRenormMatrix
          (kitaevPeriodicTilingEquiv (width := width) (height := height)) Uloc
        Mᴴ * Matrix.kroneckerMap (· * ·)
          (ManyBody.place (X := fun _ : TV ↦ Fin d) (PR q) (Pc q))
          (1 : Matrix (TV → Fin 3 → Fin d) (TV → Fin 3 → Fin d) ℂ) * M
    | Sum.inr i =>
        let M := twoByTwoDepthOneRenormMatrix
          (kitaevPeriodicTilingEquiv (width := width) (height := height)) Uloc
        Mᴴ * Matrix.kroneckerMap (· * ·) (1 : Matrix (TV → Fin d) (TV → Fin d) ℂ)
          ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i) * M
  mem
    | Sum.inl q => mem_supportedOperators_fineBlockLift_left _ Uloc (PR q)
        (ManyBody.place_mem_supportedOperators (X := fun _ : TV ↦ Fin d) (D := PR q) (Pc q))
    | Sum.inr i => mem_supportedOperators_fineBlockLift_right _ Uloc
        (twoByTwoLocalAncillaSupport i) ((twoByTwoLocalAncillaInteraction ι).mem i)

/-- Reblocked local finite-range parent Hamiltonian `H_f^{ren}` on `(2w) × (2h)`. SCP10, 6.6. -/
def twoByTwoReblockedParentHamiltonian
    (Uloc : TV → Matrix.unitaryGroup (Fin 4 → Fin d) ℂ)
    (Pc : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (ι : (Fin 4 → G) ↪ (Fin 3 → Fin d)) : Matrix (FV → Fin d) (FV → Fin d) ℂ :=
  (twoByTwoReblockedParentInteraction (width := width) (height := height) Uloc Pc ι).hamiltonian

omit [Fact (1 < width)] [Fact (1 < height)] [Group G] in
/-- Exact operator conjugation `M H_f^{ren} M† = H_c ⊗ 1 + 1 ⊗ H_anc^{loc}`. SCP10, Obs. 6.6. -/
theorem twoByTwoReblockedParentHamiltonian_conj
    (Uloc : TV → Matrix.unitaryGroup (Fin 4 → Fin d) ℂ)
    (Pc : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (ι : (Fin 4 → G) ↪ (Fin 3 → Fin d)) :
    let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
    let M := twoByTwoDepthOneRenormMatrix tile Uloc
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
    let Hanc := twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι
    M * twoByTwoReblockedParentHamiltonian (width := width) (height := height) Uloc Pc ι * Mᴴ =
      Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc := by
  dsimp only
  let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
  let M := twoByTwoDepthOneRenormMatrix tile Uloc
  let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
  let Hanc := twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι
  let S := Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc
  have hM := twoByTwoDepthOneRenormMatrix_isUnitaryBetween tile Uloc
  have hsum :
      twoByTwoReblockedParentHamiltonian (width := width) (height := height) Uloc Pc ι =
      Mᴴ * S * M := by
    rw [twoByTwoReblockedParentHamiltonian, ManyBody.Interaction.hamiltonian, Fintype.sum_sum_type]
    change (∑ q : TV, Mᴴ * Matrix.kroneckerMap (· * ·)
          (ManyBody.place (X := fun _ : TV ↦ Fin d) (PR q) (Pc q)) 1 * M) +
        (∑ i : TV ⊕ TB, Mᴴ * Matrix.kroneckerMap (· * ·) 1
          ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i) * M) =
      Mᴴ * S * M
    rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.mul_sum,
      ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
    simp only [S, Hc, Hanc, ManyBody.Interaction.hamiltonian_ofPlace,
      twoByTwoLocalAncillaHamiltonian, ManyBody.Interaction.hamiltonian, Matrix.add_apply,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [hsum]
  calc M * (Mᴴ * S * M) * Mᴴ = (M * Mᴴ) * S * (M * Mᴴ) := by simp only [Matrix.mul_assoc]
    _ = S := by rw [hM.2, Matrix.one_mul, Matrix.mul_one]

private theorem ker_kronecker_tensorSum_of_ker_singleton {C Anc : Type*} [Fintype C]
    [DecidableEq C] [Fintype Anc] [DecidableEq Anc]
    {Hc : Matrix C C ℂ} {Hanc : Matrix Anc Anc ℂ} {Ω : EuclideanSpace ℂ Anc}
    (hHc : Hc.PosSemidef) (hHanc : Hanc.PosSemidef) (hΩ : ‖Ω‖ = 1)
    (hkerA : (Matrix.toEuclideanLin Hanc).ker = ℂ ∙ Ω) :
    (Matrix.toEuclideanLin
      (Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc)).ker =
      Submodule.map (physicalStateProductRight Ω) (Matrix.toEuclideanLin Hc).ker := by
  have hHc1 := hHc.kronecker (Matrix.PosSemidef.one (n := Anc) (R := ℂ))
  have h1Ha := (Matrix.PosSemidef.one (n := C) (R := ℂ)).kronecker hHanc
  have hHancΩ : Hanc *ᵥ Ω.ofLp = 0 := by
    have hmem : Ω ∈ (Matrix.toEuclideanLin Hanc).ker := by
      rw [hkerA]; exact Submodule.mem_span_singleton_self Ω
    exact congrArg WithLp.ofLp hmem
  ext ψ; simp only [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro h0
    have hsum0 : Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ ψ.ofLp +
        Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ ψ.ofLp = 0 := by
      rw [← Matrix.add_mulVec]; exact congrArg WithLp.ofLp h0
    have hq0 : star ψ.ofLp ⬝ᵥ (Matrix.kroneckerMap (· * ·) Hc 1 *ᵥ ψ.ofLp) +
        star ψ.ofLp ⬝ᵥ (Matrix.kroneckerMap (· * ·) 1 Hanc *ᵥ ψ.ofLp) = 0 := by
      rw [← dotProduct_add, hsum0, dotProduct_zero]
    obtain ⟨hq1, hq2⟩ := (add_eq_zero_iff_of_nonneg (hHc1.dotProduct_mulVec_nonneg ψ.ofLp)
      (h1Ha.dotProduct_mulVec_nonneg ψ.ofLp)).mp hq0
    have hA0 : Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ ψ.ofLp = 0 :=
      hHc1.dotProduct_mulVec_zero_iff.mp hq1
    have hB0 : Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ ψ.ofLp = 0 :=
      h1Ha.dotProduct_mulVec_zero_iff.mp hq2
    have hslice (c : C) : ∃ z : ℂ, ∀ r : Anc, ψ.ofLp (c, r) = z * Ω.ofLp r := by
      have hmem : WithLp.toLp 2 (fun r ↦ ψ.ofLp (c, r)) ∈ (Matrix.toEuclideanLin Hanc).ker := by
        rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2; funext r
        simpa [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
          Matrix.one_apply, ite_mul, one_mul, zero_mul] using congrFun hB0 (c, r)
      rw [hkerA, Submodule.mem_span_singleton] at hmem
      obtain ⟨z, hz⟩ := hmem
      exact ⟨z, fun r ↦ by
        simpa [smul_eq_mul] using (congrFun (congrArg WithLp.ofLp hz) r).symm⟩
    choose φ hφ using hslice
    refine ⟨WithLp.toLp 2 φ, ?_, WithLp.ofLp_injective 2 <| funext fun ⟨c, r⟩ ↦ (hφ c r).symm⟩
    apply WithLp.ofLp_injective 2; funext c
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Anc, Ω.ofLp r₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have : Ω = 0 := WithLp.ofLp_injective 2 (funext hall); simp [this] at hΩ
    have hcr := congrFun hA0 (c, r₀)
    have hmul : (Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ ψ.ofLp) (c, r₀) =
        (Hc *ᵥ φ) c * Ω.ofLp r₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, hφ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
      simp only [↓reduceIte]; ring
    rw [hmul] at hcr; exact (mul_eq_zero.mp hcr).resolve_right hr₀
  · rintro ⟨φ, hφ, rfl⟩; apply WithLp.ofLp_injective 2
    change (Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc) *ᵥ
      (physicalStateProduct φ Ω).ofLp = 0
    rw [Matrix.add_mulVec]; funext ⟨c, r⟩
    have h1 : (Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ
        (physicalStateProduct φ Ω).ofLp) (c, r) = 0 := by
      have hsum : (Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) *ᵥ
          (physicalStateProduct φ Ω).ofLp) (c, r) = (Hc *ᵥ φ.ofLp) c * Ω.ofLp r := by
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
          Matrix.one_apply, physicalStateProduct, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [Ne.symm hr']) (by simp)]
        simp only [↓reduceIte]; ring
      have hφ' : Hc *ᵥ φ.ofLp = 0 := congrArg WithLp.ofLp hφ
      rw [hsum, hφ']; simp
    have h2 : (Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ
        (physicalStateProduct φ Ω).ofLp) (c, r) = 0 := by
      have hsum : (Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc *ᵥ
          (physicalStateProduct φ Ω).ofLp) (c, r) = φ.ofLp c * (Hanc *ᵥ Ω.ofLp) r := by
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
          Matrix.one_apply, physicalStateProduct, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [Ne.symm hc']) (by simp)]
        simp only [↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, hHancΩ]; simp
    rw [Pi.add_apply, h1, h2, add_zero]; rfl

/-- **Parametric excited-spectrum conjugation (`width, height ≥ 2`):** for any PSD ancilla
Hamiltonian `H_anc(ι)` with unique ground state `Ω_anc(ι)` (covering both `H_anc^{loc}` and
`H_anc^{proj}`), pulling `H_c(a₀) ⊗ 1 + 1 ⊗ H_anc(ι)` back through the depth-1 renormalization
unitary yields exact operator equality, common ground space `G_f(a) = ker H_f^{plaq}(a)`, exact
`charpoly` and Minkowski-sum `spectrum ℂ`, spectral-gap inheritance (`min γ δ`), and finite-size
two-sided Loewner equivalence with `H_f^{plaq}(a)`. Source: SCP10, §5 and Obs. 6.5–6.6. -/
theorem exists_regularTwoByTwoDisorderedToFixedPoint_excitedSpectrum_of_ancilla
    (a : FV → (Fin 4 → G) → Fin d → ℂ) (ha : ∀ p, RegIso (a p))
    (a₀ : (Fin 4 → G) → Fin d → ℂ) (ha₀ : RegIso a₀)
    (Pc : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hPc : ∀ q, IsTorusLabelledPlaquetteParent (fun t r d' l ↦ a₀ ![t, r, d', l]) q (Pc q))
    (Hanc : ((Fin 4 → G) ↪ (Fin 3 → Fin d)) →
      Matrix (TV → Fin 3 → Fin d) (TV → Fin 3 → Fin d) ℂ)
    (hHanc : ∀ ι, (Hanc ι).PosSemidef ∧ (Matrix.toEuclideanLin (Hanc ι)).ker = ℂ ∙ Ωanc ι) :
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
    let Hplaq := torusLabelledPlaquetteHamiltonianHet a
    let Gf := torusCommutingClosureSubspaceHet a; let Gc := (Matrix.toEuclideanLin Hc).ker
    ∃ ι : (Fin 4 → G) ↪ (Fin 3 → Fin d), ∃ Uloc : TV → Matrix.unitaryGroup (Fin 4 → Fin d) ℂ,
      let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
      let M := twoByTwoDepthOneRenormMatrix tile Uloc
      let Hren :=
        Mᴴ * (Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 (Hanc ι)) * M
      let projF := Gf.starProjectionMatrix
      let projC := Gc.starProjectionMatrix
      M.IsUnitaryBetween ∧
        M * Hren * Mᴴ =
          Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 (Hanc ι) ∧
        Hren.PosSemidef ∧
        (Matrix.toEuclideanLin Hren).ker = Gf ∧
        (Matrix.toEuclideanLin Hren).ker = (Matrix.toEuclideanLin Hplaq).ker ∧
        Hren.charpoly =
          (Matrix.kroneckerMap (· * ·) Hc 1 +
            Matrix.kroneckerMap (· * ·) 1 (Hanc ι)).charpoly ∧
        spectrum ℂ Hren =
          {z : ℂ | ∃ x ∈ spectrum ℂ Hc, ∃ y ∈ spectrum ℂ (Hanc ι), z = x + y} ∧
        (∀ γ δ : ℝ, (γ : ℂ) • (1 - projC) ≤ Hc →
          (δ : ℂ) • twoByTwoGlobalAncillaProjector (width := width) (height := height) ι ≤
            Hanc ι →
          ((min γ δ : ℝ) : ℂ) • (1 - projF) ≤ Hren) ∧
        ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ (κ : ℂ) • Hren ≤ Hplaq ∧ Hplaq ≤ (C : ℂ) • Hren := by
  dsimp only
  let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
  let Hplaq := torusLabelledPlaquetteHamiltonianHet a
  let Gf := torusCommutingClosureSubspaceHet a; let Gc := (Matrix.toEuclideanLin Hc).ker
  obtain ⟨_, _, _, _, ι, Uloc, hM, hω, hmap, hproj, _⟩ :=
    exists_regularTwoByTwoDisorderedToFixedPoint_groundSector (width := width) (height := height)
      a ha a₀ ha₀ Pc hPc
  obtain ⟨_, _, _, _, _, _, _, hHplaq_psd, _, hker_plaq⟩ :=
    exists_onSiteUnitary_conj_torusLabelledPlaquetteHamiltonianHet a ha a₀ ha₀
  let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
  let Uren := twoByTwoDepthOneRenormUnitary tile Uloc
  let M := twoByTwoDepthOneRenormMatrix tile Uloc
  let S := Matrix.kroneckerMap (· * ·) Hc
      (1 : Matrix (TV → Fin 3 → Fin d) (TV → Fin 3 → Fin d) ℂ) +
    Matrix.kroneckerMap (· * ·) (1 : Matrix (TV → Fin d) (TV → Fin d) ℂ) (Hanc ι)
  let Hren := Mᴴ * S * M
  have hHc_psd : Hc.PosSemidef := by
    rw [show Hc = ∑ q : TV, ManyBody.place (X := fun _ : TV ↦ Fin d) (PR q) (Pc q) from
      ManyBody.Interaction.hamiltonian_ofPlace _ _]
    have hsum : ∀ s : Finset TV,
        (∑ q ∈ s, ManyBody.place (X := fun _ : TV ↦ Fin d) (PR q) (Pc q)).PosSemidef := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | @insert q t hq ih =>
        rw [Finset.sum_insert hq]
        exact (ManyBody.posSemidef_place (hPc q).1).add ih
    exact hsum Finset.univ
  have hS_psd : S.PosSemidef :=
    (hHc_psd.kronecker Matrix.PosSemidef.one).add (Matrix.PosSemidef.one.kronecker (hHanc ι).1)
  have hconj : M * Hren * Mᴴ = S := by
    calc M * (Mᴴ * S * M) * Mᴴ = (M * Mᴴ) * S * (M * Mᴴ) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hM.2, Matrix.one_mul, Matrix.mul_one]
  have hHren_psd : Hren.PosSemidef := hS_psd.conjTranspose_mul_mul_same M
  have hkerS :
      (Matrix.toEuclideanLin S).ker = Submodule.map (physicalStateProductRight (Ωanc ι)) Gc :=
    ker_kronecker_tensorSum_of_ker_singleton hHc_psd (hHanc ι).1 hω (hHanc ι).2
  have hker_ren : (Matrix.toEuclideanLin Hren).ker = Gf := by
    have hM_lin : Matrix.toEuclideanLin M = Uren.toLinearMap := LinearEquiv.apply_symm_apply _ _
    have hmap_ker : Submodule.map Uren.toLinearMap (Matrix.toEuclideanLin Hren).ker =
        (Matrix.toEuclideanLin S).ker := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨x, hx, rfl⟩; apply WithLp.ofLp_injective 2
        have hx' : Hren *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
        have hMx : (Uren x).ofLp = M *ᵥ x.ofLp :=
          congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe hM_lin.symm) x)
        change S *ᵥ (Uren x).ofLp = 0; rw [hMx, ← hconj, Matrix.mulVec_mulVec,
          Matrix.mul_assoc (M * Hren), hM.1, Matrix.mul_one, ← Matrix.mulVec_mulVec,
          hx', Matrix.mulVec_zero]
      · intro hy; refine ⟨Uren.symm y, ?_, Uren.apply_symm_apply y⟩
        apply WithLp.ofLp_injective 2
        have hy' : S *ᵥ y.ofLp = 0 := congrArg WithLp.ofLp hy
        have hMsy : M *ᵥ (Uren.symm y).ofLp = y.ofLp := by
          have := congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe hM_lin) (Uren.symm y))
          simpa using this
        change Hren *ᵥ (Uren.symm y).ofLp = 0
        rw [show Hren *ᵥ (Uren.symm y).ofLp = Mᴴ *ᵥ (S *ᵥ (M *ᵥ (Uren.symm y).ofLp)) by
          simp only [Hren, Matrix.mulVec_mulVec, Matrix.mul_assoc], hMsy,
          hy', Matrix.mulVec_zero]
    ext x; have hx := SetLike.ext_iff.mp (hmap_ker.trans (hkerS.trans hmap.symm)) (Uren x)
    simp only [Submodule.mem_map] at hx
    exact ⟨fun h ↦ by obtain ⟨x', hx', hxx⟩ := hx.mp ⟨x, h, rfl⟩; exact Uren.injective hxx ▸ hx',
      fun h ↦ by obtain ⟨x', hx', hxx⟩ := hx.mpr ⟨x, h, rfl⟩; exact Uren.injective hxx ▸ hx'⟩
  have hker_eq : (Matrix.toEuclideanLin Hren).ker = (Matrix.toEuclideanLin Hplaq).ker :=
    hker_ren.trans hker_plaq.symm
  refine ⟨ι, Uloc, hM, hconj, hHren_psd, hker_ren, hker_eq,
    (charpoly_conj_of_isUnitaryBetween hM Hren).symm.trans (congrArg Matrix.charpoly hconj),
    ((spectrum_conj_of_isUnitaryBetween hM Hren).symm.trans (congrArg (spectrum ℂ) hconj)).trans
      (spectrum_kronecker_tensorSum_of_isHermitian hHc_psd.isHermitian (hHanc ι).1.isHermitian),
    fun γ δ hγ hδ ↦ ?_, exists_pos_smul_le_of_posSemidef_of_ker_eq hHren_psd hHplaq_psd hker_eq⟩
  have hPcProj : IsStarProjection (Gc.starProjectionMatrix) :=
    Gc.isStarProjection_starProjectionMatrix
  have hPω_proj : IsStarProjection (Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp)) := by
    have hdot : star (Ωanc ι).ofLp ⬝ᵥ (Ωanc ι).ofLp = 1 := by
      have hsq : ‖Ωanc ι‖ ^ 2 = 1 := by rw [hω]; norm_num
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hsq
      refine Complex.ext hsq ?_
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.one_im]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring
    refine ⟨?_, ?_⟩
    · change Matrix.vecMulVec _ _ * Matrix.vecMulVec _ _ = _
      ext r₁ r₂; rw [Matrix.mul_apply]; simp only [Matrix.vecMulVec_apply, Pi.star_apply]
      calc ∑ r', (Ωanc ι).ofLp r₁ * star ((Ωanc ι).ofLp r') *
              ((Ωanc ι).ofLp r' * star ((Ωanc ι).ofLp r₂)) =
            (Ωanc ι).ofLp r₁ * (star (Ωanc ι).ofLp ⬝ᵥ (Ωanc ι).ofLp) *
              star ((Ωanc ι).ofLp r₂) := by
              simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (Ωanc ι).ofLp r₁ * star ((Ωanc ι).ofLp r₂) := by rw [hdot, mul_one]
    · ext r₁ r₂; simp [Matrix.vecMulVec_apply, mul_comm]
  have hgapS := spectralGap_kronecker_tensorSum hHc_psd (hHanc ι).1 hPcProj hPω_proj hγ hδ
  rw [Matrix.le_iff] at hgapS ⊢
  have hpull : Hren - ((min γ δ : ℝ) : ℂ) •
      (1 - Gf.starProjectionMatrix) =
      Mᴴ * (S - ((min γ δ : ℝ) : ℂ) •
        (1 - Matrix.kroneckerMap (· * ·)
          (Gc.starProjectionMatrix)
          (Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp)))) * M := by
    rw [← hproj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, hM.1]
    congr 2; congr 2
    symm
    calc Mᴴ * (M * Gf.starProjectionMatrix * Mᴴ) * M =
          (Mᴴ * M) * Gf.starProjectionMatrix * (Mᴴ * M) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hM.1, Matrix.one_mul, Matrix.mul_one]
  rw [hpull]; exact hgapS.conjTranspose_mul_mul_same M

/-- **Full spectrum of the disordered-to-fixed-point `2 × 2` regular PEPS (`width, height ≥ 2`):**
for any site-dependent regular `G`-isometric PEPS `a` on `(2w) × (2h)`, any homogeneous fixed-point
tensor `a₀`, and any coarse plaquette parents `Pc`, the reblocked local parent interaction
`twoByTwoReblockedParentInteraction Uloc Pc ι` (all supports `≤ 16` sites) satisfies:
1. Exact full-spectrum conjugation `M H_f^{ren}(a) M† = H_c(a₀) ⊗ 1 + 1 ⊗ H_anc^{loc}`;
2. Locality (`≤ 16`), positivity, frustration-freeness, and exact common ground space
   `ker H_f^{ren}(a) = G_f(a) = ker H_f^{plaq}(a)`;
3. Exact `charpoly` equality and Minkowski-sum `spectrum ℂ`;
4. Uniform spectral-gap inheritance `H_c(a₀) ≥ γ(1 - Π_c) → H_f^{ren}(a) ≥ min(γ, 1)(1 - Π_f)`;
5. Finite-size two-sided Loewner comparison `κ H_f^{ren}(a) ≤ H_f^{plaq}(a) ≤ C H_f^{ren}(a)`.
Source: SCP10, Section 5 and Observations 6.5–6.6. -/
theorem exists_regularTwoByTwoDisorderedToFixedPoint_excitedSpectrum
    (a : FV → (Fin 4 → G) → Fin d → ℂ) (ha : ∀ p, RegIso (a p))
    (a₀ : (Fin 4 → G) → Fin d → ℂ) (ha₀ : RegIso a₀)
    (Pc : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hPc : ∀ q, IsTorusLabelledPlaquetteParent (fun t r d' l ↦ a₀ ![t, r, d', l]) q (Pc q)) :
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
    let Hplaq := torusLabelledPlaquetteHamiltonianHet a
    let Gf := torusCommutingClosureSubspaceHet a; let Gc := (Matrix.toEuclideanLin Hc).ker
    ∃ ι : (Fin 4 → G) ↪ (Fin 3 → Fin d), ∃ Uloc : TV → Matrix.unitaryGroup (Fin 4 → Fin d) ℂ,
      let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
      let M := twoByTwoDepthOneRenormMatrix tile Uloc
      let Hanc := twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι
      let Φren := twoByTwoReblockedParentInteraction (width := width) (height := height) Uloc Pc ι
      let Hren := twoByTwoReblockedParentHamiltonian (width := width) (height := height) Uloc Pc ι
      let projF := Gf.starProjectionMatrix
      let projC := Gc.starProjectionMatrix
      M.IsUnitaryBetween ∧
        M * Hren * Mᴴ =
          Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc ∧
        (∀ j, (twoByTwoReblockedParentSupport (width := width) (height := height) j).card ≤ 16) ∧
        Hren.PosSemidef ∧
        Φren.IsFrustrationFree ∧
        (Matrix.toEuclideanLin Hren).ker = Gf ∧
        (Matrix.toEuclideanLin Hren).ker = (Matrix.toEuclideanLin Hplaq).ker ∧
        Hren.charpoly =
          (Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc).charpoly ∧
        spectrum ℂ Hren =
          {z : ℂ | ∃ x ∈ spectrum ℂ Hc, ∃ y ∈ spectrum ℂ Hanc, z = x + y} ∧
        (∀ γ : ℝ, (γ : ℂ) • (1 - projC) ≤ Hc →
          ((min γ 1 : ℝ) : ℂ) • (1 - projF) ≤ Hren) ∧
        ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ (κ : ℂ) • Hren ≤ Hplaq ∧ Hplaq ≤ (C : ℂ) • Hren := by
  dsimp only
  obtain ⟨ι, Uloc, hM, _, hpsd, hkerGf, hkerPlaq, hcp, hspec, hgap, hloew⟩ :=
    exists_regularTwoByTwoDisorderedToFixedPoint_excitedSpectrum_of_ancilla
      (width := width) (height := height) a ha a₀ ha₀ Pc hPc
      (fun ι ↦ twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι)
      (fun ι ↦ ⟨posSemidef_twoByTwoLocalAncillaHamiltonian ι,
        ker_twoByTwoLocalAncillaHamiltonian ι⟩)
  let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
  let M := twoByTwoDepthOneRenormMatrix tile Uloc
  let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
  let Hanc := twoByTwoLocalAncillaHamiltonian (width := width) (height := height) ι
  let Φren := twoByTwoReblockedParentInteraction (width := width) (height := height) Uloc Pc ι
  let Hren := twoByTwoReblockedParentHamiltonian (width := width) (height := height) Uloc Pc ι
  have hHren_eq : Hren = Mᴴ * (Matrix.kroneckerMap (· * ·) Hc 1 +
      Matrix.kroneckerMap (· * ·) 1 Hanc) * M := by
    have h1 :=
      twoByTwoReblockedParentHamiltonian_conj (width := width) (height := height) Uloc Pc ι
    calc Hren = (Mᴴ * M) * Hren * (Mᴴ * M) := by rw [hM.1, Matrix.one_mul, Matrix.mul_one]
      _ = Mᴴ * (M * Hren * Mᴴ) * M := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  have hterm_psd (j : TV ⊕ (TV ⊕ TB)) : (Φren.term j).PosSemidef := by
    cases j with
    | inl q =>
      exact ((ManyBody.posSemidef_place (hPc q).1).kronecker
        Matrix.PosSemidef.one).conjTranspose_mul_mul_same M
    | inr i =>
      have hp := isStarProjection_twoByTwoLocalAncillaInteraction_term
        (width := width) (height := height) ι i
      have hi : ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i
          ).PosSemidef := by
        have hmul : (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i =
            ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i)ᴴ *
            (twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i := by
          rw [show ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i
              )ᴴ = _ from hp.isSelfAdjoint, hp.isIdempotentElem]
        rw [hmul]; exact Matrix.posSemidef_conjTranspose_mul_self _
      exact (Matrix.PosSemidef.one.kronecker hi).conjTranspose_mul_mul_same M
  have hff : Φren.IsFrustrationFree := by
    refine ManyBody.Interaction.isFrustrationFree_of_zeroSpace_ne_bot hterm_psd ?_
    have hfin : 0 < Module.finrank ℂ (Matrix.toEuclideanLin Hren).ker := by
      rw [hHren_eq, hkerGf]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfin_eq, _⟩ :=
        exists_regularTwoByTwoDisorderedToFixedPoint_groundSector
          (width := width) (height := height) a ha a₀ ha₀ Pc hPc
      rw [hfin_eq]
      have : Nonempty (CommutingPairConjugacyClass G) :=
        ⟨⟨pairConjugacyClass G (1, 1), Commute.one_left 1⟩⟩
      exact Nat.card_pos
    have hne : (Matrix.toEuclideanLin Hren).ker ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hfin; exact lt_irrefl 0 hfin
    obtain ⟨ψ, hψ, hψne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hψ' : Hren *ᵥ ψ.ofLp = 0 := congrArg WithLp.ofLp hψ
    rw [Submodule.ne_bot_iff]
    refine ⟨ψ, ManyBody.Interaction.mem_zeroSpace_iff.mpr fun j ↦ ?_, hψne⟩
    have hsum0 : ∑ k : TV ⊕ (TV ⊕ TB), star ψ.ofLp ⬝ᵥ (Φren.term k *ᵥ ψ.ofLp) = 0 := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec]
      change star ψ.ofLp ⬝ᵥ (Hren *ᵥ ψ.ofLp) = 0
      rw [hψ', dotProduct_zero]
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      (hterm_psd k).dotProduct_mulVec_nonneg ψ.ofLp).mp hsum0 j (Finset.mem_univ j)
    exact (hterm_psd j).dotProduct_mulVec_zero_iff.mp hj0
  refine ⟨ι, Uloc, hM, twoByTwoReblockedParentHamiltonian_conj Uloc Pc ι,
    card_twoByTwoReblockedParentSupport_le_sixteen, ?_, hff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Hren.PosSemidef; rw [hHren_eq]; exact hpsd
  · change (Matrix.toEuclideanLin Hren).ker = _; rw [hHren_eq]; exact hkerGf
  · change (Matrix.toEuclideanLin Hren).ker = _; rw [hHren_eq]; exact hkerPlaq
  · change Hren.charpoly = _; rw [hHren_eq]; exact hcp
  · change spectrum ℂ Hren = _; rw [hHren_eq]; exact hspec
  · intro γ hγ; change _ ≤ Hren; rw [hHren_eq]
    have h1 : ((1 : ℝ) : ℂ) •
        twoByTwoGlobalAncillaProjector (width := width) (height := height) ι ≤ Hanc := by
      simpa only [Complex.ofReal_one, one_smul] using
        twoByTwoGlobalAncillaProjector_le_localAncillaHamiltonian
          (width := width) (height := height) ι
    exact hgap γ 1 hγ h1
  · change ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      (κ : ℂ) • Hren ≤ torusLabelledPlaquetteHamiltonianHet a ∧
      torusLabelledPlaquetteHamiltonianHet a ≤ (C : ℂ) • Hren
    rw [hHren_eq]; exact hloew

end TorusReblockedSpectrum

end TNLean.PEPS
