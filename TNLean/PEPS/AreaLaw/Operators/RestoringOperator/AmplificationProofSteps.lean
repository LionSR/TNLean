/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.LatticeAncillaSites
public import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.LatticeAncillaTransport
import QICLean.ManyBody.Entropy.MutualInformationPerturbation
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.RootChannel

/-!
# Steps of the proof of Proposition 10.2 on the enlarged sites

The proof of Proposition 10.2 (`prop:amplification`) works on the physical sites enlarged by
two copies `s', e'` of the target `X`. This module states its last step on those sites, the
entropy comparison: if a unitary acting on `N ⊔ s'` moves the copied vector `φ` to within
`C₁ n^(-K/2)` of the restored vector `η`, then every part of `X` has mutual information at most
`8 √C₁ (1 + C₂) n^(-M)` in `Ω` with every physical set avoiding `N`, where `|X| log q ≤ C₂ n²`.

It also records the supports of the restoring and column operators on these sites.

## Main statements

* `TNLean.PEPS.AreaLaw.mutualInformation_le_of_ancilla_unitary`: the entropy comparison on
  the enlarged sites.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 10.2 (`prop:amplification`), `09-amplification.tex`, lines 330–356 (the
  enlarged sites and the restoring operator) and 547–561 (the entropy comparison).
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open Matrix QuantumCircuit
open scoped Kronecker Matrix.Norms.L2Operator

namespace TNLean.PEPS.AreaLaw

variable {Λ : Finset (ℤ × ℤ)} {q : ℕ}

/-- **The support of a sum of restoring blocks on the enlarged sites.** A sum of operators
`P_i ⊗ (b_i ⊗ 1_{e'})`, with every `P_i` acting on a physical region `S`, acts on `S ⊔ s'`.
Source: `eq:amplification-restoring-operator`, `09-amplification.tex`, lines 350–356 and
524–525. -/
theorem sum_kronecker_submatrix_ancillaSplit_mem_supportedOperators {X S : Finset ↥Λ}
    {κ : Type*} (s : Finset κ) {P : κ → Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
    (hP : ∀ i, P i ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S)
    (b : κ → Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ) :
    (∑ i ∈ s, P i ⊗ₖ (b i ⊗ₖ
      (1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ))).submatrix
        (ancillaSplit q X) (ancillaSplit q X) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin q)
          (S.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X)) := by
  have hsum : (∑ i ∈ s, P i ⊗ₖ (b i ⊗ₖ
      (1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ))).submatrix
        (ancillaSplit q X) (ancillaSplit q X) = ∑ i ∈ s, (P i ⊗ₖ (b i ⊗ₖ
      (1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ))).submatrix
        (ancillaSplit q X) (ancillaSplit q X) := by
    ext c c'
    simp only [submatrix_apply, Matrix.sum_apply]
  rw [hsum]
  exact sum_mem fun i _ =>
    kronecker_submatrix_ancillaSplit_mem_supportedOperators (hP i) (b i)

/-- **The blocks of a column operator act on a physical region.** If `B = ∑_i P_i ⊗ A_i` with
every `P_i` acting on a physical region `S`, then for all ancillary labels `x, y` the block
`σ, τ ↦ B (σ, x) (τ, y)` acts on `S`.
Source: `eq:amplification-column-operator`, `09-amplification.tex`, lines 359–364. -/
theorem block_mem_supportedOperators_of_eq_sum {S : Finset ↥Λ} {α κ : Type*}
    (s : Finset κ) {P : κ → Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
    (hP : ∀ i, P i ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S) (A : κ → Matrix α α ℂ)
    (x y : α) :
    (Matrix.of fun σ τ => (∑ i ∈ s, P i ⊗ₖ A i) (σ, x) (τ, y)) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin q) S := by
  have hblock : (Matrix.of fun σ τ => (∑ i ∈ s, P i ⊗ₖ A i) (σ, x) (τ, y)) =
      ∑ i ∈ s, A i x y • P i := by
    ext σ τ
    simp only [of_apply, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hblock]
  exact sum_mem fun i _ => SMulMemClass.smul_mem _ (hP i)

/-- The copy `e'` of a part of the target is disjoint from every physical region. -/
theorem disjoint_ancillaCopyRegion_ancillaPhysicalRegion {X : Finset ↥Λ}
    (X' : Finset ↥X) (J : Finset ↥Λ) :
    Disjoint (ancillaCopyRegion X') (ancillaPhysicalRegion X J) := by
  rw [Finset.disjoint_left]
  rintro (v | x | x) h1 h2
  · simp only [ancillaCopyRegion, Finset.inl_mem_disjSum, Finset.notMem_empty] at h1
  · simp only [ancillaPhysicalRegion, Finset.inr_mem_disjSum, Finset.notMem_empty] at h2
  · simp only [ancillaPhysicalRegion, Finset.inr_mem_disjSum, Finset.notMem_empty] at h2

/-- The region `N ⊔ s'` of the enlarged sites is disjoint from the copy `e'` of the target
together with any physical region avoiding `N`. -/
theorem disjoint_disjSum_ancillaCopyRegion_union {X N J : Finset ↥Λ}
    (hJ : Disjoint J N) (X' : Finset ↥X) :
    Disjoint (N.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X))
      (ancillaCopyRegion X' ∪ ancillaPhysicalRegion X J) := by
  rw [Finset.disjoint_left]
  rintro (v | x | x) h1 h2
  · simp only [Finset.inl_mem_disjSum] at h1
    simp only [ancillaCopyRegion, ancillaPhysicalRegion, Finset.mem_union,
      Finset.inl_mem_disjSum, Finset.notMem_empty, false_or] at h2
    exact Finset.disjoint_left.mp hJ h2 h1
  · simp only [ancillaCopyRegion, ancillaPhysicalRegion, Finset.mem_union,
      Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, Finset.notMem_empty, or_self] at h2
  · simp only [Finset.inr_mem_disjSum, Finset.notMem_empty] at h1

/-- **The entropy comparison on the enlarged sites.** Let `X, Y` be disjoint physical regions,
let `φ` be the copied vector built from unit blank vectors on `s'` and on the target, and
let `η` be a restored vector, both of unit norm. If a unitary acting on `N ⊔ s'`, with `X ⊆ N`,
moves `φ` to within `C₁ n^(-K/2)` of `η` with `K ≥ 4(M + 2)`, and `|X| log q ≤ C₂ n²`,
then every part of `X` has mutual information at most `8 √C₁ (1 + C₂) n^(-M)` in `Ω` with
every physical set avoiding `N`.
Source: `09-amplification.tex`, lines 547–561. -/
theorem mutualInformation_le_of_ancilla_unitary {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1)
    {X Y N J : Finset ↥Λ} (hXY : Disjoint X Y) (hXN : X ⊆ N) (hJ : Disjoint J N)
    {sBlank xBlank : RegionalConfiguration q X → ℂ} (hs : ‖WithLp.toLp 2 sBlank‖ = 1)
    (hx : ‖WithLp.toLp 2 xBlank‖ = 1) {p : RegionalConfiguration q X → ℝ}
    (hφ : ‖WithLp.toLp 2 (restoringTransport Ω X Y hXY *ᵥ
      (Entropy.restoringCopy sBlank xBlank (restoringVector Ω X Y hXY)).ofLp)‖ = 1)
    (hη : ‖WithLp.toLp 2 (restoringTransport Ω X Y hXY *ᵥ
      (Entropy.restoringRestored p (restoringVector Ω X Y hXY)).ofLp)‖ = 1)
    {U : Matrix (AncillaSites Λ X → Fin q) (AncillaSites Λ X → Fin q) ℂ}
    (hU : U ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
        (N.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X)))
        (hUu : Uᴴ * U = 1)
    {C₁ C₂ : ℝ} {n M K : ℕ} (hn : 1 ≤ n) (hK : 4 * (M + 2) ≤ K)
    (hδ : ‖WithLp.toLp 2 (U *ᵥ ((restoringTransport Ω X Y hXY *ᵥ
        (Entropy.restoringCopy sBlank xBlank (restoringVector Ω X Y hXY)).ofLp) ∘
          ancillaSplit q X)) -
      WithLp.toLp 2 ((restoringTransport Ω X Y hXY *ᵥ
        (Entropy.restoringRestored p (restoringVector Ω X Y hXY)).ofLp) ∘ ancillaSplit q X)‖ ≤
      C₁ * (n : ℝ) ^ (-(K : ℝ) / 2))
    (hdim : (X.card : ℝ) * Real.log q ≤ C₂ * (n : ℝ) ^ 2) :
    ∀ X' ⊆ X, ManyBody.regionMutualInformation Ω X' J ≤
      8 * √C₁ * (1 + C₂) * ((n : ℝ) ^ M)⁻¹ := by
  intro X' hX'
  set sp := ancillaSplit q X with hspdef
  set φ := restoringTransport Ω X Y hXY *ᵥ
    (Entropy.restoringCopy sBlank xBlank (restoringVector Ω X Y hXY)).ofLp with hφdef
  set η := restoringTransport Ω X Y hXY *ᵥ
    (Entropy.restoringRestored p (restoringVector Ω X Y hXY)).ofLp with hηdef
  set copyAll := ancillaCopyRegion (Finset.univ : Finset ↥X) with hcopyAll
  set physJ := ancillaPhysicalRegion X J with hphysJ
  have hJX : Disjoint J X := Finset.disjoint_of_subset_right hXN hJ
  have hTn (v : (↥Λ → Fin q) × (RegionalConfiguration q X ×
      RegionalConfiguration q X) → ℂ) : ‖WithLp.toLp 2 (v ∘ sp)‖ = ‖WithLp.toLp 2 v‖ :=
    EuclideanSpace.norm_toLp_comp_equiv sp v
  have hφform : φ = fun c => sBlank c.2.1 *
      (restoringEigenbasis Ω X *ᵥ xBlank) (restoringSplit q X Y hXY c.1).1.1 *
      Ω ((restoringSplit q X Y hXY).symm ((c.2.2, (restoringSplit q X Y hXY c.1).1.2),
        (restoringSplit q X Y hXY c.1).2)) := restoringTransport_copy Ω X Y hXY sBlank xBlank
  have hUx : ‖WithLp.toLp 2 (restoringEigenbasis Ω X *ᵥ xBlank)‖ = 1 := by
    rw [norm_toLp_mulVec_of_conjTranspose_mul_self (restoringEigenbasis_unitary Ω X).2, hx]
  -- `η` is `Ω` tensored with a unit ancillary vector.
  set χ0 : RegionalConfiguration q X × RegionalConfiguration q X → ℂ :=
    fun a => if a.1 = a.2 then (Real.sqrt (p a.1) : ℂ) else 0
  set χ := ((1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ) ⊗ₖ
    restoringEigenbasis Ω X) *ᵥ χ0
  have hηform : η = fun c => Ω c.1 * χ c.2 := restoringTransport_restored Ω X Y hXY p
  have hχ : ‖WithLp.toLp 2 χ‖ = 1 := by
    have h := EuclideanSpace.norm_vecKron Ω (WithLp.toLp 2 χ)
    rw [hΩ, one_mul] at h
    rw [← h, ← hη, hηform]
    rfl
  have hprod : ManyBody.regionMutualInformation
      (WithLp.toLp 2 (η ∘ sp)) copyAll physJ = 0 := by
    rw [hηform]
    exact mutualInformation_ancillaProduct_copy_eq_zero hΩ hχ _ _
  have hdim' : Real.log (Fintype.card (ManyBody.RegionConfig
      (fun _ : AncillaSites Λ X => Fin q) copyAll)) ≤ C₂ * (n : ℝ) ^ 2 := by
    have hc : copyAll.card = X.card := by
      rw [hcopyAll, ancillaCopyRegion, Finset.card_disjSum, Finset.card_disjSum,
        Finset.card_empty, Finset.card_empty, Finset.card_univ, Fintype.card_coe, zero_add,
        zero_add]
    rw [Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Finset.card_univ,
      Fintype.card_coe, hc, Nat.cast_pow, Real.log_pow]
    exact hdim
  have hfinal := ManyBody.regionMutualInformation_le_inv_pow_of_supported_unitary _
    (φ := WithLp.toLp 2 (φ ∘ sp))
    (η := WithLp.toLp 2 (η ∘ sp)) (by rw [hTn]; exact hφ) (by rw [hTn]; exact hη)
    (disjoint_ancillaCopyRegion_ancillaPhysicalRegion _ _)
    (disjoint_disjSum_ancillaCopyRegion_union hJ _)
    hU hUu hprod hn hK hδ hdim'
  -- Back to `Ω` and the part `X'` of the target.
  set X'' : Finset ↥X := X'.subtype (· ∈ X)
  have hX''map : X''.map (Function.Embedding.subtype _) = X' :=
    Finset.subtype_map_of_mem fun x hx => hX' hx
  have hcopy := mutualInformation_ancillaCopy_eq hXY hΩ hs hUx X'' hJX
  rw [hX''map, ← hφform] at hcopy
  rw [← hcopy]
  exact hfinal _ (Finset.disjSum_mono le_rfl (Finset.disjSum_mono le_rfl
    (Finset.subset_univ _)))

/-- The square root of `(n^K)⁻¹` is `n^(-K/2)`. -/
theorem sqrt_inv_pow_eq_rpow (n K : ℕ) :
    √(((n : ℝ) ^ K)⁻¹) = (n : ℝ) ^ (-(K : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg n),
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  ring_nf

/-- A unit blank vector on a nonempty finite set. -/
theorem norm_toLp_single_eq_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    ‖WithLp.toLp 2 (fun x : α => if x = a then (1 : ℂ) else 0)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The final scale estimate: `4ε + √(14ε + 9ε²) ≤ 9 √ε` for `0 ≤ ε ≤ 1`. -/
theorem unitary_error_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    4 * ε + √(2 * (4 * ε) + 2 * (3 * ε) + (3 * ε) ^ 2) ≤ 9 * √ε := by
  have hs : ε ≤ √ε := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq : √(2 * (4 * ε) + 2 * (3 * ε) + (3 * ε) ^ 2) ≤ 5 * √ε := by
    rw [show (5 : ℝ) * √ε = √(25 * ε) by
      rw [Real.sqrt_mul (by norm_num), show √(25 : ℝ) = 5 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

end TNLean.PEPS.AreaLaw
