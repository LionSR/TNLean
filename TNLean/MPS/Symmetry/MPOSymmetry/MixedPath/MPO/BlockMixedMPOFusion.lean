/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.BlockMixedMPO
public import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionLMatrix
public import TNLean.MPS.Operator.Fusion.MPOSymmetry
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPOFusionMaps
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionCrossTransport
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryMultiplicity
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPOAction

/-!
# Fusion of the common MPO of the block-injective mixed path

GLM23 asserts, for the block-injective path (`REsubmission.tex`,
lines 1724--1726): "The previous MPO tensors define an MPO representation of
$\mathcal{C}$ if $L^0=L^1$ and $F^0=F^1$, this can be seen as in the
injective case."

The endpoint blocks are square-alphabet injective tensors placed in the
sectors of the restricted local Hilbert space, so the simultaneous span of
their letters is already full. The actual L matrices of the two endpoints are
indexed by the shared block labels and multiplicities; equality of the chosen
raw L matrices for every pair of blocks gives the cross sectors of the
fusion, exactly as in the injective case. The diagonal sectors use the
endpoint fusion decompositions. The fusion maps are the direct sums of the
endpoint fusion maps, so the F-symbols they define are the common ones once
`F⁰ = F¹` holds; that gauge statement is not needed for exact fusion.

**Scope restriction (sector-separated blocks):** the endpoint blocks are
square-alphabet tensors placed in disjoint physical sectors, that is, the
local Hilbert space is already the span `⊕ₓ ℂ^{D^p_x} ⊗ ℂ^{D^p_x}` of the
block-diagonal tensor. The source takes this restriction without loss of
generality (lines 317 and 1584--1586); its derivation from block-injective
tensors on an arbitrary common physical alphabet is not formalized. The
injectivity of the common MPO and the commutation of the path Hamiltonians
with the common MPO are not asserted. See
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, `REsubmission.tex`,
lines 1695--1726, using `fusiontensors`, `eq:orthoW`, `fusiontensors2`,
`eq:orthoV`, and `eq:F_symbol2`.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker

namespace MPSTensor.MPOSymmetry

section Span

variable {s : ℕ} {n D : Fin s → ℕ}

/-- Square-alphabet injective blocks placed in the sectors of the direct sum
have full simultaneous one-letter span. -/
theorem wordTupleSpanTop_sectorTensor (A : ∀ y, MPSTensor (n y) (D y))
    (hInj : ∀ y, Kraus.IsInjective (A y)) :
    WordTupleSpanTop (sectorTensor A) 1 := by
  classical
  let S := Submodule.span ℂ (Set.range (wordTuple (sectorTensor A) 1))
  have hsingle : ∀ y (Z : Matrix (Fin (D y)) (Fin (D y)) ℂ), Pi.single y Z ∈ S := by
    intro y Z
    have hZ : Z ∈ Submodule.span ℂ (Set.range (A y)) := (hInj y) ▸ Submodule.mem_top
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
        obtain ⟨t, rfl⟩ := hZ
        refine Submodule.subset_span ⟨fun _ => finSigmaFinEquiv ⟨y, t⟩, ?_⟩
        funext k
        simp only [wordTuple, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
          Kraus.evalWord_nil, Matrix.mul_one]
        by_cases hk : k = y
        · subst hk
          simp
        · rw [sectorTensor_of_ne A (Ne.symm hk), Pi.single_eq_of_ne hk]
    | zero => simp
    | add Z Z' _ _ hZ hZ' => simpa [Pi.single_add] using S.add_mem hZ hZ'
    | smul c Z _ hZ => simpa [Pi.single_smul] using S.smul_mem c hZ
  rw [WordTupleSpanTop, eq_top_iff]
  intro F _
  rw [← Finset.univ_sum_single F]
  exact S.sum_mem fun y _ => hsingle y (F y)

end Span

section Fusion

variable {r s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  (O₀ : ∀ a, MPOTensor (∑ x, D₀ x * D₀ x) (χ₀ a))
  (O₁ : ∀ a, MPOTensor (∑ x, D₁ x * D₁ x) (χ₁ a))
  (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)

/-- Fusion reconstruction of one block sector of the common MPOs, in
direct-sum coordinates, with the intermediate block summed. The diagonal
sectors use the endpoint fusion relations; the cross sectors use the block
cross-endpoint relations. Source: GLM23, lines 1724--1726. -/
theorem blockMixedMPOLetter_fusion (a b : Fin r) (y x : Fin s)
    (hdiag₀ : ∀ (r₀ s₀ : Fin (D₀ y)) (k₀ l₀ : Fin (D₀ x))
        (α γ : Fin (χ₀ a)) (β δ : Fin (χ₀ b)),
      (∑ z : Fin s, ∑ u : Fin (D₀ z), ∑ v : Fin (D₀ z),
        operatorSector (O₀ a) y z (finProdFinEquiv (r₀, s₀)) (finProdFinEquiv (u, v)) α γ *
          operatorSector (O₀ b) z x (finProdFinEquiv (u, v)) (finProdFinEquiv (k₀, l₀)) β δ) =
        ∑ c, ∑ μ : Fin (N a b c),
          (WF₀ a b c μ * (operatorSector (O₀ c) y x (finProdFinEquiv (r₀, s₀))
            (finProdFinEquiv (k₀, l₀)) * VF₀ a b c μ))
            (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ)))
    (hdiag₁ : ∀ (r₁ s₁ : Fin (D₁ y)) (k₁ l₁ : Fin (D₁ x))
        (α γ : Fin (χ₁ a)) (β δ : Fin (χ₁ b)),
      (∑ z : Fin s, ∑ u : Fin (D₁ z), ∑ v : Fin (D₁ z),
        operatorSector (O₁ a) y z (finProdFinEquiv (r₁, s₁)) (finProdFinEquiv (u, v)) α γ *
          operatorSector (O₁ b) z x (finProdFinEquiv (u, v)) (finProdFinEquiv (k₁, l₁)) β δ) =
        ∑ c, ∑ μ : Fin (N a b c),
          (WF₁ a b c μ * (operatorSector (O₁ c) y x (finProdFinEquiv (r₁, s₁))
            (finProdFinEquiv (k₁, l₁)) * VF₁ a b c μ))
            (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ)))
    (hcross₀₁ : ∀ (r₀ : Fin (D₀ y)) (k₀ : Fin (D₀ x)) (s₁ : Fin (D₁ y)) (l₁ : Fin (D₁ x))
        (α₀ : Fin (χ₀ a)) (γ₀ : Fin (χ₀ b)) (β₁ : Fin (χ₁ a)) (δ₁ : Fin (χ₁ b)),
      (∑ z : Fin s, ∑ u : Fin (D₀ z), ∑ v : Fin (D₁ z),
        (∑ i : Fin (M a z y),
          WA₀ a z y i (finProdFinEquiv (α₀, u)) r₀ *
            VA₁ a z y i s₁ (finProdFinEquiv (β₁, v))) *
        (∑ j : Fin (M b x z),
          WA₀ b x z j (finProdFinEquiv (γ₀, k₀)) u *
            VA₁ b x z j v (finProdFinEquiv (δ₁, l₁)))) =
      ∑ c : Fin r, ∑ mu : Fin (N a b c),
        ∑ ξ : Fin (χ₀ c), ∑ η : Fin (χ₁ c),
          WF₀ a b c mu (finProdFinEquiv (α₀, γ₀)) ξ *
            (∑ h : Fin (M c x y),
              WA₀ c x y h (finProdFinEquiv (ξ, k₀)) r₀ *
                VA₁ c x y h s₁ (finProdFinEquiv (η, l₁))) *
            VF₁ a b c mu η (finProdFinEquiv (β₁, δ₁)))
    (hcross₁₀ : ∀ (r₁ : Fin (D₁ y)) (k₁ : Fin (D₁ x)) (s₀ : Fin (D₀ y)) (l₀ : Fin (D₀ x))
        (α₁ : Fin (χ₁ a)) (γ₁ : Fin (χ₁ b)) (β₀ : Fin (χ₀ a)) (δ₀ : Fin (χ₀ b)),
      (∑ z : Fin s, ∑ u : Fin (D₁ z), ∑ v : Fin (D₀ z),
        (∑ i : Fin (M a z y),
          WA₁ a z y i (finProdFinEquiv (α₁, u)) r₁ *
            VA₀ a z y i s₀ (finProdFinEquiv (β₀, v))) *
        (∑ j : Fin (M b x z),
          WA₁ b x z j (finProdFinEquiv (γ₁, k₁)) u *
            VA₀ b x z j v (finProdFinEquiv (δ₀, l₀)))) =
      ∑ c : Fin r, ∑ mu : Fin (N a b c),
        ∑ ξ : Fin (χ₁ c), ∑ η : Fin (χ₀ c),
          WF₁ a b c mu (finProdFinEquiv (α₁, γ₁)) ξ *
            (∑ h : Fin (M c x y),
              WA₁ c x y h (finProdFinEquiv (ξ, k₁)) r₁ *
                VA₀ c x y h s₀ (finProdFinEquiv (η, l₀))) *
            VF₀ a b c mu η (finProdFinEquiv (β₀, δ₀)))
    (p₁ p₂ : Fin (D₀ y) ⊕ Fin (D₁ y)) (q₁ q₂ : Fin (D₀ x) ⊕ Fin (D₁ x))
    (α γ : Fin (χ₀ a) ⊕ Fin (χ₁ a)) (β δ : Fin (χ₀ b) ⊕ Fin (χ₁ b)) :
    (∑ z : Fin s, ∑ u : Fin (D₀ z) ⊕ Fin (D₁ z), ∑ v : Fin (D₀ z) ⊕ Fin (D₁ z),
      blockMixedMPOLetter (operatorSector (O₀ a) y z) (operatorSector (O₁ a) y z)
        (VA₀ a z y) (VA₁ a z y) (WA₀ a z y) (WA₁ a z y) p₁ p₂ u v α γ *
      blockMixedMPOLetter (operatorSector (O₀ b) z x) (operatorSector (O₁ b) z x)
        (VA₀ b x z) (VA₁ b x z) (WA₀ b x z) (WA₁ b x z) u v q₁ q₂ β δ) =
      ∑ c, ∑ μ : Fin (N a b c),
        (mixedEndpointFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ) *
          blockMixedMPOLetter (operatorSector (O₀ c) y x) (operatorSector (O₁ c) y x)
            (VA₀ c x y) (VA₁ c x y) (WA₀ c x y) (WA₁ c x y) p₁ p₂ q₁ q₂ *
          mixedEndpointFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ)) (α, β) (γ, δ) := by
  classical
  by_cases h : p₁.isLeft = q₁.isLeft ∧ p₂.isLeft = q₂.isLeft
  swap
  · have h0 (z u v) :
        blockMixedMPOLetter (operatorSector (O₀ a) y z) (operatorSector (O₁ a) y z)
          (VA₀ a z y) (VA₁ a z y) (WA₀ a z y) (WA₁ a z y) p₁ p₂ u v α γ *
        blockMixedMPOLetter (operatorSector (O₀ b) z x) (operatorSector (O₁ b) z x)
          (VA₀ b x z) (VA₁ b x z) (WA₀ b x z) (WA₁ b x z) u v q₁ q₂ β δ = 0 := by
      by_cases hu : p₁.isLeft = u.isLeft ∧ p₂.isLeft = v.isLeft
      · rw [blockMixedMPOLetter_eq_zero _ _ _ _ _ _ u v q₁ q₂
          (fun h' ↦ h ⟨hu.1.trans h'.1, hu.2.trans h'.2⟩), Matrix.zero_apply, mul_zero]
      · rw [blockMixedMPOLetter_eq_zero _ _ _ _ _ _ p₁ p₂ u v hu, Matrix.zero_apply, zero_mul]
    simp only [h0, blockMixedMPOLetter_eq_zero _ _ _ _ _ _ p₁ p₂ q₁ q₂ h, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_apply, Finset.sum_const_zero]
  rcases p₁ with p₁ | p₁ <;> rcases p₂ with p₂ | p₂ <;> rcases q₁ with q₁ | q₁ <;>
    rcases q₂ with q₂ | q₂ <;> try (simp at h; done)
  all_goals
    simp only [sum_blockMixedMPOLetter_inl_inl_mul, sum_blockMixedMPOLetter_inl_inr_mul,
      sum_blockMixedMPOLetter_inr_inl_mul, sum_blockMixedMPOLetter_inr_inr_mul,
      blockMixedMPOLetter_inl_inl, blockMixedMPOLetter_inl_inr, blockMixedMPOLetter_inr_inl,
      blockMixedMPOLetter_inr_inr, mixedEndpointFusion_fromBlocks_sandwich_apply]
    rcases α with α | α <;> rcases β with β | β <;> rcases γ with γ | γ <;>
    rcases δ with δ | δ <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_mul,
      mul_zero, Finset.sum_const_zero, Matrix.of_apply, mul_mul_apply_eq_sum_sum]
  · simpa only [← Matrix.mul_assoc, mul_mul_apply_eq_sum_sum] using hdiag₀ p₁ p₂ q₁ q₂ α γ β δ
  · exact hcross₀₁ p₁ q₁ p₂ q₂ α β γ δ
  · exact hcross₁₀ p₁ q₁ p₂ q₂ α β γ δ
  · simpa only [← Matrix.mul_assoc, mul_mul_apply_eq_sum_sum] using hdiag₁ p₁ p₂ q₁ q₂ α γ β δ

end Fusion


/-- The sector form of an endpoint fusion decomposition, with the
intermediate physical letter split into its block and its two registers. -/
theorem operatorSector_fusion_entry {r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {N : Fin r → Fin r → Fin r → ℕ}
    (O : ∀ a, MPOTensor (∑ x, D x * D x) (χ a))
    (VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (a b : Fin r)
    (h : IsBiorthogonalDecomposition (MPOTensor.mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (y x : Fin s) (r₀ s₀ : Fin (D y)) (k₀ l₀ : Fin (D x))
    (α γ : Fin (χ a)) (β δ : Fin (χ b)) :
    (∑ z : Fin s, ∑ u : Fin (D z), ∑ v : Fin (D z),
      operatorSector (O a) y z (finProdFinEquiv (r₀, s₀)) (finProdFinEquiv (u, v)) α γ *
        operatorSector (O b) z x (finProdFinEquiv (u, v)) (finProdFinEquiv (k₀, l₀)) β δ) =
      ∑ c, ∑ μ : Fin (N a b c),
        (WF a b c μ * (operatorSector (O c) y x (finProdFinEquiv (r₀, s₀))
          (finProdFinEquiv (k₀, l₀)) * VF a b c μ))
          (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ)) := by
  have he := congrArg
    (fun Z ↦ Z (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ)))
    (h.letter (finSigmaFinEquiv ⟨y, finProdFinEquiv (r₀, s₀)⟩,
      finSigmaFinEquiv ⟨x, finProdFinEquiv (k₀, l₀)⟩))
  simp only [MPOTensor.mulTensor, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_sigma, Matrix.mul_assoc] at he
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma] at he
  simp only [operatorSector]
  rw [← he]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

section Global

variable {r s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  (O₀ : ∀ a, MPOTensor (∑ x, D₀ x * D₀ x) (χ₀ a))
  (O₁ : ∀ a, MPOTensor (∑ x, D₁ x * D₁ x) (χ₁ a))
  (A₀ : ∀ x, MPSTensor (D₀ x * D₀ x) (D₀ x))
  (A₁ : ∀ x, MPSTensor (D₁ x * D₁ x) (D₁ x))
  (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
  (hF₀ : ∀ a b,
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
  (hA₀ : ∀ a x,
    IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (sectorTensor A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ sectorTensor A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
  (hF₁ : ∀ a b,
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
  (hA₁ : ∀ a x,
    IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (sectorTensor A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ sectorTensor A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
  (hInj₀ : ∀ x, Kraus.IsInjective (A₀ x)) (hInj₁ : ∀ x, Kraus.IsInjective (A₁ x))
  (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)

include hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ hD₀ hD₁ in
/-- The common MPOs of the block-injective path fuse exactly into copies of
the labelled common MPOs, with the original fusion multiplicities and the
direct sums of the endpoint fusion maps, provided the chosen raw L matrices
of the two endpoints agree for the selected labels and every pair of
corresponding blocks. Source: GLM23, `REsubmission.tex`, lines 1724--1726:
"The previous MPO tensors define an MPO representation of $\mathcal{C}$ if
$L^0=L^1$ and $F^0=F^1$, this can be seen as in the injective case." -/
theorem isBiorthogonalDecomposition_blockMixedMPO (a b : Fin r)
    (hL : ∀ x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y) :
    IsBiorthogonalDecomposition
      (MPOTensor.mulTensor
        (blockMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
        (blockMixedMPO (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)))
      (fun q : (c : Fin r) × Fin (N a b c) ↦
        (blockMixedMPO (O₀ q.1) (O₁ q.1) (VA₀ q.1) (VA₁ q.1)
          (WA₀ q.1) (WA₁ q.1)))
      (fun q ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b q.1 q.2) (VF₁ a b q.1 q.2))
      (fun q ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b q.1 q.2) (WF₁ a b q.1 q.2)) where
  retract q := by
    rw [mixedEndpointMPOFusionAnalysis_mul_synthesis, (hF₀ a b).retract q,
      (hF₁ a b).retract q, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  orthogonal q t hqt := by
    rw [mixedEndpointMPOFusionAnalysis_mul_synthesis,
      (hF₀ a b).orthogonal q t hqt, (hF₁ a b).orthogonal q t hqt,
      Matrix.fromBlocks_zero]
    rfl
  letter p := by
    classical
    have hInj₀' : ∀ x, Kraus.IsInjective (sectorTensor A₀ x) :=
      fun x => (isInjective_sectorTensor_iff A₀ x).2 (hInj₀ x)
    have hInj₁' : ∀ x, Kraus.IsInjective (sectorTensor A₁ x) :=
      fun x => (isInjective_sectorTensor_iff A₁ x).2 (hInj₁ x)
    have hSpan₀ := wordTupleSpanTop_sectorTensor A₀ hInj₀
    have hSpan₁ := wordTupleSpanTop_sectorTensor A₁ hInj₁
    obtain ⟨i, j⟩ := p
    obtain ⟨⟨y, t⟩, rfl⟩ := finSigmaFinEquiv.surjective i
    obtain ⟨⟨x, u⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    obtain ⟨⟨p₁, p₂⟩, rfl⟩ := (mixedEndpointPhysicalEquiv (D₀ y) (D₁ y)).surjective t
    obtain ⟨⟨q₁, q₂⟩, rfl⟩ := (mixedEndpointPhysicalEquiv (D₀ x) (D₁ x)).surjective u
    ext e f
    obtain ⟨⟨α, β⟩, rfl⟩ :=
      (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b)).surjective e
    obtain ⟨⟨γ, δ⟩, rfl⟩ :=
      (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b)).surjective f
    simp only [MPOTensor.mulTensor, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply]
    rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    simp only [blockMixedMPO_finSigmaFinEquiv]
    have hz : ∀ z : Fin s,
        (∑ w : Fin ((D₀ z + D₁ z) * (D₀ z + D₁ z)),
          blockMixedMPOSector (operatorSector (O₀ a) y z) (operatorSector (O₁ a) y z)
              (VA₀ a z y) (VA₁ a z y) (WA₀ a z y) (WA₁ a z y)
              (mixedEndpointPhysicalEquiv (D₀ y) (D₁ y) (p₁, p₂)) w
              (finProdFinEquiv.symm (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b)
                (α, β))).1
              (finProdFinEquiv.symm (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b)
                (γ, δ))).1 *
            blockMixedMPOSector (operatorSector (O₀ b) z x) (operatorSector (O₁ b) z x)
              (VA₀ b x z) (VA₁ b x z) (WA₀ b x z) (WA₁ b x z) w
              (mixedEndpointPhysicalEquiv (D₀ x) (D₁ x) (q₁, q₂))
              (finProdFinEquiv.symm (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b)
                (α, β))).2
              (finProdFinEquiv.symm (mixedEndpointActedEquiv (χ₀ a) (χ₁ a) (χ₀ b) (χ₁ b)
                (γ, δ))).2) =
        ∑ u : Fin (D₀ z) ⊕ Fin (D₁ z), ∑ v : Fin (D₀ z) ⊕ Fin (D₁ z),
          blockMixedMPOLetter (operatorSector (O₀ a) y z) (operatorSector (O₁ a) y z)
            (VA₀ a z y) (VA₁ a z y) (WA₀ a z y) (WA₁ a z y) p₁ p₂ u v α γ *
          blockMixedMPOLetter (operatorSector (O₀ b) z x) (operatorSector (O₁ b) z x)
            (VA₀ b x z) (VA₁ b x z) (WA₀ b x z) (WA₁ b x z) u v q₁ q₂ β δ := by
      intro z
      rw [← (mixedEndpointPhysicalEquiv (D₀ z) (D₁ z)).sum_comp, Fintype.sum_prod_type]
      simp [blockMixedMPOSector, mixedEndpointActedEquiv]
    simp only [hz]
    simp only [blockMixedMPOSector,
      mixedEndpointMPOFusion_sandwich, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Fintype.sum_sigma]
    simpa [mixedEndpointActedEquiv] using
      blockMixedMPOLetter_fusion O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ a b y x
        (operatorSector_fusion_entry O₀ VF₀ WF₀ a b (hF₀ a b) y x)
        (operatorSector_fusion_entry O₁ VF₁ WF₁ a b (hF₁ a b) y x)
        (blockCrossEndpoint_fusion_entry VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
          hF₀ hA₀ hF₁ hA₁ hInj₀' hInj₁' hD₀ hD₁ one_pos one_pos hSpan₀ hSpan₁ a b x y
          (hL x y))
        (blockCrossEndpoint_fusion_entry VF₁ WF₁ VA₁ WA₁ VF₀ WF₀ VA₀ WA₀
          hF₁ hA₁ hF₀ hA₀ hInj₁' hInj₀' hD₁ hD₀ one_pos one_pos hSpan₁ hSpan₀ a b x y
          (hL x y).symm)
        p₁ p₂ q₁ q₂ α γ β δ

include hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ hD₀ hD₁ in
/-- With equal chosen raw L matrices for every pair of labels and every pair
of corresponding blocks, the common MPOs of the block-injective path satisfy
the original fusion rules at every positive length. Source: GLM23,
`REsubmission.tex`, lines 1724--1726. -/
theorem isMPOFusionAlgebra_blockMixedMPO
    (hL : ∀ a b x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y) :
    MPOTensor.IsMPOFusionAlgebra
      (fun a ↦ blockMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N :=
  MPOTensor.isMPOFusionAlgebra_of_biorthogonalDecompositions
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ))
    (fun a b ↦ isBiorthogonalDecomposition_blockMixedMPO O₀ O₁ A₀ A₁
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ hD₀ hD₁ a b (hL a b))

end Global

end MPSTensor.MPOSymmetry
