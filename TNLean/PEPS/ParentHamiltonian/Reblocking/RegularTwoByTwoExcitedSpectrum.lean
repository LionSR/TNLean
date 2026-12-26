/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoAncillaHamiltonian
public import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoDisorderRemoval
import QICLean.ManyBody.Sites.PairSwap
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Hamiltonian.KroneckerSum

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
  intro M
  let c := twoByTwoBlockSplitEquiv P
  let e := Equiv.arrowProdEquivProdArrow V (fun _ ↦ P) (fun _ ↦ Fin 3 → P)
  let g : (FV → P) ≃ (V → P × (Fin 3 → P)) := (twoByTwoDepthOneSplitEquiv tile).trans e.symm
  let m (v : V) : Matrix (P × (Fin 3 → P)) (P × (Fin 3 → P)) ℂ :=
    (Matrix.reindex c c (Uloc v : Matrix (Fin 4 → P) (Fin 4 → P) ℂ))ᴴ
  have hm (v : V) : m v * (m v)ᴴ = 1 := by
    simp only [m, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_reindex,
      ← Matrix.reindex_mul]
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp (Uloc v).property]
    simp
  have hM : M = (Matrix.piKronecker m)ᴴ.submatrix e.symm g := by
    ext p τ
    simp only [M, twoByTwoDepthOneRenormMatrix_apply, m, Matrix.conjTranspose_piKronecker,
      Matrix.conjTranspose_conjTranspose]
    exact Finset.prod_congr rfl fun v _ ↦ congrArg₂ (Uloc v : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
      rfl (c.symm_apply_apply _).symm
  have hS := ManyBody.piKronecker_mul_mul_conjTranspose_mem_supportedOperators
    (fun v _ ↦ hm v) (ManyBody.reindex_kronecker_mem_supportedOperators hA hB)
  rw [Finset.union_self] at hS
  have hconj : Mᴴ * Matrix.kroneckerMap (· * ·) A B * M =
      (Matrix.piKronecker m * Matrix.reindex e.symm e.symm (Matrix.kroneckerMap (· * ·) A B) *
        (Matrix.piKronecker m)ᴴ).submatrix g g := by
    rw [hM, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose,
      ← Matrix.submatrix_mul_equiv _ _ g e.symm g, ← Matrix.submatrix_mul_equiv _ _ g e.symm e.symm]
    simp [Matrix.reindex_apply]
  rw [hconj]
  have hg {τ₁ τ₂ : FV → P} {v : V} (h : ∀ i, τ₁ (tile (v, i)) = τ₂ (tile (v, i))) :
      g τ₁ v = g τ₂ v := congrArg c (funext h)
  have hmem {v : V} {i : Fin 4} : tile (v, i) ∈ fineBlockLift tile D ↔ v ∈ D := by
    simp [mem_fineBlockLift_iff]
  refine ⟨fun τ₁ τ₂ ⟨p, hp, hne⟩ ↦ hS.1 _ _ ⟨(tile.symm p).1,
      mt (mem_fineBlockLift_iff tile D p).mpr hp, fun h ↦ hne ?_⟩,
    fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ hS.2 _ _ _ _ (fun _ hv ↦ hg fun _ ↦ h₁ _ (hmem.mpr hv))
      (fun _ hv ↦ hg fun _ ↦ h₂ _ (hmem.mpr hv)) (fun _ hv ↦ hg fun _ ↦ h₃ _ (mt hmem.mp hv))
      fun _ hv ↦ hg fun _ ↦ h₄ _ (mt hmem.mp hv)⟩
  have h' := c.injective (show c (fun i ↦ τ₁ (tile ((tile.symm p).1, i))) =
    c fun i ↦ τ₂ (tile ((tile.symm p).1, i)) from h)
  rw [← tile.apply_symm_apply p]
  exact congrFun h' (tile.symm p).2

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
    rw [twoByTwoReblockedParentHamiltonian, ManyBody.LocalInteraction.hamiltonian,
      Fintype.sum_sum_type]
    change (∑ q : TV, Mᴴ * Matrix.kroneckerMap (· * ·)
          (ManyBody.place (X := fun _ : TV ↦ Fin d) (PR q) (Pc q)) 1 * M) +
        (∑ i : TV ⊕ TB, Mᴴ * Matrix.kroneckerMap (· * ·) 1
          ((twoByTwoLocalAncillaInteraction (width := width) (height := height) ι).term i) * M) =
      Mᴴ * S * M
    rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.mul_sum,
      ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
    simp only [S, Hc, Hanc, ManyBody.Interaction.hamiltonian_ofPlace,
      twoByTwoLocalAncillaHamiltonian, ManyBody.LocalInteraction.hamiltonian, Matrix.add_apply,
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
  have hHancΩ : Hanc *ᵥ Ω.ofLp = 0 :=
    congrArg WithLp.ofLp (LinearMap.mem_ker.mp (hkerA ▸ Submodule.mem_span_singleton_self Ω))
  have hact (φ : EuclideanSpace ℂ C) :
      (Matrix.kroneckerMap (· * ·) Hc (1 : Matrix Anc Anc ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix C C ℂ) Hanc) *ᵥ (physicalStateProduct φ Ω).ofLp =
      fun p ↦ (Hc *ᵥ φ.ofLp) p.1 * Ω.ofLp p.2 := by
    rw [Matrix.add_mulVec]
    refine (congrArg₂ (· + ·) (Matrix.kronecker_mulVec_mul Hc 1 φ.ofLp Ω.ofLp)
      (Matrix.kronecker_mulVec_mul 1 Hanc φ.ofLp Ω.ofLp)).trans ?_
    funext p
    simp [hHancΩ]
  ext ψ; simp only [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro h0
    have hHc1 := hHc.kronecker (Matrix.PosSemidef.one (n := Anc) (R := ℂ))
    have h1Ha := (Matrix.PosSemidef.one (n := C) (R := ℂ)).kronecker hHanc
    have h0' := congrArg (star ψ.ofLp ⬝ᵥ ·) (congrArg WithLp.ofLp h0)
    simp only [Matrix.toLpLin_apply, Matrix.add_mulVec, dotProduct_add, WithLp.ofLp_zero,
      dotProduct_zero] at h0'
    have hB0 := h1Ha.dotProduct_mulVec_zero_iff.mp ((add_eq_zero_iff_of_nonneg
      (hHc1.dotProduct_mulVec_nonneg ψ.ofLp) (h1Ha.dotProduct_mulVec_nonneg ψ.ofLp)).mp h0').2
    -- Every slice of `ψ` lies in the kernel of `Hanc`, so `ψ` is a product with `Ω`.
    have hslice (c : C) : ∃ z : ℂ, ∀ r : Anc, z * Ω.ofLp r = ψ.ofLp (c, r) := by
      have hmem : WithLp.toLp 2 (fun r ↦ ψ.ofLp (c, r)) ∈ (Matrix.toEuclideanLin Hanc).ker := by
        rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2; funext r
        simpa [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
          Matrix.one_apply, ite_mul, one_mul, zero_mul] using congrFun hB0 (c, r)
      rw [hkerA, Submodule.mem_span_singleton] at hmem
      exact hmem.imp fun z hz r ↦ congrFun (congrArg WithLp.ofLp hz) r
    choose φ hφ using hslice
    have hψ : physicalStateProduct (WithLp.toLp 2 φ) Ω = ψ :=
      WithLp.ofLp_injective 2 <| funext fun p ↦ hφ p.1 p.2
    obtain ⟨r, hr⟩ : ∃ r, Ω.ofLp r ≠ 0 := by
      by_contra! hall
      simp [show Ω = 0 from WithLp.ofLp_injective 2 (funext hall)] at hΩ
    refine ⟨WithLp.toLp 2 φ, WithLp.ofLp_injective 2 <| funext fun c ↦ ?_, hψ⟩
    rw [← hψ] at h0
    exact (mul_eq_zero.mp (congrFun ((hact _).symm.trans (congrArg WithLp.ofLp h0)) (c, r))
      ).resolve_right hr
  · rintro ⟨φ, hφ, rfl⟩
    refine WithLp.ofLp_injective 2 ((hact φ).trans <| funext fun p ↦ ?_)
    rw [show Hc *ᵥ φ.ofLp = 0 from congrArg WithLp.ofLp hφ]
    exact zero_mul _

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
    exact Matrix.posSemidef_sum _ fun q _ ↦ ManyBody.posSemidef_place (hPc q).1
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
    rw [ker_toEuclideanLin_conjTranspose_mul_mul hM, hM_lin, hkerS, ← hmap,
      Submodule.comap_map_eq_of_injective Uren.injective]
  have hker_eq : (Matrix.toEuclideanLin Hren).ker = (Matrix.toEuclideanLin Hplaq).ker :=
    hker_ren.trans hker_plaq.symm
  refine ⟨ι, Uloc, hM, hconj, hHren_psd, hker_ren, hker_eq,
    (charpoly_conj_of_isUnitaryBetween hM Hren).symm.trans (congrArg Matrix.charpoly hconj),
    ((spectrum_conj_of_isUnitaryBetween hM Hren).symm.trans (congrArg (spectrum ℂ) hconj)).trans
      (spectrum_kronecker_tensorSum_of_isHermitian hHc_psd.isHermitian (hHanc ι).1.isHermitian),
    fun γ δ hγ hδ ↦ ?_, exists_pos_smul_le_of_posSemidef_of_ker_eq hHren_psd hHplaq_psd hker_eq⟩
  have hPcProj : IsStarProjection (Gc.starProjectionMatrix) :=
    Gc.isStarProjection_starProjectionMatrix
  have hPω_proj : IsStarProjection (Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp)) :=
    Matrix.isStarProjection_vecMulVec_of_norm_eq_one hω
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
      have hi := Matrix.nonneg_iff_posSemidef.mp hp.nonneg
      exact (Matrix.PosSemidef.one.kronecker hi).conjTranspose_mul_mul_same M
  have hff : Φren.IsFrustrationFree := by
    refine ManyBody.Interaction.isFrustrationFree_of_zeroSpace_ne_bot hterm_psd ?_
    rw [ManyBody.Interaction.zeroSpace_eq_groundSpace hterm_psd, ManyBody.groundSpace_zero]
    change (Matrix.toEuclideanLin Hren).ker ≠ ⊥
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfin_eq, _⟩ :=
      exists_regularTwoByTwoDisorderedToFixedPoint_groundSector
        (width := width) (height := height) a ha a₀ ha₀ Pc hPc
    have : Nonempty (CommutingPairConjugacyClass G) :=
      ⟨⟨pairConjugacyClass G (1, 1), Commute.one_left 1⟩⟩
    rw [hHren_eq, hkerGf]
    exact Submodule.one_le_finrank_iff.mp (hfin_eq ▸ Nat.card_pos)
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
