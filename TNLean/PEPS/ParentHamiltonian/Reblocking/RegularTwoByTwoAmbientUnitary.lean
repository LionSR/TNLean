/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Unitary.MatrixGramUnitary
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoMultigraphFixedPoint
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace

/-!
# Ambient physical-space unitary renormalization for two-by-two regular PEPS fixed points

For any finite group `G`, finite physical alphabet `P`, and homogeneous regular `G`-isometric
four-leg tensor `a : (Fin 4 → G) → P → ℂ`, local `G`-isometry forces `|G|^3 ≤ |P|` and
`|G|^4 ≤ |P|^3`. Splitting `Fin 4 → P ≃ P × (Fin 3 → P)` embeds all four surplus Bell half-edges
into three ancilla spins via `ι : (Fin 4 → G) ↪ (Fin 3 → P)`. Comparing the `2 × 2` block Gram
matrix with the embedded coarse-plus-surplus Gram matrix yields one translation-invariant local
unitary `Uloc ∈ Matrix.unitaryGroup (Fin 4 → P) ℂ`. Its depth-1 tensor product `Utor = ⨂_v Uloc`
is a full ambient unitary on `EuclideanSpace ℂ (TorusVertex (2w) (2h) → P)`, mapping every
native closure `Ψ_f(g, h)` (untwisted and twisted) and coherent superposition onto
`Ψ_c(g, h) ⊗ Ω_anc` up to `(√(|G| c))^{3 w h}` (`w, h ≥ 1`). For `w, h ≥ 2` and `P = Fin d`, it
conjugates `ker H_f` onto `ker H_c ⊗ ℂ Ω_anc` and `projF` onto `projC ⊗ |Ω_anc⟩⟨Ω_anc|` for any
complete positive four-spin labelled plaquette parent Hamiltonians.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Definition 5.6, Theorems 5.7
and 5.9, Observations 6.5–6.6, `Papers/1001.3807/paper_v3.tex`, lines 1515–1621, 1818–1915.
**Scope restriction (native periodic regular fixed point):** homogeneous regular finite-group
tensors on periodic tori; ambient physical-space unitary extension and exact ground-space and
projector conjugation are proved here (open-boundary, site-dependent, and excited-spectrum
operator renormalization are proved in companion reblocking developments), leaving only nonregular
representations and approximate schemes outside scope. See
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder
open TNLean.Network.DependentBondNetwork
namespace TNLean.PEPS
open DependentBondNetwork

/-! ### Ancilla dimension bound and translation-invariant local block unitary -/

section LocalBlockUnitary
variable {G P : Type*} [Group G] [Fintype G] [Fintype P]

/-- Four-leg regular `G`-isometry forces `|G|^3 ≤ |P|`. Source: SCP10, Definition 6.1. -/
theorem IsGIsometric.card_regularFourLeg_le {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    Fintype.card G ^ 3 ≤ Fintype.card P := by
  let ι : ((Fin 3 → G) → ℂ) →ₗ[ℂ] ((Fin 4 → G) → ℂ) :=
    { toFun := fun x η ↦ x (fun i : Fin 3 ↦ (η 0)⁻¹ * η i.succ)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinv (x : (Fin 3 → G) → ℂ) :
      ι x ∈ (regularLegRepresentation (Fin 4)).invariants := fun g ↦ funext fun η ↦ by
    simp only [regularLegRepresentation_apply, ι, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  have hinj : Function.Injective ((regularSiteMap a).comp ι) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ funext fun t ↦ by
      simpa [ι] using congrFun (ha.injOn_invariants (ι x) (hinv x) hx) (Fin.cons (1 : G) t)
  simpa only [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- Surplus Bell half-edges fit in three ancilla spins: `|Fin 4 → G| ≤ |Fin 3 → P|`. SCP10, 6.6. -/
theorem IsGIsometric.card_surplus_le_ancilla {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    Fintype.card (Fin 4 → G) ≤ Fintype.card (Fin 3 → P) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  calc Fintype.card G ^ 4 ≤ Fintype.card G ^ 9 := Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ = (Fintype.card G ^ 3) ^ 3 := by ring
    _ ≤ Fintype.card P ^ 3 := Nat.pow_le_pow_left ha.card_regularFourLeg_le 3

/-- Canonical injection embedding `Fin 4 → G` into `Fin 3 → P`. Source: SCP10, Obs. 6.6. -/
def regularFourLegSurplusAncillaEmb {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    (Fin 4 → G) ↪ (Fin 3 → P) :=
  ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ha.card_surplus_le_ancilla)).trans
    (Fintype.equivFin _).symm.toEmbedding

/-- Split a `2 × 2` block into site `0` (coarse) and sites `1, 2, 3` (ancilla). SCP10, Obs. 6.6. -/
def twoByTwoBlockSplitEquiv (P : Type*) : (Fin 4 → P) ≃ P × (Fin 3 → P) :=
  (Fin.consEquiv (fun _ : Fin 4 ↦ P)).symm

/-- Literal `2 × 2` blocked tensor as a matrix `Fin 4 → G × G` to `Fin 4 → P`. SCP10, Obs. 6.6. -/
def twoByTwoBlockMatrix (a : (Fin 4 → G) → P → ℂ) : Matrix (Fin 4 → P) (Fin 4 → G × G) ℂ :=
  Matrix.of fun σ α ↦ twoByTwoTensor (fun _ ↦ a) α σ

/-- Original tensor `a` on site `0` with surplus labels embedded via `ι` in `1..3`. SCP10, 6.6. -/
def twoByTwoEmbeddedSurplusMatrix [DecidableEq P]
    (a : (Fin 4 → G) → P → ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    Matrix (Fin 4 → P) (Fin 4 → G × G) ℂ :=
  Matrix.of fun σ α ↦ a (fun i ↦ (α i).1) (σ 0) *
    if (fun i : Fin 3 ↦ σ i.succ) = ι (fun i ↦ (α i).1⁻¹ * (α i).2) then 1 else 0

private theorem twoByTwoBlockMatrix_gram [DecidableEq G] (a : (Fin 4 → G) → P → ℂ) (c : ℝ)
    (hlocal : ∀ η θ : Fin 4 → G, (∑ s : P, star (a η s) * a θ s) =
      ((c : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0) :
    (twoByTwoBlockMatrix a)ᴴ * twoByTwoBlockMatrix a =
      Matrix.of fun α β ↦ (c : ℂ) ^ 4 * ∑ g : G, if α = g • β then 1 else 0 := by
  classical
  ext α β
  change (∑ σ : Fin 4 → P,
      star (twoByTwoTensor (fun _ ↦ a) α σ) * twoByTwoTensor (fun _ ↦ a) β σ) = _
  rw [twoByTwoTensor_gram_expansion]
  simp_rw [hlocal, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.prod_sum, Fintype.prod_boole, ← Finset.mul_sum]
  calc _ = ((c : ℂ) ^ 4 / (Fintype.card G : ℂ) ^ 4) *
          ((Fintype.card G : ℂ) ^ 4 * ∑ g : G, if α = g • β then (1 : ℂ) else 0) := by
        congr 1; convert sum_twoByTwoSiteLegs_compatible α β using 4; split_ifs <;> rfl
    _ = _ := by
        rw [← mul_assoc, div_mul_cancel₀ _
          (pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G))))]; rfl

private theorem twoByTwoEmbeddedSurplusMatrix_gram [DecidableEq G] [DecidableEq P]
    (a : (Fin 4 → G) → P → ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (c : ℝ)
    (hlocal : ∀ η θ : Fin 4 → G, (∑ s : P, star (a η s) * a θ s) =
      ((c : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0) :
    (twoByTwoEmbeddedSurplusMatrix a ι)ᴴ * twoByTwoEmbeddedSurplusMatrix a ι =
      Matrix.of fun α β ↦
        ((c : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if α = g • β then 1 else 0 := by
  classical
  ext α β; let α₁ : Fin 4 → G := fun i ↦ (α i).1; let β₁ : Fin 4 → G := fun i ↦ (β i).1
  let α₂ : Fin 4 → G := fun i ↦ (α i).1⁻¹ * (α i).2
  let β₂ : Fin 4 → G := fun i ↦ (β i).1⁻¹ * (β i).2
  change (∑ σ : Fin 4 → P, star (twoByTwoEmbeddedSurplusMatrix a ι σ α) *
      twoByTwoEmbeddedSurplusMatrix a ι σ β) = _
  rw [← (twoByTwoBlockSplitEquiv P).symm.sum_comp, Fintype.sum_prod_type]
  have hterm (s : P) : (∑ r : Fin 3 → P,
        star (twoByTwoEmbeddedSurplusMatrix a ι ((twoByTwoBlockSplitEquiv P).symm (s, r)) α) *
          twoByTwoEmbeddedSurplusMatrix a ι ((twoByTwoBlockSplitEquiv P).symm (s, r)) β) =
      (star (a α₁ s) * a β₁ s) * if α₂ = β₂ then 1 else 0 := by
    simp only [twoByTwoEmbeddedSurplusMatrix, twoByTwoBlockSplitEquiv, Matrix.of_apply,
      Equiv.symm_symm, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_eq_single (ι α₂)]
    · simp only [α₁, β₁, α₂, β₂, ↓reduceIte, mul_one, ι.injective.eq_iff]; split_ifs <;> simp
    · exact fun r _ hr ↦ by simp [show r ≠ ι (fun i ↦ (α i).1⁻¹ * (α i).2) from hr]
    · simp
  simp_rw [hterm, ← Finset.sum_mul, hlocal α₁ β₁, mul_assoc, Finset.sum_mul]
  change _ = ((c : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if α = g • β then 1 else 0
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hiff : α = g • β ↔ α₁ = g • β₁ ∧ α₂ = β₂ :=
    ⟨fun h ↦ by subst h; exact ⟨rfl, funext fun i ↦ by
        simp [α₂, β₂, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_assoc]⟩,
      fun ⟨h1, h2⟩ ↦ funext fun i ↦ Prod.ext (congrFun h1 i) <| by
        have hi1 : (α i).1 = g * (β i).1 := congrFun h1 i
        have hi2 : (α i).1⁻¹ * (α i).2 = (β i).1⁻¹ * (β i).2 := congrFun h2 i
        calc (α i).2 = (α i).1 * ((α i).1⁻¹ * (α i).2) := by rw [mul_inv_cancel_left]
          _ = (g * (β i).1) * ((β i).1⁻¹ * (β i).2) := by rw [hi2, hi1]
          _ = g * (β i).2 := by rw [mul_assoc, mul_inv_cancel_left]⟩
  by_cases h1 : α₁ = g • β₁ <;> by_cases h2 : α₂ = β₂ <;> simp [hiff, h1, h2]

/-- **Local ambient `2 × 2` block unitary:** one square unitary matrix
`Uloc ∈ Matrix.unitaryGroup (Fin 4 → P) ℂ` transforms `twoByTwoBlockMatrix a` into
`√(|G| c^3)` times `twoByTwoEmbeddedSurplusMatrix a ι`.
Source: SCP10, Observation 6.6, lines 1888–1909. -/
theorem exists_localTwoByTwoAmbientUnitary [DecidableEq P]
    (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a))
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    ∃ c : ℝ, 0 < c ∧ ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
      (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * twoByTwoBlockMatrix a =
        (Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) : ℂ) • twoByTwoEmbeddedSurplusMatrix a ι ∧
      (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)ᴴ *
          ((Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) : ℂ) •
            twoByTwoEmbeddedSurplusMatrix a ι) = twoByTwoBlockMatrix a := by
  classical
  obtain ⟨c, hc, hlocal⟩ := ha.exists_regularSiteGram
  let lam := Real.sqrt ((Fintype.card G : ℝ) * c ^ 3)
  have hGram : ((lam : ℂ) • twoByTwoEmbeddedSurplusMatrix a ι)ᴴ *
        ((lam : ℂ) • twoByTwoEmbeddedSurplusMatrix a ι) =
      (twoByTwoBlockMatrix a)ᴴ * twoByTwoBlockMatrix a := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, show (lam : ℂ) * (lam : ℂ) = (Fintype.card G : ℂ) * (c : ℂ) ^ 3
        by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_pow],
      twoByTwoEmbeddedSurplusMatrix_gram a ι c hlocal, twoByTwoBlockMatrix_gram a c hlocal]
    ext α β; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  obtain ⟨Uloc, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq
    ((lam : ℂ) • twoByTwoEmbeddedSurplusMatrix a ι) (twoByTwoBlockMatrix a) hGram
  refine ⟨c, hc, Uloc, hU.symm, ?_⟩
  rw [hU, ← Matrix.mul_assoc, show (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)ᴴ * Uloc = 1 by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Uloc.2,
    Matrix.one_mul]

end LocalBlockUnitary

/-! ### Global depth-1 blockwise ambient unitary and embedded Bell state on the torus -/

section GlobalAmbientTorusUnitary

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "TB" => TorusLabelledBond width height
local notation "tT" => torusLabelledBondTail (width := width) (height := height)
local notation "tH" => torusLabelledBondHead (width := width) (height := height)

/-- Partition `(2w) × (2h)` spins into `w × h` coarse and `3 w h` ancilla spins. SCP10, Obs. 6.6. -/
def twoByTwoTorusSplitEquiv (P : Type*) : (FV → P) ≃ (TV → P) × (TV → Fin 3 → P) :=
  ((twoByTwoPhysicalEquiv (width := width) (height := height) (P := P)).trans
    (Equiv.piCongrRight fun _ : TV ↦ twoByTwoBlockSplitEquiv P)).trans
    (Equiv.arrowProdEquivProdArrow TV (fun _ ↦ P) (fun _ ↦ Fin 3 → P))

/-- Hilbert-space unitary separating coarse spins from three ancilla spins. SCP10, Obs. 6.6. -/
def twoByTwoTorusSplitIsometry (P : Type*) [Fintype P] :
    EuclideanSpace ℂ (FV → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((TV → P) × (TV → Fin 3 → P)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (twoByTwoTorusSplitEquiv (width := width) (height := height) P)

/-- Depth-1 blockwise ambient unitary matrix `⨂_v Uloc` on `FV → P`. SCP10, Obs. 6.6, l. 1894. -/
def twoByTwoAmbientTorusMatrix {P : Type*} [Fintype P]
    (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) : Matrix (FV → P) (FV → P) ℂ :=
  Matrix.reindex (twoByTwoPhysicalEquiv (width := width) (height := height) (P := P)).symm
    (twoByTwoPhysicalEquiv (width := width) (height := height) (P := P)).symm
    (Matrix.piKronecker fun _ : TV ↦ Uloc)

local notation "UtorMat" => twoByTwoAmbientTorusMatrix (width := width) (height := height)

/-- The depth-1 blockwise torus matrix is a full ambient unitary (`Uᴴ*U=1`, `U*Uᴴ=1`). SCP10. -/
theorem twoByTwoAmbientTorusMatrix_mem_unitaryGroup {P : Type*} [Fintype P] [DecidableEq P]
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    UtorMat (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) ∈ Matrix.unitaryGroup (FV → P) ℂ := by
  have hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)ᴴ * Uloc = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Uloc.2
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  change (Matrix.reindex twoByTwoPhysicalEquiv.symm twoByTwoPhysicalEquiv.symm _)ᴴ *
      Matrix.reindex twoByTwoPhysicalEquiv.symm twoByTwoPhysicalEquiv.symm _ = 1
  rw [Matrix.conjTranspose_reindex, ← Matrix.reindex_mul, Matrix.conjTranspose_piKronecker,
    Matrix.piKronecker_mul]; simp only [hU, Matrix.piKronecker_one]
  ext σ τ; simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Global depth-1 blockwise ambient unitary on `EuclideanSpace ℂ (FV → P)`. SCP10, Obs. 6.6. -/
def twoByTwoAmbientTorusUnitary {P : Type*} [Fintype P] [DecidableEq P]
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    EuclideanSpace ℂ (FV → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (FV → P) := by
  let M := UtorMat (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
  have hU := twoByTwoAmbientTorusMatrix_mem_unitaryGroup (width := width) (height := height) Uloc
  have hmul (A B : Matrix (FV → P) (FV → P) ℂ) (h : A * B = 1) (ψ) :
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) = ψ := by
    change (Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B) ψ = ψ
    rw [← Matrix.toLpLin_mul_same, h, Matrix.toLpLin_one, LinearMap.id_apply]
  have hL : Mᴴ * M = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  exact
    { toLinearEquiv :=
        { Matrix.toEuclideanLin M with
          invFun := Matrix.toEuclideanLin Mᴴ, left_inv := hmul Mᴴ M hL
          right_inv := hmul M Mᴴ (by
            simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU) }
      norm_map' := fun ψ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        change ‖Matrix.toEuclideanLin M ψ‖ ^ 2 = ‖ψ‖ ^ 2
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul Mᴴ M hL] }

/-- Ambient renormalization unitary `FV → P` onto `(TV → P) × (TV → Fin 3 → P)`. SCP10, 6.6. -/
def twoByTwoRenormUnitary {P : Type*} [Fintype P] [DecidableEq P]
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    EuclideanSpace ℂ (FV → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((TV → P) × (TV → Fin 3 → P)) :=
  (twoByTwoAmbientTorusUnitary (width := width) (height := height) Uloc).trans
    (twoByTwoTorusSplitIsometry (width := width) (height := height) P)

local notation "UrenEq" => twoByTwoRenormUnitary (width := width) (height := height)

/-- Unitary matrix representing `twoByTwoRenormUnitary Uloc`. Source: SCP10, Obs. 6.6. -/
def twoByTwoRenormMatrix {P : Type*} [Fintype P] [DecidableEq P]
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    Matrix ((TV → P) × (TV → Fin 3 → P)) (FV → P) ℂ :=
  Matrix.toEuclideanLin.symm (UrenEq Uloc).toLinearMap

/-- For a linear isometry equivalence `U` represented by matrix `M`, the conjugate transpose `Mᴴ`
represents `U.symm`. Source: SCP10, Observation 6.6. -/
theorem toEuclideanLin_conjTranspose_of_isometryEquiv {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (M : Matrix β α ℂ)
    (hM : Matrix.toEuclideanLin M = U.toLinearMap) :
    Matrix.toEuclideanLin Mᴴ = U.symm.toLinearMap := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM]; ext1 y
  exact ext_inner_left ℂ fun x ↦ by
    rw [LinearMap.adjoint_inner_right]; simpa using U.inner_map_map x (U.symm y)

/-- `twoByTwoRenormMatrix` satisfies `Uᴴ * U = 1` and `U * Uᴴ = 1`. Source: SCP10, Obs. 6.6. -/
theorem twoByTwoRenormMatrix_isUnitaryBetween {P : Type*} [Fintype P] [DecidableEq P]
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    (twoByTwoRenormMatrix (width := width) (height := height) Uloc).IsUnitaryBetween := by
  have hlin : Matrix.toEuclideanLin (twoByTwoRenormMatrix (width := width) (height := height) Uloc)
      = (UrenEq Uloc).toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hadj := toEuclideanLin_conjTranspose_of_isometryEquiv (UrenEq Uloc) _ hlin
  constructor <;> exact Matrix.toEuclideanLin.injective <| by
    rw [Matrix.toLpLin_mul_same, hadj, hlin, Matrix.toLpLin_one]; ext1 x; simp

/-- Coordinate formula for `twoByTwoRenormUnitary Uloc`. Source: SCP10, Observation 6.6. -/
theorem twoByTwoRenormUnitary_apply {P : Type*} [Fintype P] [DecidableEq P]
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (ψ : EuclideanSpace ℂ (FV → P)) (p : (TV → P) × (TV → Fin 3 → P)) :
    UrenEq Uloc ψ p =
      (Matrix.piKronecker (fun _ : TV ↦ (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)) *ᵥ
        (fun τ ↦ ψ (twoByTwoPhysicalEquiv.symm τ))) (fun v ↦ Fin.cons (p.1 v) (p.2 v)) := by
  change (UtorMat (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) *ᵥ ψ.ofLp)
    ((twoByTwoTorusSplitEquiv P).symm p) = _
  simp only [twoByTwoAmbientTorusMatrix, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← (twoByTwoPhysicalEquiv (width := width) (height := height) (P := P)).symm.sum_comp]
  refine Finset.sum_congr rfl fun τ _ ↦ by
    rw [show twoByTwoPhysicalEquiv ((twoByTwoTorusSplitEquiv P).symm p) =
        fun v ↦ Fin.cons (p.1 v) (p.2 v) from
      funext fun v ↦ by simp [twoByTwoTorusSplitEquiv, twoByTwoBlockSplitEquiv],
      Equiv.apply_symm_apply]

variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]

/-- Identification of the four surplus half-edge labels at `v` with `Fin 4 → G`. SCP10, Obs. 6.6. -/
def torusSurplusFinFourEquiv (v : TV) : LocalConfig tT tH (fun _ ↦ Unit → G) v ≃ (Fin 4 → G) :=
  ((torusLocalTupleEquiv v).trans (finFourArrowEquiv (Unit → G)).symm).trans
    ((Equiv.refl (Fin 4)).arrowCongr (Equiv.funUnique Unit G))

/-- Vertex-local isometric embedding from surplus registers into `Fin 3 → P`. SCP10, Obs. 6.6. -/
def twoByTwoAncillaEmbedMatrix (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (v : TV) :
    Matrix (Fin 3 → P) (LocalConfig tT tH (fun _ ↦ Unit → G) v) ℂ :=
  Matrix.of fun r τ ↦ if r = ι (torusSurplusFinFourEquiv v τ) then 1 else 0

/-- Closure-independent unit product of `2 w h` coarse-bond Bell pairs embedded locally into
`3 w h` ancilla spins. Source: SCP10, Observations 6.5–6.6, lines 1865–1909. -/
def twoByTwoEmbeddedBellState (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    EuclideanSpace ℂ (TV → Fin 3 → P) :=
  WithLp.toLp 2
    (Matrix.piKronecker (twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι) *ᵥ
      regularMultigraphNormalizedBell tT tH (G := G) (fun _ ↦ Unit))

local notation "Ωanc" => twoByTwoEmbeddedBellState (width := width) (height := height)

/-- `Ω_anc` has unit norm for all `width, height ≥ 1`. Source: SCP10, Obs. 6.5, l. 1865–1874. -/
theorem norm_twoByTwoEmbeddedBellState (ι : (Fin 4 → G) ↪ (Fin 3 → P)) : ‖Ωanc ι‖ = 1 := by
  classical
  let Emat := twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι
  have hloc (v : TV) : (Emat v)ᴴ * Emat v = 1 := by
    ext τ₁ τ₂; simp only [Emat, Matrix.mul_apply, Matrix.conjTranspose_apply,
      twoByTwoAncillaEmbedMatrix, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (ι (torusSurplusFinFourEquiv v τ₁))]
    · simp [ι.injective.eq_iff, (torusSurplusFinFourEquiv v).injective.eq_iff]
    · exact fun r _ hr ↦ by simp [hr]
    · simp
  have hsq : ‖Ωanc ι‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    change (star (Matrix.piKronecker Emat *ᵥ _) ⬝ᵥ (Matrix.piKronecker Emat *ᵥ _)).re = 1
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
    simp only [hloc, Matrix.piKronecker_one, Matrix.vecMul_one,
      regularMultigraphNormalizedBell_dotProduct]; rfl
  nlinarith [norm_nonneg (Ωanc ι)]

/-! ### All-period (`width, height ≥ 1`) ambient unitary renormalization on native closures -/

omit [Group G] [DecidableEq G] in
/-- Global scale `(√(|G| c^3))^{w h} (√|G|)^{2 w h}` relating fine and coarse closures. SCP10. -/
def twoByTwoAmbientScale (G : Type*) [Fintype G] (width height : ℕ) (c : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) ^ (width * height) *
    Real.sqrt (Fintype.card G : ℝ) ^ (2 * (width * height))

omit [NeZero width] [NeZero height] [DecidableEq G] in
/-- The global ambient renormalization scale is strictly positive for `c > 0`. SCP10, Obs. 6.6. -/
theorem twoByTwoAmbientScale_pos (c : ℝ) (hc : 0 < c) :
    0 < twoByTwoAmbientScale G width height c :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (pow_pos hc 3))) _) (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _)

omit [NeZero width] [NeZero height] [Group G] [DecidableEq G] in
/-- Closed form `twoByTwoAmbientScale G width height c = (√(|G| c))^{3 w h}`. SCP10, Obs. 6.6. -/
theorem twoByTwoAmbientScale_eq_pow (c : ℝ) (hc : 0 ≤ c) :
    twoByTwoAmbientScale G width height c =
      Real.sqrt ((Fintype.card G : ℝ) * c) ^ (3 * (width * height)) := by
  have hbase : Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) * Real.sqrt (Fintype.card G : ℝ) ^ 2 =
      Real.sqrt ((Fintype.card G : ℝ) * c) ^ 3 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm 3 2, pow_mul,
      Real.sq_sqrt (by positivity)]; ring
  unfold twoByTwoAmbientScale
  rw [pow_mul (Real.sqrt (Fintype.card G : ℝ)) 2 (width * height), ← mul_pow, hbase, ← pow_mul]

/-- **Deterministic ambient unitary renormalization on native closures (`width, height ≥ 1`):**
any local block unitary `Uloc` intertwining `twoByTwoBlockMatrix a` and
`twoByTwoEmbeddedSurplusMatrix a ι` induces a depth-1 blockwise torus unitary transporting every
native closure `(g, h)` (forward and inverse) to the coarse closure tensored with `Ω_anc`.
Source: SCP10, Definition 5.6 and Observation 6.6. -/
theorem twoByTwoRenormUnitary_closure
    (a : (Fin 4 → G) → P → ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (c : ℝ) (hc : 0 < c) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * twoByTwoBlockMatrix a =
      (Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) : ℂ) • twoByTwoEmbeddedSurplusMatrix a ι)
    (g h : G) :
    let ψf := WithLp.toLp 2 (torusGClosure (width := width * 2) (height := height * 2)
      (leftRegularMatrix G) (fun t r d l ↦ a ![t, r, d, l]) g h)
    let ψc := WithLp.toLp 2 (torusGClosure (width := width) (height := height)
      (leftRegularMatrix G) (fun t r d l ↦ a ![t, r, d, l]) g h)
    let R := twoByTwoAmbientScale G width height c
    UrenEq Uloc ψf = (R : ℂ) • physicalStateProduct ψc (Ωanc ι) ∧
      (UrenEq Uloc).symm (physicalStateProduct ψc (Ωanc ι)) = (R : ℂ)⁻¹ • ψf := by
  classical
  dsimp only
  let lam := Real.sqrt ((Fintype.card G : ℝ) * c ^ 3)
  let Tloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ := Uloc; let D : TB → Type _ := fun _ ↦ G × (Unit → G)
  let aC : G → G → G → G → P → ℂ := fun t r d l ↦ a ![t, r, d, l]
  let A := torusLabelledFourLegSite (width := width) (height := height) (fun _ ↦ a)
  let B := twoByTwoBundledLabelledSite (width := width) (height := height) (fun _ : FV ↦ a)
  let C := regularMultigraphSurplusSite tT tH (fun _ ↦ Unit) A
  let F (v : TV) : Matrix (Fin 4 → P) (P × LocalConfig tT tH (fun _ ↦ Unit → G) v) ℂ :=
    Matrix.of fun σ p ↦ if σ 0 = p.1 ∧
      (fun i : Fin 3 ↦ σ i.succ) = ι (torusSurplusFinFourEquiv v p.2) then 1 else 0
  let M (e : TB) := regularBundleMatrix Unit (torusLabelledClosure g h e)
  have hsite : DependentBondNetwork.physicalMapSite tT tH D (fun _ : TV ↦ Tloc) B =
      fun v η σ ↦ (lam : ℂ) * DependentBondNetwork.physicalMapSite tT tH D F C v η σ := by
    funext v η σ; let α := twoByTwoBoundaryEquiv.symm (twoByTwoLabelledBoundaryEquiv v η)
    rw [show DependentBondNetwork.physicalMapSite tT tH D (fun _ : TV ↦ Tloc) B v η σ =
        (Tloc * twoByTwoBlockMatrix a) σ α by
      simp only [DependentBondNetwork.physicalMapSite, Matrix.mul_apply, twoByTwoBlockMatrix,
        Matrix.of_apply, B, twoByTwoBundledLabelledSite, α], hU, Matrix.smul_apply, smul_eq_mul]
    congr 1; let rel := regularMultigraphLocalBlockingEquiv tT tH (fun _ ↦ Unit) v η
    have hα1 : (fun i : Fin 4 ↦ (α i).1) = ![(torusLocalTupleEquiv v rel.1).1,
        (torusLocalTupleEquiv v rel.1).2.1, (torusLocalTupleEquiv v rel.1).2.2.1,
        (torusLocalTupleEquiv v rel.1).2.2.2] := funext fun i ↦ by fin_cases i <;> rfl
    have hα2 : (fun i : Fin 4 ↦ (α i).1⁻¹ * (α i).2) = torusSurplusFinFourEquiv v rel.2 :=
      funext fun i ↦ by fin_cases i <;> rfl
    change a (fun i ↦ (α i).1) (σ 0) * (if (fun i : Fin 3 ↦ σ i.succ) =
        ι (fun i ↦ (α i).1⁻¹ * (α i).2) then 1 else 0) = ∑ p, F v σ p * C v η p
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (σ 0)]
    · rw [Finset.sum_eq_single rel.2]
      · simp only [F, Matrix.of_apply, true_and, C, regularMultigraphSurplusSite, ↓reduceIte,
          mul_one, A, torusLabelledFourLegSite, hα1, hα2, rel]; split_ifs <;> simp
      · exact fun r _ hr ↦ by simp [C, regularMultigraphSurplusSite, rel, hr]
      · simp
    · exact fun s _ hs ↦ Finset.sum_eq_zero fun r _ ↦ by simp [F, Ne.symm hs]
    · simp
  have hfwd : UrenEq Uloc (WithLp.toLp 2 (torusGClosure (width := width * 2)
        (height := height * 2) (leftRegularMatrix G) aC g h)) =
      (twoByTwoAmbientScale G width height c : ℂ) • physicalStateProduct (WithLp.toLp 2
        (torusGClosure (width := width) (height := height) (leftRegularMatrix G) aC g h))
        (Ωanc ι) := by
    apply WithLp.ofLp_injective 2; funext ⟨σc, r⟩; rw [twoByTwoRenormUnitary_apply]
    change ((Matrix.piKronecker (fun _ : TV ↦ Tloc)).mulVecLin _)
      (fun v ↦ Fin.cons (σc v) (r v)) = _
    rw [show (fun τ ↦ torusGClosure (width := width * 2) (height := height * 2)
          (leftRegularMatrix G) aC g h (twoByTwoPhysicalEquiv.symm τ)) = network tT tH D B M from
        funext fun τ ↦ by
          rw [torusGClosure_leftRegular_eq_twoByTwoBundledLabelledSite, Equiv.apply_symm_apply],
      congrFun (physicalMap_network tT tH D (fun _ : TV ↦ Tloc) B M) _, hsite,
      network_mul, ← congrFun (physicalMap_network tT tH D F C M) _]
    simp only [Matrix.mulVecLin_apply, Matrix.piKronecker_mulVec_apply]
    let E := Equiv.arrowProdEquivProdArrow TV (fun _ ↦ P)
      (fun v ↦ LocalConfig tT tH (fun _ ↦ Unit → G) v)
    rw [show (∑ x, (∏ v : TV, F v (Fin.cons (σc v) (r v)) (x v)) * network tT tH D C M x) =
        torusGClosure (width := width) (height := height) (leftRegularMatrix G) aC g h σc *
          (Matrix.piKronecker (twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι) *ᵥ
            regularMultigraphResidualBell tT tH (G := G) (fun _ ↦ Unit)) r by
      rw [← E.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single σc]
      · simp only [Matrix.piKronecker_mulVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [show network tT tH D C M (E.symm (σc, τ)) = _ from by
            change network tT tH D C M (fun v ↦ (σc v, τ v)) = _
            rw [network_regularMultigraphSurplusSite, network_torusLabelledFourLegSite_closure],
          Finset.prod_congr rfl fun v _ ↦ by
            change F v (Fin.cons (σc v) (r v)) (σc v, τ v) =
              twoByTwoAncillaEmbedMatrix (width := width) (height := height) ι v (r v) (τ v)
            simp [F, twoByTwoAncillaEmbedMatrix]]; ring
      · exact fun σ' _ hσ' ↦ Finset.sum_eq_zero fun τ _ ↦ by
          have ⟨v₀, hv₀⟩ : ∃ v : TV, σc v ≠ σ' v := by
            by_contra hall; push Not at hall; exact hσ' (funext hall).symm
          rw [Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [F, E, hv₀]), zero_mul]
      · simp, show regularMultigraphResidualBell tT tH (G := G) (fun _ ↦ Unit) =
        ((Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ (2 * (width * height))) •
          regularMultigraphNormalizedBell tT tH (G := G) (fun _ ↦ Unit) from funext fun τ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, regularMultigraphNormalizedBell, Fintype.card_unit,
        pow_one, Finset.prod_const, Finset.card_univ, show Fintype.card TB = 2 * (width * height) by
          simp [TorusLabelledBond, TorusVertex, ZMod.card, mul_comm]]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))), one_pow, one_mul],
      Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_const, Finset.card_univ,
      show Fintype.card TV = width * height by simp [TorusVertex, ZMod.card],
      physicalStateProduct, twoByTwoEmbeddedBellState, twoByTwoAmbientScale,
      WithLp.ofLp_smul, WithLp.ofLp_toLp, Complex.ofReal_mul, Complex.ofReal_pow, lam]; ring
  exact ⟨hfwd, (UrenEq Uloc).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hfwd, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (twoByTwoAmbientScale_pos c hc).ne'), one_smul]⟩

/-- **All-period (`width, height ≥ 1`) twisted and coherent ambient unitary renormalization:**
one translation-invariant local block unitary `Uloc` gives `Utor` (`Utorᴴ * Utor = 1`,
`Utor * Utorᴴ = 1`) and `Uren`, transporting every native closure `(g, h)` (forward and inverse,
unnormalized and normalized) and every coherent superposition onto the coarse state tensored
with `Ω_anc`. Source: SCP10, Definition 5.6, Theorem 5.9, and Observation 6.6. -/
theorem exists_regularTwoByTwoAmbientUnitary_twisted
    (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    let ψf := fun g h ↦ WithLp.toLp 2 (torusGClosure (width := width * 2) (height := height * 2)
      (leftRegularMatrix G) (fun t r d l ↦ a ![t, r, d, l]) g h)
    let ψc := fun g h ↦ WithLp.toLp 2 (torusGClosure (width := width) (height := height)
      (leftRegularMatrix G) (fun t r d l ↦ a ![t, r, d, l]) g h)
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let Utor := UtorMat (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
        let R := twoByTwoAmbientScale G width height c
        (Utorᴴ * Utor = 1 ∧ Utor * Utorᴴ = 1) ∧ ‖Ωanc ι‖ = 1 ∧
          (∀ g h, ψf g h ≠ 0 ∧ ψc g h ≠ 0 ∧
            UrenEq Uloc (ψf g h) = (R : ℂ) • physicalStateProduct (ψc g h) (Ωanc ι) ∧
            (UrenEq Uloc).symm (physicalStateProduct (ψc g h) (Ωanc ι)) = (R : ℂ)⁻¹ • ψf g h ∧
            UrenEq Uloc ((‖ψf g h‖ : ℂ)⁻¹ • ψf g h) =
              physicalStateProduct ((‖ψc g h‖ : ℂ)⁻¹ • ψc g h) (Ωanc ι) ∧
            (UrenEq Uloc).symm (physicalStateProduct ((‖ψc g h‖ : ℂ)⁻¹ • ψc g h) (Ωanc ι)) =
              (‖ψf g h‖ : ℂ)⁻¹ • ψf g h) ∧
          ∀ z : G × G → ℂ,
            let x := ∑ p, z p • ψf p.1 p.2; let y := ∑ p, z p • ψc p.1 p.2
            UrenEq Uloc x = (R : ℂ) • physicalStateProduct y (Ωanc ι) ∧
              (UrenEq Uloc).symm (physicalStateProduct y (Ωanc ι)) = (R : ℂ)⁻¹ • x ∧
              (x ≠ 0 ↔ y ≠ 0) ∧
              UrenEq Uloc ((‖x‖ : ℂ)⁻¹ • x) =
                physicalStateProduct ((‖y‖ : ℂ)⁻¹ • y) (Ωanc ι) := by
  dsimp only; let ι := regularFourLegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localTwoByTwoAmbientUnitary a ha ι
  have hUtor := twoByTwoAmbientTorusMatrix_mem_unitaryGroup (width := width) (height := height) Uloc
  have hω := norm_twoByTwoEmbeddedBellState (width := width) (height := height) ι
  have hRpos := twoByTwoAmbientScale_pos (width := width) (height := height) (G := G) c hc
  have hcl (g h : G) :=
    twoByTwoRenormUnitary_closure (width := width) (height := height) a ι c hc Uloc hU g h
  refine ⟨c, hc, ι, Uloc,
    ⟨by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUtor,
     by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUtor⟩,
    hω, fun g h ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨hfwd, hinv⟩ := hcl g h
    have hnorm := LinearIsometry.normalized_physicalStateProduct
      (UrenEq Uloc).toLinearIsometry _ _ (Ωanc ι) hRpos hω hfwd
    exact ⟨fun hz ↦ ha.regularFourLegClosure_ne_zero (width := width * 2) (height := height * 2)
        g h (congrArg WithLp.ofLp hz),
      fun hz ↦ ha.regularFourLegClosure_ne_zero g h (congrArg WithLp.ofLp hz), hfwd, hinv, hnorm,
      (UrenEq Uloc).injective (by rw [LinearIsometryEquiv.apply_symm_apply]; exact hnorm.symm)⟩
  · obtain ⟨hcoh, hiff, hcnorm⟩ := LinearIsometry.coherent_physicalStateProduct
      (UrenEq Uloc).toLinearIsometry (fun p : G × G ↦ WithLp.toLp 2 (torusGClosure
        (width := width * 2) (height := height * 2) (leftRegularMatrix G)
        (fun t r d l ↦ a ![t, r, d, l]) p.1 p.2))
      (fun p : G × G ↦ WithLp.toLp 2 (torusGClosure (width := width) (height := height)
        (leftRegularMatrix G) (fun t r d l ↦ a ![t, r, d, l]) p.1 p.2))
      (Ωanc ι) hRpos hω (fun p ↦ (hcl p.1 p.2).1) z
    have hcoh' : UrenEq Uloc _ = (twoByTwoAmbientScale G width height c : ℂ) • _ := hcoh
    exact ⟨hcoh', (UrenEq Uloc).injective (by rw [LinearIsometryEquiv.apply_symm_apply, map_smul,
      hcoh', smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]),
      hiff, hcnorm⟩

/-- **All-period (`width, height ≥ 1`) untwisted ambient unitary renormalization:**
specialization to `g = h = 1`. Source: SCP10, Observation 6.6, lines 1888–1909. -/
theorem exists_regularTwoByTwoAmbientUnitary_untwisted
    (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    let ψ := WithLp.toLp 2 (twoByTwoFineState (width := width) (height := height) (fun _ ↦ a))
    let χ := WithLp.toLp 2 (fun σ : TV → P ↦
      torusBondNetwork (fun v c ↦ a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1)
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let Utor := UtorMat (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
        let R := twoByTwoAmbientScale G width height c
        (Utorᴴ * Utor = 1 ∧ Utor * Utorᴴ = 1) ∧ ψ ≠ 0 ∧ χ ≠ 0 ∧ ‖Ωanc ι‖ = 1 ∧
          UrenEq Uloc ψ = (R : ℂ) • physicalStateProduct χ (Ωanc ι) ∧
          (UrenEq Uloc).symm (physicalStateProduct χ (Ωanc ι)) = (R : ℂ)⁻¹ • ψ ∧
          UrenEq Uloc ((‖ψ‖ : ℂ)⁻¹ • ψ) = physicalStateProduct ((‖χ‖ : ℂ)⁻¹ • χ) (Ωanc ι) ∧
          (UrenEq Uloc).symm (physicalStateProduct ((‖χ‖ : ℂ)⁻¹ • χ) (Ωanc ι)) =
            (‖ψ‖ : ℂ)⁻¹ • ψ := by
  dsimp only
  obtain ⟨c, hc, ι, Uloc, hUtor, hω, hcl, _⟩ :=
    exists_regularTwoByTwoAmbientUnitary_twisted (width := width) (height := height) a ha
  have hcl_one {w h : ℕ} [NeZero w] [NeZero h] :
      WithLp.toLp 2 (torusGClosure (width := w) (height := h) (leftRegularMatrix G)
          (fun t r d l ↦ a ![t, r, d, l]) 1 1) =
        WithLp.toLp 2 (fun σ : TorusVertex w h → P ↦
          torusBondNetwork (fun v c ↦ a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1) :=
    congrArg (WithLp.toLp 2) <| funext fun σ ↦ by
      unfold torusGClosure; congr 1 <;> funext v <;>
        simp [torusHorizontalClosure, torusVerticalClosure]
  obtain ⟨hfine, hcoarse, hfwd, hinv, hnorm, hnorm_inv⟩ := hcl 1 1
  dsimp only at hfine hcoarse hfwd hinv hnorm hnorm_inv
  rw [hcl_one (w := width * 2) (h := height * 2)] at hfine hfwd hinv hnorm hnorm_inv
  rw [hcl_one (w := width) (h := height)] at hcoarse hfwd hinv hnorm hnorm_inv
  exact ⟨c, hc, ι, Uloc, hUtor, hfine, hcoarse, hω, hfwd, hinv, hnorm, hnorm_inv⟩

end GlobalAmbientTorusUnitary

/-! ### Exact parent-Hamiltonian ground-space and projector conjugation (`width, height ≥ 2`) -/

section ParentGroundSpaceConjugation
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Right tensor-product linear map `ψ ↦ ψ ⊗ ω`. Source: SCP10, Observation 6.6. -/
def physicalStateProductRight (ω : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) where
  toFun ψ := physicalStateProduct ψ ω
  map_add' _ _ := WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct, add_mul]
  map_smul' _ _ := WithLp.ofLp_injective 2 <| funext fun _ ↦ by
    simp [physicalStateProduct, mul_assoc]

/-- Right tensoring with a unit vector `ω` is a linear isometry. Source: SCP10, Obs. 6.6. -/
def physicalStateProductRightIsometry (ω : EuclideanSpace ℂ κ) (hω : ‖ω‖ = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  { physicalStateProductRight ω with
    norm_map' := fun ψ ↦ by
      change ‖physicalStateProduct ψ ω‖ = ‖ψ‖; rw [norm_physicalStateProduct, hω, mul_one] }

private theorem inner_physicalStateProduct (ψ₁ ψ₂ : EuclideanSpace ℂ ι)
    (ω₁ ω₂ : EuclideanSpace ℂ κ) :
    ⟪physicalStateProduct ψ₁ ω₁, physicalStateProduct ψ₂ ω₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪ω₁, ω₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    physicalStateProduct, star_mul', Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Orthogonal projection onto `K ⊗ ℂ ω` acts on products as `Π_K ⊗ |ω⟩⟨ω|`. SCP10, Obs. 6.6. -/
theorem starProjection_map_physicalStateProductRight
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (ω : EuclideanSpace ℂ κ) (hω : ‖ω‖ = 1)
    (φ : EuclideanSpace ℂ ι) (ξ : EuclideanSpace ℂ κ) :
    (K.map (physicalStateProductRight ω)).starProjection (physicalStateProduct φ ξ) =
      ⟪ω, ξ⟫_ℂ • physicalStateProduct (K.starProjection φ) ω := by
  let L := K.map (physicalStateProductRight ω)
  let v := ⟪ω, ξ⟫_ℂ • physicalStateProduct (K.starProjection φ) ω
  have hsub : physicalStateProduct φ ξ - v ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨η, hη, rfl⟩
    change ⟪physicalStateProduct η ω, physicalStateProduct φ ξ - v⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, inner_physicalStateProduct, inner_physicalStateProduct]
    have hK : ⟪η, K.starProjection φ⟫_ℂ = ⟪η, φ⟫_ℂ := (sub_eq_zero.mp <| by
      rw [← inner_sub_right]
      exact (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal φ) η hη).symm
    simp [inner_self_eq_norm_sq_to_K, hω, hK, mul_comm ⟪ω, ξ⟫_ℂ]
  change L.starProjection (physicalStateProduct φ ξ) = v
  conv_lhs => rw [show physicalStateProduct φ ξ = v + (physicalStateProduct φ ξ - v) by abel]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr (show v ∈ L from
      L.smul_mem _ ⟨K.starProjection φ, K.starProjection_apply_mem φ, rfl⟩),
    L.starProjection_apply_eq_zero_iff.mpr hsub, add_zero]

/-- Matrix form of the orthogonal projector onto `K ⊗ ℂ ω`: `Π_K ⊗ |ω⟩⟨ω|`. SCP10, Obs. 6.6. -/
theorem toMatrix_starProjection_map_physicalStateProductRight [DecidableEq ι] [DecidableEq κ]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (ω : EuclideanSpace ℂ κ) (hω : ‖ω‖ = 1) :
    Matrix.toEuclideanLin.symm (K.map (physicalStateProductRight ω)).starProjection.toLinearMap =
      Matrix.kroneckerMap (· * ·) (Matrix.toEuclideanLin.symm K.starProjection.toLinearMap)
        (Matrix.vecMulVec ω.ofLp (star ω.ofLp)) := by
  apply Matrix.toEuclideanLin.injective; rw [LinearEquiv.apply_symm_apply]; ext1 v
  let b := EuclideanSpace.basisFun (ι × κ) ℂ
  let MK := Matrix.toEuclideanLin.symm K.starProjection.toLinearMap
  rw [← b.sum_repr v, map_sum, map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul]; congr 1; apply WithLp.ofLp_injective 2; funext q
  have hK (q₁ : ι) : (K.starProjection (EuclideanSpace.basisFun ι ℂ p.1)).ofLp q₁ = MK q₁ p.1 := by
    have he : (Matrix.toEuclideanLin MK (EuclideanSpace.basisFun ι ℂ p.1)).ofLp q₁ =
        (K.starProjection (EuclideanSpace.basisFun ι ℂ p.1)).ofLp q₁ :=
      congrArg (fun f ↦ (f (EuclideanSpace.basisFun ι ℂ p.1)).ofLp q₁)
        (Matrix.toEuclideanLin.apply_symm_apply K.starProjection.toLinearMap)
    rw [← he]; change (MK *ᵥ (EuclideanSpace.basisFun ι ℂ p.1).ofLp) q₁ = MK q₁ p.1
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  have hbp : b p = physicalStateProduct
      (EuclideanSpace.basisFun ι ℂ p.1) (EuclideanSpace.basisFun κ ℂ p.2) :=
    WithLp.ofLp_injective 2 <| funext fun q' ↦ by
      simp [b, physicalStateProduct, EuclideanSpace.basisFun_apply, Prod.ext_iff]
      split_ifs <;> simp_all
  rw [show (Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) MK
        (Matrix.vecMulVec ω.ofLp (star ω.ofLp))) (b p)).ofLp q =
      MK q.1 p.1 * (ω.ofLp q.2 * star (ω.ofLp p.2)) by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, b, EuclideanSpace.basisFun_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]]
  change ((K.map (physicalStateProductRight ω)).starProjection (b p)).ofLp q = _
  rw [hbp, starProjection_map_physicalStateProductRight K ω hω]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, physicalStateProduct,
    show ⟪ω, EuclideanSpace.basisFun κ ℂ p.2⟫_ℂ = star (ω.ofLp p.2) by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.basisFun_apply],
    hK]; ring

private theorem unitary_conjugate_kernel_and_projector
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ (β × γ))
    (M : Matrix (β × γ) α ℂ) (hM : Matrix.toEuclideanLin M = U.toLinearMap)
    (Hf : Matrix α α ℂ) (hHf : Hf.PosSemidef) (Hc : Matrix β β ℂ) (ω : EuclideanSpace ℂ γ)
    (hω : ‖ω‖ = 1) (hmap : Submodule.map U.toLinearMap (Matrix.toEuclideanLin Hf).ker =
      Submodule.map (physicalStateProductRight ω) (Matrix.toEuclideanLin Hc).ker) :
    let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
    (M * Hf * Mᴴ).PosSemidef ∧
      (Matrix.toEuclideanLin (M * Hf * Mᴴ)).ker =
        Submodule.map (physicalStateProductRight ω) Gc ∧
      M * Matrix.toEuclideanLin.symm Gf.starProjection.toLinearMap * Mᴴ =
        Matrix.kroneckerMap (· * ·) (Matrix.toEuclideanLin.symm Gc.starProjection.toLinearMap)
          (Matrix.vecMulVec ω.ofLp (star ω.ofLp)) ∧
      ∃ Φ : Gf ≃ₗᵢ[ℂ] Gc, ∀ x : Gf, U x.val = physicalStateProduct (Φ x).val ω := by
  dsimp only; let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
  have hadj := toEuclideanLin_conjTranspose_of_isometryEquiv U M hM
  refine ⟨hHf.mul_mul_conjTranspose_same M, ?_, ?_, ?_⟩
  · rw [← hmap]; ext y
    change Matrix.toEuclideanLin (M * Hf * Mᴴ) y = 0 ↔ y ∈ Submodule.map U.toLinearMap Gf
    rw [show Matrix.toEuclideanLin (M * Hf * Mᴴ) y = U (Matrix.toEuclideanLin Hf (U.symm y)) by
        rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          LinearMap.comp_apply, hM, hadj]; rfl, Submodule.mem_map]
    exact ⟨fun hy ↦ ⟨U.symm y, U.injective (by simpa [map_zero] using hy), U.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; change U (Matrix.toEuclideanLin Hf (U.symm (U x))) = 0
                            rw [U.symm_apply_apply, hx, map_zero]⟩
  · rw [← toMatrix_starProjection_map_physicalStateProductRight Gc ω hω]
    apply Matrix.toEuclideanLin.injective; rw [LinearEquiv.apply_symm_apply]; ext1 y
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.comp_apply, hM, hadj, LinearEquiv.apply_symm_apply]
    change U (Gf.starProjection (U.symm y)) = _
    rw [show U (Gf.starProjection (U.symm y)) =
        (Submodule.map U.toLinearMap Gf).starProjection (U (U.symm y)) from
      U.toLinearIsometry.map_starProjection Gf (U.symm y), U.apply_symm_apply]
    exact (show ∀ {K₁ K₂ : Submodule ℂ _}, K₁ = K₂ →
      K₁.starProjection y = K₂.starProjection y from by rintro K _ rfl; rfl) hmap
  · let e1 : Gf ≃ₗᵢ[ℂ] Submodule.map U.toLinearMap Gf :=
      { toLinearEquiv := U.toLinearEquiv.submoduleMap Gf, norm_map' := fun x ↦ U.norm_map x.val }
    let J := (physicalStateProductRightIsometry (ι := β) ω hω).comp Gc.subtypeₗᵢ
    have hJ : LinearMap.range J.toLinearMap = Submodule.map (physicalStateProductRight ω) Gc := by
      ext z; simp only [LinearMap.mem_range, Submodule.mem_map]
      exact ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, hz⟩⟩
    exact ⟨((e1.trans (LinearIsometryEquiv.ofEq _ _ hmap)).trans
        (LinearIsometryEquiv.ofEq _ _ hJ.symm)).trans J.equivRange.symm,
      fun x ↦ (congrArg Subtype.val (LinearIsometryEquiv.apply_symm_apply J.equivRange
        (LinearIsometryEquiv.ofEq _ _ hJ.symm
          (LinearIsometryEquiv.ofEq _ _ hmap (e1 x))))).symm⟩

/-- The Euclidean-space kernel of `H` is the pushforward of `(Matrix.mulVecLin H).ker` along
`WithLp.linearEquiv 2 ℂ`. Source: SCP10, Theorem 5.9. -/
theorem ker_toEuclideanLin_eq_ker_mulVecLin {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) :
    (Matrix.toEuclideanLin H).ker = Submodule.map
      (WithLp.linearEquiv 2 ℂ (α → ℂ)).symm.toLinearMap (Matrix.mulVecLin H).ker := by
  ext ψ
  exact ⟨fun h0 ↦ ⟨ψ.ofLp, congrArg WithLp.ofLp h0, WithLp.toLp_ofLp 2 ψ⟩,
    fun ⟨_, hx, hψ⟩ ↦ hψ ▸ congrArg (WithLp.toLp 2) hx⟩

/-- For any semi-regular virtual representation `U`, `G`-injective tensor `a`, and complete positive
four-spin labelled plaquette parent Hamiltonian `H` on a `w × h` torus (`w, h ≥ 2`), the Euclidean
kernel of `H` equals the commuting-closure span and has dimension
`Nat.card (CommutingPairConjugacyClass G)`. Source: SCP10, Theorems 5.7 and 5.9. -/
theorem ker_torusLabelledPlaquetteHamiltonian_of_isSemiRegular
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    {d w h : ℕ} [NeZero w] [NeZero h] [Fact (1 < w)] [Fact (1 < h)]
    {U : G →* Matrix X X ℂ}
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    {a : X → X → X → X → Fin d → ℂ}
    (haInj : IsGInjective (torusLegRep U) (siteMap a))
    (P : (q : TorusVertex w h) →
      Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
        (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    let H := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian
    (Matrix.toEuclideanLin H).ker = Submodule.span ℂ (Set.range
        fun p : {p : G × G // Commute p.1 p.2} ↦
          WithLp.toLp 2 (torusGClosure (width := w) (height := h) U a p.1.1 p.1.2)) ∧
    Module.finrank ℂ (Matrix.toEuclideanLin H).ker =
      Nat.card (CommutingPairConjugacyClass G) := by
  classical
  let := Fintype.ofFinite G
  intro H
  rw [ker_toEuclideanLin_eq_ker_mulVecLin]
  exact ⟨by rw [haInj.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular
        hSemi P hP, Submodule.map_span, ← Set.range_comp]; rfl,
    by rw [LinearEquiv.finrank_map_eq]
       exact haInj.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular hSemi P hP⟩

private theorem ker_plaquetteHam_eq_span {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    {w h : ℕ} [NeZero w] [NeZero h] [Fact (1 < w)] [Fact (1 < h)] {a : (Fin 4 → G) → Fin d → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a))
    (P : (q : TorusVertex w h) →
      Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
        (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent (fun t r d' l ↦ a ![t, r, d', l]) q (P q)) :
    let H := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian
    H.PosSemidef ∧
      (Matrix.toEuclideanLin H).ker =
        Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
          WithLp.toLp 2 (torusGClosure (width := w) (height := h)
            (leftRegularMatrix G) (fun t r d' l ↦ a ![t, r, d', l]) p.1.1 p.1.2))) ∧
      Module.finrank ℂ (Matrix.toEuclideanLin H).ker =
        Nat.card (CommutingPairConjugacyClass G) ∧
      ∀ g h', (WithLp.toLp 2 (torusGClosure (width := w) (height := h)
        (leftRegularMatrix G) (fun t r d' l ↦ a ![t, r, d', l]) g h') ∈
          (Matrix.toEuclideanLin H).ker ↔ Commute g h') := by
  dsimp only; let H := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
    torusLabelledPlaquetteRegion P).hamiltonian
  have haInj := ha.torusLegRep_of_regularFourLeg.toIsGInjective
  have hker := ker_toEuclideanLin_eq_ker_mulVecLin H
  refine ⟨ManyBody.Interaction.posSemidef_hamiltonian fun q ↦ by
      change (ManyBody.place (X := fun _ : TorusVertex w h ↦ Fin d)
        (torusLabelledPlaquetteRegion q) (P q)).PosSemidef
      exact ManyBody.posSemidef_place (hP q).1,
    by rw [hker, haInj.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan P hP,
        Submodule.map_span, ← Set.range_comp]; rfl,
    by rw [hker, LinearEquiv.finrank_map_eq]
       exact haInj.finrank_torusLabelledPlaquetteParentKernel P hP,
    fun g h' ↦ by
      change Matrix.toEuclideanLin H (WithLp.toLp 2 _) = 0 ↔ Commute g h'
      rw [← haInj.torusLabelledPlaquetteHamiltonian_commutingClosure_iff P hP g h']
      exact ⟨fun h0 ↦ congrArg WithLp.ofLp h0, fun h0 ↦ congrArg (WithLp.toLp 2) h0⟩⟩

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
local instance : Fact (1 < width * 2) := ⟨by have := Fact.out (p := 1 < width); omega⟩
local instance : Fact (1 < height * 2) := ⟨by have := Fact.out (p := 1 < height); omega⟩
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "PR" => torusLabelledPlaquetteRegion
local notation "RP" => RegionPhysicalConfig (d := d)
local notation "UrenEq" => twoByTwoRenormUnitary (width := width) (height := height)
local notation "UrenMat" => twoByTwoRenormMatrix (width := width) (height := height)
local notation "Ωanc" => twoByTwoEmbeddedBellState (width := width) (height := height)

/-- **Parent ground-space ambient unitary equivalence capstone (`width, height ≥ 2`):**
`Uloc` induces a depth-1 ambient unitary conjugating `ker H_f` onto `ker H_c ⊗ ℂ Ω_anc`,
`H_f` to a PSD matrix with kernel `ker H_c ⊗ ℂ Ω_anc`, and `projF` onto
`projC ⊗ |Ω_anc⟩⟨Ω_anc|`, with `Φ : ker H_f ≃ₗᵢ[ℂ] ker H_c` preserving dimension,
orthogonality, and commuting-closure sectors. Source: SCP10, Thms. 5.7, 5.9, Obs. 6.6. -/
theorem exists_regularTwoByTwoAmbientUnitary_parentGroundSpace
    (a : (Fin 4 → G) → Fin d → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a))
    (Pf : (q : FV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hPf : ∀ q, IsTorusLabelledPlaquetteParent (fun t r d' l ↦ a ![t, r, d', l]) q (Pf q))
    (Pc : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hPc : ∀ q, IsTorusLabelledPlaquetteParent (fun t r d' l ↦ a ![t, r, d', l]) q (Pc q)) :
    let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : FV ↦ Fin d) PR Pf).hamiltonian
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
    let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
    let ψf := fun g h ↦ WithLp.toLp 2 (torusGClosure (width := width * 2) (height := height * 2)
      (leftRegularMatrix G) (fun t r d' l ↦ a ![t, r, d', l]) g h)
    let ψc := fun g h ↦ WithLp.toLp 2 (torusGClosure (width := width) (height := height)
      (leftRegularMatrix G) (fun t r d' l ↦ a ![t, r, d', l]) g h)
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G) ↪ (Fin 3 → Fin d),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → Fin d) ℂ,
        let projF := Matrix.toEuclideanLin.symm Gf.starProjection.toLinearMap
        let projC := Matrix.toEuclideanLin.symm Gc.starProjection.toLinearMap
        ‖Ωanc ι‖ = 1 ∧
          Submodule.map (UrenEq Uloc).toLinearMap Gf =
            Submodule.map (physicalStateProductRight (Ωanc ι)) Gc ∧
          (UrenMat Uloc * Hf * (UrenMat Uloc)ᴴ).PosSemidef ∧
          (Matrix.toEuclideanLin (UrenMat Uloc * Hf * (UrenMat Uloc)ᴴ)).ker =
            Submodule.map (physicalStateProductRight (Ωanc ι)) Gc ∧
          UrenMat Uloc * projF * (UrenMat Uloc)ᴴ =
            Matrix.kroneckerMap (· * ·) projC
              (Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp)) ∧
          Module.finrank ℂ Gf = Module.finrank ℂ Gc ∧
          Module.finrank ℂ Gf = Nat.card (CommutingPairConjugacyClass G) ∧
          (∀ g h, (ψf g h ∈ Gf ↔ Commute g h) ∧ (ψc g h ∈ Gc ↔ Commute g h)) ∧
          ∃ Φ : Gf ≃ₗᵢ[ℂ] Gc,
            (∀ x : Gf, UrenEq Uloc x.val = physicalStateProduct (Φ x).val (Ωanc ι)) ∧
            ∀ g h (_ : Commute g h) (hf : ψf g h ∈ Gf) (_ : ψc g h ∈ Gc),
              (Φ ⟨(‖ψf g h‖ : ℂ)⁻¹ • ψf g h, Gf.smul_mem _ hf⟩).val =
                (‖ψc g h‖ : ℂ)⁻¹ • ψc g h := by
  let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : FV ↦ Fin d) PR Pf).hamiltonian
  let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
  let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
  let ι := regularFourLegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localTwoByTwoAmbientUnitary a ha ι
  have hω := norm_twoByTwoEmbeddedBellState (width := width) (height := height) ι
  have hRpos := twoByTwoAmbientScale_pos (width := width) (height := height) (G := G) c hc
  have hcl (g h : G) :=
    (twoByTwoRenormUnitary_closure (width := width) (height := height) a ι c hc Uloc hU g h).1
  obtain ⟨hHf_psd, hGf, hdim_f, hiff_f⟩ := ker_plaquetteHam_eq_span ha Pf hPf
  obtain ⟨_, hGc, hdim_c, hiff_c⟩ := ker_plaquetteHam_eq_span ha Pc hPc
  have hmap : Submodule.map (UrenEq Uloc).toLinearMap Gf =
      Submodule.map (physicalStateProductRight (Ωanc ι)) Gc := by
    rw [show Gf = _ from hGf, show Gc = _ from hGc, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, rfl⟩; change UrenEq Uloc _ ∈ _; rw [hcl p.1.1 p.1.2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))
    · rintro _ ⟨p, rfl⟩; change physicalStateProductRight (Ωanc ι) _ ∈ _
      rw [show physicalStateProductRight (Ωanc ι) _ =
          (twoByTwoAmbientScale G width height c : ℂ)⁻¹ • (UrenEq Uloc).toLinearMap _ from by
        change _ = (twoByTwoAmbientScale G width height c : ℂ)⁻¹ • UrenEq Uloc _
        rw [hcl p.1.1 p.1.2, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'),
          one_smul]; rfl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))
  obtain ⟨hpsd, hconj_ker, hproj, Φ, hΦ_apply⟩ := unitary_conjugate_kernel_and_projector
    (UrenEq Uloc) (UrenMat Uloc) (LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _)
    Hf hHf_psd Hc (Ωanc ι) hω hmap
  refine ⟨c, hc, ι, Uloc, hω, hmap, hpsd, hconj_ker, hproj, hdim_f.trans hdim_c.symm, hdim_f,
    fun g h ↦ ⟨hiff_f g h, hiff_c g h⟩, Φ, hΦ_apply, fun g h _ hf _ ↦ ?_⟩
  let ψfg := WithLp.toLp 2 (torusGClosure (width := width * 2) (height := height * 2)
    (leftRegularMatrix G) (fun t r d' l ↦ a ![t, r, d', l]) g h)
  exact (physicalStateProductRightIsometry (ι := TV → Fin d) (Ωanc ι) hω).injective
    ((hΦ_apply ⟨(‖ψfg‖ : ℂ)⁻¹ • ψfg, Gf.smul_mem _ hf⟩).symm.trans
      (LinearIsometry.normalized_physicalStateProduct
        (UrenEq Uloc).toLinearIsometry _ _ (Ωanc ι) hRpos hω (hcl g h)))

/-- Canonical labelled plaquette projector specialization for all `width, height ≥ 2`.
Source: SCP10, Theorems 5.7 and 5.9, and Observation 6.6. -/
theorem exists_regularTwoByTwoAmbientUnitary_plaquetteProjectorGroundSpace
    (a : (Fin 4 → G) → Fin d → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    let aC : G → G → G → G → Fin d → ℂ := fun t r d' l ↦ a ![t, r, d', l]
    let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : FV ↦ Fin d) PR
      (torusLabelledPlaquetteProjector (width := width * 2) (height := height * 2) aC)).hamiltonian
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR
      (torusLabelledPlaquetteProjector (width := width) (height := height) aC)).hamiltonian
    let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G) ↪ (Fin 3 → Fin d),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → Fin d) ℂ,
        ‖Ωanc ι‖ = 1 ∧
          Submodule.map (UrenEq Uloc).toLinearMap Gf =
            Submodule.map (physicalStateProductRight (Ωanc ι)) Gc ∧
          UrenMat Uloc * Matrix.toEuclideanLin.symm Gf.starProjection.toLinearMap *
              (UrenMat Uloc)ᴴ =
            Matrix.kroneckerMap (· * ·) (Matrix.toEuclideanLin.symm Gc.starProjection.toLinearMap)
              (Matrix.vecMulVec (Ωanc ι).ofLp (star (Ωanc ι).ofLp)) ∧
          Module.finrank ℂ Gf = Module.finrank ℂ Gc ∧
          Module.finrank ℂ Gf = Nat.card (CommutingPairConjugacyClass G) := by
  obtain ⟨c, hc, ι, Uloc, hω, hmap, _, _, hproj, hdim1, hdim2, _, _⟩ :=
    exists_regularTwoByTwoAmbientUnitary_parentGroundSpace (width := width) (height := height) a ha
      (torusLabelledPlaquetteProjector (width := width * 2) (height := height * 2)
        (fun t r d' l ↦ a ![t, r, d', l])) (isTorusLabelledPlaquetteParent_projector _)
      (torusLabelledPlaquetteProjector (width := width) (height := height)
        (fun t r d' l ↦ a ![t, r, d', l])) (isTorusLabelledPlaquetteParent_projector _)
  exact ⟨c, hc, ι, Uloc, hω, hmap, hproj, hdim1, hdim2⟩

end ParentGroundSpaceConjugation
end TNLean.PEPS
