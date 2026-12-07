/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoOpenBoundaryUnitary

/-!
# Twisted-cylinder `(2w) × (2h)` ambient unitary renormalization for regular PEPS

Using the exact same translation-invariant local block unitary
`Uloc ∈ Matrix.unitaryGroup (Fin 4 → P) ℂ` and surplus embedding `ι : (Fin 4 → G) ↪ (Fin 3 → P)`
from `exists_localTwoByTwoAmbientUnitary`, this module establishes exact depth-1 ambient unitary
renormalization on the periodic-horizontal / open-vertical `(2w) × (2h)` cylinder (`w, h ≥ 1`)
with an arbitrary horizontal seam flux twist `g ∈ G`:

1. `⨂_v Uloc` maps every fine twisted-cylinder state `Ψ_f^{cyl}(g, β)` (forward, inverse,
   unnormalized, and normalized) onto `Ψ_c^{cyl}(g, Prod.fst ∘ β) ⊗ Ω^{cyl}(δ)` with the
   twist-independent orthonormal `|G|^{2w}`-dimensional boundary-surplus ancilla family `Ω^{cyl}`
   and globally `G`-invariant `δ e = (β e).1⁻¹ * (β e).2`.
2. Non-abelian centralizer dimension law (`finrank_cylBoundaryImage_mul_centralizer`):
   for every `w, h ≥ 1` and every `g ∈ G`,
   `dim Im(Ψ^{cyl}(g)) · |Z_G(g)| = |G|^{2w}` (specializing at `g = 1` to `|G|^{2w - 1}`),
   and `U_ren^{cyl}` maps `Im(Ψ_f^{cyl}(g))` isometrically onto `Im(Ψ_c^{cyl}(g)) ⊗ span{Ω^{cyl}}`,
   realizing `dim Im(Ψ_f^{cyl}(g)) = dim Im(Ψ_c^{cyl}(g)) · |G|^{2w}`.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6 and
Theorem 6.9, `Papers/1001.3807/paper_v3.tex`, lines 1818–1915 and 2027–2076.
**Scope restriction (regular homogeneous fixed point):** regular finite-group four-leg tensors
on periodic tori, open rectangles (`RegularTwoByTwoOpenBoundaryUnitary.lean`), and twisted
cylinders; nonregular representations, approximate schemes, and excited-spectrum
parent-Hamiltonian operator equality remain outside scope. See
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace TNLean.PEPS

section Cylinder

/-- Coarse vertices of a periodic-horizontal / open-vertical `w × h` cylinder. SCP10, Obs. 6.6. -/
abbrev CylVertex (w h : ℕ) := ZMod w × Fin h

/-- Interior coarse bonds (`2wh - w`: periodic horizontal + open vertical) of `w × h`. SCP10. -/
abbrev CylInteriorBond (w h : ℕ) := (ZMod w × Fin h) ⊕ (ZMod w × Fin (h - 1))

/-- Open boundary legs (`2 w`: top and bottom periodic rings) of a `w × h` cylinder. SCP10, 6.6. -/
abbrev CylBoundary (w : ℕ) := ZMod w ⊕ ZMod w

/-- Tiling bijection grouping `(2w) × (2h)` cylinder sites into `w × h` `2 × 2` blocks. SCP10. -/
def cylTilingEquiv (w h : ℕ) [NeZero w] : CylVertex w h × Fin 4 ≃ CylVertex (w * 2) (h * 2) :=
  ((Equiv.refl (CylVertex w h)).prodCongr kitaevCornerEquiv).trans
    ((Equiv.prodProdProdComm (ZMod w) (Fin h) (Fin 2) (Fin 2)).trans
      ((kitaevDoubleCoordinateEquiv w).prodCongr (finProdFinEquiv (m := h) (n := 2))))

/-- Incidence bijection for the periodic-horizontal / open-vertical `w × h` cylinder. SCP10. -/
def cylLegEquiv (w h : ℕ) [NeZero w] [NeZero h] :
    (CylInteriorBond w h × Bool) ⊕ CylBoundary w ≃ CylVertex w h × Fin 4 where
  toFun
    | Sum.inl (Sum.inl (x, y), false) => ((x, y), 1)
    | Sum.inl (Sum.inl (x, y), true) => ((x + 1, y), 3)
    | Sum.inl (Sum.inr (x, y), false) => ((x, ⟨y.val, by omega⟩), 0)
    | Sum.inl (Sum.inr (x, y), true) => ((x, ⟨y.val + 1, by omega⟩), 2)
    | Sum.inr (Sum.inl x) => ((x, ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩), 0)
    | Sum.inr (Sum.inr x) => ((x, ⟨0, NeZero.pos h⟩), 2)
  invFun p := match p.2 with
    | 0 => if hy : p.1.2.val + 1 < h then Sum.inl (Sum.inr (p.1.1, ⟨p.1.2.val, by omega⟩), false)
        else Sum.inr (Sum.inl p.1.1)
    | 1 => Sum.inl (Sum.inl p.1, false)
    | 2 => if hy : 0 < p.1.2.val then Sum.inl (Sum.inr (p.1.1, ⟨p.1.2.val - 1, by omega⟩), true)
        else Sum.inr (Sum.inr p.1.1)
    | 3 => Sum.inl (Sum.inl (p.1.1 - 1, p.1.2), true)
  left_inv z := by
    have hh := NeZero.pos h
    rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, b⟩ | b
    · cases b <;> simp
    · cases b <;> (dsimp only; split_ifs <;> first | omega | rfl)
    · rcases b with x | x <;> (dsimp only; split_ifs <;> first | omega | rfl)
  right_inv := fun ⟨⟨_, _⟩, j⟩ ↦ by
    fin_cases j
    · dsimp only; split_ifs <;> (dsimp only; first | (simp [Fin.ext_iff]; done) |
        (simp [Fin.ext_iff]; omega))
    · rfl
    · dsimp only; split_ifs <;> (dsimp only; first | (simp [Fin.ext_iff]; done) |
        (simp [Fin.ext_iff]; omega))
    · simp

/-- Pairing bijection from coarse cylinder open boundary legs to adjacent fine boundary legs. -/
def cylFineBoundaryEquiv (w : ℕ) [NeZero w] : CylBoundary w × Fin 2 ≃ CylBoundary (w * 2) where
  toFun
    | (Sum.inl x, k) => Sum.inl (kitaevDoubleCoordinateEquiv w (x, k))
    | (Sum.inr x, k) => Sum.inr (kitaevDoubleCoordinateEquiv w (x, k))
  invFun
    | Sum.inl x => let p := (kitaevDoubleCoordinateEquiv w).symm x; (Sum.inl p.1, p.2)
    | Sum.inr x => let p := (kitaevDoubleCoordinateEquiv w).symm x; (Sum.inr p.1, p.2)
  left_inv := fun ⟨b, k⟩ ↦ by rcases b with x | x <;> simp
  right_inv b := by rcases b with x | x <;> simp

/-- Decomposition of fine interior cylinder bonds into paired coarse interior bonds plus the four
internal bonds of each `2 × 2` block. Source: SCP10, Observation 6.6. -/
def cylFineBondEquiv (w h : ℕ) [NeZero w] :
    (CylInteriorBond w h × Fin 2) ⊕ (CylVertex w h × Fin 4) ≃ CylInteriorBond (w * 2) (h * 2) where
  toFun
    | Sum.inl (Sum.inl (x, y), k) =>
        Sum.inl (kitaevDoubleCoordinateEquiv w (x, 1), ⟨2 * y.val + (1 - k.val), by omega⟩)
    | Sum.inl (Sum.inr (x, y), k) =>
        Sum.inr (kitaevDoubleCoordinateEquiv w (x, k), ⟨2 * y.val + 1, by omega⟩)
    | Sum.inr ((x, y), 0) =>
        Sum.inl (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val + 1, by omega⟩)
    | Sum.inr ((x, y), 1) => Sum.inr (kitaevDoubleCoordinateEquiv w (x, 1), ⟨2 * y.val, by omega⟩)
    | Sum.inr ((x, y), 2) => Sum.inl (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val, by omega⟩)
    | Sum.inr ((x, y), 3) => Sum.inr (kitaevDoubleCoordinateEquiv w (x, 0), ⟨2 * y.val, by omega⟩)
  invFun
    | Sum.inl (xf, y) =>
        let p := (kitaevDoubleCoordinateEquiv w).symm xf
        if p.2 = 1 then Sum.inl (Sum.inl (p.1, ⟨y.val / 2, by omega⟩), ⟨1 - y.val % 2, by omega⟩)
        else Sum.inr ((p.1, ⟨y.val / 2, by omega⟩), if y.val % 2 = 1 then 0 else 2)
    | Sum.inr (xf, y) =>
        let p := (kitaevDoubleCoordinateEquiv w).symm xf
        if hy : y.val % 2 = 1 then Sum.inl (Sum.inr (p.1, ⟨y.val / 2, by omega⟩), p.2)
        else Sum.inr ((p.1, ⟨y.val / 2, by omega⟩), if p.2 = 1 then 1 else 3)
  left_inv z := by
    rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, k⟩ | ⟨⟨x, y⟩, i⟩
    · fin_cases k <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
    · fin_cases k <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
    · fin_cases i <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | contradiction | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
  right_inv e := by
    rcases e with ⟨xf, y⟩ | ⟨xf, y⟩
    · obtain ⟨⟨x, b⟩, rfl⟩ := (kitaevDoubleCoordinateEquiv w).surjective xf
      fin_cases b <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | contradiction | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
    · obtain ⟨⟨x, b⟩, rfl⟩ := (kitaevDoubleCoordinateEquiv w).surjective xf
      fin_cases b <;> (dsimp only; simp only [Equiv.symm_apply_apply]; split_ifs <;>
        first | contradiction | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))

private def cylTwist {G : Type*} [Group G] (w h : ℕ) [NeZero w] (g : G) :
    CylInteriorBond w h → G
  | Sum.inl (x, _) => if x + 1 = 0 then g else 1
  | Sum.inr _ => 1

variable {G P : Type*}

/-- Regular PEPS state on the `w × h` cylinder (`w, h ≥ 1`) with horizontal seam flux twist
`g ∈ G` and open top/bottom boundary configuration `β`. Source: SCP10, Obs. 6.5–6.6. -/
def cylRegularState [Group G] [Fintype G] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ) (g : G) (β : CylBoundary w → G) :
    EuclideanSpace ℂ (CylVertex w h → P) :=
  openNetState (cylLegEquiv w h) (cylTwist w h g) a β

/-- Fine regular PEPS state on the `(2w) × (2h)` cylinder (`w, h ≥ 1`) with horizontal twist `g`
and paired open boundary configuration `β`. Source: SCP10, Observations 6.5–6.6. -/
def cylFineState [Group G] [Fintype G] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ) (g : G) (β : CylBoundary w → G × G) :
    EuclideanSpace ℂ (CylVertex (w * 2) (h * 2) → P) :=
  cylRegularState (w * 2) (h * 2) a g fun b ↦
    let p := (cylFineBoundaryEquiv w).symm b; if p.2 = 0 then (β p.1).1 else (β p.1).2

/-- Depth-1 blockwise ambient unitary matrix `⨂_v Uloc` on `(2w) × (2h)` cylinder spins. -/
def cylTwoByTwoAmbientMatrix {w h : ℕ} [NeZero w] (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) :
    Matrix (CylVertex (w * 2) (h * 2) → P) (CylVertex (w * 2) (h * 2) → P) ℂ :=
  openNetAmbientMatrix (P := P) (cylTilingEquiv w h) Uloc

/-- The depth-1 blockwise cylinder matrix is unitary. Source: SCP10, Obs. 6.6. -/
theorem cylTwoByTwoAmbientMatrix_mem_unitaryGroup [Fintype P] [DecidableEq P] {w h : ℕ} [NeZero w]
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    cylTwoByTwoAmbientMatrix (w := w) (h := h) (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) ∈
      Matrix.unitaryGroup (CylVertex (w * 2) (h * 2) → P) ℂ :=
  openNetAmbientMatrix_mem_unitaryGroup (P := P) (cylTilingEquiv w h) Uloc

/-- Depth-1 ambient unitary renormalization on the `(2w) × (2h)` cylinder. SCP10, Obs. 6.6. -/
def cylTwoByTwoRenormUnitary [Fintype P] [DecidableEq P] {w h : ℕ} [NeZero w]
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    EuclideanSpace ℂ (CylVertex (w * 2) (h * 2) → P) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((CylVertex w h → P) × (CylVertex w h → Fin 3 → P)) :=
  openNetRenormUnitary (cylTilingEquiv w h) Uloc

/-- Twist-independent embedded ancilla state on the `w × h` cylinder (`2wh - w` interior Bell pairs
and `2w` fixed top/bottom boundary surplus states `δ`, embedded via `ι`). SCP10, Obs. 6.5–6.6. -/
def cylEmbeddedAncillaState [Group G] [Fintype G] [DecidableEq P] (w h : ℕ) [NeZero w] [NeZero h]
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (δ : CylBoundary w → G) :
    EuclideanSpace ℂ (CylVertex w h → Fin 3 → P) :=
  openNetEmbeddedAncilla (cylLegEquiv w h) ι δ

/-- Exact orthonormality inner product of `cylEmbeddedAncillaState`. Source: SCP10, 6.5–6.6. -/
theorem inner_cylEmbeddedAncillaState [Group G] [Fintype G] [DecidableEq G] [Fintype P]
    [DecidableEq P] (w h : ℕ) [NeZero w] [NeZero h] (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (δ₁ δ₂ : CylBoundary w → G) :
    ⟪cylEmbeddedAncillaState w h ι δ₁, cylEmbeddedAncillaState w h ι δ₂⟫_ℂ =
      if δ₁ = δ₂ then 1 else 0 :=
  openNetEmbeddedAncilla_inner (cylLegEquiv w h) ι δ₁ δ₂

/-- The `|G|^{2w}` twist-independent embedded cylinder ancilla states are orthonormal. SCP10. -/
theorem orthonormal_cylEmbeddedAncillaState [Group G] [Fintype G] [Fintype P] [DecidableEq P]
    (w h : ℕ) [NeZero w] [NeZero h] (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    Orthonormal ℂ (cylEmbeddedAncillaState w h (G := G) ι) := by
  classical
  exact orthonormal_iff_ite.mpr (inner_cylEmbeddedAncillaState w h ι)

/-- Positive renormalization scale `(√(|G| c^3))^{wh} (√|G|)^{2wh - w}` on the cylinder. -/
def cylTwoByTwoScale (G : Type*) [Fintype G] (w h : ℕ) (c : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) ^ (w * h) *
    Real.sqrt (Fintype.card G : ℝ) ^ (2 * w * h - w)

/-- The cylinder renormalization scale is strictly positive for `c > 0`. Source: SCP10, 6.6. -/
theorem cylTwoByTwoScale_pos [Group G] [Fintype G] (w h : ℕ) (c : ℝ) (hc : 0 < c) :
    0 < cylTwoByTwoScale G w h c :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (pow_pos hc 3))) _) (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _)

/-- Subtracting `1` from the upper half of a doubled periodic coordinate yields its lower half.
Source: SCP10, Observation 6.6. -/
theorem doubleCoord_sub1 (w : ℕ) [NeZero w] (x : ZMod w) :
    kitaevDoubleCoordinateEquiv w (x, 1) - 1 = kitaevDoubleCoordinateEquiv w (x, 0) := by
  have h := congrArg Prod.fst (kitaevPeriodicTilingEquiv_right (width := w) (height := 1)
    ((x, 0), 2))
  exact (eq_sub_of_add_eq (by simpa [kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
    kitaevTiledRight] using h.symm)).symm

/-- Subtracting `1` from the lower half of a doubled periodic coordinate steps to the previous
upper half. Source: SCP10, Observation 6.6. -/
theorem doubleCoord_sub0 (w : ℕ) [NeZero w] (x : ZMod w) :
    kitaevDoubleCoordinateEquiv w (x, 0) - 1 = kitaevDoubleCoordinateEquiv w (x - 1, 1) := by
  have h := congrArg Prod.fst (kitaevPeriodicTilingEquiv_right (width := w) (height := 1)
    ((x - 1, 0), 1))
  exact (eq_sub_of_add_eq (by simpa [kitaevPeriodicTilingEquiv, kitaevCornerEquiv,
    kitaevTiledRight, sub_add_cancel] using h.symm)).symm

private theorem cylFineState_eq_blocked [Group G] [Fintype G] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ) (g : G) (β : CylBoundary w → G × G)
    (τ : CylVertex w h → Fin 4 → P) :
    cylFineState w h a g β ((openNetPhysEquiv (P := P) (cylTilingEquiv w h)).symm τ) =
      openNetBlockedState (cylLegEquiv w h) (cylTwist w h g) a β τ := by
  refine openNetFine_eq_blocked_of_legs (cylLegEquiv w h) (cylLegEquiv (w * 2) (h * 2))
    (cylTilingEquiv w h) (cylFineBondEquiv w h) (cylTwist w h g) (cylTwist (w * 2) (h * 2) g)
    a β _ τ fun η xint ⟨x, y⟩ k j ↦ ?_
  have hh := NeZero.pos h
  have hc0 : kitaevCornerEquiv 0 = (1, 1) := rfl; have hc1 : kitaevCornerEquiv 1 = (1, 0) := rfl
  have hc2 : kitaevCornerEquiv 2 = (0, 0) := rfl; have hc3 : kitaevCornerEquiv 3 = (0, 1) := rfl
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl
  all_goals
    simp only [twoByTwoSiteLegs, cylTilingEquiv, finProdFinEquiv, openLegConfig, cylLegEquiv,
      cylTwist, hc0, hc1, hc2, hc3, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.prodProdProdComm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.map_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, doubleCoord_sub0, doubleCoord_sub1,
      kitaevDoubleCoordinateEquiv_seam, true_and, false_and, zero_ne_one, ↓reduceIte]
    try split_ifs <;> try omega
    all_goals
      simp only [openNetBondPackEquiv, cylFineBondEquiv, cylFineBoundaryEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, one_smul]
      try split_ifs <;> try omega
      all_goals
        try simp only [Fin.ext_iff, Fin.val_zero, Prod.smul_def, smul_eq_mul, ↓reduceIte]
        try split_ifs <;> try omega
        all_goals first
          | (apply congrArg (fun p : CylVertex w h ↦ xint p _);
              exact Prod.ext rfl (Fin.ext (by dsimp; omega)))
          | (first
              | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).1)
              | apply congrArg (fun e : CylInteriorBond w h ↦ (η e).2)
              | apply congrArg (fun e : CylInteriorBond w h ↦ g * (η e).1)
              | apply congrArg (fun e : CylInteriorBond w h ↦ g * (η e).2)
             congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega)))

/-- **Deterministic depth-1 ambient unitary renormalization on the `(2w) × (2h)` twisted cylinder
(`w, h ≥ 1`, arbitrary `g ∈ G`):** the exact same `Uloc` and `ι` map every fine twisted-cylinder
state `Ψ_f^{cyl}(g, β)` (forward, inverse, unnormalized, and normalized) onto
`Ψ_c^{cyl}(g, Prod.fst ∘ β) ⊗ Ω^{cyl}(δ)` with twist-independent `Ω^{cyl}` and globally
`G`-invariant `δ e = (β e).1⁻¹ * (β e).2`. Source: SCP10, Observations 6.5–6.6. -/
theorem cylTwoByTwoRenormUnitary_state [Group G] [Fintype G] [Fintype P] [DecidableEq P]
    (w h : ℕ) [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (c : ℝ) (hc : 0 < c) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * twoByTwoBlockMatrix a =
      (Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) : ℂ) • twoByTwoEmbeddedSurplusMatrix a ι)
    (g : G) (β : CylBoundary w → G × G) :
    let ψf := cylFineState w h a g β
    let ψc := cylRegularState w h a g (Prod.fst ∘ β)
    let δ : CylBoundary w → G := fun e ↦ (β e).1⁻¹ * (β e).2
    let Ω := cylEmbeddedAncillaState w h ι δ
    let R := cylTwoByTwoScale G w h c
    cylTwoByTwoRenormUnitary Uloc ψf = (R : ℂ) • physicalStateProduct ψc Ω ∧
      (cylTwoByTwoRenormUnitary Uloc).symm (physicalStateProduct ψc Ω) = (R : ℂ)⁻¹ • ψf ∧
      cylTwoByTwoRenormUnitary Uloc ((‖ψf‖ : ℂ)⁻¹ • ψf) =
        physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) Ω ∧
      (cylTwoByTwoRenormUnitary Uloc).symm
          (physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) Ω) = (‖ψf‖ : ℂ)⁻¹ • ψf ∧
      ∀ (k : G) (e : CylBoundary w), (k * (β e).1)⁻¹ * (k * (β e).2) = δ e := by
  dsimp only
  have hE : Fintype.card (CylInteriorBond w h) = 2 * w * h - w := by
    have hh := NeZero.pos h; have hle : w ≤ 2 * w * h := by nlinarith
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    zify [hh, hle]; ring
  have hfwd : cylTwoByTwoRenormUnitary Uloc (cylFineState w h a g β) =
      (cylTwoByTwoScale G w h c : ℂ) • physicalStateProduct
        (cylRegularState w h a g (Prod.fst ∘ β))
        (cylEmbeddedAncillaState w h ι (fun e ↦ (β e).1⁻¹ * (β e).2)) := by
    rw [show cylTwoByTwoScale G w h c = openNetScale G (CylVertex w h) (CylInteriorBond w h) c by
      simp [openNetScale, cylTwoByTwoScale, hE]]
    exact openNetRenormUnitary_blocked (cylLegEquiv w h) (cylTilingEquiv w h) (cylTwist w h g)
      a ι c Uloc hU β _ (cylFineState_eq_blocked w h a g β)
  have hRpos := cylTwoByTwoScale_pos (G := G) w h c hc
  have hnorm := LinearIsometry.normalized_physicalStateProduct
    (cylTwoByTwoRenormUnitary (w := w) (h := h) Uloc).toLinearIsometry _ _ _ hRpos
    ((orthonormal_cylEmbeddedAncillaState w h ι).1 _) hfwd
  refine ⟨hfwd, (cylTwoByTwoRenormUnitary Uloc).injective ?_, hnorm,
    (cylTwoByTwoRenormUnitary Uloc).injective ?_, fun k e ↦ by simp [mul_inv_rev, mul_assoc]⟩
  · rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hfwd, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]
  · rw [LinearIsometryEquiv.apply_symm_apply]; exact hnorm.symm

/-- The boundary-to-bulk physical image of the `w × h` twisted-cylinder regular PEPS. SCP10. -/
def cylBoundaryImage [Group G] [Fintype G] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ) (g : G) : Submodule ℂ (EuclideanSpace ℂ (CylVertex w h → P)) :=
  Submodule.span ℂ (Set.range (cylRegularState w h a g))

private theorem cyl_gram_and_dim [Group G] [Fintype G] [Fintype P] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) (g : G) :
    (∀ β, cylRegularState w h a g β ≠ 0) ∧
    (∀ k ∈ Subgroup.centralizer ({g} : Set G), ∀ β : CylBoundary w → G,
      cylRegularState w h a g (k • β) = cylRegularState w h a g β) ∧
    Module.finrank ℂ (cylBoundaryImage w h a g) * Nat.card (Subgroup.centralizer ({g} : Set G)) =
      Fintype.card G ^ (2 * w) := by
  classical
  have hh := NeZero.pos h; have : Nonempty (CylBoundary w) := ⟨Sum.inl 0⟩
  let H := Subgroup.centralizer ({g} : Set G)
  obtain ⟨hne, hinv, hdim⟩ := openNet_subgroup_gram_dim (cylLegEquiv w h) (cylTwist w h g)
    a ha H ((0 : ZMod w), ⟨0, hh⟩) fun q ↦ ⟨fun hq ↦ by
      have hy0 (y : ℕ) (hy : y < h) : q (0, ⟨y, hy⟩) = q (0, ⟨0, hh⟩) := by
        induction y with
        | zero => rfl
        | succ n ih =>
          have hs : q (0, ⟨n, by omega⟩) = q (0, ⟨n + 1, hy⟩) := by
            simpa [cylLegEquiv, cylTwist] using hq (Sum.inr (0, ⟨n, by omega⟩))
          exact hs.symm.trans (ih (by omega))
      have hxn (n : ℕ) (hn : n < w) (y : Fin h) : q ((n : ZMod w), y) = q (0, y) := by
        induction n with
        | zero => simp
        | succ m ih =>
          have hne0 : (m : ZMod w) + 1 ≠ 0 := by
            rw [show (m : ZMod w) + 1 = ((m + 1 : ℕ) : ZMod w) by push_cast; rfl,
              Ne, ZMod.natCast_eq_zero_iff]
            exact fun hd ↦ absurd (Nat.le_of_dvd (Nat.succ_pos m) hd) (by omega)
          have hs : q ((m : ZMod w), y) = q ((m : ZMod w) + 1, y) := by
            simpa [cylLegEquiv, cylTwist, hne0] using hq (Sum.inl ((m : ZMod w), y))
          simpa [Nat.cast_add, Nat.cast_one] using hs.symm.trans (ih (by omega))
      have hconst : q = fun _ ↦ q (0, ⟨0, hh⟩) := funext fun ⟨x, y⟩ ↦ by
        have hx := hxn x.val (ZMod.val_lt x) y
        rw [ZMod.natCast_zmod_val] at hx; exact hx.trans (hy0 y.val y.isLt)
      refine ⟨hconst, Subgroup.mem_centralizer_iff.mpr fun m hm ↦ ?_⟩
      rcases Set.mem_singleton_iff.mp hm with rfl
      have hseam := hq (Sum.inl ((-1 : ZMod w), ⟨0, hh⟩))
      simp only [cylLegEquiv, cylTwist, neg_add_cancel, ↓reduceIte, Equiv.coe_fn_mk] at hseam
      rw [congrFun hconst ((-1 : ZMod w), ⟨0, hh⟩), congrFun hconst ((0 : ZMod w), ⟨0, hh⟩)]
        at hseam
      exact hseam,
      fun ⟨hq, hmem⟩ e ↦ by
        rw [hq]; rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> dsimp only [cylLegEquiv, cylTwist]
        · split_ifs
          · exact Subgroup.mem_centralizer_iff.mp hmem g (Set.mem_singleton g)
          · simp
        · simp⟩
  have hB : Fintype.card (CylBoundary w) = 2 * w := by
    simp only [Fintype.card_sum, ZMod.card]; omega
  rw [hB, ← Nat.card_eq_fintype_card] at hdim
  exact ⟨hne, hinv, hdim⟩

/-- **Non-abelian twisted-cylinder dimension theorem (`w, h ≥ 1`, arbitrary `g ∈ G`):**
the boundary-to-bulk physical image of the `w × h` cylinder with horizontal seam flux twist `g`
satisfies `dim Im(Ψ^{cyl}(g)) · |Z_G(g)| = |G|^{2w}`. Source: SCP10, Obs. 6.6 & Thm. 6.9. -/
theorem finrank_cylBoundaryImage_mul_centralizer [Group G] [Fintype G] [Fintype P]
    (w h : ℕ) [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) (g : G) :
    Module.finrank ℂ (cylBoundaryImage w h a g) * Nat.card (Subgroup.centralizer ({g} : Set G)) =
      Fintype.card G ^ (2 * w) :=
  (cyl_gram_and_dim w h a ha g).2.2

/-- Untwisted (`g = 1`) cylinder boundary-image dimension `|G|^{2w - 1}` for all `w, h ≥ 1`. -/
theorem finrank_cylBoundaryImage_one [Group G] [Fintype G] [Fintype P]
    (w h : ℕ) [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    Module.finrank ℂ (cylBoundaryImage w h a 1) = Fintype.card G ^ (2 * w - 1) := by
  have hw := NeZero.pos w
  have hdim := finrank_cylBoundaryImage_mul_centralizer w h a ha 1
  have hcent : Nat.card (Subgroup.centralizer ({(1 : G)} : Set G)) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective (fun k : Subgroup.centralizer ({(1 : G)} : Set G) ↦
      (k : G)) ⟨fun _ _ h ↦ Subtype.ext h, fun k ↦ ⟨⟨k, Subgroup.mem_centralizer_iff.mpr
        fun m hm ↦ by rcases Set.mem_singleton_iff.mp hm with rfl; simp⟩, rfl⟩⟩)
  rw [hcent, show Fintype.card G ^ (2 * w) = Fintype.card G ^ (2 * w - 1) * Fintype.card G by
    rw [← pow_succ]; congr 1; omega] at hdim
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hdim

/-- **Twisted-cylinder `(2w) × (2h)` ambient unitary renormalization capstone (`w, h ≥ 1`):**
the exact same local block unitary `Uloc` and surplus embedding `ι` from
`exists_localTwoByTwoAmbientUnitary` induce a twist-independent depth-1 ambient unitary `U_ren`
and orthonormal `|G|^{2w}`-dimensional ancilla subspace `span{Ω^{cyl}}` mapping every fine
twisted-cylinder state, coherent boundary superposition, and full twisted boundary image
`Im(Ψ_f^{cyl}(g))` isometrically onto `Im(Ψ_c^{cyl}(g)) ⊗ span{Ω^{cyl}}` for EVERY `g ∈ G`,
realizing `dim Im(Ψ_f^{cyl}(g)) = dim Im(Ψ_c^{cyl}(g)) · |G|^{2w}` alongside the non-abelian
centralizer law `dim Im(Ψ_c^{cyl}(g)) · |Z_G(g)| = |G|^{2w}`. Source: SCP10, Obs. 6.5–6.6. -/
theorem exists_regularTwoByTwoCylinderAmbientUnitary [Group G] [Fintype G] [Fintype P]
    [DecidableEq P] (w h : ℕ) [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let Uamb := cylTwoByTwoAmbientMatrix (w := w) (h := h)
          (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
        let Uren := cylTwoByTwoRenormUnitary (w := w) (h := h) Uloc
        let Ω := cylEmbeddedAncillaState w h (G := G) ι
        let Lanc := Submodule.span ℂ (Set.range Ω)
        let R := cylTwoByTwoScale G w h c
        (Uambᴴ * Uamb = 1 ∧ Uamb * Uambᴴ = 1) ∧ Orthonormal ℂ Ω ∧
          Module.finrank ℂ Lanc = Fintype.card G ^ (2 * w) ∧
          (∀ g : G,
            let Imf := cylBoundaryImage (w * 2) (h * 2) a g
            let Imc := cylBoundaryImage w h a g
            (∀ β : CylBoundary w → G × G,
              let ψf := cylFineState w h a g β
              let ψc := cylRegularState w h a g (Prod.fst ∘ β)
              let δ : CylBoundary w → G := fun e ↦ (β e).1⁻¹ * (β e).2
              ψf ≠ 0 ∧ ψc ≠ 0 ∧
                Uren ψf = (R : ℂ) • physicalStateProduct ψc (Ω δ) ∧
                Uren.symm (physicalStateProduct ψc (Ω δ)) = (R : ℂ)⁻¹ • ψf ∧
                Uren ((‖ψf‖ : ℂ)⁻¹ • ψf) = physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ω δ) ∧
                Uren.symm (physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ω δ)) = (‖ψf‖ : ℂ)⁻¹ • ψf ∧
                (∀ k ∈ Subgroup.centralizer ({g} : Set G),
                  cylFineState w h a g (k • β) = ψf ∧
                  cylRegularState w h a g (k • (Prod.fst ∘ β)) = ψc) ∧
                ∀ k : G, ∀ e, (k * (β e).1)⁻¹ * (k * (β e).2) = δ e) ∧
            (∀ z : (CylBoundary w → G × G) → ℂ,
              Uren (∑ β, z β • cylFineState w h a g β) =
                (R : ℂ) • ∑ β, z β • physicalStateProduct
                  (cylRegularState w h a g (Prod.fst ∘ β))
                  (Ω fun e ↦ (β e).1⁻¹ * (β e).2)) ∧
            Submodule.map Uren.toLinearMap Imf = physicalSubspaceProduct Imc Lanc ∧
            (∃ Φ : Imf ≃ₗᵢ[ℂ] physicalSubspaceProduct Imc Lanc,
              ∀ x : Imf, (Φ x).val = Uren x.val) ∧
            Module.finrank ℂ Imc * Nat.card (Subgroup.centralizer ({g} : Set G)) =
              Fintype.card G ^ (2 * w) ∧
            Module.finrank ℂ Imf * Nat.card (Subgroup.centralizer ({g} : Set G)) =
              Fintype.card G ^ (4 * w) ∧
            Module.finrank ℂ Imf = Module.finrank ℂ Imc * Module.finrank ℂ Lanc) ∧
          Module.finrank ℂ (cylBoundaryImage (w * 2) (h * 2) a 1) = Fintype.card G ^ (4 * w - 1) ∧
          Module.finrank ℂ (cylBoundaryImage w h a 1) = Fintype.card G ^ (2 * w - 1) := by
  dsimp only; let ι := regularFourLegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localTwoByTwoAmbientUnitary a ha ι
  have hUamb := cylTwoByTwoAmbientMatrix_mem_unitaryGroup (w := w) (h := h) Uloc
  have hortho := orthonormal_cylEmbeddedAncillaState w h (G := G) ι
  have hdim_anc : Module.finrank ℂ
      (Submodule.span ℂ (Set.range (cylEmbeddedAncillaState w h (G := G) ι))) =
      Fintype.card G ^ (2 * w) := by
    rw [finrank_span_eq_card hortho.linearIndependent, Fintype.card_fun]
    congr 1; simp only [Fintype.card_sum, ZMod.card]; omega
  refine ⟨c, hc, ι, Uloc,
    ⟨by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUamb,
     by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUamb⟩,
    hortho, hdim_anc, fun g ↦ ?_,
    by simpa [show 2 * (w * 2) = 4 * w by omega] using
      finrank_cylBoundaryImage_one (w * 2) (h * 2) a ha,
    finrank_cylBoundaryImage_one w h a ha⟩
  obtain ⟨hne_c, hinv_c, hdim_c⟩ := cyl_gram_and_dim w h a ha g
  obtain ⟨hne_f, hinv_f, hdim_f⟩ := cyl_gram_and_dim (w * 2) (h * 2) a ha g
  have hstep (β) := cylTwoByTwoRenormUnitary_state w h a ι c hc Uloc hU g β
  have hrange : Set.range (cylFineState w h a g) =
      Set.range (cylRegularState (w * 2) (h * 2) a g) := by
    ext ψ; refine ⟨fun ⟨β, hβ⟩ ↦ ⟨_, hβ⟩, fun ⟨βf, hβf⟩ ↦ ⟨fun e ↦
      (βf (cylFineBoundaryEquiv w (e, 0)), βf (cylFineBoundaryEquiv w (e, 1))), ?_⟩⟩
    rw [← hβf]; unfold cylFineState; congr 1; funext b
    obtain ⟨⟨e, k⟩, rfl⟩ := (cylFineBoundaryEquiv w).surjective b; fin_cases k <;> simp
  have hmap : Submodule.map (cylTwoByTwoRenormUnitary (w := w) (h := h) Uloc).toLinearMap
        (cylBoundaryImage (w * 2) (h * 2) a g) =
      physicalSubspaceProduct (cylBoundaryImage w h a g)
        (Submodule.span ℂ (Set.range (cylEmbeddedAncillaState w h (G := G) ι))) := by
    rw [cylBoundaryImage, ← hrange]
    exact openNet_subspace_map (cylTwoByTwoRenormUnitary Uloc) _ _ _
      (cylTwoByTwoScale_pos (G := G) w h c hc) fun β ↦ (hstep β).1
  refine ⟨fun β ↦ ?_, fun z ↦ ?_, hmap,
    ⟨submoduleIsometryEquiv (cylTwoByTwoRenormUnitary Uloc) _ _ hmap, fun _ ↦ rfl⟩,
    hdim_c, by simpa [show 2 * (w * 2) = 4 * w by omega] using hdim_f, ?_⟩
  · obtain ⟨hfwd, hinv, hnorm, hnorm_inv, hδ⟩ := hstep β
    refine ⟨hne_f _, hne_c _, hfwd, hinv, hnorm, hnorm_inv, fun k hk ↦ ⟨?_, hinv_c k hk _⟩, hδ⟩
    change cylRegularState (w * 2) (h * 2) a g _ = _
    rw [show (fun b ↦ let p := (cylFineBoundaryEquiv w).symm b
        if p.2 = 0 then ((k • β) p.1).1 else ((k • β) p.1).2) =
      k • (fun b ↦ let p := (cylFineBoundaryEquiv w).symm b
        if p.2 = 0 then (β p.1).1 else (β p.1).2) from funext fun b ↦ by dsimp; split_ifs <;> rfl]
    exact hinv_f k hk _
  · rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, (hstep β).1, smul_comm]
  · rw [(submoduleIsometryEquiv (cylTwoByTwoRenormUnitary (w := w) (h := h) Uloc)
      _ _ hmap).toLinearEquiv.finrank_eq, finrank_physicalSubspaceProduct]

end Cylinder
end TNLean.PEPS
