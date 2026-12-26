/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundarySDP.InputEncoding
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.ViabilityStability
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundarySDP.SupportCoordinates
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.ContractionHeights

/-!
# Rational output families from support coordinates

This is part of the finite-precision analysis of the boundary optimization in
Landau, Vazirani and Vidick, arXiv:1307.5143v1, equation `eq:conv`.
-/

@[expose] public section

open Matrix BoundarySDP
open scoped Kronecker ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator
open ManyBody (interval interval_mono)

namespace TNLean.MPS.AreaLaw

variable {L q k : ℕ}

/-- Rational structured coefficients decode to a rational ambient matrix when every
retained vector carries rational open-chain tensor data. -/
theorem boundarySupportMatrixOfCoordinates_hasRationalEntries
    (S : Finset (LeftBlockVector L q k)) (m : ℕ) {n b : ℕ}
    (hk : k ≤ L)
    (c : Fin n → Fin m → S → ℂ)
    (hc : ∀ j a s, HasRationalComplexCoordinates (c j a s))
    (hS : ∀ s : S, RationalLeftOpenMPSRepresentation b s.val) :
    Matrix.HasRationalEntries (boundarySupportMatrixOfCoordinates S m c) := by
  intro p j
  apply HasRationalComplexCoordinates.fintype_sum
  intro s
  exact (hc j p.2 s).mul <| (hS s).coordinate_rational hk
    ((ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
      (interval_mono (le_refl 0) (Nat.sub_le k 1))).symm p.1)

/-- A structured rational input decodes to an ambient rational support matrix once the
retained family itself carries rational open-chain tensor data. -/
theorem RationalStructuredCompressedSDPInputEncoding.boundarySupportMatrix_hasRationalEntries
    (S : Finset (LeftBlockVector L q k)) {m n r b : ℕ}
    {c : Fin n → Fin m → S → ℂ} {K : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin r) (Fin r) ℂ} {ε εb : ℝ}
    (h : RationalStructuredCompressedSDPInputEncoding S m n r c K X ε εb)
    (hk : k ≤ L) (hS : ∀ s : S, RationalLeftOpenMPSRepresentation b s.val) :
    Matrix.HasRationalEntries (boundarySupportMatrixOfCoordinates S m c) :=
  boundarySupportMatrixOfCoordinates_hasRationalEntries S m hk c
    (fun j a s ↦ (h.coefficient_height j a s).forget) hS

/-- Uniform height bound for decoding structured support coordinates against a retained
family of height-bounded rational open-chain states. -/
theorem boundarySupportMatrixOfCoordinates_hasRationalEntriesOfHeight
    (S : Finset (LeftBlockVector L q k)) (m : ℕ) {n b Hc Hv : ℕ}
    (hk : k ≤ L)
    (c : Fin n → Fin m → S → ℂ)
    (hc : ∀ j a s, HasRationalComplexCoordinatesOfHeight Hc (c j a s))
    (hS : ∀ s : S, RationalLeftOpenMPSRepresentationOfHeight Hv b s.val) :
    let HV := RationalLeftOpenMPSRepresentationOfHeight.coordinateHeightBound Hv b k
    let HM := 2 * (Hc * HV) * (Hc * HV)
    Matrix.HasRationalEntriesOfHeight ((2 * HM) ^ S.card)
      (boundarySupportMatrixOfCoordinates S m c) := by
  dsimp only
  intro p j
  rw [boundarySupportMatrixOfCoordinates]
  simpa using HasRationalComplexCoordinatesOfHeight.finset_sum
    (s := Finset.univ) (fun s _hs ↦
      (hc j p.2 s).mul <| (hS s).coordinate_height_le hk
        ((ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1))).symm p.1))

/-- A structured rational encoding over height-bounded rational MPS data therefore
decodes to an ambient support matrix with an explicit uniform height bound. -/
theorem RationalStructuredCompressedSDPInputEncoding.boundarySupportMatrix_height
    (S : Finset (LeftBlockVector L q k)) {m n r b Hv : ℕ}
    {c : Fin n → Fin m → S → ℂ} {K : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin r) (Fin r) ℂ} {ε εb : ℝ}
    (h : RationalStructuredCompressedSDPInputEncoding S m n r c K X ε εb)
    (hk : k ≤ L)
    (hS : ∀ s : S, RationalLeftOpenMPSRepresentationOfHeight Hv b s.val) :
    let HV := RationalLeftOpenMPSRepresentationOfHeight.coordinateHeightBound Hv b k
    let HM := 2 * (h.height * HV) * (h.height * HV)
    Matrix.HasRationalEntriesOfHeight ((2 * HM) ^ S.card)
      (boundarySupportMatrixOfCoordinates S m c) :=
  boundarySupportMatrixOfCoordinates_hasRationalEntriesOfHeight S m hk c
    h.coefficient_height hS

/-- The support coefficients stored in a structured compressed input directly define
the compact rational encoding of its decoded left-column family. -/
noncomputable def RationalStructuredCompressedSDPInputEncoding.spanFamilyEncoding
    (S : Finset (LeftBlockVector L q k)) {m n r : ℕ}
    {c : Fin n → Fin m → S → ℂ} {K : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin r) (Fin r) ℂ} {ε εb : ℝ}
    (h : RationalStructuredCompressedSDPInputEncoding S m n r c K X ε εb) :
    RationalSpanFamilyEncodingOfHeight h.height S (spanColumnFamily S m c) :=
  rationalSpanFamilyEncodingOfCoefficients S m c h.coefficient_height

/-- The complete coefficient array of the decoded column family has the expected
compact bit-size bound. -/
theorem RationalStructuredCompressedSDPInputEncoding.spanFamilyBitSizeBound_le
    (S : Finset (LeftBlockVector L q k)) {m n r : ℕ}
    {c : Fin n → Fin m → S → ℂ} {K : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin r) (Fin r) ℂ} {ε εb : ℝ}
    (h : RationalStructuredCompressedSDPInputEncoding S m n r c K X ε εb) :
    RationalSpanFamilyEncodingOfHeight.coefficientBitSizeBound h.height S
        (spanColumnFamily S m c) ≤
      2 * (n * m) * S.card * (Nat.log2 h.height + 1) := by
  exact RationalSpanFamilyEncodingOfHeight.coefficientBitSizeBound_le le_rfl
    (spanColumnFamily_card_le S m c)

/-- Once certificate soundness proves viability of the decoded columns, a structured
compressed input supplies the complete compact viable-MPS invariant without any further
choice of tensor data. -/
noncomputable def RationalStructuredCompressedSDPInputEncoding.spanViableMPSData
    (S : Finset (LeftBlockVector L q k))
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} {m n r b Hv s : ℕ}
    {c : Fin n → Fin m → S → ℂ} {K : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin r) (Fin r) ℂ} {ε εb δ : ℝ}
    (h : RationalStructuredCompressedSDPInputEncoding S m n r c K X ε εb)
    (hS : ∀ u : S, RationalLeftOpenMPSRepresentationOfHeight Hv b u.val)
    (hcard : (spanColumnFamily S m c).card ≤ s)
    (hviable : IsViable Γ δ
      (spanColumnFamily S m c : Set (LeftBlockVector L q k))) :
    RationalSpanViableMPSDataOfHeight h.height Hv Γ s b δ S
      (spanColumnFamily S m c) where
  input_representation := hS
  encoding := h.spanFamilyEncoding S
  card_le := hcard
  viable := hviable

/-- A structured rational input whose decoded columns approximate one exact LVV witness
therefore yields the complete compact viable-MPS output invariant. -/
noncomputable def
    RationalStructuredCompressedSDPInputEncoding.spanViableMPSDataOfClose
    (S : Finset (LeftBlockVector L q k))
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} {m n r b Hv : ℕ}
    {c : Fin n → Fin m → S → ℂ} {K : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin r) (Fin r) ℂ} {ε εb δ θ : ℝ}
    (h : RationalStructuredCompressedSDPInputEncoding S m n r c K X ε εb)
    (hS : ∀ u : S, RationalLeftOpenMPSRepresentationOfHeight Hv b u.val)
    (hΓ : ‖Γ‖ = 1) (hθ : 0 ≤ θ) (hsmall : Real.sqrt m * θ < 1)
    (j : Fin n) (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (u : EuclideanSpace ℂ
      ((ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 k)) × Fin m))
    (hunit : ‖physicalRightApply W u‖ = 1)
    (hoverlap : 1 - δ ≤ ‖⟪physicalRightApply W u, Γ⟫_ℂ‖)
    (hclose : ∀ a,
      ‖WithLp.toLp 2 (fun x ↦ u (x, a)) - ∑ s : S, c j a s • s.val‖ ≤ θ) :
    RationalSpanViableMPSDataOfHeight h.height Hv Γ (n * m) b
      (δ + 2 * (Real.sqrt m * θ)) S (spanColumnFamily S m c) :=
  h.spanViableMPSData S hS (spanColumnFamily_card_le S m c) <|
    isViable_spanColumnFamily_of_close hΓ hθ hsmall S c j W hW u hunit hoverlap hclose

/-- The compact rational viable-MPS output associated with a general compressed vector
`Z z`.  Unlike `spanViableMPSDataOfClose`, this constructor applies directly to the
leading vector returned by the compressed eigensolver. -/
noncomputable def
    RationalStructuredCompressedSDPInputEncoding.spanViableMPSDataOfCloseMulVec
    (S : Finset (LeftBlockVector L q k))
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} {m n r b Hv : ℕ}
    {c : Fin n → Fin m → S → ℂ} {K : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin r) (Fin r) ℂ} {ε εb δ θ : ℝ}
    (h : RationalStructuredCompressedSDPInputEncoding S m n r c K X ε εb)
    (hS : ∀ u : S, RationalLeftOpenMPSRepresentationOfHeight Hv b u.val)
    (hΓ : ‖Γ‖ = 1) (hθ : 0 ≤ θ)
    (hsmall : Real.sqrt m * (Real.sqrt n * θ) < 1)
    (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1)
    (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
    (hunit : ‖physicalRightApply W
      (gluingLeftCoordinates L q k m
        (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)))‖ = 1)
    (hoverlap : 1 - δ ≤ ‖⟪physicalRightApply W
      (gluingLeftCoordinates L q k m
        (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z))), Γ⟫_ℂ‖)
    (hclose : ∀ j a,
      ‖WithLp.toLp 2 (fun x ↦
          gluingLeftCoordinates L q k m (WithLp.toLp 2 (Z.col j)) (x, a)) -
        ∑ s : S, c j a s • s.val‖ ≤ θ) :
    RationalSpanViableMPSDataOfHeight h.height Hv Γ (n * m) b
      (δ + 2 * (Real.sqrt m * (Real.sqrt n * θ))) S (spanColumnFamily S m c) :=
  h.spanViableMPSData S hS (spanColumnFamily_card_le S m c) <|
    isViable_spanColumnFamily_of_close_mulVec hΓ hθ hsmall S Z c z hz W hW
      hunit hoverlap hclose

section LeadingCoordinates

variable (S : Finset (LeftBlockVector L q k)) {m n : ℕ}
  {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ : ‖Γ‖ = 1) {δ : ℝ}
  (Z : Matrix ((CutLeft L q k × CutSite L q k) × Fin m) (Fin n) ℂ) (hZ : Zᴴ * Z = 1)
  (hZZ : Z * Zᴴ = cutSpanProjection (S : Set (LeftBlockVector L q k)) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ))
  (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1)
  (W : Matrix (CutRight L q k) (Fin m) ℂ) (hW : Wᴴ * W = 1)
  (hunit : ‖physicalRightApply W
    (gluingLeftCoordinates L q k m (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z)))‖ = 1)
  (hoverlap : 1 - δ ≤ ‖⟪physicalRightApply W
    (gluingLeftCoordinates L q k m (WithLp.toLp 2 (Z *ᵥ WithLp.ofLp z))), Γ⟫_ℂ‖)

include hΓ hZ hZZ hz hW hunit hoverlap

/-- Rationalization of the columns of a leading vector. A coordinate radius `R` is chosen
before the mesh; put `A = √m √n |S| R`. Every positive mesh with `A * mesh < 1` gives rational
span-combination coefficients `c` whose column family `spanColumnFamily S m c` is
`(δ + 2 A mesh)`-viable for `Γ`. -/
theorem exists_rational_spanColumnFamily_of_mulVec :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ mesh : ℝ, 0 < mesh →
      let A := Real.sqrt m * (Real.sqrt n * (S.card * R))
      A * mesh < 1 →
      ∃ c : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (c j a s)) ∧
        IsViable Γ (δ + 2 * (A * mesh))
          (spanColumnFamily S m c : Set (LeftBlockVector L q k)) := by
  obtain ⟨R, hR, hRapprox⟩ := exists_boundarySupportCoordinateRadius S m Z hZ hZZ
  refine ⟨R, hR, ?_⟩
  intro mesh hmesh A hsmall
  obtain ⟨c, hc, hclose⟩ := hRapprox hmesh
  have heq : A * mesh = Real.sqrt m * (Real.sqrt n * (S.card * mesh * R)) := by ring
  rw [heq] at hsmall ⊢
  exact ⟨c, hc, isViable_spanColumnFamily_of_close_mulVec hΓ (by positivity) hsmall
    S Z c z hz W hW hunit hoverlap hclose⟩

variable {ξ δtarget : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 1) (hbudget : δ + 2 * ξ ≤ δtarget)

include hξ hξ1 hbudget

/-- Rationalization of the columns of a leading vector within an error budget: the mesh
`ξ / (1 + A)`, where `A = √m √n |S| R`, makes the rationalization contribute less than `2ξ`. -/
theorem exists_rational_spanColumnFamily_of_mulVec_atTarget :
    ∃ R : ℝ, 0 ≤ R ∧
      let A := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := ξ / (1 + A)
      ∃ c : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (c j a s)) ∧
        IsViable Γ δtarget (spanColumnFamily S m c : Set (LeftBlockVector L q k)) := by
  obtain ⟨R, hR, h⟩ :=
    exists_rational_spanColumnFamily_of_mulVec S hΓ Z hZ hZZ z hz W hW hunit hoverlap
  refine ⟨R, hR, ?_⟩
  intro A mesh
  have hA : 0 ≤ A := by positivity
  have herror : A * mesh ≤ ξ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨c, hc, hviable⟩ := h mesh (by positivity) (herror.trans_lt hξ1)
  exact ⟨c, hc, hviable.mono (by linarith)⟩

/-- The rational viable matrix product state family of a leading vector at error `δtarget`.
Taking `δtarget = 1/12` is the case used in the size trimming of LVV13, with the budget split
among density, eigenvector, and rationalization errors. -/
theorem exists_rationalSpanViableMPSData_of_mulVec_atTarget {b Hv : ℕ}
    (hS : ∀ u : S, RationalLeftOpenMPSRepresentationOfHeight Hv b u.val) :
    ∃ R : ℝ, 0 ≤ R ∧
      let A := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := ξ / (1 + A)
      ∃ c : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (c j a s)) ∧
        Nonempty (RationalSpanViableMPSDataOfHeight
          (rationalBoundedMatrixGridHeight R mesh) Hv Γ (n * m) b
          δtarget S (spanColumnFamily S m c)) := by
  obtain ⟨R, hR, c, hc, hviable⟩ := exists_rational_spanColumnFamily_of_mulVec_atTarget
    S hΓ Z hZ hZZ z hz W hW hunit hoverlap hξ hξ1 hbudget
  exact ⟨R, hR, c, hc, ⟨hS, rationalSpanFamilyEncodingOfCoefficients S m c hc,
    spanColumnFamily_card_le S m c, hviable⟩⟩

/-- Coordinate-rational form, for successive trimming steps: the input is the compact family
produced by a preceding step, whose vectors need not be expanded as open-boundary tensors. -/
theorem exists_rationalCoordinateViableMPSData_of_mulVec_atTarget {s₀ b Hv : ℕ} {δ₀ : ℝ}
    (D : RationalCoordinateViableMPSDataOfHeight Hv Γ s₀ b δ₀ S) :
    ∃ R : ℝ, 0 ≤ R ∧
      let A := Real.sqrt m * (Real.sqrt n * (S.card * R))
      let mesh := ξ / (1 + A)
      ∃ c : Fin n → Fin m → S → ℂ,
        (∀ j a s, HasRationalComplexCoordinatesOfHeight
          (rationalBoundedMatrixGridHeight R mesh) (c j a s)) ∧
        Nonempty (RationalCoordinateViableMPSDataOfHeight
          (RationalSpanFamilyEncodingOfHeight.linearCombinationCoordinateHeight
            (rationalBoundedMatrixGridHeight R mesh) Hv S.card)
          Γ (n * m) (S.card * max 1 b) δtarget
          (spanColumnFamily S m c)) := by
  obtain ⟨R, hR, c, hc, hviable⟩ := exists_rational_spanColumnFamily_of_mulVec_atTarget
    S hΓ Z hZ hZZ z hz W hW hunit hoverlap hξ hξ1 hbudget
  exact ⟨R, hR, c, hc,
    ⟨(rationalSpanFamilyEncodingOfCoefficients S m c hc).coordinateViableMPSData
      D (spanColumnFamily_card_le S m c) hviable⟩⟩

end LeadingCoordinates

end TNLean.MPS.AreaLaw
