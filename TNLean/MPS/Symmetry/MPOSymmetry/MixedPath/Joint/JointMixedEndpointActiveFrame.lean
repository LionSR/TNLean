/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointEdgeCompression
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointCoreHamiltonian
public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
import QICLean.Spectral.Gap.ReducingProjectionGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointProjectorComparison
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointReducingSectors
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Sites.Placement.PlaceAlongProduct

/-!
# Active open-chain frame for the arbitrary-alphabet joint endpoint

On an open chain of length `n + 3` at `γ = 0`, placing the left boundary polar isometry `U_L` at
site `0`, the shared first-endpoint physical embedding `ι₀` on the `n + 1` bulk sites, and the
right boundary polar isometry `U_R` at site `n + 2` defines an isometric active-frame embedding
`jointChainIsometry` from `Config (JointChainAlphabet d₀ D₀ D₁ n)` into the full chain Hilbert
space.

This module proves:
* exact termwise intertwining of the full open-chain Hamiltonian with the compressed active-edge
  Hamiltonian `jointChainCompressedHamiltonian` across `jointChainIsometry`;
* a volume-independent inactive-sector energy lower bound `1 / 2` on `ker (jointChainIsometry†)`
  from the site-projection union bound `1 - Q ≤ 2 • H_open`;
* identification of the compressed edge matrices on the first, last, and interior bonds with the
  compressed boundary support projections and the bulk parent interaction.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1695–1777.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder InnerProductSpace

namespace MPSTensor.MPOSymmetry

noncomputable section

variable {d₀ d₁ r : ℕ} {D₀ D₁ : Fin r → ℕ}

private theorem submatrix_mul_submatrix_id {l m n o p : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) (f : o → l) (g : p → n) :
    A.submatrix f id * B.submatrix id g = (A * B).submatrix f g := by
  ext i j; rfl

private theorem submatrix_id_mul_mid_mul_submatrix {l m n o : Type*} [Fintype m]
    (A : Matrix l m ℂ) (B : Matrix m m ℂ) (C : Matrix m n ℂ) (f : o → l) (g : o → n) :
    A.submatrix f id * B * C.submatrix id g = (A * B * C).submatrix f g := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

/-- The `n + 3` sites of an open chain split into left boundary, `n + 1` bulk sites, and right
boundary. -/
inductive JointChainSite (n : ℕ) where
  | left
  | bulk (k : Fin (n + 1))
  | right
  deriving DecidableEq

/-- Equivalence between `JointChainSite n` and `Fin (n + 3)`. -/
def jointChainSiteEquiv (n : ℕ) : JointChainSite n ≃ Fin (n + 3) where
  toFun
    | .left => 0
    | .bulk k => k.castSucc.succ
    | .right => Fin.last (n + 2)
  invFun i :=
    Fin.cases .left (fun j ↦ Fin.lastCases .right (fun k ↦ .bulk k) j) i
  left_inv s := by
    cases s with
    | left => simp
    | bulk k => simp
    | right =>
      dsimp only
      rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  right_inv i := by
    refine Fin.cases (by simp) (fun j ↦ Fin.lastCases ?_ (fun k ↦ by simp) j) i
    dsimp only
    rw [Fin.cases_succ, Fin.lastCases_last, Fin.succ_last]

instance (n : ℕ) : Fintype (JointChainSite n) :=
  Fintype.ofEquiv (Fin (n + 3)) (jointChainSiteEquiv n).symm

/-- The `n + 2` nearest-neighbor bonds of an open chain of length `n + 3`. -/
inductive JointChainEdge (n : ℕ) where
  | first
  | interior (k : Fin n)
  | last
  deriving DecidableEq

/-- Equivalence between `JointChainEdge n` and `Fin (n + 2)`. -/
def jointChainEdgeEquiv (n : ℕ) : JointChainEdge n ≃ Fin (n + 2) where
  toFun
    | .first => 0
    | .interior k => k.castSucc.succ
    | .last => Fin.last (n + 1)
  invFun i :=
    Fin.cases .first (fun j ↦ Fin.lastCases .last (fun k ↦ .interior k) j) i
  left_inv e := by
    cases e with
    | first => simp
    | interior k => simp
    | last =>
      dsimp only
      rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
  right_inv i := by
    refine Fin.cases (by simp) (fun j ↦ Fin.lastCases ?_ (fun k ↦ by simp) j) i
    dsimp only
    rw [Fin.cases_succ, Fin.lastCases_last, Fin.succ_last]

instance (n : ℕ) : Fintype (JointChainEdge n) :=
  Fintype.ofEquiv (Fin (n + 2)) (jointChainEdgeEquiv n).symm

/-- The two-site window embedding of an edge `e : JointChainEdge n` into `JointChainSite n`. -/
def jointChainEdgeWindow (n : ℕ) : JointChainEdge n → (Fin 2 ↪ JointChainSite n)
  | .first => ⟨fun u ↦ Fin.cases .left (fun _ ↦ .bulk 0) u, by
      intro a b h
      refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun _ h ↦ by simp at h) b)
        (fun i ↦ Fin.cases (fun h ↦ by simp at h) (fun j _ ↦ by
          rw [Subsingleton.elim i j]) b) a h⟩
  | .interior k => ⟨fun u ↦ Fin.cases (.bulk k.castSucc) (fun _ ↦ .bulk k.succ) u, by
      intro a b h
      refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun _ h ↦ by
          simp only [Fin.cases_zero, Fin.cases_succ, JointChainSite.bulk.injEq] at h
          have := congrArg Fin.val h; simp at this) b)
        (fun i ↦ Fin.cases (fun h ↦ by
          simp only [Fin.cases_zero, Fin.cases_succ, JointChainSite.bulk.injEq] at h
          have := congrArg Fin.val h; simp at this)
          (fun j _ ↦ by rw [Subsingleton.elim i j]) b) a h⟩
  | .last => ⟨fun u ↦ Fin.cases (.bulk (Fin.last n)) (fun _ ↦ .right) u, by
      intro a b h
      refine Fin.cases (Fin.cases (fun _ ↦ rfl) (fun _ h ↦ by simp at h) b)
        (fun i ↦ Fin.cases (fun h ↦ by simp at h) (fun j _ ↦ by
          rw [Subsingleton.elim i j]) b) a h⟩

private theorem jointChainEdgeWindow_trans_siteEquiv (n : ℕ) (e : JointChainEdge n) :
    (jointChainEdgeWindow n e).trans (jointChainSiteEquiv n).toEmbedding =
      chainWindow (N := n + 3) (k := 2) (jointChainEdgeEquiv n e).val (by omega) := by
  ext u
  cases e with
  | first =>
    fin_cases u
    · change (jointChainSiteEquiv n .left).val = 0; simp [jointChainSiteEquiv]
    · change (jointChainSiteEquiv n (.bulk 0)).val = 1; simp [jointChainSiteEquiv]
  | interior k =>
    fin_cases u
    · change (jointChainSiteEquiv n (.bulk k.castSucc)).val =
        (jointChainEdgeEquiv n (.interior k)).val + 0
      simp [jointChainSiteEquiv, jointChainEdgeEquiv]
    · change (jointChainSiteEquiv n (.bulk k.succ)).val =
        (jointChainEdgeEquiv n (.interior k)).val + 1
      simp [jointChainSiteEquiv, jointChainEdgeEquiv]
  | last =>
    fin_cases u
    · change (jointChainSiteEquiv n (.bulk (Fin.last n))).val =
        (jointChainEdgeEquiv n .last).val + 0
      simp [jointChainSiteEquiv, jointChainEdgeEquiv]
    · change (jointChainSiteEquiv n .right).val = (jointChainEdgeEquiv n .last).val + 1
      simp [jointChainSiteEquiv, jointChainEdgeEquiv]

/-- Active-coordinate local alphabets on `JointChainSite n`. -/
def JointChainAlphabet (d₀ : ℕ) (D₀ D₁ : Fin r → ℕ) (n : ℕ) : JointChainSite n → Type
  | .left => JointMixedFirstBoundaryIndex D₀ D₁
  | .bulk _ => Fin d₀
  | .right => JointMixedLastBoundaryIndex D₀ D₁

instance (n : ℕ) (s : JointChainSite n) : Fintype (JointChainAlphabet d₀ D₀ D₁ n s) := by
  cases s <;> dsimp [JointChainAlphabet] <;> infer_instance

instance (n : ℕ) (s : JointChainSite n) : DecidableEq (JointChainAlphabet d₀ D₀ D₁ n s) := by
  cases s <;> dsimp [JointChainAlphabet] <;> infer_instance

/-- Coordinate equivalence identifying `Config (JointChainAlphabet d₀ D₀ D₁ n)` with
`JointEndpointChainCfg d₀ (n + 1) D₀ (D₀ + D₁) (D₀ + D₁)`. -/
def jointChainConfigEquiv (d₀ : ℕ) (D₀ D₁ : Fin r → ℕ) (n : ℕ) :
    Config (JointChainAlphabet d₀ D₀ D₁ n) ≃
      JointEndpointChainCfg d₀ (n + 1) D₀ (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x) where
  toFun c := (c .left, fun k ↦ c (.bulk k), c .right)
  invFun x := fun
    | .left => x.1
    | .bulk k => x.2.1 k
    | .right => x.2.2
  left_inv c := by funext s; cases s <;> rfl
  right_inv x := by rcases x with ⟨l, σ, t⟩; rfl

/-- On-site rectangular isometries defining the active chain frame at `γ = 0`. -/
def jointChainSiteIsometryMatrix
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) :
    (s : JointChainSite n) →
      Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (JointChainAlphabet d₀ D₀ D₁ n s) ℂ
  | .left => Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁)
  | .bulk _ => Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb d₁ D₀ D₁)
  | .right => Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁)

/-- Each on-site matrix of the active chain frame is an isometry under simultaneous spanning. -/
theorem jointChainSiteIsometryMatrix_isIsometry
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (n : ℕ) (s : JointChainSite n) :
    (jointChainSiteIsometryMatrix A₀ A₁ n s)ᴴ * jointChainSiteIsometryMatrix A₀ A₁ n s = 1 := by
  cases s with
  | left =>
    exact Matrix.isIsometry_polarIso_of_injective _
      (jointMixedFirstBoundaryColumns_injective A₀ A₁ h₀ h₁)
  | bulk _ => exact Matrix.coordinateInclusion_isometry _
  | right =>
    exact Matrix.isIsometry_polarIso_of_injective _
      (jointMixedLastBoundaryColumns_injective A₀ A₁ h₀ h₁)

/-- Two-site coordinate equivalence for the first edge `.first`. -/
def firstEdgeCfgEquiv (n : ℕ) :
    (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n .first u)) ≃
      (JointMixedFirstBoundaryIndex D₀ D₁ × Fin d₀) where
  toFun c := (c 0, c 1)
  invFun x u := Fin.cases x.1 (fun _ ↦ x.2) u
  left_inv c := by funext u; fin_cases u <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩; rfl

/-- Two-site coordinate equivalence for the last edge `.last`. -/
def lastEdgeCfgEquiv (n : ℕ) :
    (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n .last u)) ≃
      (Fin d₀ × JointMixedLastBoundaryIndex D₀ D₁) where
  toFun c := (c 0, c 1)
  invFun x u := Fin.cases x.1 (fun _ ↦ x.2) u
  left_inv c := by funext u; fin_cases u <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩; rfl

/-- Two-site coordinate equivalence for an interior edge `.interior k`. -/
def interiorEdgeCfgEquiv (n : ℕ) (k : Fin n) :
    (Config fun u : Fin 2 ↦
      JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n (.interior k) u)) ≃ Cfg d₀ 2 where
  toFun c u := Fin.cases (c 0) (fun _ ↦ c 1) u
  invFun τ u := Fin.cases (τ 0) (fun _ ↦ τ 1) u
  left_inv c := by funext u; fin_cases u <;> rfl
  right_inv τ := by funext u; fin_cases u <;> rfl

/-- The compressed local two-site matrix on edge `e : JointChainEdge n`. -/
def jointChainCompressedEdgeMatrix
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) (e : JointChainEdge n) :
    Matrix (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n e u))
      (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n e u)) ℂ :=
  let M : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
      (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n e u)) ℂ :=
    Matrix.piKronecker fun u : Fin 2 ↦
      jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e u)
  Mᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * M

/-- The normalized local two-site matrix on edge `e : JointChainEdge n`. -/
def jointChainNormalizedEdgeMatrix
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (D₁ : Fin r → ℕ) (n : ℕ) :
    (e : JointChainEdge n) →
      Matrix (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n e u))
        (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n e u)) ℂ
  | .first =>
    Matrix.reindex (firstEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n).symm
      (firstEdgeCfgEquiv n).symm
      (Matrix.toEuclideanLin.symm
        (jointEndpointFirstEdgeCoreSupportES A₀ (fun x ↦ D₀ x + D₁ x))ᗮ.starProjection.toLinearMap)
  | .interior k =>
    Matrix.reindex (interiorEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n k).symm
      (interiorEdgeCfgEquiv n k).symm
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A₀) 2))
  | .last =>
    Matrix.reindex (lastEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n).symm
      (lastEdgeCfgEquiv n).symm
      (Matrix.toEuclideanLin.symm
        (jointEndpointLastEdgeCoreSupportES A₀ (fun x ↦ D₀ x + D₁ x))ᗮ.starProjection.toLinearMap)

private theorem jointChainCompressedEdgeMatrix_intertwines
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (n : ℕ) (e : JointChainEdge n) :
    let M : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
        (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n e u)) ℂ :=
      Matrix.piKronecker fun u : Fin 2 ↦
        jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e u)
    M * jointChainCompressedEdgeMatrix A₀ A₁ n e =
      jointMixedEndpointParentInteraction A₀ A₁ 0 * M := by
  dsimp only [jointChainCompressedEdgeMatrix]
  let M : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
      (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n e u)) ℂ :=
    Matrix.piKronecker fun u : Fin 2 ↦
      jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e u)
  have hM_iso : Mᴴ * M = 1 := by
    simp only [M, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul,
      jointChainSiteIsometryMatrix_isIsometry A₀ A₁ h₀ h₁, Matrix.piKronecker_one]
  have hMMH : M * Mᴴ =
      placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (0 : Fin 2)
          (jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e 0) *
            (jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e 0))ᴴ) *
        placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (1 : Fin 2)
          (jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e 1) *
            (jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e 1))ᴴ) := by
    rw [show M * Mᴴ = Matrix.piKronecker fun u : Fin 2 ↦
      jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e u) *
        (jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e u))ᴴ by
      simp only [M, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]]
    rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1; funext u; fin_cases u <;> simp
  have hcomm : Commute (M * Mᴴ) (jointMixedEndpointParentInteraction A₀ A₁ 0) := by
    rw [hMMH]
    cases e with
    | first =>
      exact (toEuclideanLin_placeAt_polarFirst_commute_and_le A₀ A₁ h₀ h₁).1.mul_left
        (toEuclideanLin_placeAt_firstPhysicalProj_commute A₀ A₁ 1)
    | interior k =>
      exact (toEuclideanLin_placeAt_firstPhysicalProj_commute A₀ A₁ 0).mul_left
        (toEuclideanLin_placeAt_firstPhysicalProj_commute A₀ A₁ 1)
    | last =>
      exact (toEuclideanLin_placeAt_firstPhysicalProj_commute A₀ A₁ 0).mul_left
        (toEuclideanLin_placeAt_polarLast_commute_and_le A₀ A₁ h₀ h₁).1
  calc
    M * (Mᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * M) =
        ((M * Mᴴ) * jointMixedEndpointParentInteraction A₀ A₁ 0) * M := by
      simp only [Matrix.mul_assoc]
    _ = (jointMixedEndpointParentInteraction A₀ A₁ 0 * (M * Mᴴ)) * M := by rw [hcomm.eq]
    _ = jointMixedEndpointParentInteraction A₀ A₁ 0 * (M * (Mᴴ * M)) := by
      simp only [Matrix.mul_assoc]
    _ = jointMixedEndpointParentInteraction A₀ A₁ 0 * M := by rw [hM_iso, Matrix.mul_one]

/-- Every compressed edge matrix on `JointChainEdge n` defines a symmetric projection. -/
theorem jointChainCompressedEdgeMatrix_isSymmetricProjection
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (n : ℕ) (e : JointChainEdge n) :
    (Matrix.toEuclideanLin (jointChainCompressedEdgeMatrix A₀ A₁ n e)).IsSymmetricProjection := by
  let M : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
      (Config fun u : Fin 2 ↦ JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n e u)) ℂ :=
    Matrix.piKronecker fun u : Fin 2 ↦
      jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n e u)
  have hH := isSymmetricProjection_toEuclideanLin_iff.mp (show (Matrix.toEuclideanLin
    (jointMixedEndpointParentInteraction A₀ A₁ 0)).IsSymmetricProjection by
      rw [toEuclideanLin_jointMixedEndpointParentInteraction]
      exact ⟨(Submodule.isSymmetricProjection_starProjection _).isIdempotentElem.one_sub,
        LinearMap.IsSymmetric.id.sub
          (Submodule.isSymmetricProjection_starProjection _).isSymmetric⟩)
  have hint : M * jointChainCompressedEdgeMatrix A₀ A₁ n e =
      jointMixedEndpointParentInteraction A₀ A₁ 0 * M :=
    jointChainCompressedEdgeMatrix_intertwines A₀ A₁ h₀ h₁ n e
  have hdef : jointChainCompressedEdgeMatrix A₀ A₁ n e =
      Mᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * M := rfl
  refine isSymmetricProjection_toEuclideanLin_iff.mpr ⟨?_, ?_⟩
  · calc
      jointChainCompressedEdgeMatrix A₀ A₁ n e * jointChainCompressedEdgeMatrix A₀ A₁ n e =
          Mᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 *
            (M * jointChainCompressedEdgeMatrix A₀ A₁ n e) := by
        conv_lhs => arg 1; rw [hdef]
        simp only [Matrix.mul_assoc]
      _ = Mᴴ * (jointMixedEndpointParentInteraction A₀ A₁ 0 *
            jointMixedEndpointParentInteraction A₀ A₁ 0) * M := by
        rw [hint]; simp only [Matrix.mul_assoc]
      _ = jointChainCompressedEdgeMatrix A₀ A₁ n e := by rw [hH.1]; rfl
  · simp only [jointChainCompressedEdgeMatrix, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.2.eq, Matrix.mul_assoc]

/-- Every normalized edge matrix on `JointChainEdge n` defines a symmetric projection. -/
theorem jointChainNormalizedEdgeMatrix_isSymmetricProjection
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (D₁ : Fin r → ℕ)
    (n : ℕ) (e : JointChainEdge n) :
    (Matrix.toEuclideanLin (jointChainNormalizedEdgeMatrix A₀ D₁ n e)).IsSymmetricProjection := by
  have hreindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (f : ι ≃ κ) {P : Matrix ι ι ℂ} (hP : (Matrix.toEuclideanLin P).IsSymmetricProjection) :
      (Matrix.toEuclideanLin (Matrix.reindex f f P)).IsSymmetricProjection := by
    obtain ⟨hidem, hherm⟩ := isSymmetricProjection_toEuclideanLin_iff.mp hP
    exact isSymmetricProjection_toEuclideanLin_iff.mpr
      ⟨by rw [← Matrix.reindex_mul, hidem], hherm.reindex f⟩
  cases e with
  | first =>
    refine hreindex _ ?_
    simpa only [LinearEquiv.apply_symm_apply] using
      Submodule.isSymmetricProjection_starProjection
        (jointEndpointFirstEdgeCoreSupportES A₀ (fun x ↦ D₀ x + D₁ x))ᗮ
  | interior k =>
    refine hreindex _ ?_
    rw [toEuclideanLin_toMatrix'_parentInteraction]
    exact Submodule.isSymmetricProjection_starProjection _
  | last =>
    refine hreindex _ ?_
    simpa only [LinearEquiv.apply_symm_apply] using
      Submodule.isSymmetricProjection_starProjection
        (jointEndpointLastEdgeCoreSupportES A₀ (fun x ↦ D₀ x + D₁ x))ᗮ

/-- The compressed edge matrix on `.first` is the reindexed compressed first-edge projection. -/
theorem jointChainCompressedEdgeMatrix_first_eq
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (n : ℕ) :
    jointChainCompressedEdgeMatrix A₀ A₁ n .first =
      Matrix.reindex (firstEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n).symm
        (firstEdgeCfgEquiv n).symm
        (Matrix.toEuclideanLin.symm
          (jointMixedFirstEdgeCompressedSupportES A₀ A₁)ᗮ.starProjection.toLinearMap) := by
  let f := firstEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n
  let UL := Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁)
  let I₀ := Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁)
  let J : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
      (JointMixedFirstBoundaryIndex D₀ D₁ × Fin d₀) ℂ :=
    (UL ⊗ₖ I₀).submatrix (finTwoArrowEquiv _) id
  have hM : (Matrix.piKronecker fun u : Fin 2 ↦
      jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n .first u)) =
      J.submatrix id f := by
    ext σ c
    simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, J, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, id_eq]
    rfl
  have hcomp : jointChainCompressedEdgeMatrix A₀ A₁ n .first =
      Matrix.reindex f.symm f.symm (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J) := by
    change _ = (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J).submatrix f f
    simp only [jointChainCompressedEdgeMatrix, hM, Matrix.conjTranspose_submatrix]
    exact submatrix_id_mul_mid_mul_submatrix Jᴴ (jointMixedEndpointParentInteraction A₀ A₁ 0) J f f
  rw [hcomp]
  refine congrArg (Matrix.reindex f.symm f.symm) (Matrix.toEuclideanLin.injective ?_)
  rw [LinearEquiv.apply_symm_apply]
  exact jointMixedFirstEdge_compression_eq_supportProj A₀ A₁ h₀ h₁

/-- The compressed edge matrix on `.last` is the reindexed compressed last-edge projection. -/
theorem jointChainCompressedEdgeMatrix_last_eq
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (n : ℕ) :
    jointChainCompressedEdgeMatrix A₀ A₁ n .last =
      Matrix.reindex (lastEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n).symm
        (lastEdgeCfgEquiv n).symm
        (Matrix.toEuclideanLin.symm
          (jointMixedLastEdgeCompressedSupportES A₀ A₁)ᗮ.starProjection.toLinearMap) := by
  let f := lastEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n
  let UR := Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁)
  let I₀ := Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁)
  let J : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
      (Fin d₀ × JointMixedLastBoundaryIndex D₀ D₁) ℂ :=
    (I₀ ⊗ₖ UR).submatrix (finTwoArrowEquiv _) id
  have hM : (Matrix.piKronecker fun u : Fin 2 ↦
      jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n .last u)) =
      J.submatrix id f := by
    ext σ c
    simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, J, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, id_eq]
    rfl
  have hcomp : jointChainCompressedEdgeMatrix A₀ A₁ n .last =
      Matrix.reindex f.symm f.symm (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J) := by
    change _ = (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J).submatrix f f
    simp only [jointChainCompressedEdgeMatrix, hM, Matrix.conjTranspose_submatrix]
    exact submatrix_id_mul_mid_mul_submatrix Jᴴ (jointMixedEndpointParentInteraction A₀ A₁ 0) J f f
  rw [hcomp]
  refine congrArg (Matrix.reindex f.symm f.symm) (Matrix.toEuclideanLin.injective ?_)
  rw [LinearEquiv.apply_symm_apply]
  exact jointMixedLastEdge_compression_eq_supportProj A₀ A₁ h₀ h₁

/-- The compressed edge matrix on every interior bond equals the normalized interior edge matrix. -/
theorem jointChainCompressedEdgeMatrix_interior_eq
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) (k : Fin n) :
    jointChainCompressedEdgeMatrix A₀ A₁ n (.interior k) =
      jointChainNormalizedEdgeMatrix A₀ D₁ n (.interior k) := by
  let f := interiorEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n k
  let I₀ := Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) d₁ D₀ D₁)
  let J : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) (Cfg d₀ 2) ℂ :=
    Matrix.piKronecker fun _ : Fin 2 ↦ I₀
  have hM : (Matrix.piKronecker fun u : Fin 2 ↦
      jointChainSiteIsometryMatrix A₀ A₁ n (jointChainEdgeWindow n (.interior k) u)) =
      J.submatrix id f := by
    ext σ c
    simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, J, Matrix.submatrix_apply, id_eq]
    rfl
  have hcomp : jointChainCompressedEdgeMatrix A₀ A₁ n (.interior k) =
      Matrix.reindex f.symm f.symm (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J) := by
    change _ = (Jᴴ * jointMixedEndpointParentInteraction A₀ A₁ 0 * J).submatrix f f
    simp only [jointChainCompressedEdgeMatrix, hM, Matrix.conjTranspose_submatrix]
    exact submatrix_id_mul_mid_mul_submatrix Jᴴ (jointMixedEndpointParentInteraction A₀ A₁ 0) J f f
  rw [hcomp, jointMixedInteriorEdge_compression_eq_parentInteraction A₀ A₁]
  rfl

/-- Compressed active open-chain Hamiltonian in `Config (JointChainAlphabet d₀ D₀ D₁ n)`
coordinates. -/
def jointChainCompressedHamiltonian
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) :
    EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n)) →ₗ[ℂ]
      EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n)) :=
  ∑ e : JointChainEdge n,
    Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
      (jointChainEdgeWindow n e) (jointChainCompressedEdgeMatrix A₀ A₁ n e))

/-- Normalized active open-chain Hamiltonian in `Config (JointChainAlphabet d₀ D₀ D₁ n)`
coordinates. -/
def jointChainNormalizedHamiltonian
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (D₁ : Fin r → ℕ) (n : ℕ) :
    EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n)) →ₗ[ℂ]
      EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n)) :=
  ∑ e : JointChainEdge n,
    Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
      (jointChainEdgeWindow n e) (jointChainNormalizedEdgeMatrix A₀ D₁ n e))

/-- Matrix of the active-frame isometry from `Config (JointChainAlphabet d₀ D₀ D₁ n)` into the
full open chain of length `n + 3`. -/
def jointChainIsometryMatrix
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) :
    Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3))
      (Config (JointChainAlphabet d₀ D₀ D₁ n)) ℂ :=
  (Matrix.piKronecker (jointChainSiteIsometryMatrix A₀ A₁ n)).submatrix
    (fun σ s ↦ σ (jointChainSiteEquiv n s)) id

private theorem jointChainIsometryMatrix_isIsometry
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (n : ℕ) :
    (jointChainIsometryMatrix A₀ A₁ n)ᴴ * jointChainIsometryMatrix A₀ A₁ n = 1 := by
  let e := Equiv.piCongrLeft' (fun _ ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
    (jointChainSiteEquiv n).symm
  have hsub : jointChainIsometryMatrix A₀ A₁ n =
      (Matrix.piKronecker (jointChainSiteIsometryMatrix A₀ A₁ n)).submatrix e id := by
    ext σ c; rfl
  rw [hsub, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp only [jointChainSiteIsometryMatrix_isIsometry A₀ A₁ h₀ h₁, Matrix.piKronecker_one,
    Matrix.submatrix_id_id]

/-- Linear isometry embedding the active open-chain coordinates into the full open chain of length
`n + 3`. -/
def jointChainIsometry
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (n : ℕ) :
    EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n)) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3)) :=
  (Matrix.toEuclideanLin (jointChainIsometryMatrix A₀ A₁ n)).isometryOfInner fun v w ↦ by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same,
      jointChainIsometryMatrix_isIsometry A₀ A₁ h₀ h₁ n, Matrix.toLpLin_one,
      LinearMap.id_apply]

/-- The active-frame isometry intertwines the full open-chain Hamiltonian at `γ = 0` with
`jointChainCompressedHamiltonian`. -/
theorem jointChainIsometry_intertwines_openHamiltonian
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (n : ℕ)
    (v : EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n))) :
    Matrix.toEuclideanLin
        (chainTranslates 2 (n + 3) (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian
        (jointChainIsometry A₀ A₁ h₀ h₁ n v) =
      jointChainIsometry A₀ A₁ h₀ h₁ n (jointChainCompressedHamiltonian A₀ A₁ n v) := by
  let eP : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3) ≃
      (JointChainSite n → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (jointChainSiteEquiv n).symm
  have hmat :
      (chainTranslates 2 (n + 3) (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian *
        jointChainIsometryMatrix A₀ A₁ n =
      jointChainIsometryMatrix A₀ A₁ n *
        ∑ e : JointChainEdge n,
          placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
            (jointChainEdgeWindow n e) (jointChainCompressedEdgeMatrix A₀ A₁ n e) := by
    rw [ManyBody.LocalInteraction.hamiltonian, Matrix.sum_mul, Matrix.mul_sum]
    refine (Fintype.sum_equiv (jointChainEdgeEquiv n) _ _ fun e ↦ ?_).symm
    symm
    have hterm :
        (chainTranslates 2 (n + 3) (jointMixedEndpointParentInteraction A₀ A₁ 0)).term
            (jointChainEdgeEquiv n e) =
          (placeAlong (X := fun _ : JointChainSite n ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
            (jointChainEdgeWindow n e) (jointMixedEndpointParentInteraction A₀ A₁ 0)).submatrix
            eP eP := by
      ext σ τ
      rw [ofPlaceAlong_term, placeAlong_apply, Matrix.submatrix_apply, placeAlong_apply]
      have hwin := jointChainEdgeWindow_trans_siteEquiv n e
      have hcond : (∀ v : Fin (n + 3), (∀ u : Fin 2,
            chainWindow (N := n + 3) (k := 2) (jointChainEdgeEquiv n e).val (by omega) u ≠ v) →
            σ v = τ v) ↔
          (∀ s : JointChainSite n, (∀ u : Fin 2, jointChainEdgeWindow n e u ≠ s) →
            eP σ s = eP τ s) := by
        constructor
        · intro h s hs
          refine h (jointChainSiteEquiv n s) fun u hu ↦ hs u ?_
          have h' := congrFun (congrArg DFunLike.coe hwin) u
          exact (jointChainSiteEquiv n).injective (h'.trans hu)
        · intro h v hv
          obtain ⟨s, rfl⟩ := (jointChainSiteEquiv n).surjective v
          refine h s fun u hu ↦ hv u ?_
          have h' := congrFun (congrArg DFunLike.coe hwin) u
          exact h'.symm.trans (congrArg (jointChainSiteEquiv n) hu)
      have harg (ρ : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3)) :
          (fun u : Fin 2 ↦ ρ (chainWindow (N := n + 3) (k := 2)
            (jointChainEdgeEquiv n e).val (by omega) u)) =
          (fun u : Fin 2 ↦ eP ρ (jointChainEdgeWindow n e u)) := by
        funext u
        exact congrArg ρ (congrFun (congrArg DFunLike.coe hwin) u).symm
      rw [harg σ, harg τ]
      by_cases hcondL : ∀ v : Fin (n + 3), (∀ u : Fin 2,
          chainWindow (N := n + 3) (k := 2) (jointChainEdgeEquiv n e).val (by omega) u ≠ v) →
          σ v = τ v
      · rw [ite_eq_left hcondL, ite_eq_left (hcond.mp hcondL)]
      · rw [ite_eq_right hcondL, ite_eq_right (mt hcond.mpr hcondL)]
    rw [hterm]
    have hsubU : jointChainIsometryMatrix A₀ A₁ n =
        (Matrix.piKronecker (jointChainSiteIsometryMatrix A₀ A₁ n)).submatrix eP id := rfl
    rw [hsubU, Matrix.submatrix_mul_equiv,
      show (Matrix.piKronecker (jointChainSiteIsometryMatrix A₀ A₁ n)).submatrix eP id *
          placeAlong (jointChainEdgeWindow n e) (jointChainCompressedEdgeMatrix A₀ A₁ n e) =
        (Matrix.piKronecker (jointChainSiteIsometryMatrix A₀ A₁ n) *
          placeAlong (jointChainEdgeWindow n e)
            (jointChainCompressedEdgeMatrix A₀ A₁ n e)).submatrix
          eP id from by ext a b; rfl]
    congr 1
    exact (piKronecker_mul_placeAlong (jointChainEdgeWindow n e)
      (jointChainSiteIsometryMatrix A₀ A₁ n)
      (jointChainCompressedEdgeMatrix_intertwines A₀ A₁ h₀ h₁ n e)).symm
  have hv := congrArg (fun M ↦ Matrix.toEuclideanLin M v) hmat
  change Matrix.toEuclideanLin _ (Matrix.toEuclideanLin (jointChainIsometryMatrix A₀ A₁ n) v) =
    Matrix.toEuclideanLin (jointChainIsometryMatrix A₀ A₁ n)
      (jointChainCompressedHamiltonian A₀ A₁ n v)
  simpa only [jointChainCompressedHamiltonian, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply, map_sum, LinearMap.sum_apply] using hv

/-- The row-sector defect at the bulk site `k + 1` is dominated by the local term on the edge
starting at `k`. -/
private theorem one_sub_jointMixedRowSector_le_term
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (n : ℕ) (k : Fin (n + 1)) :
    1 - jointMixedRowSector d₀ d₁ D₀ D₁ k.castSucc.succ ≤
      Matrix.toEuclideanLin ((chainTranslates 2 (n + 3)
        (jointMixedEndpointParentInteraction A₀ A₁ 0)).term k.castSucc) := by
  have hloc : (1 - Matrix.diagonal fun ω : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2 ↦
        jointMixedRowWeight (ω 1)) ≤ jointMixedEndpointParentInteraction A₀ A₁ 0 := by
    rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, map_sub, Matrix.toLpLin_one]
    exact jointMixedEndpoint_one_sub_rowSector_one_le_parentInteraction A₀ A₁
  have hpl := placeAlong_le_placeAlong (X := fun _ : Fin (n + 3) ↦
    Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
    (chainWindow (N := n + 3) (k := 2) k.castSucc.val (by omega)) hloc
  rw [placeAlong_sub, placeAlong_one, placeAlong_diagonal] at hpl
  have hdiag : (Matrix.diagonal fun σ : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3) ↦
      jointMixedRowWeight (σ (chainWindow (N := n + 3) (k := 2) k.castSucc.val (by omega) 1))) =
      Matrix.diagonal fun σ ↦ jointMixedRowWeight (σ k.castSucc.succ) := by
    congr 1
  rw [hdiag] at hpl
  simpa only [jointMixedRowSector, ofPlaceAlong_term, map_sub,
    Matrix.toLpLin_one, Module.End.one_eq_id] using
    Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hpl

/-- The column-sector defect at the bulk site `k + 1` is dominated by the local term on the edge
starting at `k + 1`. -/
private theorem one_sub_jointMixedColumnSector_le_term
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (n : ℕ) (k : Fin (n + 1)) :
    1 - jointMixedColumnSector d₀ d₁ D₀ D₁ k.castSucc.succ ≤
      Matrix.toEuclideanLin ((chainTranslates 2 (n + 3)
        (jointMixedEndpointParentInteraction A₀ A₁ 0)).term k.succ) := by
  have hloc : (1 - Matrix.diagonal fun ω : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2 ↦
        jointMixedColumnWeight (ω 0)) ≤ jointMixedEndpointParentInteraction A₀ A₁ 0 := by
    rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, map_sub, Matrix.toLpLin_one]
    exact jointMixedEndpoint_one_sub_columnSector_zero_le_parentInteraction A₀ A₁
  have hpl := placeAlong_le_placeAlong (X := fun _ : Fin (n + 3) ↦
    Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
    (chainWindow (N := n + 3) (k := 2) k.succ.val (by omega)) hloc
  rw [placeAlong_sub, placeAlong_one, placeAlong_diagonal] at hpl
  have hdiag : (Matrix.diagonal fun σ : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3) ↦
      jointMixedColumnWeight (σ (chainWindow (N := n + 3) (k := 2) k.succ.val (by omega) 0))) =
      Matrix.diagonal fun σ ↦ jointMixedColumnWeight (σ k.castSucc.succ) := by
    congr 1
  rw [hdiag] at hpl
  simpa only [jointMixedColumnSector, ofPlaceAlong_term, map_sub,
    Matrix.toLpLin_one, Module.End.one_eq_id] using
    Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hpl

private theorem toEuclideanLin_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ms : List (Matrix ι ι ℂ)) :
    Matrix.toEuclideanLin ms.prod = (ms.map Matrix.toEuclideanLin).prod := by
  induction ms with
  | nil => exact Matrix.toLpLin_one (p := 2)
  | cons M ms ih =>
    simp only [List.prod_cons, List.map_cons, ← ih]
    exact Matrix.toLpLin_mul_same 2 M ms.prod

private theorem list_prod_placeAt_eq_piKronecker {N q : ℕ}
    (P : Fin N → Matrix (Fin q) (Fin q) ℂ) (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun i ↦ placeAt (X := fun _ : Fin N ↦ Fin q) i (P i)).prod =
      Matrix.piKronecker fun i : Fin N ↦ if i ∈ l then P i else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, placeAt_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1; funext i
    by_cases hia : i = a
    · subst hia; simp [hl.1]
    · simp [hia]

/-- On the orthogonal complement of the active frame, the full open-chain Hamiltonian at `γ = 0`
has energy at least `1 / 2` independently of the chain length `n + 3`. -/
theorem jointChainIsometry_inactive_energy_lower_bound
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (n : ℕ)
    (y : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3)))
    (hy : (jointChainIsometry A₀ A₁ h₀ h₁ n).toLinearMap.adjoint y = 0) :
    (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤
      (⟪Matrix.toEuclideanLin
          (chainTranslates 2 (n + 3) (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian y,
        y⟫_ℂ).re := by
  let Psite (i : Fin (n + 3)) :
      Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
        (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ :=
    jointChainSiteIsometryMatrix A₀ A₁ n ((jointChainSiteEquiv n).symm i) *
      (jointChainSiteIsometryMatrix A₀ A₁ n ((jointChainSiteEquiv n).symm i))ᴴ
  let Qmat : Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3))
      (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3)) ℂ :=
    jointChainIsometryMatrix A₀ A₁ n * (jointChainIsometryMatrix A₀ A₁ n)ᴴ
  have hQmat : Qmat = Matrix.piKronecker Psite := by
    ext σ τ
    let eP : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3) ≃
        (JointChainSite n → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
        (jointChainSiteEquiv n).symm
    have hmul : Qmat =
        (Matrix.piKronecker (fun s : JointChainSite n ↦
          jointChainSiteIsometryMatrix A₀ A₁ n s *
            (jointChainSiteIsometryMatrix A₀ A₁ n s)ᴴ)).submatrix eP eP := by
      have hsub : jointChainIsometryMatrix A₀ A₁ n =
          (Matrix.piKronecker (jointChainSiteIsometryMatrix A₀ A₁ n)).submatrix eP id := rfl
      rw [show Qmat = jointChainIsometryMatrix A₀ A₁ n * (jointChainIsometryMatrix A₀ A₁ n)ᴴ from
        rfl, hsub, Matrix.conjTranspose_submatrix, submatrix_mul_submatrix_id,
        Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
    rw [hmul, Matrix.submatrix_apply, Matrix.piKronecker_apply, Matrix.piKronecker_apply]
    exact Fintype.prod_equiv (jointChainSiteEquiv n) _ _ fun s ↦ by
      dsimp only [Psite]
      rw [(jointChainSiteEquiv n).symm_apply_apply]
      rfl
  let Qop (i : Fin (n + 3)) :
      EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3)) →ₗ[ℂ]
        EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (n + 3)) :=
    Matrix.toEuclideanLin (placeAt (X := fun _ : Fin (n + 3) ↦
      Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) i (Psite i))
  have hQop_proj (i : Fin (n + 3)) : (Qop i).IsSymmetricProjection := by
    refine isSymmetricProjection_toEuclideanLin_iff.mpr ⟨?_, ?_⟩
    · rw [← placeAt_mul]
      congr 1
      let U := jointChainSiteIsometryMatrix A₀ A₁ n ((jointChainSiteEquiv n).symm i)
      calc
        Psite i * Psite i = U * (Uᴴ * U) * Uᴴ := by simp only [Psite, U, Matrix.mul_assoc]
        _ = Psite i := by rw [jointChainSiteIsometryMatrix_isIsometry A₀ A₁ h₀ h₁, Matrix.mul_one]
    · exact isHermitian_placeAt (by simp [Psite, Matrix.IsHermitian, Matrix.conjTranspose_mul])
  have hQop_comm (i j : Fin (n + 3)) : Commute (Qop i) (Qop j) := by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · rw [commute_toEuclideanLin_iff_matrix]
      exact commute_placeAlong_of_disjoint _ (by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at hv1 hv2
        rcases hv1 with ⟨_, rfl⟩
        rcases hv2 with ⟨_, h⟩
        exact hij h.symm) _ _
  have hQmat_prod : Matrix.toEuclideanLin Qmat = ((List.finRange (n + 3)).map Qop).prod := by
    rw [hQmat]
    have hfull := list_prod_placeAt_eq_piKronecker Psite (List.finRange (n + 3))
      (List.nodup_finRange _)
    have hall : (Matrix.piKronecker fun i : Fin (n + 3) ↦
        if i ∈ List.finRange (n + 3) then Psite i else 1) = Matrix.piKronecker Psite := by
      congr 1; funext i; simp
    rw [hall] at hfull
    rw [← hfull]
    rw [toEuclideanLin_list_prod, List.map_map]
    rfl
  have h1subQ : 1 - Matrix.toEuclideanLin Qmat ≤ ∑ i : Fin (n + 3), (1 - Qop i) := by
    rw [hQmat_prod]
    have hle := one_sub_listProd_le_listSum_of_commute ((List.finRange (n + 3)).map Qop)
      (fun P hP ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP; exact hQop_proj i)
      (fun P hP Q hQ ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hQ
        exact hQop_comm i j)
    refine hle.trans_eq ?_
    rw [List.map_map, ← Fin.sum_univ_def]
    rfl
  let term (j : Fin (n + 2)) :=
    Matrix.toEuclideanLin
      ((chainTranslates 2 (n + 3) (jointMixedEndpointParentInteraction A₀ A₁ 0)).term j)
  have h0_le : 1 - Qop 0 ≤ term 0 := by
    have hloc := (toEuclideanLin_placeAt_polarFirst_commute_and_le A₀ A₁ h₀ h₁).2
    have hpl := placeAlong_le_placeAlong (X := fun _ : Fin (n + 3) ↦
      Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (chainWindow (N := n + 3) (k := 2) (0 : Fin (n + 2)).val (by omega)) hloc
    rw [placeAlong_sub, placeAlong_one] at hpl
    have hpl0 : placeAlong (X := fun _ : Fin (n + 3) ↦
        Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
        (chainWindow (N := n + 3) (k := 2) (0 : Fin (n + 2)).val (by omega))
        (placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (0 : Fin 2)
          (Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁) *
            (Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁))ᴴ)) =
        placeAt (X := fun _ : Fin (n + 3) ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
          0 (Psite 0) := by
      rw [placeAt, placeAt, placeAlong_placeAlong]
      have h0eq : (jointChainSiteEquiv n).symm 0 = .left := by simp [jointChainSiteEquiv]
      have hP0 : Psite 0 = Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁) *
          (Matrix.polarIso (jointMixedFirstBoundaryColumns A₀ A₁))ᴴ := by
        dsimp only [Psite]; rw [h0eq]; rfl
      rw [hP0]
      congr 1
    rw [hpl0] at hpl
    have hlin := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hpl
    rw [map_sub, Matrix.toLpLin_one] at hlin
    exact hlin
  have hlast_le : 1 - Qop (Fin.last (n + 2)) ≤ term (Fin.last (n + 1)) := by
    have hloc := (toEuclideanLin_placeAt_polarLast_commute_and_le A₀ A₁ h₀ h₁).2
    have hpl := placeAlong_le_placeAlong (X := fun _ : Fin (n + 3) ↦
      Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (chainWindow (N := n + 3) (k := 2) (Fin.last (n + 1)).val (by omega)) hloc
    rw [placeAlong_sub, placeAlong_one] at hpl
    have hplL : placeAlong (X := fun _ : Fin (n + 3) ↦
        Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
        (chainWindow (N := n + 3) (k := 2) (Fin.last (n + 1)).val (by omega))
        (placeAt (X := fun _ : Fin 2 ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (1 : Fin 2)
          (Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁) *
            (Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁))ᴴ)) =
        placeAt (X := fun _ : Fin (n + 3) ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
          (Fin.last (n + 2)) (Psite (Fin.last (n + 2))) := by
      rw [placeAt, placeAt, placeAlong_placeAlong]
      have hLeq : (jointChainSiteEquiv n).symm (Fin.last (n + 2)) = .right :=
        (jointChainSiteEquiv n).symm_apply_eq.mpr rfl
      have hPL : Psite (Fin.last (n + 2)) = Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁) *
          (Matrix.polarIso (jointMixedLastBoundaryColumns A₀ A₁))ᴴ := by
        dsimp only [Psite]; rw [hLeq]; rfl
      rw [hPL]
      congr 1
    rw [hplL] at hpl
    have hlin := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hpl
    rw [map_sub, Matrix.toLpLin_one] at hlin
    exact hlin
  have hbulk_le (k : Fin (n + 1)) :
      1 - Qop k.castSucc.succ ≤ term k.castSucc + term k.succ := by
    have hkeq : (jointChainSiteEquiv n).symm k.castSucc.succ = .bulk k := by
      simp [jointChainSiteEquiv]
    have hQop_k : Qop k.castSucc.succ =
        jointMixedRowSector d₀ d₁ D₀ D₁ k.castSucc.succ *
          jointMixedColumnSector d₀ d₁ D₀ D₁ k.castSucc.succ := by
      dsimp only [Qop, Psite]
      rw [hkeq]
      exact toEuclideanLin_placeAt_firstPhysicalProj k.castSucc.succ
    have h1Q : 1 - Qop k.castSucc.succ ≤
        (1 - jointMixedRowSector d₀ d₁ D₀ D₁ k.castSucc.succ) +
          (1 - jointMixedColumnSector d₀ d₁ D₀ D₁ k.castSucc.succ) := by
      rw [hQop_k]
      exact (jointMixedRowSector_isSymmetricProjection _).one_sub_mul_le_add_one_sub
        (jointMixedColumnSector_isSymmetricProjection _)
        (jointMixedRowSector_commute_columnSector _ _)
    have hrow_k := one_sub_jointMixedRowSector_le_term A₀ A₁ n k
    have hcol_k := one_sub_jointMixedColumnSector_le_term A₀ A₁ n k
    exact h1Q.trans (add_le_add hrow_k hcol_k)
  have hsum_le : ∑ i : Fin (n + 3), (1 - Qop i) ≤
      (2 : ℂ) • Matrix.toEuclideanLin
        (chainTranslates 2 (n + 3) (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hbulksum : (∑ k : Fin (n + 1), (1 - Qop k.castSucc.succ)) ≤
        ∑ k : Fin (n + 1), (term k.castSucc + term k.succ) :=
      Finset.sum_le_sum fun k _ ↦ hbulk_le k
    have htotal : (1 - Qop 0) + ((∑ k : Fin (n + 1), (1 - Qop k.castSucc.succ)) +
        (1 - Qop (Fin.last (n + 2)))) ≤
        term 0 + ((∑ k : Fin (n + 1), (term k.castSucc + term k.succ)) + term (Fin.last (n + 1))) :=
      add_le_add h0_le (add_le_add hbulksum hlast_le)
    refine htotal.trans_eq ?_
    rw [Finset.sum_add_distrib, ManyBody.LocalInteraction.hamiltonian, map_sum, two_smul]
    have hsum1 : term 0 + ∑ k : Fin (n + 1), term k.succ = ∑ j : Fin (n + 2), term j :=
      (Fin.sum_univ_succ term).symm
    have hsum2 : (∑ k : Fin (n + 1), term k.castSucc) + term (Fin.last (n + 1)) =
        ∑ j : Fin (n + 2), term j :=
      (Fin.sum_univ_castSucc term).symm
    calc
      term 0 + (∑ k : Fin (n + 1), term k.castSucc + ∑ k : Fin (n + 1), term k.succ +
          term (Fin.last (n + 1))) =
        (term 0 + ∑ k : Fin (n + 1), term k.succ) +
          ((∑ k : Fin (n + 1), term k.castSucc) + term (Fin.last (n + 1))) := by abel
      _ = (∑ j : Fin (n + 2), term j) + ∑ j : Fin (n + 2), term j := by rw [hsum1, hsum2]
  have h1Q_le : 1 - Matrix.toEuclideanLin Qmat ≤
      (2 : ℂ) • Matrix.toEuclideanLin
        (chainTranslates 2 (n + 3) (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian :=
    h1subQ.trans hsum_le
  have hQy : Matrix.toEuclideanLin Qmat y = 0 := by
    change Matrix.toEuclideanLin (jointChainIsometryMatrix A₀ A₁ n *
      (jointChainIsometryMatrix A₀ A₁ n)ᴴ) y = 0
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change (jointChainIsometry A₀ A₁ h₀ h₁ n)
      ((jointChainIsometry A₀ A₁ h₀ h₁ n).toLinearMap.adjoint y) = 0
    rw [hy, map_zero]
  have hpos := (LinearMap.le_def.mp h1Q_le).re_inner_nonneg_left y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hQy, sub_zero,
    inner_sub_left, inner_smul_left, map_sub, RCLike.re_to_complex, inner_self_eq_norm_sq] at hpos
  norm_num at hpos
  linarith

end
end MPSTensor.MPOSymmetry
