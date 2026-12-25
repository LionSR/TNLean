/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Channel.Peripheral.Irreducible.CornerRestriction
public import QICLean.Kraus.Blocking
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import QICLean.Channel.Peripheral.Spectrum.Spectrum
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CyclicSectorRelation
import QICLean.Channel.Peripheral.Spectrum.Conjugation
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.HLift
import QICLean.Channel.Peripheral.Irreducible.SectorPrimitivity
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import TNLean.MPS.Transfer.Irreducible.DiagonalFixedPoint
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Basic
import QICLean.Kraus.Transfer

/-!
# Period removal (cyclic-sector decomposition) after blocking

This file performs the **period-removal step** of the canonical-form
reduction.  In arXiv:1606.00608 the only required input is that after
blocking by the least common multiple of the per-block periods, the
resulting tensor has no nontrivial $p$-periodic vectors (1606.00608,
§2.3).  The non-periodic route then proceeds to the normal/BNT
comparison; there is no standalone ``cyclic-sector theory'' in
1606.00608.

The file therefore
1. derives the channel-level cyclic decomposition from the adjoint
   transfer map (Wolf 2012, Theorem 6.6);
2. combines it with the blocked-sector results to obtain the
   MPS-level period-removal decomposition for an irreducible
   trace-preserving tensor;
3. proves that the resulting sector blocks are primitive and
   tensor-irreducible.

The bulk of the projection-multiplicativity and orbit-sum
arguments are internal to the period-removal step; they are not
exposed as independent results of CPSV.

It also contains the following results.

* `MPSTensor.compressedTensor_adjointTransferMap_cornerBridge`: corner bridge for compressed
  cyclic sectors.

## References

* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, §2.3/App.A]
* [Cirac–Pérez-García–Schuch–Verstraete, arXiv:2011.12127, §IV]
* [Wolf, Quantum Channels & Operations (2012), §6.5–6.6]
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder

section CornerBridge

/-!
## Corner bridge for compressed cyclic sectors

This file transports primitivity and irreducibility from the corner restriction
of an ambient adjoint transfer map to the adjoint transfer map of a compressed
tensor. The transport runs along a multiplicative, adjoint-preserving linear
equivalence between the full matrix algebra and the corner `P M_D P` that
intertwines the two transfer maps.

### Main results

* `MPSTensor.compressedTensor_adjointTransferMap_cornerBridge` — primitivity and
  irreducibility of the corner restriction pass to the compressed tensor's
  adjoint transfer map.
-/

namespace MPSTensor

/-- **Compression-transfer comparison theorem.**

Given a `∗`-algebra compression equivalence `φ : M_n(ℂ) ≃ₗ[ℂ] cornerSubmodule P`
intertwining the compressed adjoint transfer map (of `C`) with the
`P·B`-adjoint transfer map on the corner (`hIntertwine`), and preserving both
multiplication (`hMul`) and the adjoint (`hStar`), primitivity and
irreducibility of the corner restriction of the ambient `T = Kraus.mapLM Bᴴ`
transport to primitivity and irreducibility of `Kraus.mapLM Cᴴ`.

The proof uses `hMul` / `hStar` to lift orthogonal projections on
`M_n(ℂ)` to corner projections `Q = (φ Q').1 ≤ P`, transports
`PreservesCorner` across `φ` via the intertwining identity, and applies
`IsPrimitive.conj_iff` to move primitivity across the cross-space
conjugation `cornerRestriction P T = φ.conj (Kraus.mapLM Cᴴ)`.
-/
theorem compressedTensor_adjointTransferMap_cornerBridge
    {β : Type*} [Fintype β] {D n : ℕ} [NeZero n]
    (B : MPTensor β (Fin D)) (C : MPTensor β (Fin n)) (P : MatrixAlg D)
    (T : MatrixEnd D)
    (φ : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] cornerSubmodule P)
    (hT :
      Kraus.mapLM (ι := β) (n := Fin D) (fun i => (B i)ᴴ) = T)
    (hPproj : IsOrthogonalProjection P)
    (hIntertwine : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      (φ (Kraus.mapLM (ι := β) (n := Fin n) (fun i => (C i)ᴴ) X)).val =
        Kraus.mapLM (ι := β) (n := Fin D) (fun i => (P * B i)ᴴ) ((φ X).val))
    (hMul : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      (φ (X * Y)).val = (φ X).val * (φ Y).val)
    (hStar : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      (φ Xᴴ).val = ((φ X).val)ᴴ)
    (hInv : PreservesCorner P T)
    (hCornerPrim :
      _root_.IsPrimitive (cornerRestriction P T hInv))
    (hCornerIrr : IsIrreducibleOnCorner P T) :
    _root_.IsPrimitive
      (Kraus.mapLM (ι := β) (n := Fin n) (fun i => (C i)ᴴ)) ∧
      IsIrreducibleMap
        (Kraus.mapLM (ι := β) (n := Fin n) (fun i => (C i)ᴴ)) := by
  classical
  set F_C : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    Kraus.mapLM (ι := β) (n := Fin n) (fun i => (C i)ᴴ) with hF_C_def
  have hPherm : Pᴴ = P := hPproj.1.eq
  -- On the corner, the ambient `T` and the `P*B`-adjoint transfer map agree.
  have hTeq :
      ∀ Y : MatrixAlg D, P * Y * P = Y →
        Kraus.mapLM (ι := β) (n := Fin D) (fun i => (P * B i)ᴴ) Y = T Y := by
    intro Y hY
    have hstep :
        Kraus.mapLM (ι := β) (n := Fin D) (fun i => (P * B i)ᴴ) Y =
          Kraus.mapLM (ι := β) (n := Fin D) (fun i => (B i)ᴴ) Y := by
      simp only [Kraus.transferMap_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hPBi : ((P * B i)ᴴ) = (B i)ᴴ * P := by
        rw [Matrix.conjTranspose_mul, hPherm]
      simp only [Matrix.conjTranspose_conjTranspose]
      rw [hPBi]
      calc
        (B i)ᴴ * P * Y * (P * B i)
            = (B i)ᴴ * (P * Y * P) * B i := by
              simp [Matrix.mul_assoc]
        _ = (B i)ᴴ * Y * B i := by rw [hY]
    rw [hstep, hT]
  -- `cornerRestriction P T hInv = φ.conj F_C`.
  have hConj :
      cornerRestriction P T hInv = φ.conj F_C := by
    refine LinearMap.ext ?_
    intro Y
    refine Subtype.ext ?_
    change T Y.val = (φ.conj F_C Y).val
    rw [LinearEquiv.conj_apply_apply]
    have hkey := hIntertwine (φ.symm Y)
    have hφsy : (φ (φ.symm Y)).val = Y.val :=
      congrArg Subtype.val (LinearEquiv.apply_symm_apply φ Y)
    rw [hφsy] at hkey
    rw [hkey]
    exact (hTeq Y.val Y.property).symm
  -- Primitivity: transport from the corner via cross-space conjugation.
  have hPrim_F_C : _root_.IsPrimitive F_C :=
    (IsPrimitive.conj_iff φ F_C).mp (hConj ▸ hCornerPrim)
  -- Irreducibility: map orthogonal projections `Q'` in `M_n(ℂ)` to corner projections.
  -- `(φ 1).1 = P` since `(φ 1).1` is the identity of `cornerSubmodule P`.
  have hφ1_eq_P : (φ 1).val = P := by
    have hPcorn : P * P * P = P := by rw [hPproj.2, hPproj.2]
    set Yinv : Matrix (Fin n) (Fin n) ℂ := φ.symm ⟨P, hPcorn⟩
    have hφYinv : (φ Yinv).val = P :=
      congrArg Subtype.val (LinearEquiv.apply_symm_apply φ ⟨P, hPcorn⟩)
    have hPleft : (φ 1).val * P = P := by
      have hmul := hMul 1 Yinv
      rw [one_mul, hφYinv] at hmul
      exact hmul.symm
    calc
      (φ 1).val = P * (φ 1).val * P := ((φ 1).property).symm
      _ = P * ((φ 1).val * P) := by simp [Matrix.mul_assoc]
      _ = P * P := by rw [hPleft]
      _ = P := hPproj.2
  have hIrr : IsIrreducibleMap F_C := by
    intro Q' hQ'proj hQ'preserves
    set Q : MatrixAlg D := (φ Q').val with hQ_def
    have hQ_corner : P * Q * P = Q := (φ Q').property
    have hQherm : Qᴴ = Q := by
      have hstar := hStar Q'
      rw [hQ'proj.1.eq] at hstar
      exact hstar.symm
    have hQidem : Q * Q = Q := by
      have h1 := hMul Q' Q'
      rw [hQ'proj.2] at h1
      exact h1.symm
    have hQP : Q * P = Q := by
      calc Q * P = P * Q * P * P := by rw [hQ_corner]
        _ = P * Q * (P * P) := by simp [Matrix.mul_assoc]
        _ = P * Q * P := by rw [hPproj.2]
        _ = Q := hQ_corner
    have hPQ : P * Q = Q := by
      calc P * Q = P * (P * Q * P) := by rw [hQ_corner]
        _ = (P * P) * Q * P := by simp [Matrix.mul_assoc]
        _ = P * Q * P := by rw [hPproj.2]
        _ = Q := hQ_corner
    have hQproj : IsOrthogonalProjection Q := ⟨hQherm, hQidem⟩
    -- PreservesCorner Q T: use `hIntertwine`, `hMul`, and Q'-invariance of F_C.
    have hQinv : PreservesCorner Q T := by
      intro Y
      set W : MatrixAlg D := P * Y * P with hW_def
      have hW_corner : P * W * P = W := by
        change P * (P * Y * P) * P = P * Y * P
        calc
          P * (P * Y * P) * P = (P * P) * Y * (P * P) := by simp [Matrix.mul_assoc]
          _ = P * Y * P := by rw [hPproj.2]
      have hQYQ_eq : Q * Y * Q = Q * W * Q := by
        calc Q * Y * Q
            = (Q * P) * Y * (P * Q) := by rw [hQP, hPQ]
          _ = Q * (P * Y * P) * Q := by simp [Matrix.mul_assoc]
          _ = Q * W * Q := rfl
      set W' : Matrix (Fin n) (Fin n) ℂ := φ.symm ⟨W, hW_corner⟩
      have hφW' : (φ W').val = W :=
        congrArg Subtype.val (LinearEquiv.apply_symm_apply φ ⟨W, hW_corner⟩)
      set Z' : Matrix (Fin n) (Fin n) ℂ := Q' * W' * Q' with hZ'_def
      have hQWQ_φZ' : Q * W * Q = (φ Z').val := by
        have hZ'assoc : Z' = Q' * (W' * Q') := by
          simp [hZ'_def, Matrix.mul_assoc]
        calc
          Q * W * Q = (φ Q').val * W * (φ Q').val := rfl
          _ = (φ Q').val * (φ W').val * (φ Q').val := by rw [hφW']
          _ = (φ Q').val * ((φ W').val * (φ Q').val) := by simp [Matrix.mul_assoc]
          _ = (φ Q').val * (φ (W' * Q')).val := by rw [hMul W' Q']
          _ = (φ (Q' * (W' * Q'))).val := by rw [hMul Q' (W' * Q')]
          _ = (φ Z').val := by rw [← hZ'assoc]
      have hQYQ_φZ' : Q * Y * Q = (φ Z').val := hQYQ_eq.trans hQWQ_φZ'
      -- F_C Z' ∈ corner(Q') by Q'-invariance of F_C.
      have hF_C_fix : Q' * F_C Z' * Q' = F_C Z' := by
        have := hQ'preserves W'
        simpa [hZ'_def, hF_C_def] using this
      -- Transport Q'-invariance of F_C via φ.
      have hφF_C_fix : (φ (F_C Z')).val = Q * (φ (F_C Z')).val * Q := by
        have key : (φ (Q' * F_C Z' * Q')).val = Q * (φ (F_C Z')).val * Q := by
          calc
            (φ (Q' * F_C Z' * Q')).val
                = (φ (Q' * (F_C Z' * Q'))).val := by rw [Matrix.mul_assoc]
              _ = (φ Q').val * (φ (F_C Z' * Q')).val := hMul _ _
              _ = (φ Q').val * ((φ (F_C Z')).val * (φ Q').val) := by rw [hMul (F_C Z') Q']
              _ = Q * (φ (F_C Z')).val * Q := by simp [hQ_def, Matrix.mul_assoc]
        rw [hF_C_fix] at key
        exact key
      -- `T ((φ Z').1) = (φ (F_C Z')).1`.
      have hTφZ' : T ((φ Z').val) = (φ (F_C Z')).val := by
        have hZ'corner : P * (φ Z').val * P = (φ Z').val := (φ Z').property
        have hIw := (hIntertwine Z').symm
        rw [hTeq _ hZ'corner] at hIw
        exact hIw
      rw [hQYQ_φZ', hTφZ']
      exact hφF_C_fix.symm
    rcases hCornerIrr Q hQproj hQP hPQ hQinv with hQ0 | hQP_eq
    · left
      apply φ.injective
      apply Subtype.ext
      simp only [map_zero, Submodule.coe_zero]
      exact hQ0
    · right
      apply φ.injective
      apply Subtype.ext
      rw [hφ1_eq_P]
      exact hQP_eq
  exact ⟨hPrim_F_C, hIrr⟩

end MPSTensor

end CornerBridge

section CyclicSectorDecomposition

open Filter

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}


section SectorOrbitLift

/-!
## Sector primitivity and irreducibility after period removal

The remaining theorems in this section prove that the cyclic-sector
blocks produced by period removal are primitive and tensor-irreducible.
These are internal lemmas that close the orbit-sum / corner-compression
argument; they are not independent results of CPSV.
-/

/-- The sector blocks of a period-blocked irreducible trace-preserving tensor are primitive
and tensor-irreducible: the period power of the adjoint transfer map is primitive and
irreducible on every sector corner, and the compression maps carry both properties over. -/
theorem primitive_and_irreducible_sectorBlocks_of_cyclic_decomp_after_blocking
    {α : Type*} [Fintype α] {D m : ℕ} [NeZero D] [NeZero m]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : Kraus.IsIrreducibleFamily A)
    {γ : ℂ}
    (hγprim : IsPrimitiveRoot γ m)
    (hperiph :
      peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) =
        Set.range (fun j : Fin m => γ ^ (j : ℕ)))
    {dim : Fin m → ℕ}
    (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
    (P : Fin m → MatrixAlg D)
    (φ : (k : Fin m) →
      Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k))
    (hPproj : ∀ k, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hcyclic :
      ∀ k : Fin m,
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k)
    (hIntertwine :
      ∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (Kraus.mapLM (ι := (Fin m → α)) (n := Fin (dim k))
            (fun i => (blocks k i)ᴴ) X)).val =
          Kraus.mapLM (ι := (Fin m → α)) (n := Fin D)
            (fun i => (P k * Kraus.block A m i)ᴴ) ((φ k X).val))
    (hMul :
      ∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (X * Y)).val = (φ k X).val * (φ k Y).val)
    (hStar :
      ∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k Xᴴ).val = ((φ k X).val)ᴴ)
    (hNondeg : ∀ k, dim k ≠ 0) :
    ∀ u : Fin m,
      _root_.IsPrimitive (Kraus.mapLM (blocks u)) ∧
        Kraus.IsIrreducibleFamily (blocks u) := by
  let T : MatrixEnd D := Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)
  have hIrrAdjA : IsIrreducibleMap T :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose A
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr)
  have hMulLeft := cyclic_projection_mul_left (A := A) (m := m) hTP P hPproj hcyclic
  have hMulRight := cyclic_projection_mul_right (A := A) (m := m) hTP P hPproj hcyclic
  have hPne : ∀ k : Fin m, P k ≠ 0 :=
    cyclic_projection_ne_zero_of_sum_one hPsum hcyclic
  intro u
  have : NeZero (dim u) := ⟨hNondeg u⟩
  let hInv : PreservesCorner (P u) (T ^ m) :=
    preserves_corner_pow_of_cyclic_decomp (T := T) P hPproj hPsum hcyclic hMulLeft hMulRight u
  have hCornerPrim : _root_.IsPrimitive (cornerRestriction (P u) (T ^ m) hInv) :=
    isPrimitive_restriction_of_cyclic_decomp (T := T)
      hγprim hperiph P hPproj hPsum hcyclic hMulLeft hMulRight hPne u
  have hTpow :
      Kraus.mapLM (ι := (Fin m → α)) (n := Fin D)
        (fun i => (Kraus.block A m i)ᴴ) = T ^ m := by
    ext X : 1
    exact transferMap_adjoint_blocked_eq_pow A m X
  obtain ⟨hPrimAdj, hIrrAdj⟩ :=
    compressedTensor_adjointTransferMap_cornerBridge
      (B := Kraus.block A m) (C := blocks u) (P := P u) (T := T ^ m) (φ := φ u)
      hTpow (hPproj u) (hIntertwine u) (hMul u) (hStar u) hInv hCornerPrim
      (isIrreducibleOnCorner_of_cyclic_decomp_mps hIrrAdjA hTP P hPproj hPsum hcyclic u)
  have hM : (1 : Matrix (Fin (dim u)) (Fin (dim u)) ℂ).PosDef := by
    classical
    simpa only using (Matrix.PosDef.one (n := Fin (dim u)) (R := ℂ))
  let : NormedAddCommGroup (Matrix (Fin (dim u)) (Fin (dim u)) ℂ) :=
    Matrix.toMatrixNormedAddCommGroup (Fin (dim u)) (n := Fin (dim u)) (𝕜 := ℂ) 1 hM
  let : SeminormedAddCommGroup (Matrix (Fin (dim u)) (Fin (dim u)) ℂ) :=
    Matrix.toMatrixSeminormedAddCommGroup (Fin (dim u)) (n := Fin (dim u)) (𝕜 := ℂ) 1
      hM.posSemidef
  let : InnerProductSpace ℂ (Matrix (Fin (dim u)) (Fin (dim u)) ℂ) :=
    Matrix.toMatrixInnerProductSpace (Fin (dim u)) (n := Fin (dim u)) (𝕜 := ℂ) 1
      hM.posSemidef
  have hAdj :
      Kraus.mapLM (ι := (Fin m → α)) (n := Fin (dim u)) (fun i => (blocks u i)ᴴ) =
        (Kraus.mapLM (blocks u)).adjoint := by
    simpa only using
      (Kraus.mapLM_conjTranspose_eq_adjoint (K := blocks u))
  have hPrimAdj' :
      _root_.IsPrimitive
        ((Kraus.mapLM (blocks u)).adjoint) := by
    simpa only [hAdj] using hPrimAdj
  refine ⟨(IsPrimitive.adjoint_iff
    (E := Kraus.mapLM (blocks u))).1 hPrimAdj', ?_⟩
  exact Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM (blocks u)
    ((Kraus.isIrreducibleMap_mapLM_conjTranspose_iff (blocks u)).mp hIrrAdj)

/-- The peripheral spectrum of the adjoint transfer map of an irreducible trace-preserving
tensor is the set of powers of a primitive root of unity. -/
private theorem exists_period_of_TP_of_irreducible
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ))) :
    ∃ (m : ℕ) (_ : NeZero m) (γ : ℂ),
      IsPrimitiveRoot γ m ∧
      peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) =
        Set.range (fun j : Fin m => γ ^ (j : ℕ)) := by
  have hUnital : Kraus.IsUnital (ι := α) (n := Fin D) (fun i => (A i)ᴴ) := by
    simpa [Kraus.IsUnital] using hTP
  obtain ⟨m, hm_pos, -, hperiph, -⟩ := SchwarzMap.wolf_theorem_6_6
    (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) (Kraus.isPositiveMap_mapLM _)
    (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital _ hUnital)
    (Kraus.mapLM_isSchwarzMap _ hUnital) hIrr
  exact ⟨m, ⟨hm_pos.ne'⟩, _, Complex.isPrimitiveRoot_exp m hm_pos.ne', hperiph⟩

/-- **Period removal by blocking.**

For an irreducible trace-preserving tensor `A`, the cyclic-sector decomposition
after period-removing blocking follows from trace-preservation and tensor
irreducibility alone:
the positive adjoint fixed point, primitive peripheral root, and map-level
irreducibility are consequences of quantum Perron--Frobenius theory.

The statement records the period-removal decomposition for irreducible
trace-preserving MPS tensors described in arXiv:1606.00608, lines 227--231. -/
theorem exists_cyclic_sector_decomp_after_blocking_of_TP_of_isIrreducibleFamily
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : Kraus.IsIrreducibleFamily A) :
    ∃ (m : ℕ) (_ : NeZero m) (_ : 0 < m)
      (dim : Fin m → ℕ)
      (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
      (P : Fin m → MatrixAlg D)
      (φ : (k : Fin m) →
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)),
      (∀ k, ∑ i : (Fin m → α), (blocks k i)ᴴ * blocks k i = 1) ∧
      SameMPV (Kraus.block A m)
        (toTensorFromBlocks (α := (Fin m → α)) (μ := fun _ : Fin m => (1 : ℂ))
          blocks) ∧
      (∀ k, IsOrthogonalProjection (P k)) ∧
      (∑ k : Fin m, P k = 1) ∧
      (∀ k, Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k) ∧
      (∀ k (i : Fin m → α),
        P k * (Kraus.block A m) i = (Kraus.block A m) i * P k) ∧
      (∀ k (N : ℕ) (σ : Fin N → (Fin m → α)),
        mpv (blocks k) σ = (P k * Kraus.evalWord (Kraus.block A m) (List.ofFn σ)).trace) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (Kraus.mapLM (ι := (Fin m → α)) (n := Fin (dim k))
            (fun i => (blocks k i)ᴴ) X)).val =
          Kraus.mapLM (ι := (Fin m → α)) (n := Fin D)
            (fun i => (P k * Kraus.block A m i)ᴴ) ((φ k X).val)) ∧
      (∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (X * Y)).val = (φ k X).val * (φ k Y).val) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k Xᴴ).val = ((φ k X).val)ᴴ) ∧
      (∀ k, dim k ≠ 0) := by
  have hIrrAdj := Kraus.isIrreducibleMap_mapLM_conjTranspose A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr)
  obtain ⟨m, hne, γ, hγ_prim, hperiph⟩ := exists_period_of_TP_of_irreducible A hTP hIrrAdj
  obtain ⟨dim, blocks, P, φ, _V, hTP_blocks, hSame, hPproj, hPsum, hcyclic, hComm,
      hTrace, hIntertwine, hMul, hStar, _hLetter, _hV_iso, _hV_range, _hEmbed, hNondeg⟩ :=
    exists_cyclic_sector_decomp_after_blocking_with_letter_and_isometry A hTP
      hIrrAdj hγ_prim hperiph
  exact ⟨m, hne, NeZero.pos m, dim, blocks, P, φ, hTP_blocks, hSame, hPproj, hPsum, hcyclic,
    hComm, hTrace, hIntertwine, hMul, hStar, hNondeg⟩

/-- **Period removal with primitive, irreducible sectors.**

For an irreducible TP tensor `A`, after blocking by the least common
multiple of its periods the blocked tensor is a unit-weight sum of
primitive, tensor-irreducible, trace-preserving sector blocks with
positive bond dimensions.

This encodes the unconditional sector-orbit lift into the single
result used by the common-blocking construction.  It is
the period-removal step of arXiv:1606.00608, §2.3, strengthened with
primitivity and irreducibility of the sector blocks. -/
theorem exists_primitive_irreducible_cyclic_sector_decomp_of_TP_of_isIrreducibleFamily
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : Kraus.IsIrreducibleFamily A) :
    ∃ (m : ℕ) (_ : 0 < m)
      (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))),
      (∀ k, ∑ i : (Fin m → α), (blocks k i)ᴴ * blocks k i = 1) ∧
      SameMPV (Kraus.block A m)
        (toTensorFromBlocks (α := (Fin m → α)) (μ := fun _ : Fin m => (1 : ℂ)) blocks) ∧
      (∀ k, _root_.IsPrimitive
        (Kraus.mapLM (ι := (Fin m → α)) (n := Fin (dim k)) (blocks k))) ∧
      (∀ k, Kraus.IsIrreducibleFamily (blocks k)) ∧
      (∀ k, 0 < dim k) := by
  have hIrrAdj := Kraus.isIrreducibleMap_mapLM_conjTranspose A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr)
  obtain ⟨m, hne, γ, hγ_prim, hperiph_range⟩ :=
    exists_period_of_TP_of_irreducible A hTP hIrrAdj
  obtain ⟨dim, blocks, P, φ, _V, hTP_blocks, hSame, hPproj, hPsum, hcyclic, _hComm,
      _hTrace, hIntertwine, hMul, hStar, _hLetter, _hV_iso, _hV_range, _hEmbed, hNondeg⟩ :=
    exists_cyclic_sector_decomp_after_blocking_with_letter_and_isometry A hTP
      hIrrAdj hγ_prim hperiph_range
  have hPrimIrr : ∀ u : Fin m,
      _root_.IsPrimitive (Kraus.mapLM (blocks u)) ∧
        Kraus.IsIrreducibleFamily (blocks u) :=
    primitive_and_irreducible_sectorBlocks_of_cyclic_decomp_after_blocking
      A hTP hIrr hγ_prim hperiph_range blocks P φ hPproj hPsum hcyclic hIntertwine hMul hStar
      hNondeg
  refine ⟨m, NeZero.pos m, dim, blocks, hTP_blocks, hSame, ?_, ?_, ?_⟩
  · intro k
    exact (hPrimIrr k).1
  · intro k
    exact (hPrimIrr k).2
  · intro k
    exact Nat.pos_of_ne_zero (hNondeg k)

end SectorOrbitLift

end MPSTensor

end CyclicSectorDecomposition
