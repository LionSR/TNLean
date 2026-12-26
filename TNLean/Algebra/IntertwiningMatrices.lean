/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.Character.Projector
public import QICLean.Representation.Matrix.Intertwining
import Mathlib.RepresentationTheory.Maschke

/-!
# Matrices that intertwine representations of a finite group

Let `A`, `B` be matrix representations of a finite group `G`.

* `Matrix.twirl`: the average `|G|⁻¹ ∑_g A(g) M B(g)⁻¹`, which projects the rectangular matrices
  onto the intertwining matrices.
* `Matrix.eq_of_trace_mul_eq_of_mem_intertwiningMatrices`: the trace pairing of the intertwining
  matrices in the two directions is nondegenerate.
* `Matrix.mem_span_range_of_commute_intertwiningMatrices`: a matrix that commutes with the commutant
  of `A` is a linear combination of the matrices `A(g)`.
* `Matrix.one_mem_span_intertwiningMatrices_mul`: if every irreducible representation in `A` occurs
  in `B`, then the identity is a sum of products `S M` with `S` intertwining.

These are the facts on group representations used for chains with a different representation on each
bond in Schuch, Cirac and Pérez-García, arXiv:1001.3807, Section 4.
-/

@[expose] public section

open Representation

namespace Matrix

variable {G : Type*} [Group G] {l m n : Type*} [Fintype l] [DecidableEq l] [Fintype m]
  [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A product of intertwining matrices is intertwining. -/
theorem mul_mem_intertwiningMatrices {A : G →* Matrix l l ℂ} {B : G →* Matrix m m ℂ}
    {C : G →* Matrix n n ℂ} {M : Matrix l m ℂ} {N : Matrix m n ℂ}
    (hM : M ∈ intertwiningMatrices A B) (hN : N ∈ intertwiningMatrices B C) :
    M * N ∈ intertwiningMatrices A C := fun g ↦ by
  rw [← Matrix.mul_assoc, hM g, Matrix.mul_assoc, hN g, Matrix.mul_assoc]

theorem one_mem_intertwiningMatrices (A : G →* Matrix m m ℂ) :
    (1 : Matrix m m ℂ) ∈ intertwiningMatrices A A := fun g ↦ by
  rw [Matrix.mul_one, Matrix.one_mul]

section Twirl

variable [Fintype G] (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ)

/-- The average `|G|⁻¹ ∑_g A(g) M B(g)⁻¹` of a rectangular matrix. Source: arXiv:1001.3807,
the projector onto the invariant matrices, `Papers/1001.3807/paper_v3.tex`, lines 923–937. -/
noncomputable def twirl (M : Matrix m n ℂ) : Matrix m n ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, A g * M * B g⁻¹

theorem twirl_mem (M : Matrix m n ℂ) : twirl A B M ∈ intertwiningMatrices A B := by
  intro h
  rw [twirl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
  change _ = A (h * g) * M * B (h * g)⁻¹ * B h
  rw [map_mul, Matrix.mul_assoc _ (B _), ← map_mul B, _root_.mul_inv_rev,
    inv_mul_cancel_right]
  simp only [Matrix.mul_assoc]

variable {A B}

/-- Intertwining factors on the left can be taken out of the average. -/
theorem twirl_mul {C : G →* Matrix l l ℂ} {S : Matrix l m ℂ} (hS : S ∈ intertwiningMatrices C A)
    (M : Matrix m n ℂ) : twirl C B (S * M) = S * twirl A B M := by
  rw [twirl, twirl, Matrix.mul_smul, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, hS _]

theorem twirl_one : twirl A A 1 = 1 := by
  have h (g : G) : A g * A g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp [twirl, h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

theorem twirl_eq_self {M : Matrix m n ℂ} (hM : M ∈ intertwiningMatrices A B) :
    twirl A B M = M := by
  rw [← Matrix.mul_one M, twirl_mul hM, twirl_one]

/-- The average of a matrix has the same trace pairings with intertwining matrices. -/
theorem trace_twirl_mul {N : Matrix n m ℂ} (hN : N ∈ intertwiningMatrices B A)
    (M : Matrix m n ℂ) : (twirl A B M * N).trace = (M * N).trace := by
  have h (g : G) : (A g * M * B g⁻¹ * N).trace = (M * N).trace := by
    rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  rw [twirl, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  simp [h]

end Twirl

section Finite

variable [Finite G] {A : G →* Matrix m m ℂ} {B : G →* Matrix n n ℂ}

/-- The trace pairing between the intertwining matrices in the two directions is nondegenerate. -/
theorem eq_of_trace_mul_eq_of_mem_intertwiningMatrices {M M' : Matrix m n ℂ}
    (hM : M ∈ intertwiningMatrices A B) (hM' : M' ∈ intertwiningMatrices A B)
    (h : ∀ N ∈ intertwiningMatrices B A, (M * N).trace = (M' * N).trace) : M = M' := by
  have := Fintype.ofFinite G
  refine Matrix.ext_iff_trace_mul_right.mpr fun N ↦ ?_
  have key {K : Matrix m n ℂ} (hK : K ∈ intertwiningMatrices A B) :
      (K * twirl B A N).trace = (K * N).trace := by
    rw [Matrix.trace_mul_comm, trace_twirl_mul hK, Matrix.trace_mul_comm]
  rw [← key hM, ← key hM', h _ (twirl_mem B A N)]

/-- **The double commutant of a representation.** A matrix that commutes with every matrix in the
commutant of `A` is a linear combination of the matrices `A(g)`. -/
theorem mem_span_range_of_commute_intertwiningMatrices {T : Matrix m m ℂ}
    (hT : ∀ M ∈ intertwiningMatrices A A, T * M = M * T) :
    T ∈ Submodule.span ℂ (Set.range A) := by
  classical
  let ρ := mulVecRepresentation A
  let e := ρ.asModuleEquiv
  -- An endomorphism of the module over the group algebra is a matrix in the commutant.
  have hφ (φ : Module.End (MonoidAlgebra ℂ G) ρ.asModule) :
      ∃ M ∈ intertwiningMatrices A A, ∀ v, e (φ v) = M *ᵥ e v := by
    let φ' : Module.End ℂ (m → ℂ) :=
      { toFun := fun v ↦ e (φ (e.symm v))
        map_add' := fun v w ↦ by simp
        map_smul' := fun c v ↦ by
          rw [asModuleEquiv_symm_map_smul, map_smul, asModuleEquiv_map_smul, AlgHom.commutes]
          rfl }
    refine ⟨LinearMap.toMatrix' φ', fun g ↦ Matrix.toLin'.injective ?_, fun v ↦ ?_⟩
    · refine LinearMap.ext fun v ↦ ?_
      change (A g * LinearMap.toMatrix' φ') *ᵥ v = (LinearMap.toMatrix' φ' * A g) *ᵥ v
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      change ρ g (e (φ (e.symm v))) = e (φ (e.symm (ρ g v)))
      rw [asModuleEquiv_symm_map_rho, map_smul, asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
        asAlgebraHom_single_one]
    · rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (fun v ↦ e (φ v)) (e.symm_apply_apply v).symm
  let f : Module.End (Module.End (MonoidAlgebra ℂ G) ρ.asModule) ρ.asModule :=
    { toFun := fun v ↦ e.symm (T *ᵥ e v)
      map_add' := fun v w ↦ by rw [map_add, Matrix.mulVec_add, map_add]
      map_smul' := fun φ v ↦ by
        obtain ⟨M, hM, h⟩ := hφ φ
        apply e.injective
        rw [e.apply_symm_apply, Module.End.smul_def, h, Matrix.mulVec_mulVec, hT M hM,
          ← Matrix.mulVec_mulVec]
        exact ((h _).trans (congrArg (M *ᵥ ·) (e.apply_symm_apply _))).symm }
  obtain ⟨r, hr⟩ := jacobson_density f (Finset.univ.image fun i : m ↦ e.symm (Pi.single i 1))
  have hT' : Matrix.toLin' T = ρ.asAlgebraHom r := LinearMap.pi_ext' fun i ↦ by
    ext1
    have h := congrArg e (hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [asModuleEquiv_map_smul] at h
    exact (e.apply_symm_apply _).symm.trans h
  have hmem : ρ.asAlgebraHom r ∈ Submodule.span ℂ (Set.range ρ) := by
    rw [asAlgebraHom_def, MonoidAlgebra.lift_apply]
    exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  rw [← hT'] at hmem
  refine Submodule.span_induction (p := fun K _ ↦ LinearMap.toMatrix' K ∈ _) ?_ ?_ ?_ ?_ hmem
    |> cast (congrArg (· ∈ _) (Matrix.toMatrix'_mulVecLin T))
  · rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨g, (Matrix.toMatrix'_mulVecLin (A g)).symm⟩
  · rw [map_zero]
    exact zero_mem _
  · intro K K' _ _ h h'
    rw [map_add]
    exact add_mem h h'
  · intro c K _ h
    rw [map_smul]
    exact Submodule.smul_mem _ c h

/-- If every irreducible representation in `A` also occurs in `B`, then the identity is a sum of
products `S M` with `S` intertwining `B` and `A`. -/
theorem one_mem_span_intertwiningMatrices_mul
    (h : irreducibleCharacters (mulVecRepresentation A) ⊆
      irreducibleCharacters (mulVecRepresentation B)) :
    (1 : Matrix m m ℂ) ∈
      Submodule.span ℂ {K | ∃ S ∈ intertwiningMatrices A B, ∃ M : Matrix n m ℂ, K = S * M} := by
  classical
  have := Fintype.ofFinite G
  set J := Submodule.span ℂ {K | ∃ S ∈ intertwiningMatrices A B, ∃ M : Matrix n m ℂ, K = S * M}
  let K : Submodule ℂ (m → ℂ) := ⨅ w : m → ℂ, J.comap ((vecMulVecBilin ℂ ℂ).flip w)
  have hK (v) : v ∈ K ↔ ∀ w : m → ℂ, vecMulVec v w ∈ J := by simp [K, vecMulVecBilin]
  suffices htop : K = ⊤ by
    have h1 : (1 : Matrix m m ℂ) = ∑ i, vecMulVec (Pi.single i 1) (Pi.single i 1) := by
      simp_rw [← Matrix.single_eq_single_vecMulVec_single]
      exact Matrix.sum_single_one.symm
    rw [h1]
    exact Submodule.sum_mem _ fun i _ ↦ (hK _).mp (htop ▸ Submodule.mem_top) _
  obtain ⟨s, hsA, hs⟩ := exists_isInternal_isAtom (mulVecRepresentation A)
  rw [eq_top_iff, ← hs.submodule_iSup_eq_top, iSup_le_iff]
  intro S v hv
  have hS := Subrepresentation.isIrreducible_toRepresentation_of_isAtom (hsA S.val S.property)
  obtain ⟨S', hS', hχ⟩ := h ⟨S.val, hS, rfl⟩
  obtain ⟨φ⟩ := (nonempty_equiv_iff_character_eq _ _).mpr hχ
  -- Extend `S' ≃ S` linearly to the whole space and average.
  obtain ⟨p, hp⟩ := S'.toSubmodule.exists_isCompl
  let q := S.val.toSubmodule.subtype ∘ₗ φ.toLinearMap ∘ₗ S'.toSubmodule.projectionOnto p hp
  let Q : Matrix m n ℂ := LinearMap.toMatrix' q
  let v' : S'.toSubmodule := φ.symm ⟨v, hv⟩
  have hφv (g : G) : φ (S'.toRepresentation g v') = S.val.toRepresentation g ⟨v, hv⟩ :=
    (IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v').trans
      (congrArg _ (φ.toLinearEquiv.apply_symm_apply _))
  have hterm (g : G) : (A g * Q * B g⁻¹) *ᵥ v'.val = v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h1 : q (B g⁻¹ *ᵥ v'.val) = A g⁻¹ *ᵥ v := by
      change (φ (S'.toSubmodule.projectionOnto p hp (S'.toRepresentation g⁻¹ v').val)).val = _
      rw [Submodule.projectionOnto_apply_left, hφv]
      rfl
    rw [h1, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  have hv' : v = twirl A B Q *ᵥ v'.val := by
    rw [twirl, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp [hterm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  refine (hK v).mpr fun w ↦ Submodule.subset_span
    ⟨_, twirl_mem A B Q, vecMulVec v'.val w, ?_⟩
  rw [Matrix.mul_vecMulVec, ← hv']

end Finite

end Matrix
