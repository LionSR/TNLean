/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Physical.Blocking
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceGram
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundary

/-!
# Hilbert-space spectator boundary maps

This file realizes the spectator-indexed boundary maps in finite-dimensional
unweighted Frobenius/Euclidean coordinates. It records their physical ranges,
the exact virtual factorizations of the ordinary MPS boundary map, injectivity,
and the maps acting on every spectator fiber separately.

## Main definitions

* `tailBoundaryMapES` and `leftBoundaryMapES` are the Euclidean spectator maps.
* `tailVirtualMapES` and `leftVirtualMapES` are their virtual common-factorization maps.
* `boundaryFiberwiseMap` applies a virtual endomorphism independently on every fiber.
* `physicalReassocES` identifies the two parenthesizations of a three-block physical chain.
* `reassocTailBoundaryMapES` places a whole-increment tail map in the left-associated ambient
  chain.

## Main results

* `range_tailBoundaryMapES` and `range_leftBoundaryMapES_one` identify the physical ranges.
* `physicalReassocES_comp_groundSpaceMapES` and
  `reassocTailBoundaryMapES_comp_tailVirtualMapES` give the reassociated full-map and tail-map
  factorizations.
* `norm_boundaryFiberwiseMap_le` bounds a fiberwise map uniformly in its spectator type.

## Three-interval coordinates for boundary maps

The left and right boundary maps for overlapping intervals are evaluated in
one physical configuration space. These coordinates are used in FNW Lemma 6.2
and Nachtergaele, arXiv:cond-mat/9410110, Lemma `commutation`.
-/

@[expose] public section

section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

open scoped Matrix.Norms.Frobenius

/-- Flattened Euclidean coordinates for a finite family of virtual matrices. -/
abbrev BoundaryFamilySpace (S : Type*) [Fintype S] :=
  EuclideanSpace ℂ (S × (Fin D × Fin D))

/-- The canonical linear equivalence between flattened Euclidean coordinates and a
finite family of matrices with the unweighted Frobenius coordinates. -/
noncomputable def boundaryFamilyEquiv (S : Type*) [Fintype S] :
    BoundaryFamilySpace (D := D) S ≃ₗ[ℂ] (S → Matrix (Fin D) (Fin D) ℂ) where
  toFun x s := (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm
    (WithLp.toLp 2 fun p => x (s, p))
  invFun Y := WithLp.toLp 2 fun sp =>
    Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) (Y sp.1) sp.2
  map_add' x y := by
    ext s a b
    simp
  map_smul' c x := by
    ext s a b
    simp
  left_inv x := by
    apply PiLp.ext
    rintro ⟨s, p⟩
    simp
  right_inv Y := by
    ext s a b
    simp

/-- Evaluation of `boundaryFamilyEquiv` at one family index. -/
@[simp]
theorem boundaryFamilyEquiv_apply_apply (S : Type*) [Fintype S]
    (x : BoundaryFamilySpace (D := D) S) (s : S) :
    boundaryFamilyEquiv (D := D) S x s =
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm
        (WithLp.toLp 2 fun p => x (s, p)) := rfl

/-- The tail spectator boundary map as a continuous map between Euclidean Hilbert spaces. -/
noncomputable def tailBoundaryMapES (A : MPTensor α (Fin D)) (K L : ℕ) :
    BoundaryFamilySpace (D := D) (Fin K → α) →L[ℂ] EuclideanSpace ℂ (Fin (K + L) → α) :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm.toLinearMap.comp
      ((tailBoundaryMap A K L).comp (boundaryFamilyEquiv (D := D) (Fin K → α)).toLinearMap)

/-- The left spectator boundary map as a continuous map between Euclidean Hilbert spaces. -/
noncomputable def leftBoundaryMapES (A : MPTensor α (Fin D)) (K L : ℕ) :
    BoundaryFamilySpace (D := D) (Fin L → α) →L[ℂ] EuclideanSpace ℂ (Fin (K + L) → α) :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm.toLinearMap.comp
      ((leftBoundaryMap A K L).comp (boundaryFamilyEquiv (D := D) (Fin L → α)).toLinearMap)

omit [DecidableEq α] in
/-- Evaluation of the Euclidean tail boundary map in the underlying site-space coordinates. -/
@[simp]
theorem tailBoundaryMapES_apply (A : MPTensor α (Fin D)) (K L : ℕ)
    (x : BoundaryFamilySpace (D := D) (Fin K → α)) :
    tailBoundaryMapES A K L x =
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm
        (tailBoundaryMap A K L (boundaryFamilyEquiv (D := D) (Fin K → α) x)) := rfl

omit [DecidableEq α] in
/-- Evaluation of the Euclidean left boundary map in the underlying site-space coordinates. -/
@[simp]
theorem leftBoundaryMapES_apply (A : MPTensor α (Fin D)) (K L : ℕ)
    (x : BoundaryFamilySpace (D := D) (Fin L → α)) :
    leftBoundaryMapES A K L x =
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm
        (leftBoundaryMap A K L (boundaryFamilyEquiv (D := D) (Fin L → α) x)) := rfl

omit [DecidableEq α] in
/-- The Hilbert-space tail boundary map has exactly the open-chain tail ground space as range. -/
theorem range_tailBoundaryMapES (A : MPTensor α (Fin D)) (K L : ℕ) :
    (tailBoundaryMapES A K L).range = openChainTailGroundSpaceES A K L := by
  classical
  rw [← tailBoundaryMap_range_map_symm_eq_openChainTailGroundSpaceES A K L]
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨tailBoundaryMap A K L (boundaryFamilyEquiv (D := D) (Fin K → α) x),
      ⟨boundaryFamilyEquiv (D := D) (Fin K → α) x, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨Y, rfl⟩, rfl⟩
    exact ⟨(boundaryFamilyEquiv (D := D) (Fin K → α)).symm Y, by simp⟩

omit [DecidableEq α] in
/-- At suffix length one, the Hilbert-space left boundary map has exactly the
open-chain left ground space as range. -/
theorem range_leftBoundaryMapES_one (A : MPTensor α (Fin D)) (K : ℕ) :
    (leftBoundaryMapES A K 1).range = openChainLeftGroundSpaceES A K := by
  classical
  rw [← leftBoundaryMap_range_map_symm_eq_openChainLeftGroundSpaceES A K]
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨leftBoundaryMap A K 1 (boundaryFamilyEquiv (D := D) (Fin 1 → α) x),
      ⟨boundaryFamilyEquiv (D := D) (Fin 1 → α) x, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨Y, rfl⟩, rfl⟩
    exact ⟨(boundaryFamilyEquiv (D := D) (Fin 1 → α)).symm Y, by simp⟩

/-! ### Virtual factorizations -/

/-- The virtual tail family before flattening, with fibers \(X A^u\). -/
noncomputable def tailVirtualFamilyMap (A : MPTensor α (Fin D)) (K : ℕ) :
    EuclideanSpace ℂ (Fin D × Fin D) →ₗ[ℂ]
      ((Fin K → α) → Matrix (Fin D) (Fin D) ℂ) where
  toFun x u := (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm x *
    Kraus.evalWord A (List.ofFn u)
  map_add' x y := by
    funext u
    simp [Matrix.add_mul]
  map_smul' c x := by
    funext u
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, Matrix.smul_mul]

/-- The virtual tail map with fibers \(X A^u\). -/
noncomputable def tailVirtualMapES (A : MPTensor α (Fin D)) (K : ℕ) :
    EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      BoundaryFamilySpace (D := D) (Fin K → α) :=
  LinearMap.toContinuousLinearMap <|
    (boundaryFamilyEquiv (D := D) (Fin K → α)).symm.toLinearMap.comp
      (tailVirtualFamilyMap A K)

/-- The virtual left family before flattening, with fibers \(A^\tau X\). -/
noncomputable def leftVirtualFamilyMap (A : MPTensor α (Fin D)) (L : ℕ) :
    EuclideanSpace ℂ (Fin D × Fin D) →ₗ[ℂ]
      ((Fin L → α) → Matrix (Fin D) (Fin D) ℂ) where
  toFun x τ := Kraus.evalWord A (List.ofFn τ) *
    (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm x
  map_add' x y := by
    funext τ
    simp [Matrix.mul_add]
  map_smul' c x := by
    funext τ
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, Matrix.mul_smul]

/-- The virtual left map with fibers \(A^\tau X\). -/
noncomputable def leftVirtualMapES (A : MPTensor α (Fin D)) (L : ℕ) :
    EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      BoundaryFamilySpace (D := D) (Fin L → α) :=
  LinearMap.toContinuousLinearMap <|
    (boundaryFamilyEquiv (D := D) (Fin L → α)).symm.toLinearMap.comp
      (leftVirtualFamilyMap A L)

omit [DecidableEq α] in
/-- A tail virtual vector has fiber \(X A^u\) at the prefix \(u\). -/
@[simp]
theorem boundaryFamilyEquiv_tailVirtualMapES_apply
    (A : MPTensor α (Fin D)) (K : ℕ) (x : EuclideanSpace ℂ (Fin D × Fin D))
    (u : (Fin K → α)) :
    boundaryFamilyEquiv (D := D) (Fin K → α) (tailVirtualMapES A K x) u =
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm x *
        Kraus.evalWord A (List.ofFn u) := by
  change boundaryFamilyEquiv (D := D) (Fin K → α)
    ((boundaryFamilyEquiv (D := D) (Fin K → α)).symm (tailVirtualFamilyMap A K x)) u = _
  rw [(boundaryFamilyEquiv (D := D) (Fin K → α)).apply_symm_apply]
  rfl

omit [DecidableEq α] in
/-- A left virtual vector has fiber \(A^\tau X\) at the suffix \(\tau\). -/
@[simp]
theorem boundaryFamilyEquiv_leftVirtualMapES_apply
    (A : MPTensor α (Fin D)) (L : ℕ) (x : EuclideanSpace ℂ (Fin D × Fin D))
    (τ : (Fin L → α)) :
    boundaryFamilyEquiv (D := D) (Fin L → α) (leftVirtualMapES A L x) τ =
      Kraus.evalWord A (List.ofFn τ) *
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm x := by
  change boundaryFamilyEquiv (D := D) (Fin L → α)
    ((boundaryFamilyEquiv (D := D) (Fin L → α)).symm (leftVirtualFamilyMap A L x)) τ = _
  rw [(boundaryFamilyEquiv (D := D) (Fin L → α)).apply_symm_apply]
  rfl

omit [DecidableEq α] in
/-- The ordinary Euclidean boundary map factors through the tail spectator map. -/
theorem tailBoundaryMapES_comp_tailVirtualMapES
    (A : MPTensor α (Fin D)) (K L : ℕ) :
    (tailBoundaryMapES A K L).comp (tailVirtualMapES A K) =
      groundSpaceMapES A (K + L) := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨X, rfl⟩ :=
    (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).surjective x
  change (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm
      (tailBoundaryMap A K L
        (boundaryFamilyEquiv (D := D) (Fin K → α)
          (tailVirtualMapES A K
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X)))) =
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm
      (groundSpaceMap A (K + L) X)
  refine congrArg (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm ?_
  have hfamily :
      boundaryFamilyEquiv (D := D) (Fin K → α)
          (tailVirtualMapES A K
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X)) =
        fun u => X * Kraus.evalWord A (List.ofFn u) := by
    funext u
    rw [boundaryFamilyEquiv_tailVirtualMapES_apply,
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm_apply_apply]
  rw [hfamily, tailBoundaryMap_factorization]

omit [DecidableEq α] in
/-- The ordinary Euclidean boundary map factors through the left spectator map. -/
theorem leftBoundaryMapES_comp_leftVirtualMapES
    (A : MPTensor α (Fin D)) (K L : ℕ) :
    (leftBoundaryMapES A K L).comp (leftVirtualMapES A L) =
      groundSpaceMapES A (K + L) := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨X, rfl⟩ :=
    (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).surjective x
  change (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm
      (leftBoundaryMap A K L
        (boundaryFamilyEquiv (D := D) (Fin L → α)
          (leftVirtualMapES A L
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X)))) =
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm
      (groundSpaceMap A (K + L) X)
  refine congrArg (WithLp.linearEquiv 2 ℂ (NSiteSpace α (K + L))).symm ?_
  have hfamily :
      boundaryFamilyEquiv (D := D) (Fin L → α)
          (leftVirtualMapES A L
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X)) =
        fun τ => Kraus.evalWord A (List.ofFn τ) * X := by
    funext τ
    rw [boundaryFamilyEquiv_leftVirtualMapES_apply,
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm_apply_apply]
  rw [hfamily, leftBoundaryMap_factorization]

/-! ### C3 overlapping-window projector identity -/

/-- Reassociate the physical configuration coordinates from \(K+(L+Q)\) sites to
\((K+L)+Q\) sites. -/
noncomputable def physicalReassocES (K L Q : ℕ) :
    EuclideanSpace ℂ (Fin (K + (L + Q)) → α) ≃L[ℂ]
      EuclideanSpace ℂ (Fin (K + L + Q) → α) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (finCongr (Nat.add_assoc K L Q).symm)
      (Equiv.refl α))).toContinuousLinearEquiv

omit [DecidableEq α] in
/-- Reassociation is the identity when the suffix increment has length one. -/
theorem physicalReassocES_one (K L : ℕ) :
    physicalReassocES (α := α) K L 1 = 1 := by
  have hfin : finCongr (Nat.add_assoc K L 1).symm = Equiv.refl (Fin (K + L + 1)) := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    exact finCongr_apply_coe _ _
  have harrow :
      Equiv.arrowCongr (finCongr (Nat.add_assoc K L 1).symm) (Equiv.refl α) =
        Equiv.refl (Fin (K + L + 1) → α) := by
    rw [hfin]
    rfl
  apply ContinuousLinearEquiv.coe_injective
  apply ContinuousLinearMap.ext
  intro v
  change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.arrowCongr (finCongr (Nat.add_assoc K L 1).symm)
        (Equiv.refl α)) v = v
  rw [harrow]
  rfl

omit [DecidableEq α] in
/-- Reassociation sends the length-\(K+(L+Q)\) ground-space map to the
length-\((K+L)+Q\) ground-space map in the common physical coordinates. -/
theorem physicalReassocES_comp_groundSpaceMapES
    (A : MPTensor α (Fin D)) (K L Q : ℕ) :
    (physicalReassocES K L Q).toContinuousLinearMap.comp
        (groundSpaceMapES A (K + (L + Q))) =
      groundSpaceMapES A (K + L + Q) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro σ
  have hword :
      List.ofFn (((finCongr (Nat.add_assoc K L Q)).arrowCongr
        (Equiv.refl α)) σ) = List.ofFn σ := by
    convert (List.ofFn_congr (m := K + L + Q) (n := K + (L + Q))
      (Nat.add_assoc K L Q) σ).symm using 1
    ext i
    rfl
  simp only [physicalReassocES, groundSpaceMapES, LinearIsometryEquiv.toLinearEquiv_symm,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_symm_toLinearEquiv, Function.comp_def,
    Function.comp_apply, WithLp.linearEquiv_symm_apply, AddEquiv.toEquiv_eq_coe,
    Equiv.invFun_as_coe, AddEquiv.coe_toEquiv_symm, WithLp.addEquiv_symm_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.arrowCongr_symm,
    finCongr_symm, Equiv.refl_symm, groundSpaceMap_apply,
    hword]

/-- The tail window of length \(L+Q\), reassociated into the
\((K+L)+Q\)-site ambient Euclidean space. -/
noncomputable def reassocTailBoundaryMapES (A : MPTensor α (Fin D)) (K L Q : ℕ) :
    BoundaryFamilySpace (D := D) (Fin K → α) →L[ℂ]
      EuclideanSpace ℂ (Fin (K + L + Q) → α) :=
  (physicalReassocES K L Q).toContinuousLinearMap.comp
    (tailBoundaryMapES A K (L + Q))

omit [DecidableEq α] in
/-- A one-site suffix increment needs no physical-coordinate reassociation. -/
theorem reassocTailBoundaryMapES_one (A : MPTensor α (Fin D)) (K L : ℕ) :
    reassocTailBoundaryMapES A K L 1 = tailBoundaryMapES A K (L + 1) := by
  classical
  rw [reassocTailBoundaryMapES, physicalReassocES_one]
  rfl

omit [DecidableEq α] in
/-- The reassociated tail map has the same whole-window factorization as the
left window with \(Q\) spectator sites. -/
theorem reassocTailBoundaryMapES_comp_tailVirtualMapES
    (A : MPTensor α (Fin D)) (K L Q : ℕ) :
    (reassocTailBoundaryMapES A K L Q).comp (tailVirtualMapES A K) =
      groundSpaceMapES A (K + L + Q) := by
  classical
  rw [reassocTailBoundaryMapES, ContinuousLinearMap.comp_assoc,
    tailBoundaryMapES_comp_tailVirtualMapES,
    physicalReassocES_comp_groundSpaceMapES]

/-! ### Fiberwise Gram identities -/

/-- The Euclidean virtual-matrix fiber at a spectator configuration. -/
noncomputable def boundaryFamilyFiber {S : Type*} [Fintype S]
    (x : BoundaryFamilySpace (D := D) S) (s : S) :
    EuclideanSpace ℂ (Fin D × Fin D) :=
  WithLp.toLp 2 fun p => x (s, p)

/-- A flattened family fiber is the Frobenius coordinate vector of the
corresponding matrix in `boundaryFamilyEquiv`. -/
theorem boundaryFamilyFiber_eq_frobeniusEquivEuclidean
    {S : Type*} [Fintype S]
    (x : BoundaryFamilySpace (D := D) S) (s : S) :
    boundaryFamilyFiber (D := D) x s =
      Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
        (boundaryFamilyEquiv (D := D) S x s) := by
  rw [boundaryFamilyEquiv_apply_apply,
    (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).apply_symm_apply]
  rfl

/-- Apply an endomorphism independently to every virtual-matrix fiber. -/
noncomputable def boundaryFiberwiseMap (S : Type*) [Fintype S]
    (G : EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      EuclideanSpace ℂ (Fin D × Fin D)) :
    BoundaryFamilySpace (D := D) S →L[ℂ] BoundaryFamilySpace (D := D) S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun sp => G (boundaryFamilyFiber (D := D) x sp.1) sp.2
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ⟨s, p⟩
        change (G (boundaryFamilyFiber (D := D) (x + y) s)) p = _
        rw [show boundaryFamilyFiber (D := D) (x + y) s =
            boundaryFamilyFiber (D := D) x s + boundaryFamilyFiber (D := D) y s by
          apply PiLp.ext
          intro q
          rfl, map_add]
        rfl
      map_smul' := by
        intro c x
        apply PiLp.ext
        rintro ⟨s, p⟩
        change (G (boundaryFamilyFiber (D := D) (c • x) s)) p = _
        rw [show boundaryFamilyFiber (D := D) (c • x) s =
            c • boundaryFamilyFiber (D := D) x s by
          apply PiLp.ext
          intro q
          rfl, map_smul]
        rfl }

/-- Evaluation of a fiberwise map at one family and matrix index. -/
@[simp]
theorem boundaryFiberwiseMap_apply_apply (S : Type*) [Fintype S]
    (G : EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      EuclideanSpace ℂ (Fin D × Fin D))
    (x : BoundaryFamilySpace (D := D) S) (s : S) (p : Fin D × Fin D) :
    boundaryFiberwiseMap (D := D) S G x (s, p) =
      G (boundaryFamilyFiber (D := D) x s) p := rfl

/-- The fiber of a fiberwise map is the original fiber acted on by the
virtual endomorphism. -/
@[simp]
theorem boundaryFamilyFiber_boundaryFiberwiseMap
    (S : Type*) [Fintype S]
    (G : EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      EuclideanSpace ℂ (Fin D × Fin D))
    (x : BoundaryFamilySpace (D := D) S) (s : S) :
    boundaryFamilyFiber (D := D) (boundaryFiberwiseMap (D := D) S G x) s =
      G (boundaryFamilyFiber (D := D) x s) := by
  apply PiLp.ext
  intro p
  rfl

/-- In matrix coordinates, a fiberwise map acts on the Frobenius coordinate
vector of each matrix fiber. -/
@[simp]
theorem boundaryFamilyEquiv_boundaryFiberwiseMap_apply
    (S : Type*) [Fintype S]
    (G : EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      EuclideanSpace ℂ (Fin D × Fin D))
    (x : BoundaryFamilySpace (D := D) S) (s : S) :
    boundaryFamilyEquiv (D := D) S
        (boundaryFiberwiseMap (D := D) S G x) s =
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm
        (G (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
          (boundaryFamilyEquiv (D := D) S x s))) := by
  apply (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).injective
  rw [(Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).apply_symm_apply,
    ← boundaryFamilyFiber_eq_frobeniusEquivEuclidean,
    boundaryFamilyFiber_boundaryFiberwiseMap,
    boundaryFamilyFiber_eq_frobeniusEquivEuclidean]

/-- Fiberwise maps preserve composition. -/
theorem boundaryFiberwiseMap_comp (S : Type*) [Fintype S]
    (G H : EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      EuclideanSpace ℂ (Fin D × Fin D)) :
    (boundaryFiberwiseMap (D := D) S G).comp (boundaryFiberwiseMap (D := D) S H) =
      boundaryFiberwiseMap (D := D) S (G.comp H) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨s, p⟩
  rfl

/-- The fiberwise identity is the identity on the flattened family space. -/
theorem boundaryFiberwiseMap_id (S : Type*) [Fintype S] :
    boundaryFiberwiseMap (D := D) S (ContinuousLinearMap.id ℂ _) =
      ContinuousLinearMap.id ℂ (BoundaryFamilySpace (D := D) S) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨s, p⟩
  rfl

/-- Fiberwise lifting preserves subtraction. -/
theorem boundaryFiberwiseMap_sub (S : Type*) [Fintype S]
    (G H : EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      EuclideanSpace ℂ (Fin D × Fin D)) :
    boundaryFiberwiseMap (D := D) S (G - H) =
      boundaryFiberwiseMap (D := D) S G - boundaryFiberwiseMap (D := D) S H := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- Inner products against a fiberwise map split exactly as a finite direct sum. -/
theorem inner_boundaryFiberwiseMap (S : Type*) [Fintype S]
    (G : EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      EuclideanSpace ℂ (Fin D × Fin D))
    (x y : BoundaryFamilySpace (D := D) S) :
    inner ℂ y (boundaryFiberwiseMap (D := D) S G x) =
      ∑ s : S, inner ℂ (boundaryFamilyFiber (D := D) y s)
        (G (boundaryFamilyFiber (D := D) x s)) := by
  rw [PiLp.inner_apply]
  simp only [boundaryFiberwiseMap_apply_apply, Fintype.sum_prod_type,
    boundaryFamilyFiber, PiLp.inner_apply]

/-- Applying the same operator independently on each boundary fiber does not
increase its operator norm. This estimate is uniform in the finite spectator
type and remains valid when that type is empty. -/
theorem norm_boundaryFiberwiseMap_le (S : Type*) [Fintype S]
    (G : EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ]
      EuclideanSpace ℂ (Fin D × Fin D)) :
    ‖boundaryFiberwiseMap (D := D) S G‖ ≤ ‖G‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg G) (norm_nonneg x)),
    mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    ∑ sp : S × (Fin D × Fin D),
        ‖boundaryFiberwiseMap (D := D) S G x sp‖ ^ 2 =
        ∑ s, ∑ p, ‖G (boundaryFamilyFiber (D := D) x s) p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ s, ‖G (boundaryFamilyFiber (D := D) x s)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [EuclideanSpace.norm_sq_eq]
    _ ≤ ∑ s, (‖G‖ * ‖boundaryFamilyFiber (D := D) x s‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg G) (norm_nonneg _))).mpr (G.le_opNorm _)
    _ = ‖G‖ ^ 2 * ∑ sp : S × (Fin D × Fin D), ‖x sp‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [boundaryFamilyFiber, Finset.mul_sum]

end MPSTensor

end

section

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] in
/-- Fixing the prefix of the reassociated tail boundary map leaves the
ordinary boundary vector on the middle and right intervals. -/
theorem reassocTailBoundaryMapES_apply_threeBlock
    (A : MPTensor α (Fin D)) (r m ℓ : ℕ)
    (y : BoundaryFamilySpace (D := D) (Fin r → α))
    (μr : (Fin r → α)) (μm : (Fin m → α)) (μℓ : (Fin ℓ → α)) :
    reassocTailBoundaryMapES A r m ℓ y
        (Fin.append (Fin.append μr μm) μℓ) =
      groundSpaceMap A (m + ℓ)
        (boundaryFamilyEquiv (D := D) (Fin r → α) y μr)
        (Fin.append μm μℓ) := by
  classical
  change tailBoundaryMapES A r (m + ℓ) y
      (((finCongr (Nat.add_assoc r m ℓ)).arrowCongr
        (Equiv.refl α)) (Fin.append (Fin.append μr μm) μℓ)) = _
  have hcfg :
      ((finCongr (Nat.add_assoc r m ℓ)).arrowCongr
        (Equiv.refl α)) (Fin.append (Fin.append μr μm) μℓ) =
        Fin.append μr (Fin.append μm μℓ) := by
    rw [Fin.append_assoc]
    rfl
  rw [hcfg]
  change tailBoundaryMap A r (m + ℓ)
      (boundaryFamilyEquiv (D := D) (Fin r → α) y)
      (Fin.append μr (Fin.append μm μℓ)) = _
  exact tailBoundaryMap_append A r (m + ℓ)
    (boundaryFamilyEquiv (D := D) (Fin r → α) y) μr (Fin.append μm μℓ)

end MPSTensor

end
