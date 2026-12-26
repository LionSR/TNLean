/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Hermitian.CornerCompression
public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import QICLean.Kraus.Blocking
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import QICLean.Channel.Irreducible.Basic
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.FixedAdjoint
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Kraus.BlockingTransfer
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Basic
import QICLean.Algebra.Combinatorics.IndexInduction
import QICLean.Channel.Schwarz.Closure
import QICLean.Channel.Irreducible.AdjointFamily

/-!
# Cyclic-sector relations for blocked tensors

A cyclic decomposition of the adjoint transfer map determines a sector
decomposition for the tensor obtained by blocking over one full period.  The
connection is made by comparing the blocked adjoint transfer map with the
corresponding power of the original adjoint transfer map.

An irreducible quantum channel has cyclic projections as in Wolf Chapter 6, and
periodic MPS blocks have the off-diagonal form and period-blocking behavior of
arXiv:1708.00029.  In the cyclic order used there, the relevant identities are
$$
  \mathcal E_A^*(P_u) = P_{u+1},\qquad
  A^i = \sum_u P_u A^i P_{u+1},\qquad
  C_u = P_u A^{[m]} P_u.
$$
Reversing the cyclic order gives the equivalent convention
$\mathcal E_A^*(P_{u+1}) = P_u$, which is the indexing used by the cyclic
iteration lemmas below.

## References

* [Wolf, *Quantum Channels & Operations*, Chapter 6]
* [De las Cuevas et al., arXiv:1708.00029, periodic-block decomposition]

## Tags

matrix product states, cyclic sectors, peripheral spectrum, blocking
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

section CyclicSectorRelation


/-- Cyclic shift: `(k + n) % m` as a `Fin m`. -/
private def cyclicShift {m : ℕ} [NeZero m] (k : Fin m) (n : ℕ) : Fin m :=
  ⟨((k : ℕ) + n) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

@[simp] private lemma cyclicShift_zero {m : ℕ} [NeZero m] (k : Fin m) :
    cyclicShift k 0 = k := by
  ext; simp [cyclicShift, Nat.mod_eq_of_lt k.is_lt]

private lemma cyclicShift_succ_left {m : ℕ} [NeZero m] (k : Fin m) (n : ℕ) :
    cyclicShift k (n + 1) = cyclicShift (k + 1) n := by
  ext
  simp [cyclicShift, Fin.val_add]
  congr 1
  omega

@[simp] private lemma cyclicShift_self {m : ℕ} [NeZero m] (k : Fin m) :
    cyclicShift k m = k := by
  ext
  change (↑k + m) % m = ↑k
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.is_lt]

/-- If cyclic projections sum to `1`, then none of the summands can vanish. -/
theorem cyclic_projection_ne_zero_of_sum_one
    {m D : ℕ} [NeZero m] [NeZero D]
    {T : MatrixEnd D} {P : Fin m → MatrixAlg D}
    (hPsum : ∑ k : Fin m, P k = 1)
    (hCyclic : ∀ k, T (P (k + 1)) = P k) :
    ∀ k, P k ≠ 0 := by
  intro k₀ hk₀
  have hback : ∀ l : Fin m, P (k₀ - l) = 0 := fun l =>
    Fin.cyclic_induction (P := fun l => P (k₀ - l) = 0) (by simpa using hk₀)
      (fun l hl => by
        rw [← hCyclic, show k₀ - (l + 1) + 1 = k₀ - l by abel, hl, map_zero]) l
  refine one_ne_zero (α := MatrixAlg D) ?_
  rw [← hPsum]
  exact Finset.sum_eq_zero fun k _ => by simpa using hback (k₀ - k)

/-- Iterating the cyclic relation `E†(P(k+1)) = P_k` exactly `m` times gives
`(E†)^m (P_k) = P_k`. -/
lemma adjointTransferMap_pow_fixes_cyclic_projection
    {α : Type*} [Fintype α] {D m : ℕ} [NeZero m]
    (K : α → MatrixAlg D)
    (P : Fin m → MatrixAlg D)
    (hcyclic : ∀ k : Fin m, Kraus.mapLM (ι := α) (n := Fin D) K (P (k + 1)) = P k) :
    ∀ k : Fin m, ((Kraus.mapLM (ι := α) (n := Fin D) K) ^ m) (P k) = P k := by
  intro k
  have hiter :
      ∀ n : ℕ, ∀ k : Fin m,
        ((Kraus.mapLM (ι := α) (n := Fin D) K) ^ n) (P (cyclicShift k n)) = P k := by
    intro n
    induction n with
    | zero =>
        intro k
        simp
    | succ n ih =>
        intro k
        rw [pow_succ', cyclicShift_succ_left]
        change
          Kraus.mapLM (ι := α) (n := Fin D) K
            (((Kraus.mapLM (ι := α) (n := Fin D) K) ^ n) (P (cyclicShift (k + 1) n))) =
              P k
        rw [ih (k + 1)]
        exact hcyclic k
  simpa using hiter m k

/-- The adjoint of the blocked transfer map equals the `m`-th iterate of the
adjoint transfer map:
`Kraus.mapLM (fun j => (Kraus.block A m j)ᴴ) X = ((Kraus.mapLM (fun i => (A i)ᴴ))^m) X`

This is the trace adjoint of `Kraus.transferMap_block`. -/
theorem transferMap_adjoint_blocked_eq_pow
    {α : Type*} [Fintype α] {D : ℕ} (A : MPTensor α (Fin D)) (m : ℕ) (X : MatrixAlg D) :
    Kraus.mapLM (ι := (Fin m → α)) (n := Fin D) (fun j => (Kraus.block A m j)ᴴ) X =
      ((Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m) X := by
  have h := congrArg Matrix.traceAdjointMap (Kraus.transferMap_block A m)
  simp only [Matrix.traceAdjointMap_pow,
    Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose] at h
  exact LinearMap.congr_fun h X

section Predicate

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The blocks form a **cyclic sector decomposition** of the blocked tensor
$A^{[m]}$, witnessed by orthogonal projections $P_k$ that are fixed by the
blocked adjoint transfer map and therefore commute with every blocked letter at
the **same** index:
$P_k (A^{[m]})^i = (A^{[m]})^i P_k$.

The projections arise from the peripheral spectrum of the original (unblocked)
transfer map, with the shifted relation
$\mathcal E^\dagger(P_{k+1}) = P_k$.  In the
off-diagonal convention of arXiv:1708.00029, Appendix A, the displayed blocks
satisfy $A^i = \sum_u P_u A^i P_{u+1}$ and the same adjoint transfer map is
written $\mathcal E^*$, with source labels satisfying
$\mathcal E^*(P_u) = P_{u+1}$.  The two
conventions agree after inverse cyclic reindexing: $P_k$ corresponds to the
source projection with index $-k$ modulo the period.  After blocking by the
period $m$, the blocked transfer map $\mathcal E^m$ fixes every $P_k$, so
$P_k (A^{[m]})^i = (A^{[m]})^i P_k$ for every blocked letter.

The per-sector trace relation
$V^{(N)}(C_k)_\sigma = \operatorname{tr}(P_k (A^{[m]})^\sigma)$
ties each compressed sector block $C_k$ back to the projection $P_k$.

The decomposition also carries per-sector $*$-algebra isomorphisms $\varphi_k$
from the compressed matrix algebra to the corner $P_k M_D(\mathbb C) P_k$,
which are multiplicative and
adjoint-preserving, together with the intertwining identity relating the
compressed adjoint transfer map to the sector adjoint transfer map on the
corner of $P_k$.
These isomorphisms identify the corner dynamics with the compressed matrix
algebras, so irreducibility and primitivity may be transferred through the
corner representation.  The underlying linear maps are isometries for the
canonical inner products; the support isometries record this property where
needed. -/
def IsCyclicSectorDecompWith {m : ℕ} [NeZero m] (A : MPTensor α (Fin D))
    {dim : Fin m → ℕ}
    (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (φ : (k : Fin m) →
      Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)) : Prop :=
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
      (φ k Xᴴ).val = ((φ k X).val)ᴴ)

/-- A cyclic-sector decomposition with existentially quantified projectors and
corner identifications. Use `IsCyclicSectorDecompWith` when the particular
projectors and corner maps are part of the surrounding statement. -/
def IsCyclicSectorDecomp {m : ℕ} [NeZero m] (A : MPTensor α (Fin D))
    {dim : Fin m → ℕ}
    (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))) : Prop :=
  ∃ (P : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (φ : (k : Fin m) →
      Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)),
    IsCyclicSectorDecompWith A blocks P φ

/-- The corner identification of a cyclic sector decomposition sends `1` to `P k`. It is
multiplicative and onto the corner of `P k`, so `φ k 1` is a left identity of that corner; as
`P k` lies in the corner, `P k = φ k 1 * P k = φ k 1`. -/
theorem IsCyclicSectorDecompWith.corner_one {m : ℕ} [NeZero m] {A : MPTensor α (Fin D)}
    {dim : Fin m → ℕ} {blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))}
    {P : Fin m → Matrix (Fin D) (Fin D) ℂ}
    {φ : (k : Fin m) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)}
    (h : IsCyclicSectorDecompWith A blocks P φ) (k : Fin m) : (φ k 1).val = P k := by
  obtain ⟨hPproj, -, -, -, -, -, hMul, -⟩ := h
  have hPk : P k * P k * P k = P k := by rw [(hPproj k).2, (hPproj k).2]
  have hleft : P k = (φ k 1).val * P k := by
    simpa only [one_mul, LinearEquiv.apply_symm_apply] using hMul k 1 ((φ k).symm ⟨P k, hPk⟩)
  have hcorner : P k * (φ k 1).val * P k = (φ k 1).val := (φ k 1).property
  calc (φ k 1).val = (φ k 1).val * P k := by
        conv_lhs => rw [← hcorner]
        conv_rhs => rw [← hcorner]
        rw [Matrix.mul_assoc _ (P k), (hPproj k).2]
    _ = P k := hleft.symm

/-- The sector blocks of a cyclic sector decomposition of a left-canonical tensor are
left-canonical. Apply the intertwining identity at `X = 1`: since `φ k 1 = P k` and the blocked
letters commute with `P k`, the right side is `P k * (∑ i, (A^{[m]}_i)ᴴ * A^{[m]}_i) * P k`,
which is `P k` because `A^{[m]}` is left-canonical. Source: arXiv:1708.00029, Appendix A,
lines 1003--1025. -/
theorem IsCyclicSectorDecomp.isLeftCanonical_blocks {m : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (hA : IsLeftCanonical A)
    {dim : Fin m → ℕ} {blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))}
    (h : IsCyclicSectorDecomp A blocks) (k : Fin m) : IsLeftCanonical (blocks k) := by
  obtain ⟨P, φ, h⟩ := h
  have hone := h.corner_one k
  obtain ⟨hPproj, -, -, hComm, -, hIntertwine, -, -⟩ := h
  have hTP : ∑ i, (Kraus.block A m i)ᴴ * Kraus.block A m i = 1 := Kraus.IsTP.block hA m
  apply (φ k).injective
  apply Subtype.ext
  have hI := hIntertwine k 1
  simp only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_one, hone] at hI
  change (φ k (∑ i, (blocks k i)ᴴ * blocks k i)).val = (φ k 1).val
  rw [hI, hone]
  calc ∑ i, (P k * Kraus.block A m i)ᴴ * P k * (P k * Kraus.block A m i)
      = ∑ i, (Kraus.block A m i)ᴴ * Kraus.block A m i * P k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_assoc _ (P k), ← Matrix.mul_assoc (P k) (P k), (hPproj k).2,
          Matrix.conjTranspose_mul, (hPproj k).1.eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (P k) (P k), (hPproj k).2, hComm k i, ← Matrix.mul_assoc]
    _ = P k := by rw [← Finset.sum_mul, hTP, Matrix.one_mul]

/-- Every sector of a cyclic sector decomposition on a nonzero bond space has nonzero
dimension: the cyclic relation and `∑ k, P k = 1` make every `P k` nonzero, while a sector of
dimension zero has the zero corner. -/
theorem IsCyclicSectorDecomp.dim_ne_zero {m : ℕ} [NeZero m] [NeZero D]
    {A : MPTensor α (Fin D)}
    {dim : Fin m → ℕ} {blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))}
    (h : IsCyclicSectorDecomp A blocks) (k : Fin m) : dim k ≠ 0 := by
  obtain ⟨P, φ, h⟩ := h
  have hone := h.corner_one k
  obtain ⟨-, hPsum, hCyclic, -⟩ := h
  intro hk
  apply cyclic_projection_ne_zero_of_sum_one hPsum hCyclic k
  rw [← hone, show (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) = 0 from
    Matrix.ext fun i ↦ Fin.elim0 (hk ▸ i), map_zero, Submodule.coe_zero]

/-- A cyclic sector decomposition is a unit-weight block decomposition of the blocked tensor at
the level of matrix product vectors: summing the trace identities over the sectors gives the
trace of the blocked word, because `∑ k, P k = 1`. -/
theorem IsCyclicSectorDecomp.sameMPV {m : ℕ} [NeZero m] {A : MPTensor α (Fin D)}
    {dim : Fin m → ℕ} {blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))}
    (h : IsCyclicSectorDecomp A blocks) :
    SameMPV (Kraus.block A m) (toTensorFromBlocks (μ := fun _ ↦ 1) blocks) := by
  obtain ⟨P, φ, -, hPsum, -, -, hTrace, -⟩ := h
  intro N σ
  rw [mpv_toTensorFromBlocks_eq_sum]
  simp only [one_pow, one_smul, hTrace, ← Matrix.trace_sum, ← Finset.sum_mul, hPsum,
    Matrix.one_mul]
  rfl

end Predicate

/-- **Cyclic sector decomposition for a blocked periodic tensor.**

Let `A` be a left-canonical tensor whose adjoint transfer map is irreducible with peripheral
spectrum the powers of a primitive `m`-th root of unity. The cyclic spectral projections `P k`
give a cyclic sector decomposition of `Kraus.block A m`. The corner identification `φ k` is
conjugation by an isometry `V k` with range projection `P k`, and it sends the sector letter
`blocks k i` to the ambient corner `P k * Kraus.block A m i * P k`.

The sectors are left-canonical, have positive bond dimension and reproduce the blocked matrix
product vectors: see `IsCyclicSectorDecomp.isLeftCanonical_blocks`,
`IsCyclicSectorDecomp.dim_ne_zero` and `IsCyclicSectorDecomp.sameMPV`. -/
theorem exists_cyclic_sector_decomp_after_blocking_with_letter_and_isometry
    {α : Type*} [Fintype α] {D m : ℕ} [NeZero D] [NeZero m]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrrMap : IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)))
    {γ : ℂ} (hγprim : IsPrimitiveRoot γ m)
    (hperiph : peripheralEigenvalues
        (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) =
      Set.range (fun j : Fin m => γ ^ (j : ℕ))) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
      (P : Fin m → MatrixAlg D)
      (φ : (k : Fin m) →
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k))
      (V : (k : Fin m) → Matrix (Fin D) (Fin (dim k)) ℂ),
      IsCyclicSectorDecompWith A blocks P φ ∧
      (∀ k (i : Fin m → α), (φ k (blocks k i)).val = P k * Kraus.block A m i * P k) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧
      (∀ k, V k * (V k)ᴴ = P k) ∧
      (∀ k X, (φ k X).val = V k * X * (V k)ᴴ) := by
  have hUnital : Kraus.IsUnital fun i => (A i)ᴴ := by simpa [Kraus.IsUnital] using hTP
  obtain ⟨-, P, -, -, -, hPproj, hPsum, -, hcyclic⟩ :=
    SchwarzMap.exists_cyclic_decomposition
      (Kraus.mapLM fun i => (A i)ᴴ) (Kraus.isPositiveMap_mapLM _)
      (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital _ hUnital)
      (Kraus.mapLM_isSchwarzMap _ hUnital) hIrrMap hγprim hperiph
  -- the adjoint transfer map of the blocked tensor fixes every projection
  have hFix (k : Fin m) : Kraus.mapLM (fun i => (Kraus.block A m i)ᴴ) (P k) = P k := by
    rw [transferMap_adjoint_blocked_eq_pow]
    exact adjointTransferMap_pow_fixes_cyclic_projection _ P hcyclic k
  have hTP_blocked : ∑ i, (Kraus.block A m i)ᴴ * Kraus.block A m i = 1 := Kraus.IsTP.block hTP m
  have hComm k := commutes_letters_of_adjoint_fixed_projection _ hTP_blocked (hPproj k) (hFix k)
  obtain ⟨dim, blocks, φ, V, -, -, hTrace, hIntertwine, hMul, hStar, hLetter, hV_iso, hV_range,
    hEmbed⟩ := exists_blockDecomp_of_commuting_projections_with_letter_and_isometry
      (Kraus.block A m) P hPproj hPsum hTP_blocked hComm
  exact ⟨dim, blocks, P, φ, V, ⟨hPproj, hPsum, hcyclic, hComm,
    hTrace, hIntertwine, hMul, hStar⟩, hLetter, hV_iso, hV_range, hEmbed⟩

end CyclicSectorRelation

end MPSTensor
