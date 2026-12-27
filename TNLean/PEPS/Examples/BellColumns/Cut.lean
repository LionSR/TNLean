/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.BoundaryEntropy
public import TNLean.PEPS.Examples.BellColumns.Hamiltonian
public import TNLean.PEPS.Examples.BellColumns.Restriction
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Analysis.Isometry.IsometricDomainExtension

/-!
# The physical cut of the singlet columns

Split each bottom rung into its two qutrits and separate the two side
chains. Complete internal rungs can be left in their own local bases.
The resulting unitary identifies the ground state with one singlet per
bottom pair and gives the precise sum left after deleting the crossing terms.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped ComplexOrder Kronecker

noncomputable section

namespace BellColumns

/-- The outside halves of the bottom rungs and the outside side chain. -/
abbrev Outside (I : Type) (n : ℕ) := (I → Fin 3) × Slow.State n

/-- The registers other than the bottom rungs. -/
abbrev Rest (I : Type) (n : ℕ) := (Board I n × Slow.State n) × Slow.State n

/-- Bottom rungs first, the other registers in their original local bases. -/
abbrev Grouped (I : Type) (n : ℕ) := (I → Spin) × Rest I n

variable (I : Type) (n : ℕ)

/-- Regroup the states on the two sides as physical pairs. -/
def rows : (Inside I n × Outside I n) ≃ Grouped I n where
  toFun p := (fun i ↦ (p.1.2 i, p.2.1 i), (p.1.1, p.2.2))
  invFun p := ((p.2.1, fun i ↦ (p.1 i).1), (fun i ↦ (p.1 i).2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Separate the logical labels on the bottom row. -/
def cols : Total I n ≃ Grouped I n where
  toFun p := ((stackEquiv I n).symm p.1 |>.2, (((stackEquiv I n).symm p.1).1, p.2.1), p.2.2)
  invFun p := (stack p.2.1.1 p.1, p.2.1.2, p.2.2)
  left_inv p := Prod.ext ((stackEquiv I n).apply_symm_apply p.1) rfl
  right_inv _ := rfl

variable [Fintype I] [DecidableEq I]

-- Both sides carry dependent function spaces of rungs and the chain.
set_option synthInstance.maxSize 256

/-- Change basis on just the set of bottom rungs. -/
def changeRungs : Matrix (Grouped I n) (Grouped I n) ℂ :=
  piKronecker (fun _ : I ↦ U) ⊗ₖ (1 : Matrix (Rest I n) (Rest I n) ℂ)

/-- Decode just the crossing rungs and group the spins by side. -/
def decode : Matrix (Inside I n × Outside I n) (Total I n) ℂ :=
  (changeRungs I n).submatrix (rows I n) (cols I n)

theorem decode_unitary : (decode I n).IsUnitaryBetween := by
  have h : changeRungs I n ∈ unitaryGroup (Grouped I n) ℂ :=
    kronecker_mem_unitary (piKronecker_mem_unitaryGroup (fun _ ↦ U_mem_unitaryGroup))
      (one_mem _)
  exact ((isUnitaryBetween_iff_mem_unitaryGroup _).mpr h).reindex _
    (rows I n).symm (cols I n).symm

/-- Full Hamiltonian in the tensor factors of the physical cut. -/
def physical := decode I n * full I n * (decode I n)ᴴ

/-- All-hole ground state written on the two sides of the cut. -/
def ground : Inside I n × Outside I n → ℂ :=
  boundaryVector I (fun _ ↦ hole, fun _ ↦ false) (fun _ ↦ false)

theorem decode_vacuum : decode I n *ᵥ Pi.single (vacuum I n) 1 = ground I n := by
  rw [mulVec_single_one]
  funext ⟨⟨⟨x, y⟩, a⟩, b, t⟩
  have e : cols I n (vacuum I n) =
      (fun _ ↦ hole, (fun _ ↦ hole, fun _ ↦ false), fun _ ↦ false) := rfl
  simp [ground, boundaryVector, decode, changeRungs, rows, e, Matrix.one_apply, mul_ite,
    and_assoc]

theorem adjoint_ground : (decode I n)ᴴ *ᵥ ground I n = Pi.single (vacuum I n) 1 := by
  rw [← decode_vacuum, mulVec_mulVec, (decode_unitary I n).1, one_mulVec]

theorem ground_norm : ‖WithLp.toLp 2 (ground I n)‖ = 1 := by
  rw [← decode_vacuum]
  exact (norm_toLp_mulVec_of_isometry (decode I n) (decode_unitary I n).1
    (WithLp.toLp 2 (Pi.single (vacuum I n) 1))).trans (by simp)

/-- The unique gapped ground vector is the decoded product of singlets. -/
theorem physical_gap : IsGapped (physical I n) 0 1 ∧ groundSpace (physical I n) 0 =
    Submodule.span ℂ {WithLp.toLp 2 (ground I n)} := by
  have hi : (decode I n)ᴴ * decode I n = 1 := (decode_unitary I n).1
  have hc : decode I n * (decode I n)ᴴ = 1 := (decode_unitary I n).2
  let e : EuclideanSpace ℂ (Total I n) ≃ₗ[ℂ] EuclideanSpace ℂ (Inside I n × Outside I n) :=
    LinearEquiv.ofLinearMap (toEuclideanLin (decode I n))
      (toEuclideanLin (decode I n)ᴴ)
      (by ext1 v; rw [LinearMap.comp_apply, ← toEuclideanLin_mul_apply, hc, toLpLin_one])
      (by ext1 v; rw [LinearMap.comp_apply, ← toEuclideanLin_mul_apply, hi, toLpLin_one])
  have ht (v) : toEuclideanLin (physical I n) (e v) = e (toEuclideanLin (full I n) v) := by
    change toEuclideanLin _ (toEuclideanLin (decode I n) v) = toEuclideanLin (decode I n) _
    rw [physical, toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply _ (decode I n), hi,
      toLpLin_one, LinearMap.id_apply, toEuclideanLin_mul_apply]
  refine ⟨(isGapped_iff_of_intertwine e ht).mpr (full_gap I n).1, ?_⟩
  rw [groundSpace_eq_map_of_intertwine e ht, (full_gap I n).2, Submodule.map_span,
    Set.image_singleton, ← decode_vacuum]
  rfl

/-- The entropy of this cut is exactly the number of columns times log two. -/
theorem ground_entropy :
    vonNeumannEntropy (partialTraceRight (vecMulVec (ground I n) (star (ground I n))))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian =
      Fintype.card I * Real.log 2 :=
  entropy_boundaryVector I _ _

/-- The terms meeting a split rung or crossing the side face. -/
def crossing : Matrix (Total I n) (Total I n) ℂ :=
  boundary I n ⊗ₖ (1 : Matrix (Slow.Pair n) (Slow.Pair n) ℂ) +
    (1 : Matrix (Board I (n + 1)) (Board I (n + 1)) ℂ) ⊗ₖ ∑ k, Slow.field k

private def untouched : Matrix (Rest I n) (Rest I n) ℂ :=
  core I n ⊗ₖ (1 : Matrix (Slow.State n) (Slow.State n) ℂ)

private theorem free_eq :
    full I n - crossing I n =
      ((1 : Matrix (I → Spin) (I → Spin) ℂ) ⊗ₖ untouched I n).submatrix
        (cols I n) (cols I n) := by
  apply Matrix.ext
  rintro ⟨r, s, t⟩ ⟨r', s', t'⟩
  obtain ⟨⟨x, a⟩, rfl⟩ := (stackEquiv I n).surjective r
  obtain ⟨⟨y, b⟩, rfl⟩ := (stackEquiv I n).surjective r'
  change (full I n - crossing I n) (stack x a, s, t) (stack y b, s', t') =
    ((1 : Matrix (I → Spin) (I → Spin) ℂ) ⊗ₖ untouched I n) (a, (x, s), t) (b, (y, s'), t')
  simp only [full, crossing, Matrix.sub_apply, Matrix.add_apply, Slow.coupled,
    kroneckerMap_apply, core, untouched, pinned_stack, Matrix.one_apply,
    stack_eq_stack, Prod.mk.injEq]
  split_ifs <;> first | ring1 | tauto

/-- Removing exactly the listed contacts gives the regional Hamiltonian
tensored with the identity on all exterior spins. -/
theorem physical_sub_crossing :
    physical I n - decode I n * crossing I n * (decode I n)ᴴ =
      regional I n ⊗ₖ (1 : Matrix (Outside I n) (Outside I n) ℂ) := by
  have hu : piKronecker (fun _ : I ↦ U) ∈ unitaryGroup (I → Spin) ℂ :=
    piKronecker_mem_unitaryGroup fun _ ↦ U_mem_unitaryGroup
  rw [physical, ← Matrix.sub_mul, ← Matrix.mul_sub, free_eq, decode, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, changeRungs, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, show piKronecker (fun _ : I ↦ U) *
      (piKronecker (fun _ : I ↦ U))ᴴ = 1 from mem_unitaryGroup_iff.mp hu]
  ext ⟨⟨r, a⟩, b, t⟩ ⟨⟨r', a'⟩, b', t'⟩
  have he : (fun i ↦ (a i, b i)) = (fun i ↦ (a' i, b' i)) ↔ a = a' ∧ b = b' := by
    simp only [funext_iff, Prod.mk.injEq, forall_and]
  simp only [submatrix_apply, rows, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
    regional, untouched, he, Prod.mk.injEq]
  split_ifs <;> first | ring1 | tauto

end BellColumns
