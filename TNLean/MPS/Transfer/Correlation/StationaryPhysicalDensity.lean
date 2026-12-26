/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.ObservableTransfer
public import TNLean.MPS.Tensor.Physical.PhysicalMatrix
public import QICLean.Kraus.Blocking
public import QICLean.Algebra.Kronecker.PiKronecker
import TNLean.MPS.Tensor.Physical.Blocking
import QICLean.Kraus.Transfer

/-!
# Stationary physical block densities

For a unital matrix product tensor and a trace-one stationary dual matrix Λ,
the physical density on N consecutive sites has entries tr(Λ A_s A_t†).
The construction uses the physical block alphabet and is distinct from the
virtual matrix Λ and from a reduction of a finite periodic pure state.

The physical matrix of a blocked tensor factors the density through the
D²-dimensional virtual pair space. This proves positivity, the rank bound,
and consistency under tracing out either boundary site.

## References

* Pérez-García, Wolf, Sanz, Verstraete and Cirac, arXiv:0802.0447,
  canonical normalization and Theorem 2, lines 297–323.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

namespace MPSTensor

variable {d D : ℕ}

/-- The density matrix of `N` consecutive sites of the infinite chain, with the left and right
fixed points `L` and `R` in an arbitrary gauge. Its entries are `tr (L A_s R A_t†)`.
Source: arXiv:2011.12127, line 430. -/
noncomputable def chainBlockDensity (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  physicalMatrix (Kraus.block A N) * (Lᵀ ⊗ₖ R) * (physicalMatrix (Kraus.block A N))ᴴ

theorem chainBlockDensity_apply (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ) (N : ℕ)
    (s t : Fin N → Fin d) :
    chainBlockDensity A L R N s t =
      (L * Kraus.evalWord A (List.ofFn s) * R * (Kraus.evalWord A (List.ofFn t))ᴴ).trace := by
  rw [chainBlockDensity, ← physicalMatrix_mul_left_right, physicalMatrix_mul_conjTranspose_apply]
  simp only [Kraus.block_apply]

/-- The density matrix of `N` sites for a unital tensor: the case `R = 1` of `chainBlockDensity`.
Its entries are tr(Λ A_s A_t†), indexed by the words of length N.
Source: arXiv:0802.0447, Theorem 2, lines 297–323. -/
noncomputable abbrev stationaryBlockDensity (A : MPSTensor d D)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  chainBlockDensity A Λ 1 N

/-- The stationary physical density has the source trace coefficients.
Source: arXiv:0802.0447, Theorem 2, lines 297–323. -/
theorem stationaryBlockDensity_apply (A : MPSTensor d D)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) (s t : Fin N → Fin d) :
    stationaryBlockDensity A Λ N s t =
      Matrix.trace (Λ * Kraus.evalWord A (List.ofFn s) *
        (Kraus.evalWord A (List.ofFn t))ᴴ) :=
  (chainBlockDensity_apply A Λ 1 N s t).trans (by rw [Matrix.mul_one])

/-- The stationary physical density represents the existing observable-transfer
functional on arbitrary block observables. The physical coefficients have the
source orientation O[t,s] and no Hermitian condition is required.
Source: arXiv:0802.0447, displays EU and SOPMP and Theorem 2, lines 166–181 and 297–323. -/
theorem trace_stationaryBlockDensity_mul_observable
    (A : MPSTensor d D) (Λ : Matrix (Fin D) (Fin D) ℂ) (N : ℕ)
    (O : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    Matrix.trace (stationaryBlockDensity A Λ N * O) =
      Matrix.trace (Λ * physicalObservableTransfer A N O 1) := by
  change (∑ s, ∑ t, stationaryBlockDensity A Λ N s t * O t s) = _
  simp only [stationaryBlockDensity_apply,
    physicalObservableTransfer_apply, Matrix.mul_one, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, mul_comm]

/-- Tracing out the rightmost site uses that `R` is a fixed point of the transfer map. Source:
arXiv:0802.0447, stationary reduced density family. -/
theorem chainBlockDensity_right_marginal (A : MPSTensor d D) (L : Matrix (Fin D) (Fin D) ℂ)
    {R : Matrix (Fin D) (Fin D) ℂ} (hR : Kraus.mapLM A R = R) (N : ℕ) (s t : Fin N → Fin d) :
    (∑ i : Fin d, chainBlockDensity A L R (N + 1) (Fin.snoc s i) (Fin.snoc t i)) =
      chainBlockDensity A L R N s t := by
  have hsum : ∑ i, A i * R * (A i)ᴴ = R := by rwa [Kraus.transferMap_apply] at hR
  simp only [chainBlockDensity_apply, List.ofFn_succ', Fin.snoc_castSucc,
    Fin.snoc_last, List.concat_eq_append, Kraus.evalWord_append,
    Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Matrix.conjTranspose_mul]
  rw [← Matrix.trace_sum]
  congr 1
  calc
    _ = (L * Kraus.evalWord A (List.ofFn s)) * (∑ i, A i * R * (A i)ᴴ) *
        (Kraus.evalWord A (List.ofFn t))ᴴ := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = _ := by rw [hsum]

/-- Tracing out the leftmost site uses that `L` is a fixed point of the dual transfer map. Source:
arXiv:0802.0447, stationary reduced density family. -/
theorem chainBlockDensity_left_marginal (A : MPSTensor d D) {L : Matrix (Fin D) (Fin D) ℂ}
    (R : Matrix (Fin D) (Fin D) ℂ) (hL : Kraus.mapLM (fun i ↦ (A i)ᴴ) L = L)
    (N : ℕ) (s t : Fin N → Fin d) :
    (∑ i : Fin d, chainBlockDensity A L R (N + 1) (Fin.cons i s) (Fin.cons i t)) =
      chainBlockDensity A L R N s t := by
  have hsum : ∑ i, (A i)ᴴ * L * A i = L := by
    simpa only [Kraus.transferMap_apply, Matrix.conjTranspose_conjTranspose] using hL
  simp only [chainBlockDensity_apply, List.ofFn_succ, Fin.cons_zero,
    Fin.cons_succ, Kraus.evalWord_cons, Matrix.conjTranspose_mul]
  conv_rhs => rw [← hsum]
  simp only [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
    (L * A i * Kraus.evalWord A (List.ofFn s) * R * (Kraus.evalWord A (List.ofFn t))ᴴ) (A i)ᴴ

/-- Positive fixed points give positive density matrices.
Source: arXiv:0802.0447, Theorem 2, lines 297–323. -/
theorem chainBlockDensity_posSemidef (A : MPSTensor d D) {L R : Matrix (Fin D) (Fin D) ℂ}
    (hL : L.PosSemidef) (hR : R.PosSemidef) (N : ℕ) : (chainBlockDensity A L R N).PosSemidef :=
  (hL.transpose.kronecker hR).mul_mul_conjTranspose_same _

/-- Every block density has rank at most D², independently of the block length.
Source: arXiv:0802.0447, proof of Theorem 2, lines 316–320. -/
theorem rank_chainBlockDensity_le (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    (chainBlockDensity A L R N).rank ≤ D ^ 2 := by
  apply (Matrix.rank_mul_le_left _ _).trans
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa [pow_two] using (physicalMatrix (Kraus.block A N)).rank_le_card_width

/-- The trace of a block density is one if `R` is a fixed point of the transfer map and
`tr (L R) = 1`. Source: arXiv:0802.0447, canonical normalization and Theorem 2. -/
theorem trace_chainBlockDensity (A : MPSTensor d D) {L R : Matrix (Fin D) (Fin D) ℂ}
    (hR : Kraus.mapLM A R = R) (hLR : (L * R).trace = 1) (N : ℕ) :
    (chainBlockDensity A L R N).trace = 1 := by
  have h : (chainBlockDensity A L R N).trace = (L * (Kraus.mapLM A ^ N) R).trace := by
    rw [← Kraus.transferMap_block, Kraus.transferMap_apply, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.diag_apply, chainBlockDensity_apply, Kraus.block_apply]
    simp only [Matrix.mul_assoc]
  rw [h, pow_apply_eq_iterate, Function.iterate_fixed hR, hLR]

/-- Physical rotation conjugates each physical density by the corresponding
Kronecker power. Source: arXiv:0802.0447, local symmetry, lines 297–304. -/
theorem chainBlockDensity_rotatePhysical
    (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ)
    (u : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    chainBlockDensity (rotatePhysical u A) L R N =
      (Matrix.piKronecker fun _ : Fin N ↦ u) * chainBlockDensity A L R N *
        (Matrix.piKronecker fun _ : Fin N ↦ u)ᴴ := by
  simp only [chainBlockDensity, block_rotatePhysical,
    physicalMatrix_rotatePhysical, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A phase-unitary virtual gauge preserving Λ gives equal physical density
matrices at every block length. Source: arXiv:0802.0447, proof of Theorem 2,
lines 311–315. -/
theorem stationaryBlockDensity_eq_of_unitary_gaugePhase
    (A B : MPSTensor d D) (Λ V : Matrix (Fin D) (Fin D) ℂ)
    (μ : ℂ) (hV : V * Vᴴ = 1) (hμ : ‖μ‖ = 1)
    (hΛ : Vᴴ * Λ * V = Λ)
    (hAB : ∀ i, B i = μ • (V * A i * Vᴴ)) (N : ℕ) :
    stationaryBlockDensity B Λ N = stationaryBlockDensity A Λ N := by
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  let X : GL (Fin D) ℂ := ⟨V, Vᴴ, hV, hV'⟩
  have hw (w : List (Fin d)) :
      Kraus.evalWord B w = μ ^ w.length • (V * Kraus.evalWord A w * Vᴴ) := by
    rw [show B = (fun i => μ • (V * A i * Vᴴ)) from funext hAB,
      Kraus.evalWord_smul]
    congr 1
    exact evalWord_gauge (A := A) (B := fun i => V * A i * Vᴴ) X (fun _ => rfl) w
  have hphase : star (μ ^ N) * μ ^ N = 1 := by
    simp only [Complex.star_def, Complex.conj_mul', norm_pow, hμ, one_pow, Complex.ofReal_one]
  ext s t
  simp only [stationaryBlockDensity_apply]
  rw [hw, hw]
  simp only [List.length_ofFn]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, hphase, one_smul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV', Matrix.one_mul]
  calc
    _ = Matrix.trace ((Vᴴ * Λ * V) * Kraus.evalWord A (List.ofFn s) *
          (Kraus.evalWord A (List.ofFn t))ᴴ) := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
        (Λ * V * Kraus.evalWord A (List.ofFn s) * (Kraus.evalWord A (List.ofFn t))ᴴ) Vᴴ
    _ = _ := by simp only [hΛ, Matrix.mul_assoc]

end MPSTensor
