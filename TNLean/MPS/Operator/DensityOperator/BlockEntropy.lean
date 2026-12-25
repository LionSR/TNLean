/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.PureAreaLaw
public import TNLean.MPS.Transfer.Correlation.BlockSpectrum
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import QICLean.Entropy.VonNeumann.EntropyDecomposition
import QICLean.Entropy.VonNeumann.EntropySubadditivity
import QICLean.Entropy.StrongSubadditivity.UnnormalizedStrongSubadditivity
import QICLean.Kraus.Transfer

/-!
# The entropy of a long block

Let the transfer map of a tensor have the simple eigenvalue `1`, all others being strictly inside
the unit disk, with positive semidefinite fixed points `L` and `R` and `tr (L R) = 1`. On a ring of
`N` sites the state of the first `n` sites converges for `N → ∞` to the density matrix of `n` sites
of the infinite chain, and so does its entropy. The entropy `S_n` of `n` sites of the infinite chain
converges for `n → ∞` to `2 S(√L R √L)`, a finite constant: the entropy of the entanglement spectrum
at each of the two ends.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III, line 901, and Section II.D, line 442]
-/

@[expose] public section

open Filter Topology Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace MPSTensor

variable {d D : ℕ}

private lemma schmidtMat_gram (A : MPSTensor d D) (N n : ℕ) (hn : n ≤ N) :
    schmidtMat A N n hn * (schmidtMat A N n hn)ᴴ =
      physicalMatrix (Kraus.block A n) *
        (Matrix.of fun p q : Fin D × Fin D ↦
          (Kraus.mapLM A ^ (N - n)) (Matrix.single p.1 q.1 1) p.2 q.2) *
        (physicalMatrix (Kraus.block A n))ᴴ := by
  let P := physicalMatrix (Kraus.block A (N - n))
  have hW : schmidtMat A N n hn =
      physicalMatrix (Kraus.block A n) * (P.submatrix id Prod.swap)ᵀ := schmidtMat_eq_mul A N n hn
  have hG : (P.submatrix id Prod.swap)ᵀ * ((P.submatrix id Prod.swap)ᵀ)ᴴ =
      Matrix.of fun p q : Fin D × Fin D ↦
        (Kraus.mapLM A ^ (N - n)) (Matrix.single p.1 q.1 1) p.2 q.2 := by
    ext p q
    have h := conjTranspose_physicalMatrix_mul_apply (Kraus.block A (N - n)) q.swap p.swap
    rw [Kraus.transferMap_block] at h
    refine .trans ?_ h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id, P]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hW, Matrix.conjTranspose_mul, ← hG]
  simp only [Matrix.mul_assoc]

private lemma trace_schmidtMat_gram (A : MPSTensor d D) (N n : ℕ) (hn : n ≤ N) :
    (schmidtMat A N n hn * (schmidtMat A N n hn)ᴴ).trace = (pureState A N).trace := by
  rw [← Matrix.trace_submatrix_equiv (MPOTensor.blockReindexEquiv d N n hn).symm (pureState A N),
    ← MPOTensor.blockReducedState_trace]
  congr 1
  ext u v
  simp only [MPOTensor.blockReducedState, partialTraceRight_apply,
    Matrix.submatrix_apply, MPOTensor.blockSplitEquiv_symm_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, schmidtMat, pureState, Matrix.vecMulVec_apply, Pi.star_apply]

/-- The entropy is continuous on the density matrices. -/
private lemma continuous_vonNeumannEntropy_density {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous fun x : {ρ : Matrix n n ℂ // ρ.PosSemidef ∧ ρ.trace = 1} ↦
      vonNeumannEntropy x.val x.property.1.isHermitian :=
  continuousOn_univ.mp <| Matrix.continuousOn_vonNeumannEntropy
    (fun x ↦ x.property.1.isHermitian) continuous_subtypeVal.continuousOn fun x _ i ↦
      ⟨x.property.1.eigenvalues_nonneg i,
        posSemidef_trace_one_eigenvalues_le_one x.property.1 x.property.2 i⟩

private lemma tendsto_vonNeumannEntropy {ι n : Type*} [Fintype n] [DecidableEq n] {l : Filter ι}
    {ρ : ι → Matrix n n ℂ} {σ : Matrix n n ℂ} (hρ : ∀ i, (ρ i).PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ∀ᶠ i in l, (ρ i).trace = 1) (hσ1 : σ.trace = 1) (h : Tendsto ρ l (𝓝 σ)) :
    Tendsto (fun i ↦ vonNeumannEntropy (ρ i) (hρ i).isHermitian) l
      (𝓝 (vonNeumannEntropy σ hσ.isHermitian)) := by
  classical
  let r (i : ι) : {ρ : Matrix n n ℂ // ρ.PosSemidef ∧ ρ.trace = 1} :=
    if h : (ρ i).trace = 1 then ⟨ρ i, hρ i, h⟩ else ⟨σ, hσ, hσ1⟩
  have hr : ∀ᶠ i in l, (r i).val = ρ i := hρ1.mono fun i hi ↦ by simp [r, hi]
  have h' : Tendsto r l (𝓝 ⟨σ, hσ, hσ1⟩) :=
    tendsto_subtype_rng.mpr (h.congr' (hr.mono fun _ hi ↦ hi.symm))
  refine ((continuous_vonNeumannEntropy_density.tendsto _).comp h').congr' (hr.mono fun i hi ↦ ?_)
  exact vonNeumannEntropy_congr hi _ _

/-- The matrix `√L R √L`, whose eigenvalues are those of `L R`. -/
theorem sqrt_mul_mul_sqrt_posSemidef {R : Matrix (Fin D) (Fin D) ℂ} (hR : R.PosSemidef)
    (L : Matrix (Fin D) (Fin D) ℂ) : (CFC.sqrt L * R * CFC.sqrt L).PosSemidef := by
  have hLH : (CFC.sqrt L)ᴴ = CFC.sqrt L :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian
  simpa only [hLH] using hR.mul_mul_conjTranspose_same (CFC.sqrt L)

section Limit

variable (A : MPSTensor d D) {L R : Matrix (Fin D) (Fin D) ℂ}
  (hSimple : (Kraus.mapLM A).charpoly.rootMultiplicity 1 = 1)
  (hSpec : ∀ z : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) z → z ≠ 1 → ‖z‖ < 1)
  (hR : Kraus.mapLM A R = R) (hL : Kraus.mapLM (fun i ↦ (A i)ᴴ) L = L) (hLR : (L * R).trace = 1)

theorem chainBlockDensity_posSemidef (hLpos : L.PosSemidef) (hRpos : R.PosSemidef) (n : ℕ) :
    (chainBlockDensity A L R n).PosSemidef :=
  (hLpos.transpose.kronecker hRpos).mul_mul_conjTranspose_same _

include hR hLR in
theorem trace_chainBlockDensity (n : ℕ) : (chainBlockDensity A L R n).trace = 1 := by
  have h : (chainBlockDensity A L R n).trace = (L * (Kraus.mapLM A ^ n) R).trace := by
    rw [← Kraus.transferMap_block, Kraus.transferMap_apply, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.diag_apply, chainBlockDensity_apply, Kraus.block_apply]
    simp only [Matrix.mul_assoc]
  rw [h, pow_apply_eq_iterate, Function.iterate_fixed hR, hLR]

include hSimple hSpec hR hL hLR

/-- The state of `n` sites of a long ring converges to the density matrix of `n` sites of the
infinite chain. Source: CPGSV21, line 430. -/
theorem tendsto_reducedPureBlockState (n : ℕ) :
    Tendsto (fun M ↦ reducedPureBlockState A (n + M) n (Nat.le_add_right n M)) atTop
      (𝓝 (chainBlockDensity A L R n)) := by
  have hE : Tendsto (fun M ↦ (Matrix.of fun p q : Fin D × Fin D ↦
      (Kraus.mapLM A ^ (n + M - n)) (Matrix.single p.1 q.1 1) p.2 q.2)) atTop
        (𝓝 (Lᵀ ⊗ₖ R)) := by
    refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
    have h := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
      (tendsto_mapLM_pow_of_simpleEigenvalue A hSimple hSpec hR hL hLR
        (Matrix.single p.1 q.1 1))) p.2)) q.2
    simpa [Matrix.trace_mul_single] using h
  have hG : Tendsto (fun M ↦ schmidtMat A (n + M) n (Nat.le_add_right n M) *
      (schmidtMat A (n + M) n (Nat.le_add_right n M))ᴴ) atTop (𝓝 (chainBlockDensity A L R n)) := by
    simp only [schmidtMat_gram, chainBlockDensity]
    exact (((continuous_const (y := physicalMatrix (Kraus.block A n))).matrix_mul
      continuous_id).matrix_mul continuous_const).tendsto _ |>.comp hE
  have ht := (continuous_id.matrix_trace.tendsto _).comp hG
  rw [id, trace_chainBlockDensity A hR hLR] at ht
  have := (ht.inv₀ one_ne_zero).smul hG
  rw [inv_one, one_smul] at this
  refine this.congr fun M ↦ ?_
  rw [reducedPureBlockState_eq_gram, ← trace_schmidtMat_gram A (n + M) n (Nat.le_add_right n M)]
  rfl

/-- The entropy of `n` sites of a long ring converges to the entropy `S_n` of `n` sites of the
infinite chain. -/
theorem tendsto_pureBlockEntropy (hLpos : L.PosSemidef) (hRpos : R.PosSemidef) (n : ℕ) :
    Tendsto (fun M ↦ pureBlockEntropy A (n + M) n (Nat.le_add_right n M)) atTop
      (𝓝 (vonNeumannEntropy (chainBlockDensity A L R n)
        (chainBlockDensity_posSemidef A hLpos hRpos n).isHermitian)) := by
  have ht := tendsto_reducedPureBlockState A hSimple hSpec hR hL hLR n
  refine tendsto_vonNeumannEntropy
    (fun M ↦ reducedPureBlockState_posSemidef A (n + M) n (Nat.le_add_right n M))
    (chainBlockDensity_posSemidef A hLpos hRpos n) ?_
    (trace_chainBlockDensity A hR hLR n) ht
  have h1 := (continuous_id.matrix_trace.tendsto _).comp ht
  rw [id, trace_chainBlockDensity A hR hLR] at h1
  filter_upwards [h1.eventually_ne one_ne_zero] with M hM
  refine reducedPureBlockState_trace A (n + M) n (Nat.le_add_right n M) fun h0 ↦ hM ?_
  change (reducedPureBlockState A (n + M) n (Nat.le_add_right n M)).trace = 0
  rw [reducedPureBlockState_eq_gram, h0, _root_.inv_zero, zero_smul, Matrix.trace_zero]

/-- **The entropy of a long block is finite.** The entropy `S_n` of `n` sites of the infinite chain
converges for `n → ∞` to `2 S(√L R √L)`; the eigenvalues of `√L R √L` are those of `L R`, the
entanglement spectrum of one cut. Source: CPGSV21, lines 442 and 901. -/
theorem tendsto_vonNeumannEntropy_chainBlockDensity (hLpos : L.PosSemidef) (hRpos : R.PosSemidef) :
    Tendsto (fun n ↦ vonNeumannEntropy (chainBlockDensity A L R n)
        (chainBlockDensity_posSemidef A hLpos hRpos n).isHermitian) atTop
      (𝓝 (2 * vonNeumannEntropy (CFC.sqrt L * R * CFC.sqrt L)
        (sqrt_mul_mul_sqrt_posSemidef hRpos L).isHermitian)) := by
  have hLL : CFC.sqrt L * CFC.sqrt L = L := CFC.sqrt_mul_sqrt_self L hLpos.nonneg
  have hRR : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hRpos.nonneg
  have hLH : (CFC.sqrt L)ᴴ = CFC.sqrt L :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian
  have hRH : (CFC.sqrt R)ᴴ = CFC.sqrt R :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  set K := (CFC.sqrt L)ᵀ ⊗ₖ CFC.sqrt R with hK
  have hKK : K * K = Lᵀ ⊗ₖ R := by
    rw [hK, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, hLL, hRR]
  have hKH : Kᴴ = K := by
    rw [hK, Matrix.conjTranspose_kronecker, hRH,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, hLH]
  let P (n : ℕ) := physicalMatrix (Kraus.block A n)
  have hpos (n : ℕ) : (K * ((P n)ᴴ * P n) * K).PosSemidef := by
    simpa only [hKH] using
      (Matrix.posSemidef_conjTranspose_mul_self (P n)).mul_mul_conjTranspose_same K
  have h1 (n : ℕ) : chainBlockDensity A L R n = (P n * K) * (K * (P n)ᴴ) := by
    rw [chainBlockDensity, ← hKK]; simp only [P, Matrix.mul_assoc]
  have h2 (n : ℕ) : (K * (P n)ᴴ) * (P n * K) = K * ((P n)ᴴ * P n) * K := by
    simp only [Matrix.mul_assoc]
  have hent (n : ℕ) : vonNeumannEntropy (K * ((P n)ᴴ * P n) * K) (hpos n).isHermitian =
      vonNeumannEntropy (chainBlockDensity A L R n)
        (chainBlockDensity_posSemidef A hLpos hRpos n).isHermitian := by
    rw [vonNeumannEntropy_congr (h1 n) _
        (h1 n ▸ (chainBlockDensity_posSemidef A hLpos hRpos n).isHermitian),
      vonNeumannEntropy_mul_comm (P n * K) (K * (P n)ᴴ) _
        (by rw [h2]; exact (hpos n).isHermitian),
      vonNeumannEntropy_congr (h2 n) _ (hpos n).isHermitian]
  have htr (n : ℕ) : (K * ((P n)ᴴ * P n) * K).trace = 1 := by
    rw [← h2, Matrix.trace_mul_comm, ← h1, trace_chainBlockDensity A hR hLR]
  have hlim : Tendsto (fun n ↦ K * ((P n)ᴴ * P n) * K) atTop
      (𝓝 ((CFC.sqrt L * R * CFC.sqrt L)ᵀ ⊗ₖ (CFC.sqrt R * L * CFC.sqrt R))) := by
    have h := ((tendsto_conjTranspose_physicalMatrix_mul A hSimple hSpec hR hL hLR).const_mul
      K).mul_const K
    rwa [hK, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul,
      ← Matrix.transpose_mul, ← Matrix.mul_assoc] at h
  have hM := sqrt_mul_mul_sqrt_posSemidef hRpos L
  have hM' := sqrt_mul_mul_sqrt_posSemidef hLpos R
  have ht : (CFC.sqrt L * R * CFC.sqrt L).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hLL, hLR]
  have ht' : (CFC.sqrt R * L * CFC.sqrt R).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRR, Matrix.trace_mul_comm, hLR]
  have htT : (CFC.sqrt L * R * CFC.sqrt L)ᵀ.trace = 1 := by rw [Matrix.trace_transpose, ht]
  have hkey := tendsto_vonNeumannEntropy hpos (hM.transpose.kronecker hM')
    (Eventually.of_forall htr) (by rw [Matrix.trace_kronecker, htT, ht', one_mul]) hlim
  refine (hkey.congr hent).trans_eq ?_
  have e1 : CFC.sqrt L * R * CFC.sqrt L =
      (CFC.sqrt L * CFC.sqrt R) * (CFC.sqrt R * CFC.sqrt L) := by
    rw [Matrix.mul_assoc _ (CFC.sqrt R), ← Matrix.mul_assoc (CFC.sqrt R), hRR, Matrix.mul_assoc]
  have e2 : (CFC.sqrt R * CFC.sqrt L) * (CFC.sqrt L * CFC.sqrt R) =
      CFC.sqrt R * L * CFC.sqrt R := by
    rw [Matrix.mul_assoc _ (CFC.sqrt L), ← Matrix.mul_assoc (CFC.sqrt L), hLL, Matrix.mul_assoc]
  have hswap : vonNeumannEntropy _ hM.isHermitian = vonNeumannEntropy _ hM'.isHermitian := by
    rw [vonNeumannEntropy_congr e1 _ (e1 ▸ hM.isHermitian),
      vonNeumannEntropy_mul_comm _ _ _ (e2.symm ▸ hM'.isHermitian),
      vonNeumannEntropy_congr e2 _ hM'.isHermitian]
  rw [vonNeumannEntropy_kronecker hM.transpose hM' htT ht',
    Entropy.vonNeumannEntropy_transpose hM.isHermitian, ← hswap, two_mul]

end Limit

end MPSTensor
