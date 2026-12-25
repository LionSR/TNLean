/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.Algebra.TracePowers
import TNLean.MPS.CanonicalForm.Periodic.Blocking.Spectrum
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.UnitalCanonicalSpectrum
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import QICLean.Channel.Schwarz.Closure
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Multiplicities of the peripheral eigenvalues of a periodic block

Every peripheral eigenvalue of the transfer map \(\mathcal E_A\) of an irreducible block of
spectral radius one and period \(m\) has multiplicity one, and every peripheral eigenvalue of
\(\mathcal E_A^p\) has multiplicity \(\gcd(m,p)\). Multiplicities are algebraic: they are dimensions
of maximal generalized eigenspaces.

The multiplicities are read off from traces of powers. The trace of \(\mathcal E_A^N\) is the
squared norm of the matrix product vector of length \(N\), which a similarity leaves unchanged, so
no normalization of the block is needed.

## Main results

* `MPSTensor.IsSpectrallyPeriodic.finrank_maxGenEigenspace_eq_one`.
* `MPSTensor.IsSpectrallyPeriodic.finrank_maxGenEigenspace_pow`.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix Product States: Theory
  and Applications*, arXiv:1708.00029, lines 257, 404 and 451.
-/

public section

open MPTensor
open scoped Matrix ComplexOrder

/-- The trace-pairing adjoint of an endomorphism has the same trace. -/
private theorem Matrix.trace_traceAdjointMap {n : ℕ}
    (T : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    LinearMap.trace ℂ _ (Matrix.traceAdjointMap T) = LinearMap.trace ℂ _ T := by
  rw [Matrix.linearMap_trace_eq_sum_apply_single, Matrix.linearMap_trace_eq_sum_apply_single,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h := Matrix.trace_traceAdjointMap_mul T (Matrix.single j i 1) (Matrix.single i j 1)
  simpa [Matrix.trace_mul_single, Matrix.trace_single_mul] using h

/-- A `p`-th power of an `m`-th root of unity is the `p`-th power of exactly `gcd m p` of them. -/
private theorem Complex.card_filter_pow_eq {m p : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : z ^ (m / m.gcd p) = 1) :
    ((Polynomial.nthRootsFinset m (1 : ℂ)).filter (· ^ p = z)).card = m.gcd p := by
  classical
  obtain ⟨w, hw, rfl⟩ := (Complex.image_pow_setOf_pow_eq_one hm).ge hz
  replace hw : w ^ m = 1 := hw
  have hw0 : w ≠ 0 := by rintro rfl; simp [hm.ne'] at hw
  have hg : 0 < m.gcd p := Nat.gcd_pos_of_pos_left p hm
  rw [← (Complex.isPrimitiveRoot_exp _ hg.ne').card_nthRootsFinset]
  refine (Finset.card_bij (fun x _ ↦ w * x) ?_ (fun _ _ _ _ h ↦ mul_left_cancel₀ hw0 h) ?_).symm
  · intro x hx
    rw [Polynomial.mem_nthRootsFinset hg] at hx
    obtain ⟨a, ha⟩ := m.gcd_dvd_left p
    obtain ⟨b, hb⟩ := m.gcd_dvd_right p
    have h1 : x ^ m = 1 := by rw [ha, pow_mul, hx, one_pow]
    have h2 : x ^ p = 1 := by rw [hb, pow_mul, hx, one_pow]
    simp [Polynomial.mem_nthRootsFinset hm, mul_pow, hw, h1, h2]
  · intro y hy
    simp only [Finset.mem_filter, Polynomial.mem_nthRootsFinset hm] at hy
    refine ⟨w⁻¹ * y, ?_, by field_simp⟩
    rw [Polynomial.mem_nthRootsFinset hg]
    have hwp : w ^ p ≠ 0 := pow_ne_zero _ hw0
    exact pow_gcd_eq_one.mpr ⟨by simp [mul_pow, hw, hy.1], by simp [mul_pow, hy.2, hwp]⟩

namespace MPSTensor

variable {α : Type*} [Fintype α] {D m : ℕ}

/-- **Every peripheral eigenvalue of an irreducible block of spectral radius one has multiplicity
one.** The conjugate transposes of the trace-preserving normalization of the block form a unital
irreducible family, and its transfer map has the same traces of powers as that of the block.

Source: arXiv:1708.00029, line 257. -/
theorem IsSpectrallyPeriodic.finrank_maxGenEigenspace_eq_one {A : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) {z : ℂ} (hz : z ^ m = 1) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) z) = 1 := by
  have : NeZero D := ⟨hA.bondDim_ne_zero⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp [hA.period_pos.ne'] at hz
  obtain ⟨σ, -, -, hG, hB⟩ := hA.exists_isPeriodic_tpGauge
  set B := Kraus.tpGauge A σ
  have hT : Matrix.traceAdjointMap (Kraus.mapLM B) = Kraus.mapLM fun i ↦ (B i)ᴴ :=
    Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose B
  have htrace (k : ℕ) (_ : 0 < k) : LinearMap.trace ℂ _ (Kraus.mapLM A ^ k) =
      ∑ _ : Unit, LinearMap.trace ℂ _ ((Kraus.mapLM fun i ↦ (B i)ᴴ) ^ k) := by
    rw [Fintype.sum_unique, ← hT, ← Matrix.traceAdjointMap_pow, Matrix.trace_traceAdjointMap,
      ← Kraus.mixedMapLM_self, ← Kraus.mixedMapLM_self, trace_mixedMapLM_pow_eq_mpvOverlap,
      trace_mixedMapLM_pow_eq_mpvOverlap]
    simp only [mpvOverlap, GaugeEquiv.sameMPV hG k]
  rw [Module.End.finrank_maxGenEigenspace_eq_sum_of_trace_pow_eq (Kraus.mapLM A)
    (fun _ : Unit ↦ Kraus.mapLM fun i ↦ (B i)ᴴ) htrace hz0, Fintype.sum_unique]
  refine finrank_maxGenEigenspace_eq_one_of_isUnital
    (Kraus.isUnital_conjTranspose hB.leftCanonical)
    (Kraus.isIrreducibleMap_mapLM_conjTranspose B
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hB.irreducible)) ?_
  rw [Kraus.peripheralEigenvalues_mapLM_conjTranspose, hB.peripheral_eq]
  exact ⟨star z, by rw [Set.mem_ofPred_eq, ← star_pow, hz, star_one], star_star z⟩

/-- **Every peripheral eigenvalue of the `p`-th power of the transfer map has multiplicity
`gcd m p`.** It is the `p`-th power of exactly `gcd m p` peripheral eigenvalues of the transfer map,
each of multiplicity one.

Source: arXiv:1708.00029, line 404 for `p = m` and line 451 for arbitrary `p`. -/
theorem IsSpectrallyPeriodic.finrank_maxGenEigenspace_pow {A : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) {p : ℕ} (hp : 0 < p) {z : ℂ}
    (hz : z ^ (m / m.gcd p) = 1) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A ^ p) z) = m.gcd p := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp [(Nat.div_gcd_pos_of_pos_left p hA.period_pos).ne'] at hz
  have hset : (Polynomial.nthRootsFinset m (1 : ℂ)).filter (· ^ p = z) =
      (LinearMap.charpoly (Kraus.mapLM A)).roots.toFinset.filter (· ^ p = z) := by
    ext w
    simp only [Finset.mem_filter, Polynomial.mem_nthRootsFinset hA.period_pos,
      Multiset.mem_toFinset, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    refine and_congr_left fun hwz ↦ ?_
    have hwn : ‖w‖ = 1 := by
      refine Complex.norm_eq_one_of_pow_eq_one (n := p * (m / m.gcd p)) ?_
        (Nat.mul_pos hp (Nat.div_gcd_pos_of_pos_left p hA.period_pos)).ne'
      rw [pow_mul, hwz, hz]
    exact (Set.ext_iff.mp hA.peripheral_eq w).symm.trans (and_iff_left hwn)
  rw [Module.End.finrank_maxGenEigenspace_pow _ _ hz0, ← hset,
    Finset.sum_congr rfl fun x hx ↦ hA.finrank_maxGenEigenspace_eq_one
      ((Polynomial.mem_nthRootsFinset hA.period_pos 1).1 (Finset.mem_filter.1 hx).1),
    Finset.sum_const, smul_eq_mul, mul_one, Complex.card_filter_pow_eq hA.period_pos hz]

end MPSTensor
