/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import TNLean.MPS.Tensor
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Spectrum.Conjugation
import TNLean.MPS.Tensor.DirectSum.IrreducibleDecomposition
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Basic

/-!
# Periodic irreducible tensors have traceless letters

Let `B` be an irreducible tensor whose transfer map has spectral radius `r`. If the transfer map
has a further eigenvalue `μ ≠ r` of modulus `r`, then every matrix `B^i` has trace zero. Indeed, in
the gauge in which `r^{-1/2} B` is unital there is a unitary `U` with
`B^i U = (μ / r) U B^i` for all `i`, so that `tr B^i = (μ / r) tr B^i`.

This is the content of the cyclic decomposition of the peripheral spectrum (Wolf, Theorem 6.6) that
the exclusion of periodic vectors in arXiv:1606.00608, Proposition 4.13, lines 1888--1893, needs.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- Let `K` be a unital tensor with irreducible transfer map. For every peripheral eigenvalue `γ` of
the transfer map there is a unitary `U` with `K^i U = γ U K^i` for all `i`.

Source: Wolf, *Quantum Channels & Operations*, Theorem 6.6. -/
theorem exists_unitary_mul_eq_smul_of_mem_peripheralEigenvalues [NeZero D]
    (K : MPTensor α (Fin D)) (hUnital : Kraus.IsUnital K) (hIrr : IsIrreducibleMap (Kraus.mapLM K))
    {γ : ℂ} (hγ : γ ∈ peripheralEigenvalues (Kraus.mapLM K)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ i, K i * U = γ • (U * K i) := by
  classical
  obtain ⟨⟨U, hU⟩, hUγ⟩ := SchwarzMap.exists_peripheral_unitary (Kraus.mapLM K)
    (Kraus.isPositiveMap_mapLM K)
    (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital K hUnital)
    (Kraus.mapLM_isSchwarzMap K hUnital) hIrr hγ
  refine ⟨U, hU, fun i ↦ sub_eq_zero.1 ?_⟩
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hγγ : γ * star γ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hγ.2]
    simp
  have hK : ∑ j, K j * (K j)ᴴ = 1 := hUnital
  have hUγ' : ∑ j, K j * U * (K j)ᴴ = γ • U := by
    simpa only [Kraus.mapLM_apply, Kraus.map_apply] using hUγ
  have hUγ'' : ∑ j, K j * Uᴴ * (K j)ᴴ = star γ • Uᴴ := by
    simpa [Matrix.conjTranspose_sum, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hUγ'
  refine Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero
    (fun j ↦ K j * U - γ • (U * K j)) ?_ i
  have hterm : ∀ j, (K j * U - γ • (U * K j)) * (K j * U - γ • (U * K j))ᴴ =
      K j * (K j)ᴴ - star γ • (K j * U * (K j)ᴴ * Uᴴ) - γ • (U * (K j * Uᴴ * (K j)ᴴ)) +
        U * (K j * (K j)ᴴ) * Uᴴ := by
    intro j
    have h1 : K j * U * (Uᴴ * (K j)ᴴ) = K j * (K j)ᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, h1,
      mul_comm (star γ), hγγ, one_smul, Matrix.mul_assoc]
    abel
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, hK, hUγ', hUγ'', Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hUU, hγγ, mul_comm (star γ), one_smul, Matrix.mul_one]
  abel

/-- **Periodic irreducible tensors have traceless letters.** Let `B` be irreducible with
`E_B(ρ) = r ρ` for a positive definite `ρ` and `r > 0`. If the transfer map `E_B` has an eigenvalue
`μ ≠ r` with `|μ| = r`, then `tr B^i = 0` for all `i`.

Source: arXiv:1606.00608, lines 225--230 and 1888--1893; Wolf, *Quantum Channels & Operations*,
Theorem 6.6. -/
theorem trace_eq_zero_of_norm_eigenvalue_eq (B : MPTensor α (Fin D))
    (hIrr : Kraus.IsIrreducibleFamily B) {ρ : Matrix (Fin D) (Fin D) ℂ} {r : ℝ} (hρ : ρ.PosDef)
    (hr : 0 < r) (hfix : Kraus.mapLM B ρ = (r : ℂ) • ρ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Kraus.mapLM B) μ) (hnorm : ‖μ‖ = r) (hne : μ ≠ r) (i : α) :
    (B i).trace = 0 := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact Matrix.trace_fin_zero _
  have : NeZero D := ⟨hD.ne'⟩
  set S : Matrix (Fin D) (Fin D) ℂ := CFC.sqrt ρ with hS
  have hSdet : IsUnit S.det := Matrix.PosDef.isUnit_det_cfc_sqrt hρ
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set c : ℂ := (↑((Real.sqrt r)⁻¹) : ℂ) with hc
  have hcc : star c * c = (r : ℂ)⁻¹ := by
    rw [hc, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt hr.le, Complex.ofReal_inv]
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hcc ▸ inv_ne_zero hrC)
  set K : MPTensor α (Fin D) := Kraus.spectralUnitalGauge B r ρ
  have hKi : ∀ j, K j = c • (S⁻¹ * B j * S) := fun j ↦ rfl
  -- The transfer map of the gauged tensor is similar to `r⁻¹ E_B`.
  have hmap : Kraus.mapLM K = similarityMap S ((r : ℂ)⁻¹ • Kraus.mapLM B) := by
    refine LinearMap.ext fun X ↦ ?_
    simp only [similarityMap, Kraus.mapLM_apply, Kraus.map_apply, hKi, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, ← Finset.smul_sum, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]
  have hγ : μ / r ∈ peripheralEigenvalues (Kraus.mapLM K) := by
    rw [hmap, peripheralEigenvalues_similarityMap_eq S hSdet.ne_zero]
    obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
    refine ⟨hasEigenvalue_of_eigenvector_eq _ _ X ?_ hX.2, ?_⟩
    · rw [LinearMap.smul_apply, hX.apply_eq_smul, smul_smul, div_eq_inv_mul]
    · rw [norm_div, hnorm, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  obtain ⟨U, hU, hKU⟩ := exists_unitary_mul_eq_smul_of_mem_peripheralEigenvalues K
    (Kraus.spectralUnitalGauge_isUnital_of_map_eigenvector B ρ r hρ hr hfix)
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K
      (isIrreducibleFamily_smul_conj B hIrr ((Matrix.isUnit_iff_isUnit_det S).2 hSdet) hc0)) hγ
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hK : (K i).trace = μ / r * (K i).trace := by
    calc (K i).trace = (Uᴴ * (K i * U)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc,
            show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hU, Matrix.mul_one]
      _ = μ / r * (K i).trace := by
          rw [hKU, Matrix.mul_smul, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_smul,
            smul_eq_mul]
  have hK0 : (K i).trace = 0 := by
    by_contra h0
    exact hne ((div_eq_one_iff_eq hrC).1 (mul_right_cancel₀ h0 (by rw [one_mul, ← hK])))
  have hB : (K i).trace = c * (B i).trace := by
    rw [hKi, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mul]
  exact (mul_eq_zero.1 (hB.symm.trans hK0)).resolve_left hc0

end MPSTensor
