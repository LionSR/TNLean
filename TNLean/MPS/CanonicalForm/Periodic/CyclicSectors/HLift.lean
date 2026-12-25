/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.FixedAdjoint
public import QICLean.Channel.Schwarz.AbstractMultiplicativeDomain
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.OrbitSum
import QICLean.Channel.FixedPoint.MeanErgodic.Cesaro
import QICLean.Channel.Peripheral.Irreducible.SectorPrimitivity
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Kraus.Transfer
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Irreducible.Growth.KernelDescent
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Basic

/-!
# Irreducibility of the period power on cyclic sectors

Let `T` be the adjoint transfer map of an irreducible trace-preserving tensor and `P` its
cyclic projections, `T (P (k + 1)) = P k`. An element supported on one sector and fixed by
`T ^ m` is recovered from its orbit sum, which is fixed by `T` and hence scalar. So the only
such elements are the multiples of `P k`, and `T ^ m` is irreducible on every sector corner.

## Main statements

* `hFixUpgrade_of_peripheral` — corner preservation for an adjoint transfer-map
  power upgrades to fixedness.
* `recover_supported_from_orbitSumProjection` — a sector-supported operator is
  recovered by compressing its orbit sum to the original sector.
* `cyclic_projection_mem_multiplicativeDomain`, `cyclic_projection_mul_left`
  and `cyclic_projection_mul_right` — every cyclic-sector projection lies in
  the multiplicative domain of the adjoint transfer map, which is therefore
  multiplicative against it on either side.
* `sector_supported_pow_fixed_eq_smul_projection` — a sector-supported fixed point of the
  period power is a multiple of the sector projection.
* `isIrreducibleOnCorner_of_cyclic_decomp_mps` — irreducibility of the period power on
  every sector corner.

## Tags

matrix product states, cyclic sectors, irreducibility
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix Finset Complex

namespace MPSTensor

variable {α : Type*} [Fintype α] {D m : ℕ}

/-- Fixed-point upgrade for the adjoint transfer map of an irreducible trace-preserving tensor.

If an orthogonal projection `Q` satisfies `PreservesCorner Q ((Kraus.mapLM A†)^m)`, then
`((Kraus.mapLM A†)^m) Q = Q`. The proof uses a positive definite fixed point `ρ` of
`Kraus.mapLM A`, the weighted trace identity `tr(ρ E†(X)) = tr(ρ X)`, and the PSD gap
`Q - E†^[m](Q) = Q * E†^[m](1 - Q) * Q`. -/
theorem hFixUpgrade_of_peripheral
    [NeZero D]
    {A : MPTensor α (Fin D)} {period : ℕ}
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) A))
    {Q : MatrixAlg D}
    (hQproj : IsOrthogonalProjection Q)
    (hQinv : PreservesCorner Q
      ((Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ period)) :
    ((Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ period) Q = Q := by
  classical
  let E : MatrixEnd D := Kraus.mapLM (ι := α) (n := Fin D) A
  let T : MatrixEnd D := Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)
  let F : MatrixEnd D := T ^ period
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  obtain ⟨ρ, hρ_psd, hρ_ne, hρ_fix⟩ :=
    IsPositiveMap.exists_posSemidef_fixedPoint (E := E)
      (Kraus.isPositiveMap_mapLM A)
      (Kraus.isTracePreservingMap_mapLM_of_isTP A hTP) hDpos
  have hρ_pd : ρ.PosDef :=
    posDef_of_posSemidef_eigenvector_irreducible E
      (Kraus.isPositiveMap_mapLM A) hIrr ρ 1 hρ_psd hρ_ne (by simpa using hρ_fix)
  have hT_cp : IsCPMap T := by
    simpa [T, Kraus.transferMap_apply, Kraus.map] using
      Kraus.isCPMap_mapLM (K := fun i => (A i)ᴴ)
  have hF_cp : IsCPMap F := by
    simpa [F] using (IsCPMap.pow (E := T) hT_cp period)
  have hpow_one : ∀ n : ℕ, (T ^ n) (1 : MatrixAlg D) = 1 := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        simpa [T, Kraus.transferMap_apply] using hTP
  have hF_one : F (1 : MatrixAlg D) = 1 := by
    simpa [F] using hpow_one period
  have htrace_step :
      ∀ X : MatrixAlg D, Matrix.trace (ρ * T X) = Matrix.trace (ρ * X) := by
    intro X
    calc
      Matrix.trace (ρ * T X)
          = Matrix.trace (Kraus.adjointMap (fun i => (A i)ᴴ) ρ * X) := by
              simpa [T, Kraus.transferMap_apply, Kraus.map, Kraus.adjointMap] using
                (Kraus.trace_mul_map_eq_trace_adjointMap_mul (K := fun i => (A i)ᴴ) ρ X)
      _ = Matrix.trace (E ρ * X) := by
            simp [E, Kraus.adjointMap]
      _ = Matrix.trace (ρ * X) := by rw [hρ_fix]
  have htrace_pow :
      ∀ n : ℕ, ∀ X : MatrixAlg D,
        Matrix.trace (ρ * ((T ^ n) X)) = Matrix.trace (ρ * X) := by
    intro n
    induction n with
    | zero =>
        intro X
        simp
    | succ n ih =>
        intro X
        rw [pow_succ', mul_apply_eq_comp]
        calc
          Matrix.trace (ρ * T ((T ^ n) X)) = Matrix.trace (ρ * ((T ^ n) X)) :=
            htrace_step ((T ^ n) X)
          _ = Matrix.trace (ρ * X) := ih X
  have hFQ_corner : Q * F Q * Q = F Q := by
    have h := hQinv (1 : MatrixAlg D)
    simpa [F, Matrix.mul_assoc, hQproj.2] using h
  have hOneSubQ_proj : IsOrthogonalProjection (1 - Q) :=
    hQproj.one_sub
  have hOneSubQ_psd : (1 - Q).PosSemidef := by
    have hpsd : ((1 - Q) * (1 - Q)ᴴ).PosSemidef :=
      Matrix.posSemidef_self_mul_conjTranspose (1 - Q)
    have hEq : (1 - Q) * (1 - Q)ᴴ = 1 - Q := by
      rw [hOneSubQ_proj.1.eq, hOneSubQ_proj.2]
    rwa [hEq] at hpsd
  have hFOneSubQ_psd : (F (1 - Q)).PosSemidef :=
    hF_cp.isPositiveMap (1 - Q) hOneSubQ_psd
  have hgap_eq : Q * F (1 - Q) * Q = Q - F Q := by
    rw [map_sub, hF_one]
    calc
      Q * (1 - F Q) * Q = Q * Q - Q * F Q * Q := by
        simp [Matrix.mul_assoc, mul_sub, sub_mul]
      _ = Q - F Q := by
        rw [hQproj.2, hFQ_corner]
  have hGap_psd : (Q - F Q).PosSemidef := by
    rw [← hgap_eq]
    simpa [hQproj.1.eq, Matrix.mul_assoc] using
      hFOneSubQ_psd.mul_mul_conjTranspose_same (B := Q)
  have htr_FQ : Matrix.trace (ρ * F Q) = Matrix.trace (ρ * Q) := by
    simpa [F] using htrace_pow period Q
  have htr_gap : Matrix.trace (ρ * (Q - F Q)) = 0 := by
    calc
      Matrix.trace (ρ * (Q - F Q))
          = Matrix.trace (ρ * Q) - Matrix.trace (ρ * F Q) := by
              rw [Matrix.mul_sub, Matrix.trace_sub]
      _ = 0 := by
            rw [htr_FQ]
            simp
  have hGap_zero : Q - F Q = 0 :=
    Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero hGap_psd hρ_pd htr_gap
  exact (sub_eq_zero.mp hGap_zero).symm

/-- Recover a sector-supported operator from its orbit sum by compressing the orbit sum back to
its original sector. -/
theorem recover_supported_from_orbitSumProjection
    [NeZero m]
    {T : MatrixEnd D}
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hcyclic : ∀ k : Fin m, T (P (k + 1)) = P k)
    (hMulLeft : ∀ k : Fin m, ∀ X : MatrixAlg D, T (P k * X) = T (P k) * T X)
    (hMulRight : ∀ k : Fin m, ∀ X : MatrixAlg D, T (X * P k) = T X * T (P k))
    {k : Fin m} {X : MatrixAlg D}
    (hXP : X * P k = X)
    (hPX : P k * X = X) :
    P k * orbitSumProjection (D := D) (m := m) T X * P k = X := by
  have hsupp :=
    orbit_iterate_supported_on_shifted_sector
      (T := T) (P := P) hcyclic hMulLeft hMulRight (k := k) (Q := X) hXP hPX
  have hPPair := pairwise_mul_zero_of_orthogonalProjection_sum_one (P := P) hPproj hPsum
  simp only [orbitSumProjection, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single (0 : Fin m)]
  · simp only [Fin.val_zero, pow_zero, one_apply_eq_self]
    calc
      P k * X * P k = X * P k := by rw [hPX]
      _ = X := hXP
  · intro l _ hne
    have hsupp_l := hsupp l
    have h_left : P (k - l) * (T ^ (l : ℕ)) X = (T ^ (l : ℕ)) X := hsupp_l.2
    have hPneq : (k - l : Fin m) ≠ k := by
      intro heq
      apply hne
      have hk0 : k - l = k - 0 := by simpa using heq
      exact sub_right_injective hk0
    have hP0 : P k * P (k - l) = 0 := hPPair (Ne.symm hPneq)
    calc
      P k * ((T ^ (l : ℕ)) X) * P k = P k * (P (k - l) * (T ^ (l : ℕ)) X) * P k := by
        rw [h_left]
      _ = (P k * P (k - l)) * ((T ^ (l : ℕ)) X) * P k := by
            rw [← mul_assoc (P k) (P (k - l)) ((T ^ (l : ℕ)) X)]
      _ = 0 * ((T ^ (l : ℕ)) X) * P k := by rw [hP0]
      _ = 0 := by simp
  · intro hmem
    exact absurd (Finset.mem_univ (0 : Fin m)) hmem

/-- Each cyclic projection lies in the multiplicative domain of the one-step
adjoint transfer map. -/
theorem cyclic_projection_mem_multiplicativeDomain
    {α : Type*} [Fintype α] {D m : ℕ} [NeZero D] [NeZero m]
    {A : MPTensor α (Fin D)}
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hcyclic :
      ∀ k : Fin m,
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k) :
    ∀ k : Fin m,
      P k ∈ SchwarzMap.multiplicativeDomain
        (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) := by
  have hUnital : Kraus.IsUnital (ι := α) (n := Fin D) (fun i => (A i)ᴴ) := by
    simpa [Kraus.IsUnital] using hTP
  have hSchwarz :
      IsSchwarzMap (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) :=
    Kraus.mapLM_isSchwarzMap (fun i => (A i)ᴴ) hUnital
  intro k
  have hPk_star : (P k)ᴴ = P k := (hPproj k).1.eq
  have hTPk_eq :
      Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P k) = P (k - 1) := by
    simpa [show k - 1 + 1 = k by abel] using hcyclic (k - 1)
  have hTPk_proj :
      IsOrthogonalProjection
        (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P k)) := by
    simpa [hTPk_eq] using hPproj (k - 1)
  rw [SchwarzMap.mem_multiplicativeDomain_iff _ hSchwarz]
  refine ⟨?_, ?_⟩ <;> rw [hPk_star, (hPproj k).2, hTPk_proj.2]

/-- The adjoint transfer map is multiplicative on the left of a cyclic
projection. -/
theorem cyclic_projection_mul_left
    {α : Type*} [Fintype α] {D m : ℕ} [NeZero D] [NeZero m]
    {A : MPTensor α (Fin D)}
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hcyclic :
      ∀ k : Fin m,
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k) :
    ∀ k : Fin m, ∀ X : MatrixAlg D,
      Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P k * X) =
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P k) *
          Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) X := by
  intro k X
  exact (cyclic_projection_mem_multiplicativeDomain (A := A) hTP P hPproj hcyclic k).2 X

/-- The adjoint transfer map is multiplicative on the right of a cyclic
projection. -/
theorem cyclic_projection_mul_right
    {α : Type*} [Fintype α] {D m : ℕ} [NeZero D] [NeZero m]
    {A : MPTensor α (Fin D)}
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hcyclic :
      ∀ k : Fin m,
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k) :
    ∀ k : Fin m, ∀ X : MatrixAlg D,
      Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (X * P k) =
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) X *
          Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P k) := by
  intro k X
  exact (cyclic_projection_mem_multiplicativeDomain (A := A) hTP P hPproj hcyclic k).1 X

/-- In an irreducible unital cyclic decomposition, any `T^m`-fixed element supported on one
sector is a scalar multiple of the corresponding sector projection.

The orbit sum `∑ l, T^[l](X)` is `T`-fixed, hence scalar by
`SchwarzMap.fixed_eq_scalar_of_irreducible_unital`; compressing that scalar orbit sum back to the
original
sector recovers `X`. -/
theorem sector_supported_pow_fixed_eq_smul_projection
    [NeZero D] [NeZero m]
    {A : MPTensor α (Fin D)}
    (hIrrAdj :
      IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hcyclic :
      ∀ k : Fin m,
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k)
    {k : Fin m} {X : MatrixAlg D}
    (hXP : X * P k = X)
    (hPX : P k * X = X)
    (hXfix :
      ((Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m) X = X) :
    ∃ c : ℂ, X = c • P k := by
  let T : MatrixEnd D := Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)
  let K : α → MatrixAlg D := fun i => (A i)ᴴ
  have hUnital : Kraus.IsUnital (ι := α) (n := Fin D) K := by
    simpa [Kraus.IsUnital, K] using hTP
  have hIrrAdjLM : IsIrreducibleMap (Kraus.mapLM K) := hIrrAdj
  have hOrbitFix :
      T (orbitSumProjection (D := D) (m := m) T X) =
        orbitSumProjection (D := D) (m := m) T X :=
    orbitSumProjection_fixed_of_pow_fix (T := T) (Q := X) (m := m) (by simpa [T] using hXfix)
  obtain ⟨c, hOrbitScalar⟩ :=
    SchwarzMap.fixed_eq_scalar_of_irreducible_unital
      (Kraus.mapLM K) (Kraus.isPositiveMap_mapLM K)
      (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital K hUnital)
      hIrrAdjLM (by simpa [T, K] using hOrbitFix)
  have hRecover :
      P k * orbitSumProjection (D := D) (m := m) T X * P k = X :=
    recover_supported_from_orbitSumProjection
      (D := D) (m := m) (T := T) P hPproj hPsum hcyclic
      (cyclic_projection_mul_left hTP P hPproj hcyclic)
      (cyclic_projection_mul_right hTP P hPproj hcyclic) hXP hPX
  refine ⟨c, ?_⟩
  calc
    X = P k * orbitSumProjection (D := D) (m := m) T X * P k := by
          symm
          exact hRecover
    _ = P k * (c • (1 : MatrixAlg D)) * P k := by rw [hOrbitScalar]
    _ = c • P k := by
          calc
            P k * (c • (1 : MatrixAlg D)) * P k = c • (P k * 1 * P k) := by
                  simp
            _ = c • P k := by simp [(hPproj k).2]

/-- In an irreducible trace-preserving cyclic decomposition, the period power of the adjoint
transfer map is irreducible on every sector corner: an invariant subprojection of `P k` is
fixed, hence equal to `c • P k`, and idempotency forces it to be `0` or `P k`. -/
theorem isIrreducibleOnCorner_of_cyclic_decomp_mps
    [NeZero D] {A : MPTensor α (Fin D)}
    [NeZero m]
    (hIrr :
      IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (P : Fin m → MatrixAlg D)
    (hPproj : ∀ k : Fin m, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hcyclic :
      ∀ k : Fin m,
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k) :
    ∀ k : Fin m,
      IsIrreducibleOnCorner
        (P k) ((Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m) := by
  intro k Q hQproj hQP hPQ hQinv
  have hQfix := hFixUpgrade_of_peripheral (A := A) hTP
    ((Kraus.isIrreducibleMap_mapLM_conjTranspose_iff A).mp hIrr) hQproj hQinv
  obtain ⟨c, rfl⟩ := sector_supported_pow_fixed_eq_smul_projection
    hIrr hTP P hPproj hPsum hcyclic hQP hPQ hQfix
  have hidem : (c * c - c) • P k = 0 := by
    simpa [sub_smul, smul_smul, (hPproj k).2, sub_eq_zero] using hQproj.2
  rcases smul_eq_zero.mp hidem with hc | hPk
  · rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc) with h | h
    · exact Or.inl (by rw [h, zero_smul])
    · exact Or.inr (by rw [sub_eq_zero.mp h, one_smul])
  · exact Or.inl (by rw [hPk, smul_zero])

end MPSTensor
