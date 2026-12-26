/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import TNLean.MPS.Tensor.VaryingBond.OpenMPS
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.PhysicalDGSharpApproximation
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.LargeGapComparison
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.FrustrationFreeLargeGap
import TNLean.MPS.Tensor.OpenMPS.NormalizedSequentialApproximation

/-!
# Single orthonormal matrix product state basis for a degenerate ground space

Applying the global normalized matrix product state approximation to the standard orthonormal basis
of the degenerate ground space `G` at accuracy `delta / (8 * (r + 1))` produces a single
`r`-dimensional subspace `V` of open-boundary matrix product states that is `delta`-close to `G`
in both directions and is chosen independently of any target vector. Every generator has bond
dimension at most `r * B`, and every vector of `V`—in particular its standard orthonormal basis—is
an open-boundary matrix product state of bond dimension at most `r ^ 2 * B`.

This supplies the ground-space basis formulation of Arad, Landau, Vazirani and Vidick,
arXiv:1602.08828v2, Theorem 4.9 (source lines 1048–1086) and line 288, in three forms:

* `TNLean.MPS.AreaLaw.exists_physical_dg_orthonormal_mps_basis`: capped gap `g = min gamma 1`.
* `TNLean.MPS.AreaLaw.exists_physical_dg_orthonormal_mps_basis_uncapped`: uncapped gap with the
  multiplier `max gamma 1 ≤ 1 + log r / log q`.
* `TNLean.MPS.AreaLaw.exists_physical_dg_orthonormal_mps_basis_of_isFrustrationFree`: uncapped gap
  with no rank-dependent multiplier for frustration-free chains.

**Local fix (parameter choice):** Independent scales replace the printed nonuniform prescription;
see `docs/paper-gaps/alvv16_approximation_parameters.tex`.

**Scope restriction (gap dependence):** The capped statement uses `min gamma 1`; the uncapped
general statement carries `max gamma 1 ≤ 1 + log r / log q`; the frustration-free statement removes
this factor via `gamma ≤ 2`. See `docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace Matrix

namespace TNLean.MPS.AreaLaw

/-- **Single orthonormal MPS basis for a degenerate ground space (capped gap).**
One universal constant `K > 0` constructs an `r`-dimensional subspace `V` of open-boundary
matrix product states that is `delta`-close to the full ground space `G` in both directions and is
independent of any target vector. Each generator has bond dimension at most `r * B`, and every
vector of `V`—in particular its standard orthonormal basis—has bond dimension at most `r ^ 2 * B`.
Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9 (source lines 1048–1086) and line 288. -/
theorem exists_physical_dg_orthonormal_mps_basis :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let r := Module.finrank ℂ G
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let eps := delta / (8 * ((r : ℝ) + 1))
      let a := 16 + Real.log (1 / g) + Real.log (128 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / delta)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log a) ∧
      let targetBasis := stdOrthonormalBasis ℂ G
      ∃ phi : Fin r → EuclideanSpace ℂ (Fin L → Fin q),
        (∀ i, ‖phi i‖ = 1 ∧ IsOpenMPS L q (r * B) (fun x ↦ phi i x) ∧
          ‖phi i - (targetBasis i : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2 ≤ eps / 2) ∧
      let F := targetBasis.toBasis.constr ℂ phi
      let V := LinearMap.range F
      Function.Injective F ∧ Module.finrank ℂ V = r ∧
        V = Submodule.span ℂ (Set.range phi) ∧
        Submodule.IsCloseTo delta V G ∧ Submodule.IsCloseTo delta G V ∧
        (∀ x ∈ V, IsOpenMPS L q (r ^ 2 * B) (fun w ↦ x w)) ∧
      let basis := stdOrthonormalBasis ℂ V
      ∀ i, IsOpenMPS L q (r ^ 2 * B)
        (fun w ↦ (basis i : EuclideanSpace ℂ (Fin L → Fin q)) w) := by
  classical
  obtain ⟨K, hK, hglobal⟩ := exists_physical_dg_normalized_isOpenMPS_approximation
  refine ⟨K, hK, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G r g u
    delta hdelta hdelta1 eps a
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have heps1 : eps ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((r : ℝ) + 1))).mpr
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hdelta1, hr]
  obtain ⟨B, hB, hlogB, hvec⟩ :=
    hglobal L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap eps heps heps1
  have hscale : 16 * ((L : ℝ) + 1) / eps = 128 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / delta := by
    dsimp only [eps]
    field_simp
    ring
  rw [hscale] at hlogB
  with_reducible refine ⟨B, hB, hlogB, ?_⟩
  with_reducible_and_instances
    exact exists_orthonormal_mps_basis_of_single_vector_mps G (D := r * B)
      (show r * (r * B) = r ^ 2 * B by ring) hdelta hdelta1 fun ψ hψG hψ ↦ by
        obtain ⟨φ, hφ, hmps, _hoverlap, hdist⟩ := hvec ψ (by with_reducible exact hψG) hψ
        with_reducible exact ⟨φ, hφ, hmps, hdist⟩

/-- **Single orthonormal MPS basis for a degenerate ground space (uncapped gap).**
Retains the uncapped gap `gamma` up to the multiplier `max gamma 1 ≤ 1 + log r / log q` in the
logarithmic bond bound. Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9 (source lines 1048–1086)
and line 288. -/
theorem exists_physical_dg_orthonormal_mps_basis_uncapped :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let r := Module.finrank ℂ G
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      max gamma 1 ≤ 1 + Real.log (r : ℝ) / Real.log q ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let eps := delta / (8 * ((r : ℝ) + 1))
      let a := 16 + Real.log (1 / g) + Real.log (128 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / delta)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        K * max gamma 1 *
          (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log a) ∧
      let targetBasis := stdOrthonormalBasis ℂ G
      ∃ phi : Fin r → EuclideanSpace ℂ (Fin L → Fin q),
        (∀ i, ‖phi i‖ = 1 ∧ IsOpenMPS L q (r * B) (fun x ↦ phi i x) ∧
          ‖phi i - (targetBasis i : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2 ≤ eps / 2) ∧
      let F := targetBasis.toBasis.constr ℂ phi
      let V := LinearMap.range F
      Function.Injective F ∧ Module.finrank ℂ V = r ∧
        V = Submodule.span ℂ (Set.range phi) ∧
        Submodule.IsCloseTo delta V G ∧ Submodule.IsCloseTo delta G V ∧
        (∀ x ∈ V, IsOpenMPS L q (r ^ 2 * B) (fun w ↦ x w)) ∧
      let basis := stdOrthonormalBasis ℂ V
      ∀ i, IsOpenMPS L q (r ^ 2 * B)
        (fun w ↦ (basis i : EuclideanSpace ℂ (Fin L → Fin q)) w) := by
  classical
  with_reducible_and_instances
    obtain ⟨K, hK, hunc⟩ := ALVV.exists_physical_dg_normalized_isOpenMPS_approximation_uncapped
  refine ⟨K, hK, ?_⟩
  intro L q Φ h0 h1 mu nu gamma hgamma H hH hmu hnu hmunu hgap G r g u
  obtain ⟨hmax, hglobal⟩ := hunc L q Φ h0 h1 mu nu gamma hgamma hmu hnu hmunu hgap
  with_reducible refine ⟨hmax, ?_⟩
  intro delta hdelta hdelta1 eps a
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have heps1 : eps ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((r : ℝ) + 1))).mpr
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hdelta1, hr]
  obtain ⟨B, hB, hlogB, hvec⟩ := hglobal eps heps heps1
  have hscale : 16 * ((L : ℝ) + 1) / eps = 128 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / delta := by
    dsimp only [eps]
    field_simp
    ring
  rw [hscale] at hlogB
  with_reducible refine ⟨B, hB, hlogB, ?_⟩
  with_reducible_and_instances
    exact exists_orthonormal_mps_basis_of_single_vector_mps G (D := r * B)
      (show r * (r * B) = r ^ 2 * B by ring) hdelta hdelta1 fun ψ hψG hψ ↦ by
        obtain ⟨φ, hφ, hmps, _hoverlap, hdist⟩ := hvec ψ (by with_reducible exact hψG) hψ
        with_reducible exact ⟨φ, hφ, hmps, hdist⟩

/-- **Single orthonormal MPS basis for a frustration-free degenerate ground space (uncapped gap).**
Uses the sharp frustration-free gap bound `gamma ≤ 2` to remove the multiplier `max gamma 1` from
the logarithmic bond bound. Supporting ALVV, arXiv:1602.08828v2, Theorem 4.9 (source lines
1048–1086) and line 288. -/
theorem exists_physical_dg_orthonormal_mps_basis_of_isFrustrationFree :
    ∃ K : ℝ, 0 < K ∧
      ∀ (L q : ℕ),
      ∀ (Φ : ManyBody.BondInteraction L q)
        (h0 : ∀ i, 0 ≤ Φ.term i) (_h1 : ∀ i, Φ.term i ≤ 1)
        (_hff : Φ.IsFrustrationFree) (mu nu gamma : ℝ),
      0 < gamma →
      let H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Φ.hamiltonian
      let hH : H.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      mu ∈ spectrum ℝ H → nu ∈ spectrum ℝ H → mu < nu →
      (∀ z ∈ spectrum ℝ H, z = mu ∨ mu + gamma ≤ z) →
      let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues mu
      let r := Module.finrank ℂ G
      let g := min gamma 1
      let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      let eps := delta / (8 * ((r : ℝ) + 1))
      let a := 16 + Real.log (1 / g) + Real.log (128 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / delta)
      ∃ B : ℕ, 1 ≤ B ∧
      Real.log (B : ℝ) ≤
        K * (u ^ 3 / gamma + (1 / gamma) ^ (1 / 4 : ℝ) * a ^ (3 / 4 : ℝ) * u) *
          (1 + Real.log a) ∧
      let targetBasis := stdOrthonormalBasis ℂ G
      ∃ phi : Fin r → EuclideanSpace ℂ (Fin L → Fin q),
        (∀ i, ‖phi i‖ = 1 ∧ IsOpenMPS L q (r * B) (fun x ↦ phi i x) ∧
          ‖phi i - (targetBasis i : EuclideanSpace ℂ (Fin L → Fin q))‖ ^ 2 ≤ eps / 2) ∧
      let F := targetBasis.toBasis.constr ℂ phi
      let V := LinearMap.range F
      Function.Injective F ∧ Module.finrank ℂ V = r ∧
        V = Submodule.span ℂ (Set.range phi) ∧
        Submodule.IsCloseTo delta V G ∧ Submodule.IsCloseTo delta G V ∧
        (∀ x ∈ V, IsOpenMPS L q (r ^ 2 * B) (fun w ↦ x w)) ∧
      let basis := stdOrthonormalBasis ℂ V
      ∀ i, IsOpenMPS L q (r ^ 2 * B)
        (fun w ↦ (basis i : EuclideanSpace ℂ (Fin L → Fin q)) w) := by
  classical
  with_reducible_and_instances
    obtain ⟨K, hK, hffGlobal⟩ :=
      ALVV.exists_physical_dg_normalized_isOpenMPS_approximation_of_isFrustrationFree
  refine ⟨K, hK, ?_⟩
  intro L q Φ h0 h1 hff mu nu gamma hgamma H hH hmu hnu hmunu hgap G r g u
    delta hdelta hdelta1 eps a
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have heps1 : eps ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((r : ℝ) + 1))).mpr
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith only [hdelta1, hr]
  with_reducible_and_instances
    obtain ⟨B, hB, hlogB, hvec⟩ :=
      hffGlobal L q Φ h0 h1 hff mu nu gamma hgamma hmu hnu hmunu hgap eps heps heps1
  have hscale : 16 * ((L : ℝ) + 1) / eps = 128 * ((L : ℝ) + 1) * ((r : ℝ) + 1) / delta := by
    dsimp only [eps]
    field_simp
    ring
  rw [hscale] at hlogB
  with_reducible refine ⟨B, hB, hlogB, ?_⟩
  with_reducible_and_instances
    exact exists_orthonormal_mps_basis_of_single_vector_mps G (D := r * B)
      (show r * (r * B) = r ^ 2 * B by ring) hdelta hdelta1 fun ψ hψG hψ ↦ by
        obtain ⟨φ, hφ, hmps, _hoverlap, hdist⟩ := hvec ψ (by with_reducible exact hψG) hψ
        with_reducible exact ⟨φ, hφ, hmps, hdist⟩

end TNLean.MPS.AreaLaw
