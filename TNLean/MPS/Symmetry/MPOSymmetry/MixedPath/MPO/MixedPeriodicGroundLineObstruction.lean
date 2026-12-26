/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointAdjointObstruction
import Mathlib.RingTheory.PiTensorProduct
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# A periodic ground-line obstruction for the mixed generator

For the explicit mixed generator of the nine-dimensional example, its periodic adjoint
takes the proposed mixed MPS outside its span for every interior parameter and ring length
at least three. Two cyclic words distinguish the vectors at all such lengths. A Hermitian
Hamiltonian commuting with the generator also commutes with its adjoint, so this MPS cannot
span a simple eigenspace. The conclusion concerns the prescribed generator and state.

Source context: arXiv:2203.12563v3, Section 5.7, and
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`.
-/

@[expose] public section

open scoped Matrix
open MPOTensor MPTensor

namespace MPSTensor.MPOSymmetry.MixedEndpointAdjointObstruction

noncomputable section

local notation "Aₘ" => mixedEndpointInterpolation (D₀ := 2) (D₁ := 1) endpoint scalarEndpoint

private abbrev adjointTensor (t : ℝ) : MPSTensor 9 6 :=
  actTensor (physicalAdjointTensor mixedMPO) (Aₘ t)

private theorem mixed_probe_letters (t : ℝ) :
    Aₘ t 0 = (1 - (t : ℂ)) • !![2, -2, 0; 1, -1, 0; 0, 0, 0] ∧
    Aₘ t 2 = (t : ℂ) • Matrix.single 0 2 1 ∧
    Aₘ t 5 = (t : ℂ) • Matrix.single 1 2 1 ∧
    Aₘ t 6 = (1 - (t : ℂ)) • Matrix.single 2 0 1 ∧
    Aₘ t 7 = (1 - (t : ℂ)) • Matrix.single 2 1 1 ∧
    Aₘ t 8 = (t : ℂ) • Matrix.single 2 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [mixedEndpointInterpolation_eq_smul] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    first
    | exact (mul_zero _).trans (mul_zero _).symm
    | norm_num [bondInterpolationWeight, mixedEndpointBase, mixedEndpointLetter,
      endpoint, scalarEndpoint, endpointCoefficients, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks, Matrix.single_apply, finProdFinEquiv, finSumFinEquiv, Fin.divNat,
      Fin.modNat, Fin.addCases, Matrix.one_apply]

private theorem adjoint_probe_columns (j : Fin 9) :
    physicalAdjointTensor mixedMPO (0, j) =
      (if j = 0 then Matrix.single 0 0 1 else 0) ∧
    physicalAdjointTensor mixedMPO (2, j) =
      (if j = 2 then Matrix.single 0 1 3 else if j = 5 then Matrix.single 0 1 (-4) else 0) ∧
    physicalAdjointTensor mixedMPO (6, j) =
      (if j = 6 then Matrix.single 1 0 3 else if j = 7 then Matrix.single 1 0 2 else 0) ∧
    physicalAdjointTensor mixedMPO (8, j) =
      (if j = 8 then Matrix.single 1 1 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext α β <;>
    fin_cases j <;> fin_cases α <;> fin_cases β <;>
    first
    | exact star_zero ℂ
    | norm_num [physicalAdjointTensor, mixedMPO, mixedEndpointMPO, mixedEndpointMPOLetter,
      mixedEndpointPhysicalEquiv, endpointMPO, scalarMPO, physicalInvolution, virtualInvolution,
      Matrix.single_apply, Matrix.diagonal_apply, finSumFinEquiv, finProdFinEquiv, Fin.addCases,
      Fin.divNat, Fin.modNat, Matrix.one_apply, Fin.sum_univ_one]

private abbrev topLeftLetter : Matrix (Fin 6) (Fin 6) ℂ :=
  !![2, -2, 0, 0, 0, 0;
     1, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

private theorem acted_probe_letters (t : ℝ) :
    adjointTensor t 0 = (1 - (t : ℂ)) • topLeftLetter ∧
    adjointTensor t 2 = (t : ℂ) • (Matrix.single 0 5 3 + Matrix.single 1 5 (-4)) ∧
    adjointTensor t 6 = (1 - (t : ℂ)) • (Matrix.single 5 0 3 + Matrix.single 5 1 2) ∧
    adjointTensor t 8 = (t : ℂ) • Matrix.single 5 5 1 := by
  obtain ⟨h0, h2, h5, h6, h7, h8⟩ := mixed_probe_letters t
  have col0 := fun j ↦ (adjoint_probe_columns j).1
  have col2 := fun j ↦ (adjoint_probe_columns j).2.1
  have col6 := fun j ↦ (adjoint_probe_columns j).2.2.1
  have col8 := fun j ↦ (adjoint_probe_columns j).2.2.2
  have hsub (a b : Fin 2) (i j : Fin 3) (c d : ℂ) :
      (Matrix.kroneckerMap (· * ·) (Matrix.single a b c) (Matrix.single i j d)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm =
      Matrix.single (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) (c * d) := by
    rw [Matrix.kroneckerMap_single_single _ _ _ _ _ (fun _ ↦ zero_mul _) (fun _ ↦ mul_zero _),
      Matrix.submatrix_single_equiv]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [adjointTensor, actTensor_apply, col0, col2, col6, col8, Fin.sum_univ_succ] <;>
    norm_num [Matrix.zero_kronecker, h0, h2, h5, h6, h7, h8, Matrix.submatrix_add, hsub]
  · ext i j
    fin_cases i <;> fin_cases j <;> first | exact zero_mul _ | exact one_mul _
  · rw [mul_comm (t : ℂ) 3, mul_comm (t : ℂ) 4]; rfl
  · rw [mul_comm _ (3 : ℂ), mul_comm _ (2 : ℂ)]; rfl
  · rfl

private theorem raw_probe_product (t : ℝ) :
    Kraus.evalWord (Aₘ t) [6, 0, 2] =
      (2 * (t : ℂ) * (1 - (t : ℂ))^2) • Matrix.single 2 2 1 := by
  obtain ⟨h0, h2, _, h6, _, _⟩ := mixed_probe_letters t
  simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, h0, h2, h6,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.single_mul_mul_single,
    Matrix.smul_single, smul_eq_mul]
  congr 1
  norm_num
  ring

private theorem adjoint_probe_product (t : ℝ) :
    Kraus.evalWord (adjointTensor t) [6, 0, 2] =
      (56 * (t : ℂ) * (1 - (t : ℂ))^2) • Matrix.single 5 5 1 := by
  obtain ⟨h0, h2, h6, _⟩ := acted_probe_letters t
  simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, h0, h2, h6,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, add_mul, mul_add,
    Matrix.single_mul_mul_single, ← Matrix.single_add, Matrix.smul_single,
    smul_eq_mul]
  congr 1
  norm_num [topLeftLetter]
  ring

private theorem probe_coefficient {α : Type*} {i : α} {D : ℕ} (A : MPTensor α (Fin D))
    (k : Fin D) (z c : ℂ) (w : List α) (hz : A i = z • Matrix.single k k 1)
    (hc : Kraus.evalWord A w = c • Matrix.single k k 1) (m : ℕ) :
    MPTensor.coeff A (List.replicate m i ++ w) = z ^ m * c := by
  have h (n : ℕ) : Kraus.evalWord A (List.replicate n i ++ w) =
      (z^n * c) • Matrix.single k k 1 := by
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, Kraus.evalWord_cons, hz, ih,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_single_same]
      simp only [one_mul, smul_smul, pow_succ]
      congr 1
      ring
  rw [MPTensor.coeff, h, Matrix.trace_smul, Matrix.trace_single_eq_same]
  simp

private theorem edge_probe_three {α : Type*} {i : α} {D : ℕ} (A : MPTensor α (Fin D))
    (k : Fin D) (z : ℂ) (h : A i = z • Matrix.single k k 1) :
    Kraus.evalWord A [i, i, i] = z^3 • Matrix.single k k 1 := by
  simp [Kraus.evalWord_cons, h, pow_succ, mul_assoc]

private theorem coeff_of_mpv_smul {α : Type*} {D E N : ℕ} {A : MPTensor α (Fin D)}
    {B : MPTensor α (Fin E)} {c : ℂ} (h : (fun σ : Fin N → α ↦ mpv B σ) = c • fun σ ↦ mpv A σ)
    (w : List α) (hw : w.length = N) : coeff B w = c * coeff A w := by
  subst N
  simpa only [Pi.smul_apply, smul_eq_mul, mpv, List.ofFn_get] using congrFun h w.get

/-- The original periodic vector and the vector obtained by applying the adjoint have
the same all-scalar coefficient. Their other test coefficients differ by the factors
`2` and `56`, at every length `m + 3`, including the endpoint parameters.
Source context: arXiv:2203.12563v3, Section 5.7, and
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`. -/
theorem mixedMPO_adjoint_probe_coefficients (t : ℝ) (m : ℕ) :
    let w := List.replicate m (8 : Fin 9)
    let B := actTensor (physicalAdjointTensor mixedMPO) (Aₘ t)
    let z : ℂ := t
    coeff (Aₘ t) (w ++ [8, 8, 8]) = z ^ m * z ^ 3 ∧
      coeff B (w ++ [8, 8, 8]) = z ^ m * z ^ 3 ∧
      coeff (Aₘ t) (w ++ [6, 0, 2]) = z ^ m * (2 * z * (1 - z) ^ 2) ∧
      coeff B (w ++ [6, 0, 2]) = z ^ m * (56 * z * (1 - z) ^ 2) := by
  have h8raw := (mixed_probe_letters t).2.2.2.2.2
  have h8adj := (acted_probe_letters t).2.2.2
  exact ⟨probe_coefficient _ _ _ _ _ h8raw (edge_probe_three _ _ _ h8raw) m,
    probe_coefficient _ _ _ _ _ h8adj (edge_probe_three _ _ _ h8adj) m,
    probe_coefficient _ _ _ _ _ h8raw (raw_probe_product t) m,
    probe_coefficient _ _ _ _ _ h8adj (adjoint_probe_product t) m⟩

/-- At every interior parameter and every ring length at least three, the adjoint of the
prescribed periodic mixed generator does not preserve the mixed MPS line.
Source context: arXiv:2203.12563v3, Section 5.7, and
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`. -/
theorem mixedMPO_adjoint_not_proportional {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (N : ℕ) (hN : 3 ≤ N) :
    ¬ ∃ c : ℂ, (mpo mixedMPO N)ᴴ *ᵥ (fun σ ↦ mpv (Aₘ t) σ) =
      c • fun σ ↦ mpv (Aₘ t) σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rintro ⟨c, hc⟩
  have heq : (mpo mixedMPO (3 + m))ᴴ = mpo (physicalAdjointTensor mixedMPO) (3 + m) := by
    ext σ τ
    exact (mpo_physicalAdjointTensor mixedMPO _ σ τ).symm
  rw [heq, mpo_mulVec_mpv] at hc
  change (fun σ : Fin (3 + m) → Fin 9 ↦ mpv (adjointTensor t) σ) = _ at hc
  have hz : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ho : 1 - (t : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr ht'.ne')
  obtain ⟨h8raw, h8adj, hraw, hadj⟩ := mixedMPO_adjoint_probe_coefficients t m
  have eq8 := coeff_of_mpv_smul hc (List.replicate m 8 ++ [8, 8, 8]) (by simp; omega)
  rw [h8adj, h8raw] at eq8
  have hc1 : c = 1 := by
    exact (mul_left_injective₀ (mul_ne_zero (pow_ne_zero m hz) (pow_ne_zero 3 hz)))
      (eq8.symm.trans (one_mul _).symm)
  have hpair := coeff_of_mpv_smul hc (List.replicate m 8 ++ [6, 0, 2]) (by simp; omega)
  rw [hadj, hraw, hc1, one_mul] at hpair
  have hpair' := mul_left_cancel₀ (pow_ne_zero m hz) hpair
  have he := mul_right_cancel₀ (pow_ne_zero 2 ho) hpair'
  have hbad := mul_right_cancel₀ hz he
  norm_num at hbad

/-- A commuting Hermitian matrix cannot have the mixed periodic vector as a simple
eigenline. In particular it cannot have that line as its unique ground space.
Source context: arXiv:2203.12563v3, Section 5.7; documented in
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`. -/
theorem not_exists_hermitian_mixedMPO_simple_eigenline {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (N : ℕ) (hN : 3 ≤ N) :
    ¬ ∃ (H : Matrix (Fin N → Fin 9) (Fin N → Fin 9) ℂ) (E : ℂ),
      H.IsHermitian ∧ Commute H (mpo mixedMPO N) ∧
      H *ᵥ (fun σ ↦ mpv (Aₘ t) σ) = E • (fun σ ↦ mpv (Aₘ t) σ) ∧
      ∀ v, H *ᵥ v = E • v → ∃ c : ℂ, v = c • fun σ ↦ mpv (Aₘ t) σ := by
  rintro ⟨H, E, hH, hcomm, hEig, hline⟩
  apply mixedMPO_adjoint_not_proportional ht ht' N hN
  apply hline
  have hstar := congrArg Matrix.conjTranspose hcomm.eq
  simp only [Matrix.conjTranspose_mul, hH.eq] at hstar
  rw [Matrix.mulVec_mulVec, ← hstar, ← Matrix.mulVec_mulVec, hEig, Matrix.mulVec_smul]

end
end MPSTensor.MPOSymmetry.MixedEndpointAdjointObstruction
