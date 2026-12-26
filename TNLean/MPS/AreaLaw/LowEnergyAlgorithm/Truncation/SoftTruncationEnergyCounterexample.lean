/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Analysis.Real.SoftTruncation
import QICLean.ManyBody.ReflectionPositivity.OnSite

/-!
# The energy estimate for soft truncation is not uniform

Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Lemma `lem:exp-approx`, equation
`eq:exp-approx-0` (lines 1195–1201), assert that a normalized eigenvector `ψ` of a chain
Hamiltonian `H = H_J + H_J̄` with eigenvalue `λ` satisfies
`λ - ⟨ψ, H̃ ψ⟩ ≤ O((λ - ε) ^ m / (m t ^ (m - 1)))`, where `H̃` replaces `H_J` by its soft truncation
and `ε` is the sum of the regional ground energies.

On three qubits let `h₁ = |0⟩⟨0|` and `h₂ = |v⟩⟨v|`, both on the middle qubit, with `⟨0|v⟩ = c`.
The ground energy of `h₁ + h₂` is `λ = 1 - c`, and a ground vector has energy `λ / 2` for `h₁`. The
soft truncation multiplies the projection `h₁` by a number below one, so the energy decreases by a
constant multiple of `λ`. As `c → 1` this is not bounded by a multiple of `λ ^ m`, `m ≥ 2`.

See `docs/paper-gaps/alvv16_soft_truncation_energy_estimate.tex`, which also gives an example with
terms that act nontrivially on both sites of their bonds.
-/

public section

open Matrix ManyBody
open scoped ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

/-- The soft truncation is strictly below the identity at `1`. -/
private theorem softTruncation_one_lt {t : ℝ} (m : ℕ) (ht : 0 < t) :
    Real.softTruncation t m 1 < 1 := by
  have h := (Real.softTruncation_bounds t (m + 1) 1 ht (by omega) zero_le_one).2.1
  have hu : 0 < 1 - Real.exp (-(1 / t)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact neg_neg_of_pos (by positivity)
  rw [Real.softTruncation, Finset.sum_range_succ, mul_add] at h
  have : 0 < t * ((1 - Real.exp (-(1 / t))) ^ (m + 1) / (m + 1 : ℝ)) := by positivity
  rw [Real.softTruncation]
  linarith

/-- A nonzero projection on the middle qubit of three has a normalized fixed vector. -/
private theorem exists_unit_fixed {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : R * R = R) (hR0 : R ≠ 0) :
    ∃ x : (Fin 3 → Fin 2) → ℂ, star x ⬝ᵥ x = 1 ∧
      onSite (X := fun _ : Fin 3 ↦ Fin 2) 1 R *ᵥ x = x := by
  have hE : onSite (X := fun _ : Fin 3 ↦ Fin 2) 1 R ≠ 0 := fun h ↦ hR0 <| by
    ext i j
    have := congrFun (congrFun h (fun _ ↦ i)) (Function.update (fun _ ↦ i) 1 j)
    rw [onSite_apply, ite_eq_left fun y hy ↦ by rw [Function.update_of_ne hy]] at this
    simpa using this
  obtain ⟨y, hy⟩ : ∃ y, onSite (X := fun _ : Fin 3 ↦ Fin 2) 1 R *ᵥ y ≠ 0 := by
    by_contra! h
    exact hE (Matrix.ext_of_mulVec_single fun i ↦ by rw [h, zero_mulVec])
  set z := onSite (X := fun _ : Fin 3 ↦ Fin 2) 1 R *ᵥ y with hz
  have hfix : onSite (X := fun _ : Fin 3 ↦ Fin 2) 1 R *ᵥ z = z := by
    rw [hz, mulVec_mulVec, ← map_mul, hR]
  -- Normalize the fixed vector.
  have hpos : 0 < star z ⬝ᵥ z := dotProduct_star_self_pos_iff.mpr hy
  obtain ⟨N, hN, hNz⟩ : ∃ N : ℝ, 0 < N ∧ (N : ℂ) = star z ⬝ᵥ z :=
    RCLike.pos_iff_exists_ofReal.mp hpos
  refine ⟨(((√N)⁻¹ : ℝ) : ℂ) • z, ?_, by rw [mulVec_smul, hfix]⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, ← hNz, smul_eq_mul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  norm_cast
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel₀ hN.ne']

/-- The functional calculus of a projection for a function vanishing at zero. -/
private theorem cfc_proj_eq {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : IsStarProjection P) {f : ℝ → ℝ} (hf : f 0 = 0) : cfc f P = f 1 • P := by
  have hcongr : cfc f P = cfc (fun x ↦ f 1 * x) P := cfc_congr fun x hx ↦ by
    rcases hP.isIdempotentElem.spectrum_subset ℝ hx with rfl | hx
    · simp [hf]
    · rw [Set.mem_singleton_iff.mp hx, mul_one]
  rw [hcongr, cfc_const_mul_id (f 1) P hP.isSelfAdjoint]

/-- **The first energy estimate of `lem:exp-approx` is false** (ALVV, arXiv:1602.08828v2,
equation `eq:exp-approx-0`, lines 1195–1201). For all integers `t ≥ m ≥ 2` and every constant `C`
there is a chain of three qubits with terms `0 ≤ h₁, h₂ ≤ 1`, each of ground energy zero, and a
normalized eigenvector `ψ` of `H = h₁ + h₂` with eigenvalue `λ > 0`, such that replacing `h₁` by its
soft truncation decreases the energy of `ψ` by more than `C λ ^ m / (m t ^ (m - 1))`. -/
theorem exists_softTruncation_energy_defect_gt {m t : ℕ} (hm : 2 ≤ m) (hmt : m ≤ t) (C : ℝ) :
    ∃ Φ : BondInteraction 3 2,
      (∀ i, 0 ≤ Φ.term i ∧ Φ.term i ≤ 1 ∧ ∃ x, x ≠ 0 ∧ Φ.term i *ᵥ x = 0) ∧
      ∃ (ψ : (Fin 3 → Fin 2) → ℂ) (lam : ℝ), star ψ ⬝ᵥ ψ = 1 ∧ 0 < lam ∧
        Φ.hamiltonian *ᵥ ψ = (lam : ℂ) • ψ ∧
        C * (lam ^ m / (m * t ^ (m - 1))) <
          lam - (star ψ ⬝ᵥ (cfc (Real.softTruncation t m) (Φ.term 0) + Φ.term 1) *ᵥ ψ).re := by
  have ht : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  set a : ℝ := 1 - Real.softTruncation t m 1
  have ha : 0 < a := sub_pos.mpr (softTruncation_one_lt m ht)
  have hden : 0 < (m : ℝ) * t ^ (m - 1) := by positivity
  set K : ℝ := |C| / (m * t ^ (m - 1))
  have hK : 0 ≤ K := by positivity
  -- The eigenvalue `lam = 1 - c`.
  obtain ⟨lam, hlam0, hlam1, hlamK⟩ : ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ K * lam < a / 2 := by
    refine ⟨min (1 / 2) (a / (4 * (K + 1))), by positivity, by
      linarith [min_le_left (1 / 2 : ℝ) (a / (4 * (K + 1)))], ?_⟩
    have h1 := min_le_right (1 / 2 : ℝ) (a / (4 * (K + 1)))
    rw [le_div_iff₀ (by positivity)] at h1
    have h0 : 0 < min (1 / 2 : ℝ) (a / (4 * (K + 1))) := by positivity
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * s = 1 - (1 - lam) ^ 2 :=
    ⟨√(1 - (1 - lam) ^ 2), Real.mul_self_sqrt (by nlinarith)⟩
  have hsC : (s : ℂ) * s = 1 - (1 - lam) ^ 2 := by exact_mod_cast congrArg (Complex.ofReal) hs
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![(1 - lam) ^ 2, (1 - lam) * s; (1 - lam) * s, s * s]
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![lam / 2, -s / 2; -s / 2, 1 - lam / 2]
  have hP : IsStarProjection P := ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, star_apply]⟩
  have hQ : IsStarProjection Q := ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q] <;> grind, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, star_apply]⟩
  have hR : R * R = R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R] <;> grind
  have hPQR : (P + Q) * R = (lam : ℂ) • R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, R] <;> grind
  have hRPR : R * P * R = ((lam / 2 : ℝ) : ℂ) • R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, R] <;> grind
  have hRh : Rᴴ = R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, conjTranspose_apply]
  let E := onSite (X := fun _ : Fin 3 ↦ Fin 2) 1
  let T : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![P, Q]
  have hT : ∀ i, IsStarProjection (T i) := Fin.forall_fin_two.mpr ⟨hP, hQ⟩
  have hT1 : ∀ i, 1 - T i ≠ 0 := by
    refine Fin.forall_fin_two.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [T, P] using congrFun (congrFun h 1) 1
    · have h0 : ((1 - lam) ^ 2 : ℂ) = 1 := by
        simpa [T, Q] using congrFun (congrFun (sub_eq_zero.mp h).symm 0) 0
      have h1 : (1 - lam) ^ 2 = 1 := by exact_mod_cast h0
      nlinarith
  let Φ : BondInteraction 3 2 :=
    { term i := E (T i)
      mem i := supportedOperators_mono (D := {1}) (by
        rw [Finset.singleton_subset_iff, mem_interval]
        have : (1 : Fin 3).val = 1 := rfl
        omega) (onSite_mem_supportedOperators (X := fun _ : Fin 3 ↦ Fin 2) 1 (T i)) }
  have hR0 : R ≠ 0 := fun h ↦ hlam0.ne' (by simpa [R] using congrFun (congrFun h 0) 0)
  obtain ⟨ψ, hψ, hfix⟩ := exists_unit_fixed hR hR0
  have hev : Φ.hamiltonian *ᵥ ψ = (lam : ℂ) • ψ := by
    have hH : Φ.hamiltonian = E (P + Q) := by
      rw [map_add]
      exact Fin.sum_univ_two _
    rw [hH]
    nth_rw 1 [← hfix]
    rw [mulVec_mulVec, ← map_mul, hPQR, map_smul, smul_mulVec, hfix]
  have hPψ : star ψ ⬝ᵥ E P *ᵥ ψ = ((lam / 2 : ℝ) : ℂ) := by
    have hstar : star ψ = star ψ ᵥ* E R := by
      conv_lhs => rw [← hfix]
      rw [star_mulVec, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, hRh]
    rw [hstar]
    nth_rw 2 [← hfix]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, hRPR, map_smul,
      smul_mulVec, hfix, dotProduct_smul, hψ, smul_eq_mul, mul_one]
  refine ⟨Φ, fun i ↦ ⟨((hT i).map E).nonneg, ((hT i).map E).le_one, ?_⟩, ψ, lam, hψ, hlam0, hev, ?_⟩
  · obtain ⟨x, hx, hxfix⟩ := exists_unit_fixed (hT i).one_sub.isIdempotentElem (hT1 i)
    refine ⟨x, fun h ↦ by simp [h] at hx, ?_⟩
    change E (T i) *ᵥ x = 0
    rw [← hxfix, mulVec_mulVec, ← map_mul, mul_sub, mul_one, (hT i).isIdempotentElem.eq, sub_self,
      map_zero, zero_mulVec]
  · -- The energy decreases by `a lam / 2`.
    have hdefect : lam - (star ψ ⬝ᵥ (cfc (Real.softTruncation t m) (Φ.term 0) + Φ.term 1) *ᵥ ψ).re =
        a * (lam / 2) := by
      have hcfc : cfc (Real.softTruncation t m) (Φ.term 0) = Real.softTruncation t m 1 • E P :=
        cfc_proj_eq (hP.map E) (by simp [Real.softTruncation])
      have hsplit : cfc (Real.softTruncation t m) (Φ.term 0) + Φ.term 1 =
          Φ.hamiltonian - ((a : ℝ) : ℂ) • E P := by
        rw [hcfc, show Φ.hamiltonian = E P + Φ.term 1 from Fin.sum_univ_two _]
        simp only [a, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, Complex.coe_smul]
        abel
      rw [hsplit, sub_mulVec, dotProduct_sub, hev, smul_mulVec, dotProduct_smul, dotProduct_smul,
        hψ, hPψ, smul_eq_mul, smul_eq_mul, mul_one]
      norm_cast
      ring
    rw [hdefect]
    have hpow : lam ^ m ≤ lam ^ 2 := pow_le_pow_of_le_one hlam0.le hlam1.le hm
    calc C * (lam ^ m / (m * t ^ (m - 1))) ≤ |C| * (lam ^ 2 / (m * t ^ (m - 1))) := by
          gcongr
          exact le_abs_self C
      _ = K * lam * lam := by simp only [K]; ring
      _ < a / 2 * lam := by gcongr
      _ = a * (lam / 2) := by ring

end TNLean.MPS.AreaLaw
