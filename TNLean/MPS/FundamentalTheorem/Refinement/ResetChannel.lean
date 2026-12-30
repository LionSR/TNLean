/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
import QICLean.Channel.KrausMap.KrausMap
import TNLean.MPS.FundamentalTheorem.Refinement.PairedPreparation
import TNLean.MPS.FundamentalTheorem.Refinement.ResetFrame

/-!
# A square root for every replacement channel on at most `2D-2` letters

A measurement in a real sign frame is followed by preparation of a state
flat for the same measurement. The next outcome is uniform. Assigning
a sparse ensemble to each outcome therefore realizes an arbitrary
prescribed reset after two applications, even for nonuniform spectra.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace MPSTensor.Reset

variable {D n r : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Vec" => Fin D → ℂ

private theorem exists_ensemble (hD : 2 ≤ D) {ρ : Mat} (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) :
    ∃ (n r : ℕ) (f : Fin n → Vec) (b : Fin r → Fin n) (w : Fin r → ℝ) (u : Fin r → Vec),
      0 < n ∧ r ≤ 2 * D - 2 ∧ (∀ k, 0 ≤ w k) ∧
      (∑ j, vecMulVec (f j) (star (f j))) = (n : ℂ) • 1 ∧
      (∀ j, (∑ k, if b k = j then (w k : ℂ) else 0) = 1) ∧
      (∑ k, (w k : ℂ) • vecMulVec (u k) (star (u k))) = (n : ℂ) • ρ ∧
      ∀ k j, (vecMulVec (f j) (star (f j)) * vecMulVec (u k) (star (u k))).trace = 1 := by
  let U : Mat := hρ.1.eigenvectorUnitary
  let a := hρ.1.eigenvalues
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.1.eigenvectorUnitary
  have ha : ∑ i, a i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    exact hρ.1.trace_eq_sum_eigenvalues.symm.trans ht
  obtain ⟨n, f, hn, hm, hf, hsgn⟩ := exists_sign_frame hD hU
  let E i := vecMulVec (U.col i) (star (U.col i))
  let P (X : Mat) := ∃ u : Vec, X = vecMulVec u (star u) ∧
    ∀ j, (vecMulVec (f j) (star (f j)) * X).trace = 1
  have he (i) : P (E i) := by
    refine ⟨U.col i, rfl, fun j ↦ ?_⟩
    unfold E
    rw [frame_value]
    rcases hsgn i j with h | h <;> simp [h]
  have hp (i j) (_ : i ≠ j) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) :
      ∃ X Y, P X ∧ P Y ∧ X + Y = (2 - x) • E i + x • E j := by
    obtain ⟨u, v, hu, hv, h⟩ := exists_flat_pair (hsgn i) (hsgn j) hx hx'
    exact ⟨_, _, ⟨u, rfl, hu⟩, ⟨v, rfl, hv⟩, h⟩
  obtain ⟨r, b, w, X, hr, hw, hb, hs⟩ :=
    exists_paired_preparation (s := univ) (t := (univ : Finset (Fin n)))
      (x := fun i ↦ (n : ℝ) * a i) he hp (by simp; omega)
      (fun i _ ↦ mul_nonneg (by positivity) (hρ.eigenvalues_nonneg i))
      (by rw [← Finset.mul_sum, ha]; simp) (by simpa using hm)
  choose u hu hflat using fun k ↦ (hw k).2
  refine ⟨n, r, f, b, w, u, hn, by simpa using hr, fun k ↦ (hw k).1, hf, ?_, ?_, ?_⟩
  · intro j
    simpa [apply_ite Complex.ofReal] using congrArg Complex.ofReal (hb j)
  · have heq : ρ = ∑ i, (a i : ℂ) • E i := hρ.eq_sum_eigenvalue_smul_eigenprojector
    rw [heq, Finset.smul_sum]
    simpa only [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_natCast, smul_smul, hu]
      using hs
  · intro k j
    rw [← hu]
    exact hflat k j

private theorem prepare_one (u f : Vec) {p : ℝ} (hp : 0 ≤ p) (Y : Mat) :
    let K := (Real.sqrt p : ℂ) • vecMulVec u (star f)
    K * Y * Kᴴ = ((p : ℂ) * (vecMulVec f (star f) * Y).trace) • vecMulVec u (star u) := by
  dsimp only
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hp, conjTranspose_vecMulVec, star_star,
    vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, vecMulVec_mul,
    trace_vecMulVec, dotProduct_comm, smul_smul]

private theorem sum_by_outcome {b : Fin r → Fin n} {w : Fin r → ℝ}
    (hb : ∀ j, (∑ k, if b k = j then (w k : ℂ) else 0) = 1) (c : Fin n → ℂ) :
    ∑ k, (w k : ℂ) * c (b k) = ∑ j, c j := by
  calc
    _ = ∑ k, ∑ j, (if b k = j then (w k : ℂ) else 0) * c j := by simp [ite_mul]
    _ = _ := by rw [sum_comm]; simp only [← Finset.sum_mul, hb, one_mul]

/-- Every replacement channel on dimension `D ≥ 2` has a square root with
at most `2D-2` Kraus operators. No condition on the spectrum is needed. -/
theorem exists_channel_sq_reset (hD : 2 ≤ D) {ρ : Mat} (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) :
    ∃ G : Module.End ℂ Mat, IsChannel G ∧ Channel.choiRank G ≤ 2 * D - 2 ∧
      G ρ = ρ ∧ ∀ Y, G (G Y) = Y.trace • ρ := by
  obtain ⟨n, r, f, b, w, u, hn, hr, hw, hf, hb, hu, hflat⟩ := exists_ensemble hD hρ ht
  have hn' : (n : ℂ) ≠ 0 := by positivity
  let M j := vecMulVec (f j) (star (f j))
  let R k := vecMulVec (u k) (star (u k))
  let K k := (Real.sqrt (w k / n) : ℂ) • vecMulVec (u k) (star (f (b k)))
  let G := Kraus.mapLM K
  have hG (Y) : G Y = (n : ℂ)⁻¹ • ∑ k, ((w k : ℂ) * (M (b k) * Y).trace) • R k := by
    rw [show G = Kraus.mapLM K from rfl, Kraus.mapLM_apply, Kraus.map_apply, Finset.smul_sum]
    apply sum_congr rfl
    intro k _
    have h := prepare_one (u k) (f (b k)) (div_nonneg (hw k) (Nat.cast_nonneg n)) Y
    dsimp only at h
    unfold K
    rw [h, Complex.ofReal_div, Complex.ofReal_natCast, smul_smul]
    simp only [R, M, div_eq_inv_mul, mul_assoc]
  have hsum (Y : Mat) : ∑ j, (M j * Y).trace = (n : ℂ) * Y.trace := by
    rw [← trace_sum, ← Matrix.sum_mul, show ∑ j, M j = _ from hf,
      Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  have hread (Y : Mat) (j) : (M j * G Y).trace = Y.trace := by
    rw [hG]
    simp only [Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum,
      M, R, hflat, smul_eq_mul, mul_one]
    rw [sum_by_outcome hb (fun i ↦ (M i * Y).trace), hsum, inv_mul_cancel_left₀ hn']
  have htp (Y) : (G Y).trace = Y.trace := by
    apply mul_left_cancel₀ hn'
    rw [← hsum]
    simp only [hread, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs (Y) : G (G Y) = Y.trace • ρ := by
    rw [hG (G Y)]
    simp only [hread, mul_comm _ Y.trace, ← smul_smul, ← Finset.smul_sum]
    rw [show ∑ k, (w k : ℂ) • R k = _ from hu, smul_comm _ Y.trace, inv_smul_smul₀ hn']
  refine ⟨G, ⟨Kraus.isCPMap_mapLM K, htp⟩,
    (Channel.choiRank_le_of_hasKrausCard ⟨K, fun _ ↦ rfl⟩).trans hr, ?_, hs⟩
  have hh := hs (G ρ)
  rw [hs ρ, ht, one_smul, htp, ht, one_smul] at hh
  exact hh

end MPSTensor.Reset
