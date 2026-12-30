/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
public import TNLean.MPS.FundamentalTheorem.Refinement.OrthogonalInputRank
public import TNLean.MPS.FundamentalTheorem.Refinement.SectorDynamics
public import TNLean.MPS.FundamentalTheorem.Refinement.SectorProjection
import QICLean.Channel.KrausMap.CompletelyPositiveClosure

/-!
# Cost of the asymptotic dynamics at each time

The Choi rank of the projected dynamics is the sum of a known recurrent
contribution and the rank on the remaining input corner. The recurrent
part always dominates the linear budget for one step, even when the
multiplicities change around cycles.
-/

@[expose] public section

/-!
## Kraus cost of transmitting a noiseless subsystem

A full reset uses one independent Kraus operator for each pair of
noisy coordinates on an edge, irrespective of the dimension of the
quantum state carried along that edge. The resulting quadratic cost
dominates the linear cost of the two-step construction. This gives the
rank comparison needed for the reverse direction of
arXiv:1708.00029, Theorem 4.1, lines 812--818, on the recurrent subspace.
-/

noncomputable section

open Matrix Finset

namespace MPSTensor.SectorTransport

variable {κ : Type} {D : ℕ} {m d : κ → ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {π : κ → κ} {U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ}

private def resetKraus (W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ)
    (w : ∀ i, Fin (m i) → ℝ) (π : κ → κ)
    (U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ)
    (x : (i : κ) × (Fin (m i) × Fin (m (π i)))) : Matrix (Fin D) (Fin D) ℂ :=
  let ⟨i, a, b⟩ := x
  (Real.sqrt (w i a) : ℂ) • (slice W i a * U i * (slice W (π i) b)ᴴ)

variable [DecidableEq κ]

private theorem linearIndependent_resetKraus [Finite κ] (hW : W.IsIsometry)
    (hd : ∀ i, 0 < d i) (hw : ∀ i a, 0 < w i a) (hU : ∀ i, (U i).IsIsometry) :
    LinearIndependent ℂ (resetKraus W w π U) := by
  let := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨i, a, b⟩
  have h := congrArg (fun M ↦ (slice W i a)ᴴ * M * slice W (π i) b) hc
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul] at h
  rw [sum_eq_single (⟨i, a, b⟩ : (k : κ) × (Fin (m k) × Fin (m (π k))))] at h
  · have ha : (slice W i a)ᴴ * slice W i a = 1 := slice_isIsometry hW _ _
    have hb : (slice W (π i) b)ᴴ * slice W (π i) b = 1 := slice_isIsometry hW _ _
    have hr : (Real.sqrt (w i a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hw i a)).ne'
    have hu : U i ≠ 0 := by
      have := NeZero.of_pos (hd (π i))
      intro h0
      have he : (U i)ᴴ * U i = 1 := hU i
      simp [h0] at he
    simp only [resetKraus, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ha,
      Matrix.one_mul] at h
    rw [Matrix.mul_assoc, hb, Matrix.mul_one] at h
    exact (smul_eq_zero.mp h).resolve_right (smul_ne_zero hr hu)
  · rintro ⟨j, u, v⟩ _ hne
    simp only [resetKraus, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
    by_cases hij : i = j
    · subst j
      by_cases hau : a = u
      · subst u
        have hvb : v ≠ b := by
          rintro rfl
          exact hne rfl
        rw [Matrix.mul_assoc _ (slice W (π i) v)ᴴ, slice_orthogonal_of_ne hW hvb]
        simp
      · rw [slice_orthogonal_of_ne hW hau]
        simp
    · rw [slice_orthogonal hW hij]
      simp
  · simp

variable [Fintype κ]

/-- The exact Choi rank for a reset followed by a permutation of the
noiseless registers. -/
theorem choiRank_of_reset (hW : W.IsIsometry) (hd : ∀ i, 0 < d i)
    (hw : ∀ i a, 0 < w i a) (hU : ∀ i, (U i).IsIsometry)
    {E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (he : ∀ Y, E Y = embed W w fun i ↦ U i * noiseless W Y (π i) * (U i)ᴴ) :
    Channel.choiRank E = ∑ i, m i * m (π i) := by
  have heq : E = Kraus.mapLM (resetKraus W w π U) := by
    apply LinearMap.ext
    intro Y
    simp only [he, Kraus.mapLM_apply, Kraus.map_apply, Fintype.sum_sigma,
      Fintype.sum_prod_type, embed, assemble, noiseless, Matrix.mul_sum, Matrix.sum_mul,
      Finset.smul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    simp only [resetKraus, read, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hw i a).le, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [heq, Channel.choiRank_mapLM_eq_finrank_span,
    finrank_span_eq_card (linearIndependent_resetKraus hW hd hw hU)]
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]

omit [DecidableEq κ] in
/-- The total number of labels allowed by the sparse couplings
is independent of the permutation. -/
theorem linear_cost (hm : ∀ i, 0 < m i) (hπ : Function.Bijective π) :
    (∑ i, (m i + m (π i) - 1)) + Fintype.card κ = 2 * ∑ i, m i := by
  calc
    _ = ∑ i, (m i + m (π i) - 1 + 1) := by simp [sum_add_distrib]
    _ = ∑ i, (m i + m (π i)) := sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (by have := hm i; omega)
    _ = _ := by
      rw [sum_add_distrib, two_mul]
      exact congrArg _ (Equiv.sum_comp (Equiv.ofBijective π hπ) m)

omit [DecidableEq κ] in
/-- The sparse one-step cost fits the reset budget of every permutation. -/
theorem linear_cost_le_reset (hm : ∀ i, 0 < m i) (hπ : Function.Bijective π)
    {τ : κ → κ} (hτ : Function.Bijective τ) :
    ∑ i, (m i + m (π i) - 1) ≤ ∑ i, m i * m (τ i) := by
  have he := Nat.add_right_cancel ((linear_cost hm hπ).trans (linear_cost hm hτ).symm)
  rw [he]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Nat.sub_le_iff_le_add]
  nlinarith [hm i, hm (τ i)]

end MPSTensor.SectorTransport

/-!
## Cost of the asymptotic dynamics at each time
-/

open Matrix Finset

namespace MPSTensor.SectorTransport

variable {κ : Type} {m d : κ → ℕ} {D : ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ}
  {π : κ → κ} {U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ}
  {P F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
  [Fintype κ]

variable [DecidableEq κ]

/-- The rank contribution of recurrent inputs is exact. The other summand
only describes inputs in the orthogonal complement. -/
theorem choiRank_pow_projection (hF : IsChannel F) (hP : IsChannel P)
    (hW : W.IsIsometry) (hd : ∀ i, 0 < d i)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hfix : ∀ X, P (embed W w X) = embed W w X)
    (hran : ∀ Y, ∃ X, P Y = embed W w X) (hU : ∀ i, (U i).IsUnitaryBetween)
    (hact : ∀ X, F (embed W w X) = embed W w fun i ↦ U i * X (π i) * (U i)ᴴ)
    (n : ℕ) :
    Channel.choiRank (F ^ n * P) = (∑ i, m i * m (π^[n] i)) +
      Channel.choiRank (F ^ n * P * singleKrausMap (1 - sectorProj W)) := by
  have hcorner Y : P (singleKrausMap (sectorProj W) Y) = embed W w (noiseless W Y) := by
    rw [singleKrausMap_apply, sectorProj_hermitian, Matrix.mul_assoc,
      projection_sectorProj_mul hP hW hw hw₁ hfix hran]
    congr 1
    funext i
    simp only [noiseless, read, Matrix.mul_assoc, sectorProj_mul_slice hW]
  have hs : F ^ n * P * singleKrausMap (sectorProj W) +
      F ^ n * P * singleKrausMap (1 - sectorProj W) = F ^ n * P := by
    apply LinearMap.ext
    intro Y
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hcorner]
    rw [singleKrausMap_apply, conjTranspose_sub, conjTranspose_one, sectorProj_hermitian]
    rw [← map_add, ← projection_split hP hW hw hw₁ hfix hran]
  have hcp : IsCPMap (F ^ n * P) := (hF.cp.pow n).comp hP.cp
  have he := choiRank_add_complementary_inputs hcp hcp (sectorProj_sq hW)
  rw [hs] at he
  rw [he]
  congr 1
  apply choiRank_of_reset hW hd hw (fun i ↦ (isUnitaryBetween_pathProduct hU n i).1)
  intro Y
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hcorner, pow_embed hact]

/-- Each sector uses at least as many ambient dimensions as noisy basis states. -/
theorem linear_cost_bound (hW : W.IsIsometry) (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i)
    (hπ : Function.Bijective π) :
    ∑ i, (m i + m (π i) - 1) ≤ 2 * D - 1 := by
  have hcard := hW.card_le W
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at hcard
  have hsum : ∑ i, m i ≤ D := (sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hd i)).trans hcard
  by_cases h : Nonempty κ
  · have := linear_cost hm hπ
    have := Fintype.card_pos (α := κ)
    omega
  · have := not_nonempty_iff.mp h
    simp

/-- A faithful output supported on this corner forces it to be the whole space. -/
theorem sectorProj_eq_one_of_isUnit (hW : W.IsIsometry)
    {Y : Matrix (Fin D) (Fin D) ℂ} (hY : IsUnit Y) (h : ∃ X, Y = embed W w X) :
    sectorProj W = 1 := by
  obtain ⟨X, rfl⟩ := h
  apply hY.mul_right_cancel
  rw [Matrix.one_mul, embed, sectorProj_mul_assemble hW]

/-- The product of complementary dimensions cannot exceed one quarter
of the squared ambient dimension. -/
theorem corner_product_bound {h t : ℕ} (he : h + t = D) : h * t ≤ D ^ 2 / 4 := by
  have : 4 * (h * t) ≤ D ^ 2 := by
    rw [← he]
    nlinarith [sq_nonneg ((h : ℤ) - t)]
  omega

omit [DecidableEq κ] in
private theorem cost_for_sector (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i)
    (hπ : Function.Bijective π) (i : κ) :
    (∑ j, (m j + m (π j) - 1)) + 2 * d i ≤ 2 * (∑ j, m j * d j) + 1 := by
  have hdiff : (∑ j, m j) + d i ≤ (∑ j, m j * d j) + 1 := by
    have haux : ∑ j, (m j + (m j * d j - m j)) = ∑ j, m j * d j := by
      exact sum_congr rfl fun j _ ↦ Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (hd j))
    rw [sum_add_distrib] at haux
    have hi : m i * d i - m i ≤ ∑ j, (m j * d j - m j) :=
      single_le_sum (f := fun j ↦ m j * d j - m j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have : m i + d i ≤ m i * d i + 1 := by nlinarith [hm i, hd i]
    omega
  have : Nonempty κ := ⟨i⟩
  have := Fintype.card_pos (α := κ)
  have := linear_cost hm hπ
  omega

omit [DecidableEq κ] in
/-- The Fourier construction can exceed `2D-2` only for a single
scalar sector with full support. Such a projection is a reset. -/
theorem scalar_sector_of_excess {t : ℕ} (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i)
    (hπ : Function.Bijective π) (he : (∑ i, m i * d i) + t = D)
    (hex : D + (D - 2) < ∑ i, (m i + m (π i) - 1)) :
    2 ≤ D ∧ t = 0 ∧ (∃ i : κ, ∀ j, j = i) ∧ ∀ i, d i = 1 := by
  have hsum : ∑ i, m i ≤ ∑ i, m i * d i :=
    sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hd i)
  have hc := linear_cost hm hπ
  have hk : Nonempty κ := by
    by_contra! h
    simp at hex
  have := Fintype.card_pos (α := κ)
  refine ⟨by omega, by omega, Fintype.card_eq_one_iff.mp (by omega), fun i ↦ ?_⟩
  have := cost_for_sector hd hm hπ i
  have := hd i
  omega

omit [DecidableEq κ] in
/-- Sharing all transient labels can exceed the general bound only if the
recurrent part costs a single Kraus operator. -/
theorem cost_excess {t : ℕ} (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i)
    (hπ : Function.Bijective π) (he : (∑ i, m i * d i) + t = D)
    {r : κ → ℕ} (hr : ∀ i, r i ≤ t * d i)
    (hlin : (∑ i, (m i + m (π i) - 1)) ≤ D + (D - 2))
    (hex : max (D + (D - 2)) (D ^ 2 / 4) <
      (∑ i, (m i + m (π i) - 1)) + univ.sup r) :
    2 ≤ t ∧ ∑ i, (m i + m (π i) - 1) ≤ 1 := by
  by_cases hk : Nonempty κ
  swap
  · have := not_nonempty_iff.mp hk
    simp at hex
  obtain ⟨i, -, hi⟩ := Finset.sup_mem_of_nonempty (f := r) (univ_nonempty (α := κ))
  rw [← hi] at hex
  let h := ∑ j, m j * d j
  let L := ∑ j, (m j + m (π j) - 1)
  have hcost : L + 2 * d i ≤ 2 * h + 1 := cost_for_sector hd hm hπ i
  have hdle : d i ≤ h := (Nat.le_mul_of_pos_left _ (hm i)).trans
    (single_le_sum (f := fun j ↦ m j * d j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  have hb : h * t ≤ D ^ 2 / 4 := corner_product_bound he
  have hr' := hr i
  have hD := hd i
  have ht : 2 ≤ t := by
    by_contra! ha
    interval_cases t <;> simp only [zero_mul, one_mul] at hr' <;> omega
  refine ⟨ht, ?_⟩
  by_contra! hl
  have hh : d i < h := by omega
  rcases ht.eq_or_lt with h₂ | h₃
  · have hh : t * d i = 2 * d i := by rw [← h₂]
    omega
  · have hh' : t * d i + 2 * h + 1 ≤ h * t + 2 * d i := by nlinarith
    omega

end MPSTensor.SectorTransport
