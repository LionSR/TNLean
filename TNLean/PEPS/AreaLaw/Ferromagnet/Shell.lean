/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.PairCost

/-!
# Entropy left after observing a shell

The first register is the shell. Conditioning on it can increase a particular
correlation. The averaged conditional covariance, however, is bounded by
the unconditional one. For a null shell the row and its weight are both zero.
-/

@[expose] public section

open Matrix ProbabilityTheory Entropy Real Finset
open scoped ComplexOrder

noncomputable section

namespace ManyBody.Ferromagnet

variable {σ α β ι κ : Type} [Fintype σ] [Fintype α] [Fintype β]

/-- Probability of an observed shell configuration. -/
def shellMass (p : σ × α → ℝ) (s : σ) := ∑ x, p (s, x)

variable [DistribLattice σ] [DistribLattice α] [DistribLattice β]

omit [Fintype σ] in
private theorem row_mtp {p : σ × α → ℝ} (hp : IsMTP2 p) (s : σ) :
    IsMTP2 (conditionalRow p s) :=
  ⟨hp.conditionalRow_nonneg s, hp.conditionalRow_holley le_rfl⟩

/-- Covariance after discarding the classical shell label. -/
def interiorCov (p : σ × α × β → ℝ) (t : LatticeHom α Bool) (u : LatticeHom β Bool) :=
  bitCov p ((t.comp LatticeHom.fst).comp LatticeHom.snd)
    (fun x ↦ if u x.2.2 then 1 else 0)

private theorem covariance_after {p : σ × α → ℝ} (hp : IsMTP2 p) (hn : ∑ x, p x = 1)
    (t : LatticeHom α Bool) (f : α → ℝ) (hf : Monotone f) :
    ∑ s, shellMass p s * bitCov (conditionalRow p s) t f ≤
      bitCov p (t.comp LatticeHom.snd) (fun x ↦ f x.2) := by
  let r := fun s ↦ ∑ y, conditionalRow p s y * f y
  have hs (x : σ × α) (h : 0 < p x) : 0 < shellMass p x.1 :=
    h.trans_le (single_le_sum (f := fun y ↦ p (x.1, y)) (fun _ _ ↦ hp.1 _) (mem_univ x.2))
  have hmono (x y : σ × α) (hx : 0 < p x) (hy : 0 < p y) (hxy : x ≤ y) :
      r x.1 ≤ r y.1 :=
    sum_mul_le_sum_mul_of_holley (hp.conditionalRow_nonneg x.1) (hp.conditionalRow_nonneg y.1)
      (conditionalRow_sum (hs x hx)) (conditionalRow_sum (hs y hy))
      (hp.conditionalRow_holley hxy.1) f f (fun _ _ _ _ h ↦ hf h)
  have hpos := bitCov_nonneg hp hn (t.comp LatticeHom.snd) (fun x ↦ r x.1) hmono
  have he : ∑ x, p x * r x.1 = ∑ x, p x * f x.2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ ↦ ?_
    dsimp only
    rw [← sum_mul]
    unfold r
    rw [mul_sum]
    exact sum_congr rfl fun y _ ↦ by rw [← mul_assoc, hp.mul_conditionalRow]
  refine le_of_eq_of_le (b := bitCov p (t.comp LatticeHom.snd) (fun x ↦ f x.2) -
    bitCov p (t.comp LatticeHom.snd) (fun x ↦ r x.1)) ?_ (sub_le_self _ hpos)
  simp only [bitCov, he, sub_sub_sub_cancel_right]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sub]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    change shellMass p s * (if t x then _ else _) = if t x then _ else _
    unfold shellMass
    split <;> simp only [mul_zero, ← mul_assoc, hp.mul_conditionalRow]
  · rw [← mul_assoc, bitMass, mul_sum (a := shellMass p s), sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    change shellMass p s * (if t x then _ else _) * r s = if t x then _ else _
    unfold shellMass
    split <;> simp only [mul_zero, zero_mul, hp.mul_conditionalRow]

/-- A single shell average is sufficient, even with zeros in the support. -/
theorem avg_crossCov_le {p : σ × α × β → ℝ} (hp : IsMTP2 p) (hn : ∑ x, p x = 1)
    (t : LatticeHom α Bool) (u : LatticeHom β Bool) :
    ∑ s, shellMass p s * crossCov (conditionalRow p s) t u ≤ interiorCov p t u := by
  apply covariance_after hp hn (t.comp LatticeHom.fst) (fun x : α × β ↦ if u x.2 then 1 else 0)
  intro x y hxy
  have h : u x.2 ≤ u y.2 := inf_eq_left.mp (by rw [← map_inf, inf_eq_left.mpr hxy.2])
  cases hx : u x.2 <;> cases hy : u y.2 <;> simp [hx, hy, show ¬true ≤ false by decide] at h ⊢

variable [DecidableEq α]

/-- Conditional entropy in nats at a fixed shell value. -/
def shellEntropy (p : σ × α × β → ℝ) (s : σ) :=
  vonNeumannEntropy (partialTraceRight
    (vecMulVec (sqrtAmplitude (conditionalRow p s)) (star (sqrtAmplitude (conditionalRow p s)))))
    (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian

/-- The conditional entropies in nats are controlled on average by the
unconditional threshold covariances between interior and exterior. -/
theorem avg_shellEntropy_le {p : σ × α × β → ℝ} (hp : IsMTP2 p) (hn : ∑ x, p x = 1)
    (S : ι → LatticeHom α Bool) (T : κ → LatticeHom β Bool) (I : Finset ι) (J : Finset κ)
    (hS : ∀ x y, (∀ i ∈ I, S i x = S i y) → x = y)
    (hT : ∀ x y, (∀ j ∈ J, T j x = T j y) → x = y) :
    ∑ s, shellMass p s * shellEntropy p s ≤
      ∑ i ∈ I, cappedBinaryEntropy (2 * ∑ j ∈ J, interiorCov p (S i) (T j)) := by
  let c := fun i s j ↦ crossCov (conditionalRow p s) (S i) (T j)
  have hsum : ∑ s, shellMass p s = 1 := (Fintype.sum_prod_type p).symm.trans hn
  have hc (i s j) : 0 ≤ c i s j := by
    rcases (hp.marginal.1 s).eq_or_lt with hs | hs
    · simp [c, crossCov, bitCov, bitMass, conditionalRow, ← hs]
    exact (row_mtp hp s).crossCov_nonneg (conditionalRow_sum hs) _ _
  refine le_trans (b := ∑ s, shellMass p s *
    ∑ i ∈ I, cappedBinaryEntropy (2 * ∑ j ∈ J, c i s j)) ?_ ?_
  · refine sum_le_sum fun s _ ↦ ?_
    rcases (hp.marginal.1 s).eq_or_lt with hs | hs
    · rw [show shellMass p s = 0 from hs.symm, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left
      ((row_mtp hp s).entropy_le (conditionalRow_sum hs) S T I J hS hT) hs.le
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  refine sum_cappedBinaryEntropy_le (shellMass p) (fun s ↦ ∑ j ∈ J, 2 * c i s j)
    (fun s ↦ hp.marginal.1 s) hsum
    (fun s ↦ sum_nonneg fun j _ ↦ mul_nonneg (by norm_num) (hc i s j)) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  simp_rw [mul_left_comm (shellMass p _) (2 : ℝ), ← mul_sum]
  exact mul_le_mul_of_nonneg_left (avg_crossCov_le hp hn _ _) (by norm_num)

end ManyBody.Ferromagnet
