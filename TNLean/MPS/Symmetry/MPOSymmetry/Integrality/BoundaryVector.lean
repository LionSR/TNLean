/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.LeftCanonicalGauge
public import TNLean.MPS.FundamentalTheorem.Arbitrary.RankDensity
import QICLean.Algebra.Word.OrderedProduct

/-!
# Boundary vectors on which an operator tensor ends

Let `S` be an operator tensor with on-site dimension `d` and `x` a bond vector with
`∑_i S^{ii} x = d x`. Write `S^{ij} x = δ_{ij} x + r_{ij}`, so that `∑_i r_{ii} = 0`. The words
of length `n` applied to `x` then satisfy

`∑_{|w| = n + 1} ‖S_w x‖² = d ∑_{|w| = n} ‖S_w x‖² + ∑_{ij} ∑_{|w| = n} ‖S_w r_{ij}‖²`,

because the cross terms contain `∑_i S_w r_{ii} = 0`. The numbers `d ^ (-n) ∑_{|w| = n} ‖S_w x‖²`
therefore increase, and if they are bounded, then `d ^ (-n) ∑_{|w| = n} ‖S_w r_{ij}‖²` tends to
zero.

If every nonzero irreducible diagonal block of `S` has words of squared norm of order `d ^ n`, a
vector whose words are of smaller order is annihilated by all long words: its last nonzero
coordinate block would otherwise lie in one of these diagonal blocks. Together:
`S_{w (i,j)} x = δ_{ij} S_w x` for all long words `w`. The operator string `S` ends on the
boundary vector `x`, up to a neighbourhood of fixed size.

## Main results

* `MPOTensor.wordEnergy_succ`: the identity above.
* `MPOTensor.tendsto_wordEnergy_residual`: the residuals are of smaller order.
* `MPOTensor.isTight_of_multiBlockCompression`: vectors of smaller order are annihilated.
* `MPOTensor.IsTight.exists_evalWord_snoc_mulVec`: the string ends on `x`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology

open scoped Matrix

namespace MPOTensor

variable {d D : ℕ}

/-- The partial trace `∑_i A^{ii}` of an operator tensor over the physical indices. -/
def physicalTrace (A : MPOTensor d D) : Matrix (Fin D) (Fin D) ℂ := ∑ i, A (i, i)

/-- The sum of the squared norms of `S_w x` over the words `w` of length `n`. -/
noncomputable def wordEnergy (S : MPOTensor d D) (x : Fin D → ℂ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin d × Fin d, ‖WithLp.toLp 2 (Kraus.evalWord S (List.ofFn w) *ᵥ x)‖ ^ 2

/-- The residual `r_p = S^p x - δ_p x` of a boundary vector. -/
def boundaryResidual (S : MPOTensor d D) (x : Fin D → ℂ) (p : Fin d × Fin d) : Fin D → ℂ :=
  S p *ᵥ x - if p.1 = p.2 then x else 0

/-- Pythagoras for a family `δ_p v + g_p` whose diagonal residuals sum to zero. -/
theorem sum_norm_sq_add_of_sum_diag_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : E} {g : Fin d × Fin d → E} (hg : ∑ i, g (i, i) = 0) :
    ∑ p : Fin d × Fin d, ‖(if p.1 = p.2 then v else 0) + g p‖ ^ 2 =
      d * ‖v‖ ^ 2 + ∑ p, ‖g p‖ ^ 2 := by
  have h1 : ∀ p : Fin d × Fin d, ‖(if p.1 = p.2 then v else 0) + g p‖ ^ 2 =
      (if p.1 = p.2 then ‖v‖ ^ 2 else 0) + 2 * RCLike.re (inner ℂ v (if p.1 = p.2 then g p else 0))
        + ‖g p‖ ^ 2 := fun p => by
    split_ifs
    · exact norm_add_sq (𝕜 := ℂ) v (g p)
    · simp
  have h2 : ∑ p : Fin d × Fin d, (if p.1 = p.2 then g p else 0) = 0 := by
    simpa [Fintype.sum_prod_type] using hg
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← map_sum, ← inner_sum, h2, inner_zero_right, map_zero, mul_zero, add_zero]
  simp [Fintype.sum_prod_type]

theorem wordEnergy_succ_eq (S : MPOTensor d D) (x : Fin D → ℂ) (n : ℕ) :
    wordEnergy S x (n + 1) = ∑ p, wordEnergy S (S p *ᵥ x) n := by
  simp only [wordEnergy]
  rw [← (Fin.snocEquiv fun _ => Fin d × Fin d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Fin.snocEquiv_apply, List.ofFn_snoc, Kraus.evalWord_append, Kraus.evalWord_cons,
    Kraus.evalWord_nil, Matrix.mul_one, Matrix.mulVec_mulVec]

/-- **The energy of the words increases by the energy of the residuals.** -/
theorem wordEnergy_succ (S : MPOTensor d D) {x : Fin D → ℂ}
    (hx : physicalTrace S *ᵥ x = (d : ℂ) • x) (n : ℕ) :
    wordEnergy S x (n + 1) =
      d * wordEnergy S x n + ∑ p, wordEnergy S (boundaryResidual S x p) n := by
  have hr : ∑ i, boundaryResidual S x (i, i) = 0 := by
    have : ∑ i, S (i, i) *ᵥ x = (d : ℂ) • x := by rw [← hx, physicalTrace, Matrix.sum_mulVec]
    simp [boundaryResidual, Finset.sum_sub_distrib, this, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [wordEnergy_succ_eq]
  simp only [wordEnergy]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (γ := Fin d × Fin d),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  set W := Kraus.evalWord S (List.ofFn w)
  rw [← sum_norm_sq_add_of_sum_diag_eq_zero (v := WithLp.toLp 2 (W *ᵥ x))
    (g := fun p => WithLp.toLp 2 (W *ᵥ boundaryResidual S x p))
    (by rw [← WithLp.toLp_sum, ← Matrix.mulVec_sum, hr, Matrix.mulVec_zero, WithLp.toLp_zero])]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  rw [boundaryResidual, Matrix.mulVec_sub, WithLp.toLp_sub]
  split_ifs <;> simp

/-- **The residuals are of smaller order.** If `d ^ (-n) ∑_{|w| = n} ‖S_w x‖²` is bounded, the
corresponding numbers of each residual tend to zero. -/
theorem tendsto_wordEnergy_residual [NeZero d] (S : MPOTensor d D) {x : Fin D → ℂ}
    (hx : physicalTrace S *ᵥ x = (d : ℂ) • x) {C : ℝ}
    (hC : ∀ n, wordEnergy S x n ≤ C * (d : ℝ) ^ n) (p : Fin d × Fin d) :
    Tendsto (fun n => wordEnergy S (boundaryResidual S x p) n / (d : ℝ) ^ n) atTop (𝓝 0) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have h0 : ∀ y n, 0 ≤ wordEnergy S y n := fun y n => Finset.sum_nonneg fun _ _ => by positivity
  set a : ℕ → ℝ := fun n => wordEnergy S x n / (d : ℝ) ^ n
  have hstep : ∀ n, wordEnergy S (boundaryResidual S x p) n / (d : ℝ) ^ n ≤
      d * (a (n + 1) - a n) := fun n => by
    have h1 := Finset.single_le_sum (f := fun p => wordEnergy S (boundaryResidual S x p) n)
      (fun q _ => h0 _ n) (Finset.mem_univ p)
    have h2 := wordEnergy_succ S hx n
    have h3 : (d : ℝ) * (a (n + 1) - a n) * (d : ℝ) ^ n =
        wordEnergy S x (n + 1) - d * wordEnergy S x n := by
      simp only [a, pow_succ]; field_simp
    rw [div_le_iff₀ (by positivity), h3]
    linarith
  have hmono : Monotone a := monotone_nat_of_le_succ fun n => by
    have h1 := (div_nonneg (h0 (boundaryResidual S x p) n) (by positivity : 0 ≤ (d : ℝ) ^ n)).trans
      (hstep n)
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 hd)
  have hlim := tendsto_atTop_ciSup hmono ⟨C, by
    rintro _ ⟨n, rfl⟩
    exact (div_le_iff₀ (by positivity)).2 (hC n)⟩
  have h3 := ((hlim.comp (tendsto_add_atTop_nat 1)).sub hlim).const_mul (d : ℝ)
  rw [sub_self, mul_zero] at h3
  exact squeeze_zero (fun n => div_nonneg (h0 _ n) (by positivity)) hstep h3

/-- The words of `S` applied to `v` are of smaller order than `d ^ (n / 2)`. -/
def IsNegligible (S : MPOTensor d D) (v : Fin D → ℂ) : Prop :=
  Tendsto (fun n => wordEnergy S v n / (d : ℝ) ^ n) atTop (𝓝 0)

theorem wordEnergy_nonneg (S : MPOTensor d D) (v : Fin D → ℂ) (n : ℕ) : 0 ≤ wordEnergy S v n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem IsNegligible.mulVec [NeZero d] {S : MPOTensor d D} {v : Fin D → ℂ} (h : IsNegligible S v)
    (p : Fin d × Fin d) : IsNegligible S (S p *ᵥ v) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have h1 := (h.comp (tendsto_add_atTop_nat 1)).const_mul (d : ℝ)
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => div_nonneg (wordEnergy_nonneg _ _ n) (by positivity))
    (fun n => ?_) h1
  have h2 : wordEnergy S (S p *ᵥ v) n ≤ wordEnergy S v (n + 1) := by
    rw [wordEnergy_succ_eq]
    exact Finset.single_le_sum (f := fun p => wordEnergy S (S p *ᵥ v) n)
      (fun q _ => wordEnergy_nonneg _ _ n) (Finset.mem_univ p)
  simp only [Function.comp_apply, pow_succ]
  rw [div_le_iff₀ (by positivity)]
  field_simp
  exact h2

/-- A linear map that intertwines the words on `v` carries a negligible vector to a negligible
vector. -/
theorem IsNegligible.of_forall_mulVec_eq [NeZero d] {S : MPOTensor d D} {v : Fin D → ℂ}
    (h : IsNegligible S v) {D' : ℕ} {C : MPOTensor d D'} {y : Fin D' → ℂ}
    (F : Matrix (Fin D') (Fin D) ℂ)
    (hF : ∀ w, Kraus.evalWord C w *ᵥ y = F *ᵥ (Kraus.evalWord S w *ᵥ v)) : IsNegligible C y := by
  open scoped Matrix.Norms.L2Operator in
  have h1 := h.const_mul (‖F‖ ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => div_nonneg (wordEnergy_nonneg _ _ n) (by positivity))
    (fun n => ?_) h1
  rw [← mul_div_assoc]
  gcongr
  rw [wordEnergy, wordEnergy, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [hF, ← mul_pow]
  gcongr
  exact Matrix.l2_opNorm_mulVec F (WithLp.toLp 2 (Kraus.evalWord S (List.ofFn w) *ᵥ v))

/-- A tensor is **tight** if its negligible vectors are annihilated by all long words. -/
def IsTight (S : MPOTensor d D) : Prop :=
  ∀ v, IsNegligible S v → ∃ k, ∀ w : List (Fin d × Fin d), k ≤ w.length →
    Kraus.evalWord S w *ᵥ v = 0

/-- **Tightness from the irreducible blocks.** If `S` has a reduction onto tensors `C_s` without
nonzero negligible vectors, then `S` is tight. -/
theorem isTight_of_multiBlockCompression [NeZero d] {ι : Type*} [DecidableEq ι]
    {S : MPOTensor d D} {T : Finset ι} {D' : ι → ℕ} {C : ∀ s, MPOTensor d (D' s)}
    (P : MultiBlockCompression S T C) (hC : ∀ s ∈ T, ∀ y, IsNegligible (C s) y → y = 0) :
    IsTight S := by
  intro v hv
  -- the coordinates of `S_w v` in the last block that `v` meets
  have key : ∀ (w : List (Fin d × Fin d)) (u : Fin D → ℂ) (b : BlockIndex T P.z),
      (∀ b', P.ord b < P.ord b' → ∀ i, P.gauge u ⟨b', i⟩ = 0) → ∀ i,
      P.gauge (Kraus.evalWord S w *ᵥ u) ⟨b, i⟩ = ((conjMatrix P.gauge
        (Kraus.evalWord S w)).blockDiag' b *ᵥ fun j => P.gauge u ⟨b, j⟩) i := by
    intro w u b hu i
    have htri : (conjMatrix P.gauge (Kraus.evalWord S w)).BlockTriangular fun x => P.ord x.1 := by
      rw [← evalWord_conjMatrix]
      induction w with
      | nil => exact Matrix.blockTriangular_one
      | cons p w ih => rw [Kraus.evalWord_cons]; exact (P.triangular p).mul ih
    have h1 : P.gauge (Kraus.evalWord S w *ᵥ u) =
        conjMatrix P.gauge (Kraus.evalWord S w) *ᵥ P.gauge u := by
      rw [conjMatrix_eq_gaugeMatrix_mul, ← gaugeMatrix_mulVec, ← gaugeMatrix_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        gaugeMatrixInv_mul_gaugeMatrix, Matrix.mul_one]
    rw [h1, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single b]
    · rfl
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases lt_or_gt_of_ne (P.ord.injective.ne hb') with h | h
      · rw [htri h, zero_mul]
      · rw [hu b' h j, mul_zero]
    · simp
  have main : ∀ k ≤ T.card + P.z, ∀ u, IsNegligible S u →
      (∀ b, k ≤ (P.ord b : ℕ) → ∀ i, P.gauge u ⟨b, i⟩ = 0) →
      ∀ w : List (Fin d × Fin d), k ≤ w.length → Kraus.evalWord S w *ᵥ u = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ u _ h w _
      have : u = 0 := P.gauge.injective (by ext ⟨b, i⟩; simpa using h b (Nat.zero_le _) i)
      rw [this, Matrix.mulVec_zero]
    | succ k ih =>
      intro hk u hu h w hw
      obtain ⟨b, hb⟩ : ∃ b, (P.ord b : ℕ) = k := ⟨P.ord.symm ⟨k, hk⟩, by simp⟩
      have hlast : ∀ b', P.ord b < P.ord b' → ∀ i, P.gauge u ⟨b', i⟩ = 0 := fun b' hb' =>
        h b' (by have : (P.ord b : ℕ) < P.ord b' := hb'; lia)
      rcases b with s | t
      · -- the last block is nonzero: the coordinates in it are negligible
        have hz : (fun j => P.gauge u ⟨Sum.inl s, j⟩) = 0 := by
          refine hC s.val s.property _ (hu.of_forall_mulVec_eq (P.left s) fun w => ?_)
          ext i
          have h1 := key w u (Sum.inl s) hlast i
          rw [← evalWord_conjMatrix, Matrix.blockDiag'_evalWord P.ord.injective P.triangular] at h1
          simp only [P.matched] at h1
          rw [← h1, MultiBlockCompression.left, ← Matrix.mulVec_mulVec, gaugeMatrix_mulVec,
            blockProj_mulVec]
        refine ih (by lia) u hu (fun b' hb' i => ?_) w (by lia)
        rcases Nat.eq_or_lt_of_le hb' with h1 | h1
        · obtain rfl : b' = Sum.inl s := P.ord.injective (Fin.ext (h1.symm.trans hb.symm))
          exact congrFun hz i
        · exact h b' h1 i
      · -- the last block is a zero block: one letter annihilates the coordinates in it
        obtain ⟨w', p, rfl⟩ : ∃ w' p, w = w' ++ [p] :=
          ⟨w.dropLast, w.getLast (by rintro rfl; simp at hw), (List.dropLast_append_getLast _).symm⟩
        rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
        refine ih (by lia) _ (hu.mulVec p) (fun b' hb' i => ?_) w' (by simpa using hw)
        have h1 := key [p] u b' (fun b'' hb'' => hlast b'' (by
          have : (P.ord b' : ℕ) < P.ord b'' := hb''
          exact Fin.lt_def.2 (by lia))) i
        rw [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at h1
        rw [h1]
        rcases Nat.eq_or_lt_of_le hb' with h2 | h2
        · obtain rfl : b' = Sum.inr t := P.ord.injective (Fin.ext (h2.symm.trans hb.symm))
          simp [P.unmatched]
        · have : (fun j => P.gauge u ⟨b', j⟩) = 0 := funext (h b' h2)
          rw [this, Matrix.mulVec_zero, Pi.zero_apply]
  exact ⟨T.card + P.z, main _ le_rfl v hv fun b hb => absurd (P.ord b).isLt (not_lt.2 hb)⟩

/-- **The string ends on the boundary vector.** If `S` is tight, `∑_i S^{ii} x = d x` and the
numbers `d ^ (-n) ∑_{|w| = n} ‖S_w x‖²` are bounded, then `S_{w (i,j)} x = δ_{ij} S_w x` for all
words `w` of length at least some `k`. -/
theorem IsTight.exists_evalWord_snoc_mulVec [NeZero d] {S : MPOTensor d D} (hS : IsTight S)
    {x : Fin D → ℂ} (hx : physicalTrace S *ᵥ x = (d : ℂ) • x) {K : ℝ}
    (hK : ∀ n, wordEnergy S x n ≤ K * (d : ℝ) ^ n) :
    ∃ k, ∀ w : List (Fin d × Fin d), k ≤ w.length → ∀ p : Fin d × Fin d,
      Kraus.evalWord S (w ++ [p]) *ᵥ x = if p.1 = p.2 then Kraus.evalWord S w *ᵥ x else 0 := by
  choose k hk using fun p => hS _ (tendsto_wordEnergy_residual S hx hK p)
  refine ⟨Finset.univ.sup k, fun w hw p => ?_⟩
  have h := hk p w ((Finset.le_sup (Finset.mem_univ p)).trans hw)
  rw [boundaryResidual, Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec] at h
  rw [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, h]
  split_ifs <;> simp

end MPOTensor
