/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.Spectral.Filter.EnergyTruncation
import TNLean.MPS.AreaLaw.ChebyshevAGSP.Robustness
import QICLean.Algebra.Hermitian.HermitianPartSum
import QICLean.ManyBody.Hamiltonian.DisjointRegionalGround
import QICLean.Spectral.Filter.ExteriorClippingGap
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Spectral.Eigenvalue.GlobalGap
import QICLean.Spectral.Eigenvalue.GroundEnergyBounds

/-!
# AKLV robustness on the normalized nearest-neighbour chain

The two removed boundary bonds determine the three disconnected regional
blocks. Their commutations and their sum are derived from the original
chain supports. The only regional order assumptions are the positivity
obtained by the normalization in AKLV, arXiv:1301.1162v1, Section 6.1.
No commutator, tail, residual, or gap of the clipped operator is assumed.

It also contains the following results.

* `TNLean.MPS.AreaLaw.AKLV.exists_chain_normalization`,
  `TNLean.MPS.AreaLaw.AKLV.middleCutBlock_le_window`: regional scalar normalization of an original
  nearest-neighbour chain.
-/

@[expose] public section

section NormalizedChain

open ManyBody (interval mem_interval)

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.MPS.AreaLaw.AKLV

/-- The shifted left exterior, including the bond immediately before
the removed boundary bond. AKLV, Section 6.1: `H_L + H_1`. -/
def leftCutBlock {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (a : Fin (L - 1)) (z : ℝ) : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  Φ.partialHamiltonian (Finset.univ.filter (fun i : Fin (L - 1) ↦ i.val < a.val)) - (z : ℂ) • 1

/-- The shifted middle after removing the two boundary bonds.
AKLV, Section 6.3: `H_3 + ⋯ + H_(s-2)`. -/
def middleCutBlock {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (a b : Fin (L - 1)) (z : ℝ) : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  Φ.partialHamiltonian
      (Finset.univ.filter (fun i : Fin (L - 1) ↦ a.val < i.val ∧ i.val < b.val)) -
    (z : ℂ) • 1

/-- The shifted right exterior after the second removed boundary bond.
AKLV, Section 6.1: `H_s + H_R`. -/
def rightCutBlock {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (b : Fin (L - 1)) (z : ℝ) : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  Φ.partialHamiltonian (Finset.univ.filter (fun i : Fin (L - 1) ↦ b.val < i.val)) - (z : ℂ) • 1

/-- Regional sums separated by a missing bond commute by their original
two-site supports. Auxiliary to the source normalization of AKLV. -/
private theorem commute_separated_bond_sums {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (S T : Finset (Fin (L - 1)))
    (hsep : ∀ i ∈ S, ∀ j ∈ T, i.val + 1 < j.val) :
    Commute (Φ.partialHamiltonian S) (Φ.partialHamiltonian T) := by
  apply Commute.sum_left
  intro i hi
  apply Commute.sum_right
  intro j hj
  have hd : Disjoint (interval L i.val (i.val + 2)) (interval L j.val (j.val + 2)) := by
    simp only [Finset.disjoint_left, mem_interval]
    have := hsep i hi j hj
    omega
  exact ManyBody.commute_of_mem_supportedOperators_of_disjoint ((Φ.mem i)) ((Φ.mem j)) hd

/-- Commutation of the three normalized blocks is a consequence of the
nearest-neighbour supports and the two removed bonds. AKLV, Section 6.3. -/
theorem normalizedCutBlock_commutations {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (a b : Fin (L - 1)) (hab : a.val < b.val) (x m y : ℝ) :
    Commute (leftCutBlock Φ a x) (middleCutBlock Φ a b m) ∧
      Commute (leftCutBlock Φ a x) (rightCutBlock Φ b y) ∧
      Commute (middleCutBlock Φ a b m) (rightCutBlock Φ b y) := by
  exact ⟨Matrix.commute_sub_smul_one (commute_separated_bond_sums Φ _ _ (by simp; omega)) x m,
    Matrix.commute_sub_smul_one (commute_separated_bond_sums Φ _ _ (by simp; omega)) x y,
    Matrix.commute_sub_smul_one (commute_separated_bond_sums Φ _ _ (by simp; omega)) m y⟩

/-- The three normalized blocks and the two removed boundary bonds
reconstruct the original normalized Hamiltonian. AKLV, Section 6.1. -/
theorem normalizedCutBlock_sum {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (a b : Fin (L - 1)) (hab : a.val < b.val) (x m y : ℝ) :
    leftCutBlock Φ a x + middleCutBlock Φ a b m + rightCutBlock Φ b y + (Φ.term a + Φ.term b) =
      Φ.hamiltonian - ((x + m + y : ℝ) : ℂ) • 1 := by
  classical
  have hpoint (i : Fin (L - 1)) :
      (if i.val < a.val then Φ.term i else 0) +
      (if a.val < i.val ∧ i.val < b.val then Φ.term i else 0) +
      (if b.val < i.val then Φ.term i else 0) +
      (if i = a then Φ.term i else 0) + (if i = b then Φ.term i else 0) = Φ.term i := by
    by_cases hia : i = a
    · subst i
      have hne : a ≠ b := fun heq ↦ (lt_irrefl a.val) (heq ▸ hab)
      simp [hab, hne, not_lt.mpr hab.le]
    by_cases hib : i = b
    · subst i
      have hne : b ≠ a := fun heq ↦ (lt_irrefl b.val) (heq ▸ hab)
      simp [hab, hne, not_lt.mpr hab.le]
    have ha : i.val ≠ a.val := fun heq ↦ hia (Fin.ext heq)
    have hb : i.val ≠ b.val := fun heq ↦ hib (Fin.ext heq)
    simp only [ite_eq_right hia, ite_eq_right hib, add_zero]
    split_ifs <;> simp_all <;> omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hsum
  simp only [← Finset.sum_filter] at hsum
  dsimp [leftCutBlock, middleCutBlock, rightCutBlock, ManyBody.LocalInteraction.partialHamiltonian,
    ManyBody.LocalInteraction.hamiltonian]
  simp only [add_smul]
  rw [← hsum]
  abel

/-- The three normalized blocks are the sum of the original terms over the
bonds other than the two removed ones, shifted by `x+m+y`. AKLV, Section 6.1. -/
theorem exists_normalizedCutBlock_eq_sum_sub {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (a b : Fin (L - 1)) (hab : a.val < b.val) (x m y : ℝ) :
    ∃ I : Finset (Fin (L - 1)),
      leftCutBlock Φ a x + middleCutBlock Φ a b m + rightCutBlock Φ b y =
        Φ.partialHamiltonian I - ((x + m + y : ℝ) : ℂ) • 1 := by
  classical
  refine ⟨(Finset.univ.filter (·.val < a.val) ∪
    Finset.univ.filter fun i ↦ a.val < i.val ∧ i.val < b.val) ∪
      Finset.univ.filter (b.val < ·.val), ?_⟩
  dsimp only [leftCutBlock, middleCutBlock, rightCutBlock,
    ManyBody.LocalInteraction.partialHamiltonian]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr (by omega), Finset.disjoint_filter.mpr (by omega)⟩),
    Finset.sum_union (Finset.disjoint_filter.mpr (by omega))]
  simp only [Complex.ofReal_add, add_smul]
  abel

/-- The normalized energy and gap bounds turn the refined cutoff into
an inverse-gap bound. Auxiliary to the refinement of AKLV, Theorem 6.1. -/
private theorem refined_cutoff_le (e g t : ℝ) (he6 : e ≤ 6)
    (hg : 0 < g) (hg1 : g ≤ 1) (htg : 16 ≤ t * g) :
    e + 3 * g / 2 + 8 / g ≤ t := by
  apply le_of_mul_le_mul_right (a := g) _ hg
  rw [add_mul, add_mul, div_mul_cancel₀ _ hg.ne']
  have heg := mul_le_mul_of_nonneg_right he6 hg.le
  have hg2 : g ^ 2 ≤ 1 := by nlinarith
  linarith

/-- **Refined AKLV robustness for a normalized chain with its disconnected
regional blocks.** The local positive contractions imply both the
constant-fraction gap and exponentially small phase-aligned ground-vector
squared distance for the actual separate exterior clipping at `t ≥ 32768/g`.
AKLV, arXiv:1301.1162v1, Theorem 6.1 and Sections 6.1, 6.3.
The block commutations and decomposition are the algebraic data coming
from their disjoint supports; no tail, residual or new gap is assumed. -/
theorem exists_robust_ground_twoSidedEnergyTruncation_of_inverse_gap_cutoff {L q : ℕ}
    (I : Finset (Fin (L - 1)))
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (a b : Fin (L - 1)) (z e g t : ℝ)
    (X N Y : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hX : X.PosSemidef) (hN : N.PosSemidef) (hY : Y.PosSemidef)
    (hXN : Commute X N) (hXY : Commute X Y) (hNY : Commute N Y)
    (hB : X + N + Y = Φ.partialHamiltonian I - (z : ℂ) • 1)
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (he0 : 0 ≤ e) (he6 : e ≤ 6) (hg : 0 < g) (hg1 : g ≤ 1)
    (ht : 32768 / g ≤ t)
    (heig : Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (X + N + Y + (Φ.term a + Φ.term b)) Ω = (e : ℂ) • Ω)
    (hgap : ∀ v : EuclideanSpace ℂ (Fin L → Fin q),
      g * (‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2) ≤
        (⟪v, Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
          (X + N + Y + (Φ.term a + Φ.term b)) v⟫_ℂ).re - e * ‖v‖ ^ 2) :
    let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
    let K := Matrix.twoSidedEnergyTruncation X (N + (Φ.term a + Φ.term b)) Y t
    ∃ (e' : ℝ) (φ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖φ‖ = 1 ∧ ι K φ = (e' : ℂ) • φ ∧ 0 ≤ e' ∧ e' ≤ e ∧
      (∀ v : EuclideanSpace ℂ (Fin L → Fin q),
        (g / 2) * (‖v‖ ^ 2 - ‖⟪φ, v⟫_ℂ‖ ^ 2) ≤
          (⟪v, ι K v⟫_ℂ).re - e' * ‖v‖ ^ 2) ∧
      ∃ θ : ℝ, ‖Ω - Complex.exp (θ * Complex.I) • φ‖ ^ 2 ≤ Real.exp (-t / 16) := by
  intro ι K
  let A := Φ.term a + Φ.term b
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (add_nonneg (h0 a) (h0 b))
  have hAcap : A ≤ (2 : ℂ) • 1 := by
    simpa only [two_smul] using add_le_add (h1 a) (h1 b)
  have htg : 32768 ≤ t * g := (div_le_iff₀ hg).mp ht
  have ht0 : 0 < t := by nlinarith only [hg, htg]
  have hcut : e + 3 * g / 2 + 8 / g ≤ t :=
    refined_cutoff_le e g t he6 hg hg1 (by linarith)
  have hH : X + (N + A) + Y = X + N + Y + A := by abel
  obtain ⟨e', φ, hφ, hφeig, he'0, he'e, hstrong, horth⟩ :=
    Matrix.exists_ground_gap_twoSidedEnergyTruncation_of_inverse_gap_cutoff
      X N Y A hX hN hY hA hXN hXY hNY hAcap
      Ω hΩ e g t hg ht0.le hcut (by simpa only [hH] using heig)
      (by simpa only [hH] using hgap)
  obtain ⟨hweak, θ, hθ⟩ := robust_ground_of_clipped_ground_gap I Φ h0 h1 a b z e g t
    X N Y hX hN hY hXN hXY hNY hB Ω hΩ he0 he6 hg hg1 htg heig e' φ hφ hφeig he'e
    hstrong horth
  exact ⟨e', φ, hφ, hφeig, he'0, he'e, hweak, θ, hθ⟩

/-- **Refinement of AKLV Theorem 6.1 on the normalized nearest-neighbour chain.**
For `t ≥ 32768/g`, separate clipping of the exterior blocks has
an actual unit ground vector, gap at least `g/2`, and phase-aligned
squared distance at most `exp(-t/16)` from the original ground vector.
The regional positivity and `0 ≤ e ≤ 6` are precisely the normalization
of Section 6.1; commutations, decompositions and all analytic estimates
are derived. Source: arXiv:1301.1162v1, Theorem 6.1 and Section 6.3. -/
theorem normalized_chain_robustness_of_inverse_gap_cutoff {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (a b : Fin (L - 1)) (hab : a.val < b.val) (x m y e g t : ℝ)
    (hX : (leftCutBlock Φ a x).PosSemidef)
    (hN : (middleCutBlock Φ a b m).PosSemidef)
    (hY : (rightCutBlock Φ b y).PosSemidef)
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (he0 : 0 ≤ e) (he6 : e ≤ 6) (hg : 0 < g) (hg1 : g ≤ 1)
    (ht : 32768 / g ≤ t) :
    let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
    let X := leftCutBlock Φ a x
    let N := middleCutBlock Φ a b m
    let Y := rightCutBlock Φ b y
    let H := Φ.hamiltonian - ((x + m + y : ℝ) : ℂ) • 1
    let K := Matrix.twoSidedEnergyTruncation X (N + (Φ.term a + Φ.term b)) Y t
    ι H Ω = (e : ℂ) • Ω →
    (H - (e : ℂ) • 1 - (g : ℂ) •
      (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
    ∃ (e' : ℝ) (φ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖φ‖ = 1 ∧ ι K φ = (e' : ℂ) • φ ∧ 0 ≤ e' ∧ e' ≤ e ∧
      (K - (e' : ℂ) • 1 - ((g / 2 : ℝ) : ℂ) •
        (1 - Matrix.vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)))).PosSemidef ∧
      ∃ θ : ℝ, ‖Ω - Complex.exp (θ * Complex.I) • φ‖ ^ 2 ≤ Real.exp (-t / 16) := by
  intro ι X N Y H _ heig hgap
  obtain ⟨I, hB⟩ := exists_normalizedCutBlock_eq_sum_sub Φ a b hab x m y
  obtain ⟨hXN, hXY, hNY⟩ := normalizedCutBlock_commutations Φ a b hab x m y
  have hH : X + N + Y + (Φ.term a + Φ.term b) = H := normalizedCutBlock_sum Φ a b hab x m y
  obtain ⟨e', φ, hφ, hφeig, he'0, he'e, hquad, θ, hθ⟩ :=
    exists_robust_ground_twoSidedEnergyTruncation_of_inverse_gap_cutoff
      I Φ h0 h1 a b (x + m + y) e g t
    X N Y hX hN hY hXN hXY hNY hB Ω hΩ he0 he6 hg hg1 ht
    (by simpa only [hH] using heig) (by
      intro v
      have hv := hgap.gap_le v
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin H] at hv
      change g * (‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2) ≤ (⟪v, ι H v⟫_ℂ).re - e * ‖v‖ ^ 2 at hv
      simpa only [hH] using hv)
  have hAHerm : (Φ.term a + Φ.term b).IsHermitian := IsSelfAdjoint.of_nonneg
    (add_nonneg (h0 a) (h0 b))
  exact ⟨e', φ, hφ, hφeig, he'0, he'e,
    Matrix.posSemidef_gap_twoSidedEnergyTruncation_of_quadratic X N Y (Φ.term a + Φ.term b)
      hN.isHermitian hAHerm t e' (g / 2) φ hquad, θ, hθ⟩

/-- **AKLV Theorem 6.1 on the normalized nearest-neighbour chain.**
For `t ≥ 32768 (e+g)/g²`, separate clipping of the exterior blocks has
an actual unit ground vector, gap at least `g/2`, and phase-aligned
squared distance at most `exp(-t/16)` from the original ground vector.
This cutoff is at least `32768/g`, so the statement is contained in
`normalized_chain_robustness_of_inverse_gap_cutoff`. The regional positivity
and `0 ≤ e ≤ 6` are precisely the normalization of Section 6.1.
Source: arXiv:1301.1162v1, Theorem 6.1 and Section 6.3. -/
theorem normalized_chain_robustness {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (a b : Fin (L - 1)) (hab : a.val < b.val) (x m y e g t : ℝ)
    (hX : (leftCutBlock Φ a x).PosSemidef)
    (hN : (middleCutBlock Φ a b m).PosSemidef)
    (hY : (rightCutBlock Φ b y).PosSemidef)
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (he0 : 0 ≤ e) (he6 : e ≤ 6) (hg : 0 < g) (hg1 : g ≤ 1)
    (ht : 32768 * (e + g) / g ^ 2 ≤ t) :
    let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
    let X := leftCutBlock Φ a x
    let N := middleCutBlock Φ a b m
    let Y := rightCutBlock Φ b y
    let H := Φ.hamiltonian - ((x + m + y : ℝ) : ℂ) • 1
    let K := Matrix.twoSidedEnergyTruncation X (N + (Φ.term a + Φ.term b)) Y t
    ι H Ω = (e : ℂ) • Ω →
    (H - (e : ℂ) • 1 - (g : ℂ) •
      (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef →
    ∃ (e' : ℝ) (φ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖φ‖ = 1 ∧ ι K φ = (e' : ℂ) • φ ∧ 0 ≤ e' ∧ e' ≤ e ∧
      (K - (e' : ℂ) • 1 - ((g / 2 : ℝ) : ℂ) •
        (1 - Matrix.vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ)))).PosSemidef ∧
      ∃ θ : ℝ, ‖Ω - Complex.exp (θ * Complex.I) • φ‖ ^ 2 ≤ Real.exp (-t / 16) :=
  normalized_chain_robustness_of_inverse_gap_cutoff Φ h0 h1 a b hab x m y e g t hX hN hY Ω hΩ
    he0 he6 hg hg1 <| ht.trans' <| by
      rw [div_le_div_iff₀ hg (sq_pos_of_pos hg)]
      nlinarith [mul_nonneg he0 hg.le]

end TNLean.MPS.AreaLaw.AKLV

end

end NormalizedChain

section ChainNormalization

/-!
## Regional scalar normalization of an original nearest-neighbour chain

Removing two bonds leaves three operators on disjoint site regions. Their
ground energies provide actual scalar shifts making all three blocks positive,
with a common zero-energy test. The two positive connecting bonds then bound
the normalized ground energy by two, hence by six as required in AKLV,
arXiv:1301.1162v1, Section 6.1, lines 901–925. Scalar shifts preserve the
ground vector and the full-system projector gap.
-/

open ManyBody (disjoint_interval_interval interval mem_interval)

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.MPS.AreaLaw.AKLV

private theorem isSupportedOn_bond_sum {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (I : Finset (Fin (L - 1))) (S : Finset (Fin L))
    (hIS : ∀ i ∈ I, interval L i.val (i.val + 2) ⊆ S) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (Φ.partialHamiltonian I) S := by
  change _ ∈ ManyBody.supportedOperators _ _
  exact (sum_mem fun i hi ↦
      ((Φ.mem i).mono (hIS i hi)))

/-- The original positive nearest-neighbour chain admits the regional shifts
and bounded ground energy used in the truncation proof. The shifts, positive
blocks and normalized energy are derived, rather than supplied.
AKLV, Section 6.1. The sharper bound two uses the two removed connecting bonds. -/
theorem exists_chain_normalization {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (a b : Fin (L - 1)) (hab : a.val < b.val)
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (E₀ g : ℝ) (hg : 0 ≤ g)
    (heig : Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) Φ.hamiltonian Ω =
      (E₀ : ℂ) • Ω)
    (hgap : (Φ.hamiltonian - (E₀ : ℂ) • 1 - (g : ℂ) •
      (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef) :
    ∃ x m y e : ℝ,
      (leftCutBlock Φ a x).PosSemidef ∧ (middleCutBlock Φ a b m).PosSemidef ∧
      (rightCutBlock Φ b y).PosSemidef ∧ 0 ≤ e ∧ e ≤ 2 ∧ (0 ≤ x ∧ 0 ≤ m ∧ 0 ≤ y) ∧
      (let H := Φ.hamiltonian - ((x + m + y : ℝ) : ℂ) • 1
       Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ) H Ω = (e : ℂ) • Ω ∧
       (H - (e : ℂ) • 1 - (g : ℂ) •
         (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef) := by
  classical
  let I : Fin 3 → Finset (Fin (L - 1)) := ![Finset.univ.filter fun i ↦ i.val < a.val,
    Finset.univ.filter fun i ↦ a.val < i.val ∧ i.val < b.val,
    Finset.univ.filter fun i ↦ b.val < i.val]
  let R : Fin 3 → Finset (Fin L) := ![interval L 0 (a.val + 1),
    interval L (a.val + 1) (b.val + 1), interval L (b.val + 1) L]
  have hpos (S : Finset (Fin (L - 1))) : (Φ.partialHamiltonian S).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ ↦ h0 i)
  have hrawunit := EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hΩ
  obtain ⟨σ₀, _⟩ : ∃ σ, WithLp.ofLp Ω σ ≠ 0 := Function.ne_iff.mp fun hz ↦ by simp [hz] at hrawunit
  obtain ⟨ε, w, hwunit, hw, hlow⟩ := @ManyBody.exists_common_unit_ground_of_disjoint_family
    (Fin L) _ _ (fun _ ↦ Fin q) _ _ (fun v ↦ ⟨σ₀ v⟩) (Fin 3) Finset.univ R
    (fun j ↦ Φ.partialHamiltonian (I j)) (fun j _ ↦ (hpos _).isHermitian)
    (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v hv hv' ↦ by
      fin_cases i <;> fin_cases j <;> simp [R, mem_interval] at hij hv hv' <;> omega)
    (fun j _ ↦ isSupportedOn_bond_sum Φ (I j) (R j) fun i hi v hv ↦ by
      fin_cases j <;> simp [I, R, mem_interval] at hi hv ⊢ <;> omega)
  have hε (j) : 0 ≤ ε j :=
    (hpos _).nonneg_of_normalized_eigenvector _ w (hw j (Finset.mem_univ j)) hwunit
  have hX : (leftCutBlock Φ a (ε 0)).PosSemidef := hlow 0 (Finset.mem_univ _)
  have hN : (middleCutBlock Φ a b (ε 1)).PosSemidef := hlow 1 (Finset.mem_univ _)
  have hY : (rightCutBlock Φ b (ε 2)).PosSemidef := hlow 2 (Finset.mem_univ _)
  have hwzero : (leftCutBlock Φ a (ε 0) + middleCutBlock Φ a b (ε 1) +
      rightCutBlock Φ b (ε 2)) *ᵥ w = 0 := by
    have h (j) : (Φ.partialHamiltonian (I j) - (ε j : ℂ) • 1) *ᵥ w = 0 := by
      rw [Matrix.sub_mulVec, hw j (Finset.mem_univ j), Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_self]
    rw [Matrix.add_mulVec, Matrix.add_mulVec]
    exact (congrArg₂ _ (congrArg₂ _ (h 0) (h 1)) (h 2)).trans (by simp)
  -- the scalar shift moves the ground energy and keeps the gap
  have hshift : Φ.hamiltonian - ((ε 0 + ε 1 + ε 2 : ℝ) : ℂ) • 1 -
      ((E₀ - (ε 0 + ε 1 + ε 2) : ℝ) : ℂ) • 1 = Φ.hamiltonian - (E₀ : ℂ) • 1 := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  have hnewEig : Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
      (Φ.hamiltonian - ((ε 0 + ε 1 + ε 2 : ℝ) : ℂ) • 1) Ω =
        ((E₀ - (ε 0 + ε 1 + ε 2) : ℝ) : ℂ) • Ω := by
    rw [map_sub, map_smul, map_one, sub_apply, heig, Complex.ofReal_sub,
      sub_smul]
    rfl
  have hP := Matrix.one_sub_vecMulVec_posSemidef_of_sum_normSq_le_one (WithLp.ofLp Ω)
    (by rw [← EuclideanSpace.norm_sq_eq, hΩ]; norm_num)
  have hAcap : Φ.term a + Φ.term b ≤ ((2 : ℝ) : ℂ) • 1 := by
    simpa [two_smul] using add_le_add (h1 a) (h1 b)
  have hH := normalizedCutBlock_sum Φ a b hab (ε 0) (ε 1) (ε 2)
  have he := Matrix.groundEnergy_bounds_of_positive_boundary_and_zero_test _ _ 2 _
    ((hX.add hN).add hY) (Matrix.nonneg_iff_posSemidef.mp (add_nonneg (h0 a) (h0 b))) hAcap
    w (WithLp.ofLp Ω) hwzero hwunit (by rw [hH]; exact congrArg WithLp.ofLp hnewEig) hrawunit
    (by rw [hH, hshift]
        simpa only [sub_add_cancel] using hgap.add (hP.smul (Complex.zero_le_real.mpr hg)))
  exact ⟨ε 0, ε 1, ε 2, _, hX, hN, hY, he.1, he.2, ⟨hε 0, hε 1, hε 2⟩, hnewEig,
    by rw [hshift]; exact hgap⟩

/-- The derived nonnegative middle shift leaves its operator bounded by
its window length. AKLV, Section 6.1, the norm cap before Chebyshev filtering. -/
theorem middleCutBlock_le_window {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h1 : ∀ i, Φ.term i ≤ 1) (a b : Fin (L - 1)) (m : ℝ) (hm : 0 ≤ m) :
    middleCutBlock Φ a b m ≤ (((b.val - a.val : ℕ) : ℝ) : ℂ) • 1 := by
  classical
  let J := Finset.univ.filter fun i : Fin (L - 1) ↦ a.val < i.val ∧ i.val < b.val
  have hcard : J.card ≤ b.val - a.val := by
    have hh := Finset.card_le_card_of_injOn (s := J) (t := Finset.Ico a.val b.val) Fin.val
      (by
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨hi'.1.le, hi'.2⟩)
      (by intro i _ j _ hij; exact Fin.ext hij)
    simpa only [Nat.card_Ico] using hh
  have hsum : (∑ i ∈ J, Φ.term i) ≤ (J.card : ℂ) • 1 := by
    simpa only [Nat.cast_smul_eq_nsmul ℂ] using Finset.sum_le_card_nsmul J Φ.term 1
      (fun i _ ↦ h1 i)
  have hshift : 0 ≤ (m : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :=
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hm)).nonneg
  calc
    middleCutBlock Φ a b m ≤ ∑ i ∈ J, Φ.term i := sub_le_self _ hshift
    _ ≤ (J.card : ℂ) • 1 := hsum
    _ ≤ _ := by
      apply Matrix.le_iff.mpr
      have hc : (J.card : ℝ) ≤ (b.val - a.val : ℕ) := by exact_mod_cast hcard
      have hp := (Matrix.PosSemidef.one :
        (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ).PosSemidef).smul
          (Complex.zero_le_real.mpr (sub_nonneg.mpr hc))
      simpa only [Complex.ofReal_sub, Complex.ofReal_natCast, sub_smul] using hp

end TNLean.MPS.AreaLaw.AKLV

end

end ChainNormalization
