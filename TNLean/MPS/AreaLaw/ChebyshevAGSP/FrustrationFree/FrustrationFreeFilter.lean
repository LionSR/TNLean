/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.ChebyshevAGSP.Normalization
import TNLean.MPS.AreaLaw.ChebyshevAGSP.SchmidtRank.PolynomialRank
import TNLean.MPS.AreaLaw.ChebyshevAGSP.NormalizedChain
import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound
import QICLean.Spectral.LowEnergy.Coordinates
import QICLean.Spectral.Gap.PositiveGapUniqueness
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# A physical Chebyshev filter for the original frustration-free ground vector

Separate exterior clipping fixes the original zero-energy vector and retains
half its projector gap. The actual clipping has both the spatial decomposition
and the spectral ceiling needed to construct a Chebyshev polynomial with a rank
bound for that same operator at the original central cut. No clipped target,
first excitation, decomposition, norm bound or filter is supplied.

Source: AKLV, arXiv:1301.1162v1, Section 4, the polynomial construction and
Lemma `l:agsp`, lines 530–663, and frustration-free clipping before Theorem
`t:ent`, lines 810–818.

**Scope restriction (window):** The original window has at least six
interactions and fits in the chain, as in
`docs/paper-gaps/aklv13_two_block_robustness.tex`. The inverse-gap cutoff is
`t ≥ 1024/g`; no final sharp entropy rate without inverse-gap logarithms is
asserted. The corrected polynomial word count is recorded at
https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf.

It also contains the following results.

* `TNLean.MPS.AreaLaw.AKLV.frustrationFree_twoSidedEnergyTruncation_ground_gap`: exact ground-vector
  preservation for frustration-free clipping.
-/

section FrustrationFreeFilterSection

open ManyBody (interval)

section FrustrationFreeClipping

/-!
## Exact ground-vector preservation for frustration-free clipping

The actual separate exterior clipping of a positive nearest-neighbour chain
preserves its original zero-energy unit ground vector exactly. At cutoff
`t ≥ 1024/g`, the same vector has projector gap at least `g/2` for the clipped
Hamiltonian. Regional positivity, commutation, reconstruction and the clipped
order comparison are derived from the original supported positive contractions.

Source: AKLV, arXiv:1301.1162v1, Section 4, frustration-free clipping preceding
Theorem 4.3 (`t:ent`), `1dfrustrated34.tex`, lines 810–818. The inverse-gap cutoff
uses the accepted Theorem 6.1(a) estimate at original energy zero. This result
asserts no final entropy rate, parameter optimization, or detectability argument.
-/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.MPS.AreaLaw.AKLV

/-- Separate exterior clipping preserves the original frustration-free ground
vector and gives a gap of at least half the original gap at cutoff `1024/g`.
The boundary bonds `a < b` are retained, the bonds strictly before `a` and
strictly after `b` form the clipped exteriors, and the intervening bonds are
unchanged. All three existing cut blocks have zero regional shift.

Source: AKLV, arXiv:1301.1162v1, Section 4, lines 810–818, and Theorem 6.1(a).
The source's unique-ground-vector setting is expressed by the original
projector-gap hypothesis; no gap or comparison for the clipped operator is supplied. -/
lemma frustrationFree_twoSidedEnergyTruncation_ground_gap {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (a b : Fin (L - 1)) (hab : a.val < b.val)
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (g t : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) (ht : 1024 / g ≤ t)
    (hzero : Ω ∈ Φ.zeroSpace)
    (hgap : (Φ.hamiltonian - (g : ℂ) •
      (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef) :
    let X := leftCutBlock Φ a 0
    let N := middleCutBlock Φ a b 0
    let Y := rightCutBlock Φ b 0
    let K := Matrix.twoSidedEnergyTruncation X (N + (Φ.term a + Φ.term b)) Y t
    K.PosSemidef ∧ K ≤ Φ.hamiltonian ∧ K *ᵥ WithLp.ofLp Ω = 0 ∧
      (K - ((g / 2 : ℝ) : ℂ) •
        (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef := by
  replace hzero : Φ.hamiltonian *ᵥ WithLp.ofLp Ω = 0 :=
    (ManyBody.Interaction.mem_zeroSpace_iff_hamiltonian_mulVec_eq_zero
      fun j ↦ Matrix.nonneg_iff_posSemidef.mp (h0 j)).mp hzero
  intro X N Y K
  classical
  let H := Φ.hamiltonian
  let A := Φ.term a + Φ.term b
  let ι := Matrix.toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)
  have hsumpos (S : Finset (Fin (L - 1))) : (Φ.partialHamiltonian S).PosSemidef :=
    Matrix.posSemidef_sum S fun i _ ↦ Matrix.nonneg_iff_posSemidef.mp (h0 i)
  have hX : X.PosSemidef := by
    simpa only [X, leftCutBlock, Complex.ofReal_zero, zero_smul, sub_zero] using
      hsumpos (Finset.univ.filter fun i ↦ i.val < a.val)
  have hN : N.PosSemidef := by
    simpa only [N, middleCutBlock, Complex.ofReal_zero, zero_smul, sub_zero] using
      hsumpos (Finset.univ.filter fun i ↦ a.val < i.val ∧ i.val < b.val)
  have hY : Y.PosSemidef := by
    simpa only [Y, rightCutBlock, Complex.ofReal_zero, zero_smul, sub_zero] using
      hsumpos (Finset.univ.filter fun i ↦ b.val < i.val)
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (add_nonneg (h0 a) (h0 b))
  have hAcap : A ≤ (2 : ℂ) • 1 := by
    simpa only [A, two_smul] using add_le_add (h1 a) (h1 b)
  obtain ⟨hXN, hXY, hNY⟩ := normalizedCutBlock_commutations Φ a b hab 0 0 0
  have hsum : X + N + Y + A = H := by
    simpa only [H, X, N, Y, A, zero_add, Complex.ofReal_zero, zero_smul, sub_zero] using
      normalizedCutBlock_sum Φ a b hab 0 0 0
  have hH : X + (N + A) + Y = H := by rw [← hsum]; abel
  have ht0 : 0 < t := (div_pos (by norm_num : (0 : ℝ) < 1024) hg).trans_le ht
  obtain ⟨hK, hKle⟩ := Matrix.twoSidedEnergyTruncation_posSemidef_le X (N + A) Y
    hX (hN.add hA) hY t ht0.le
  rw [hH] at hKle
  have hKzero : K *ᵥ WithLp.ofLp Ω = 0 := by
    have hz := Matrix.mulVec_eq_smul_of_order_sandwich H K 0 (WithLp.ofLp Ω)
      (by simpa only [Complex.ofReal_zero, zero_smul] using hK.nonneg) hKle
      (by simpa only [H, Complex.ofReal_zero, zero_smul] using hzero)
    simpa only [Complex.ofReal_zero, zero_smul] using hz
  have hgap0 : (H - (0 : ℂ) • 1 - (g : ℂ) •
      (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef := by
    simpa only [H, zero_smul, sub_zero] using hgap
  have hcut : 1024 * (0 + g) ≤ t * g ^ 2 := by
    have htg := (div_le_iff₀ hg).mp ht
    have hmul := mul_le_mul_of_nonneg_right htg hg.le
    linarith only [hmul]
  have horth := Matrix.orthogonal_clipped_energy_ge X N Y A hX hN hY hA hXN hXY hNY hAcap
    Ω hΩ 0 g t (by norm_num) (by norm_num) hg hg1 ht0 hcut
    (by
      intro v
      simpa only [hH, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        ContinuousLinearMap.coe_coe] using hgap0.gap_le v)
  have hKΩ : ι K Ω = (0 : ℂ) • Ω := by
    change WithLp.toLp 2 (K *ᵥ WithLp.ofLp Ω) = _
    rw [hKzero]
    simp
  refine ⟨hK, hKle, hKzero, ?_⟩
  suffices hfull : (K - (0 : ℂ) • 1 - ((g / 2 : ℝ) : ℂ) •
      (1 - Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef by
    simpa only [zero_smul, sub_zero] using hfull
  apply (hK.isHermitian.posSemidef_gap_iff 0 (g / 2) Ω).2
  intro v
  let α := ⟪Ω, v⟫_ℂ
  let w := v - α • Ω
  have hself : ⟪Ω, Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  have hw : ⟪Ω, w⟫_ℂ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hself, mul_one, α, sub_self]
  have hv : v = α • Ω + w := by dsimp only [w]; module
  have hn : ‖v‖ ^ 2 = ‖α‖ ^ 2 + ‖w‖ ^ 2 := by
    have hi : ⟪α • Ω, w⟫_ℂ = 0 := by rw [inner_smul_left, hw, mul_zero]
    conv_lhs => rw [hv]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi, norm_smul, hΩ]
    ring
  have he : (⟪v, ι K v⟫_ℂ).re = (⟪w, ι K w⟫_ℂ).re := by
    conv_lhs => rw [hv]
    simpa only [mul_zero, zero_add] using
      re_inner_smul_add_eigenvector hK.isPositive_toEuclideanCLM.isSymmetric hΩ hKΩ hw α
  have hlower := horth w hw
  change (g / 2) * (‖v‖ ^ 2 - ‖α‖ ^ 2) ≤ (⟪v, ι K v⟫_ℂ).re - 0 * ‖v‖ ^ 2
  rw [hn, he]
  simpa only [zero_add, add_sub_cancel_left, zero_mul, sub_zero] using hlower

end TNLean.MPS.AreaLaw.AKLV

end

end FrustrationFreeClipping

section FrustrationFreeFilter

open Matrix Polynomial
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

open Classical in
private theorem ff_clipped_hamiltonian_eq {L q a s : ℕ}
    (hs : 6 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q) (t : ℝ) :
    let α : Fin (L - 1) := ⟨a + 1, by omega⟩
    let β : Fin (L - 1) := ⟨a + s - 2, by omega⟩
    ManyBody.BondInteraction.twoBlockTruncatedHamiltonian
      (a + 2) (a + s - 1) Φ (fun _ ↦ 0) t Finset.univ =
      Matrix.twoSidedEnergyTruncation (AKLV.leftCutBlock Φ α 0)
        (AKLV.middleCutBlock Φ α β 0 + (Φ.term α + Φ.term β)) (AKLV.rightCutBlock Φ β 0) t := by
  intro α β
  let C := ManyBody.BondInteraction.threeRegionHamiltonians (a + 2) (a + s - 1) Φ
  have hleft : AKLV.leftCutBlock Φ α 0 = C 0 := by
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦ i.val < a + 1), Φ.term i) -
      (0 : ℂ) • 1 = ∑ i ∈ Finset.univ.filter
        (fun i : Fin (L - 1) ↦ 0 ≤ i.val ∧ i.val + 1 < a + 2), Φ.term i
    simp only [zero_smul, sub_zero]
    congr 1
  have hmiddle : AKLV.middleCutBlock Φ α β 0 = C 1 := by
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
      a + 1 < i.val ∧ i.val < a + s - 2), Φ.term i) - (0 : ℂ) • 1 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        a + 2 ≤ i.val ∧ i.val + 1 < a + s - 1), Φ.term i
    simp only [zero_smul, sub_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hright : AKLV.rightCutBlock Φ β 0 = C 2 := by
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦ a + s - 2 < i.val), Φ.term i) -
      (0 : ℂ) • 1 = ∑ i ∈ Finset.univ.filter (fun i : Fin (L - 1) ↦
        a + s - 1 ≤ i.val ∧ i.val + 1 < L), Φ.term i
    simp only [zero_smul, sub_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := i.isLt
    omega
  have hcross : Finset.univ.filter (fun i : Fin (L - 1) ↦
      i.val + 1 ∈ ({a + 2, a + s - 1} : Finset ℕ)) = {α, β} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    change (i.val + 1 = a + 2 ∨ i.val + 1 = a + s - 1) ↔
      i.val = a + 1 ∨ i.val = a + s - 2
    omega
  have hne : α ≠ β := by
    intro heq
    have hv := congrArg Fin.val heq
    change a + 1 = a + s - 2 at hv
    omega
  have hselector : (Finset.univ : Finset (Fin 2)).image
      (fun j ↦ (⟨2 * j.val, by omega⟩ : Fin 3)) = {0, 2} := by
    ext x
    fin_cases x <;> simp
  dsimp only [ManyBody.BondInteraction.twoBlockTruncatedHamiltonian]
  rw [hselector, Fin.sum_univ_three, hcross, Finset.sum_pair hne]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    or_false, or_true, ite_true, ite_false, zero_add, Complex.ofReal_zero, zero_smul,
    sub_zero]
  rw [Matrix.twoSidedEnergyTruncation, hleft, hmiddle, hright]
  change cfc (fun x : ℝ ↦ min x t) (C 0) + C 1 +
      cfc (fun x : ℝ ↦ min x t) (C 2) + (Φ.term α + Φ.term β) =
    energyTruncation (C 0) t + (C 1 + (Φ.term α + Φ.term β)) + energyTruncation (C 2) t
  unfold energyTruncation
  abel

private theorem ff_shorter_window_div_le {s ell : ℕ} (hs : 6 ≤ s) :
    ell / (s - 2) ≤ 2 * (ell / s) + 1 := by
  have hrem : ell < (ell / s + 1) * s :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < s)).mp (Nat.lt_succ_self (ell / s))
  have hs' : s ≤ 2 * (s - 2) := by omega
  have hmul : (ell / s + 1) * s ≤ (2 * (ell / s) + 2) * (s - 2) := by
    linarith [Nat.mul_le_mul_left (ell / s + 1) hs']
  have hdiv : ell / (s - 2) < 2 * (ell / s) + 2 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < s - 2)).mpr (hrem.trans_le hmul)
  omega

open Classical in
/-- The original frustration-free unit vector is fixed by one actual physical
Chebyshev filter with both its shrinking and same-cut operator Schmidt rank
bounds. All clipping, support, gap and spectral ceiling data are derived from
the original nearest-neighbour positive contractions.
AKLV, arXiv:1301.1162v1, Section 4, Lemma `l:agsp`, lines 530–663,
and the clipping preceding Theorem `t:ent`, lines 810–818. -/
theorem exists_aklv_frustrationFree_chebyshev_filter {L q a s : ℕ}
    (hq : 1 ≤ q) (hs : 6 ≤ s) (ha : a + s + 1 ≤ L)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (g t : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) (ht : 1024 / g ≤ t)
    (hzero : Ω ∈ Φ.zeroSpace)
    (hgap : (Φ.hamiltonian - (g : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef) :
    let B := ManyBody.BondInteraction.twoBlockTruncatedHamiltonian
      (a + 2) (a + s - 1) Φ (fun _ ↦ 0) t Finset.univ
    B.PosSemidef ∧ B ≤ Φ.hamiltonian ∧ ‖B‖ ≤ 2 * t + s ∧
      B *ᵥ WithLp.ofLp Ω = 0 ∧
      (B - ((g / 2 : ℝ) : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef ∧
      ∀ ell : ℕ, ∃ p : Polynomial ℝ, p.natDegree = ell ∧ p.eval 0 = 1 ∧
        let K : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := Polynomial.aeval B p
        toEuclideanLin K Ω = Ω ∧
        ‖K - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
          2 * Real.exp (-2 * (ell : ℝ) * Real.sqrt ((g / 2) / (2 * t + s))) ∧
        operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval L 0 (a + s / 2)) K) ≤
            (q * (ell + 1)) ^ (16 * (ell / (s - 2) + Nat.sqrt ell + 1)) ∧
        operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval L 0 (a + s / 2)) K) ≤
            (q * (ell + 1)) ^ (32 * (ell / s + Nat.sqrt ell + 1)) ∧
        ∀ ψ : EuclideanSpace ℂ (Fin L → Fin q), ‖ψ‖ = 1 → ⟪Ω, ψ⟫_ℂ = 0 →
          ⟪Ω, toEuclideanLin K ψ⟫_ℂ = 0 ∧
          ‖toEuclideanLin K ψ‖ ^ 2 ≤
            (2 * Real.exp (-2 * (ell : ℝ) * Real.sqrt ((g / 2) / (2 * t + s)))) ^ 2 := by
  intro B
  let α : Fin (L - 1) := ⟨a + 1, by omega⟩
  let β : Fin (L - 1) := ⟨a + s - 2, by omega⟩
  have heq := ff_clipped_hamiltonian_eq hs ha Φ t
  obtain ⟨hBpos, hBH, hBΩ, hBgap⟩ :=
    AKLV.frustrationFree_twoSidedEnergyTruncation_ground_gap Φ h0 h1 α β
      (by dsimp only [α, β]; omega) Ω hΩ g t hg hg1 ht hzero hgap
  rw [← heq] at hBpos hBH hBΩ hBgap
  have ht0 : 0 ≤ t := le_trans (by positivity : 0 ≤ 1024 / g) ht
  have he (j : Fin 3) : (aklvNormalizationHamiltonians a s Φ j -
      (((fun _ : Fin 3 ↦ (0 : ℝ)) j) : ℂ) • 1).PosSemidef := by
    simp only [Complex.ofReal_zero, zero_smul, sub_zero]
    exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ ↦ h0 i)
  have hBnorm := (aklv_clipped_hamiltonian_posSemidef_norm_le (by omega) ha Φ h0 h1
    (fun _ ↦ 0) he le_rfl ht0).2
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hupper (x : ℝ) (hx : x ∈ spectrum ℝ B) : x ≤ 2 * t + s :=
    (le_abs_self x).trans ((by simpa only [Real.norm_eq_abs] using
      spectrum.norm_le_norm_of_mem hx : |x| ≤ ‖B‖).trans hBnorm)
  have ht1 : 1 ≤ t :=
    (show (1 : ℝ) ≤ 1024 / g from (le_div_iff₀ hg).mpr (by linarith only [hg1])).trans ht
  have hgu : 0 + g / 2 ≤ 2 * t + s := by
    have hs0 : (0 : ℝ) ≤ s := by positivity
    linarith only [hg1, ht1]
  refine ⟨hBpos, hBH, hBnorm, hBΩ, hBgap, ?_⟩
  intro ell
  let H := fun j : Fin (s - 2) ↦ Φ.term ⟨a + 1 + j.val, by omega⟩
  obtain ⟨HL, HR, hL, hR, hmiddle, hdecomp, hcenter⟩ :=
    aklv_clipped_hamiltonian_decomposition (by omega) ha Φ (fun _ ↦ 0) t
  have hR' : ManyBody.IsSupportedOn HR (interval L (a + 1 + (s - 2)) L) := by
    convert hR using 1
    congr 1
    omega
  obtain ⟨p, hdegree, hp0, hfix, herr, hrank, horth⟩ :=
    exists_aklv_chebyshev_filter (E0 := 0) (gap := g / 2) (u := 2 * t + s)
      hq (by omega : 0 < s - 2)
      (by omega : a + 1 + (s - 2) + 1 ≤ L) H hmiddle HL HR
      (by simpa only [Nat.add_assoc] using hL) hR'
      (by rw [← hdecomp]; exact hBpos.isHermitian) hΩ
      (by rw [← hdecomp]; simpa only [Complex.ofReal_zero, zero_smul] using hBΩ)
      (by rw [← hdecomp]; simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using hBgap)
      (by positivity : 0 < g / 2) hgu (by rwa [← hdecomp]) ell
  rw [← hdecomp] at hfix herr hrank horth
  rw [hcenter] at hrank
  have hexponent : 16 * (ell / (s - 2) + Nat.sqrt ell + 1) ≤
      32 * (ell / s + Nat.sqrt ell + 1) := by
    have := ff_shorter_window_div_le (ell := ell) hs
    omega
  refine ⟨p, hdegree, hp0, hfix, ?_, hrank,
    hrank.trans (Nat.pow_le_pow_right (by nlinarith only [hq] : 1 ≤ q * (ell + 1)) hexponent), ?_⟩
  · simpa only [sub_zero] using herr
  · intro ψ hψ hperp
    simpa only [sub_zero] using horth ψ hψ hperp

end TNLean.MPS.AreaLaw

end FrustrationFreeFilter

end FrustrationFreeFilterSection

section FrustrationFreeGapBounds

/-!
## Local dimension and gap of a frustration-free chain

A positive nearest-neighbour chain with frustration-free unit ground vector and an
excitation at energy `g > 0` has local dimension at least two and `g ≤ 1`. The
source theorems take the gap to be an actual spectral value, so both bounds are
derived rather than assumed.

Source: AKLV, arXiv:1301.1162v1, Section 5, before equation (4), and Theorem `t:ent`,
lines 820–846, at ground energy zero.
-/

open ManyBody (interval)

open Matrix Real
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- Two spectral values `0` and `g > 0` of a positive nearest-neighbour chain with
frustration-free unit ground vector force local dimension at least two and `g ≤ 1`.
This is the normalization of AKLV, arXiv:1301.1162v1, Section 5, before equation (4),
at ground energy zero. -/
theorem aklv_frustrationFree_dimension_and_gap_bounds {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    (g : ℝ) (Ω : EuclideanSpace ℂ (Fin L → Fin q)) (hΩ : ‖Ω‖ = 1)
    (hzero : Ω ∈ Φ.zeroSpace)
    (hgap : (Φ.hamiltonian - (g : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef)
    (hg : 0 < g) (hexcited : g ∈ spectrum ℝ Φ.hamiltonian) :
    2 ≤ q ∧ g ≤ 1 := by
  classical
  replace hzero : Φ.hamiltonian *ᵥ WithLp.ofLp Ω = 0 :=
    (ManyBody.Interaction.mem_zeroSpace_iff_hamiltonian_mulVec_eq_zero
      fun j ↦ Matrix.nonneg_iff_posSemidef.mp (h0 j)).mp hzero
  have hH : Φ.hamiltonian.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian
  have hground : Φ.hamiltonian *ᵥ WithLp.ofLp Ω = ((0 : ℝ) : ℂ) • WithLp.ofLp Ω := by
    rw [hzero, Complex.ofReal_zero, zero_smul]
  have hmu := Matrix.mem_spectrum_real_of_mulVec_eq_smul
    (by intro hz; simp only [hz, norm_zero, zero_ne_one] at hΩ) hground
  have hq : 2 ≤ q :=
    hH.two_le_local_dimension_of_two_spectral_values hmu hexcited (ne_of_lt hg)
  have hL : 0 < L := by
    by_contra hnot
    have hL0 : L = 0 := by omega
    have hcfg : Subsingleton (Fin L → Fin q) := by subst L; infer_instance
    let := hcfg
    obtain ⟨i, hi⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hmu
    obtain ⟨j, hj⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hexcited
    have heq : (0 : ℝ) = g := hi.symm.trans
      ((congrArg hH.eigenvalues (Subsingleton.elim i j)).trans hj)
    linarith only [hg, heq]
  obtain ⟨-, -, hgap, hspan⟩ := (ManyBody.isGapped_and_groundSpace_eq_span_iff hg Ω).mp
    ⟨hΩ, by rw [← (WithLp.ofLp_injective 2).eq_iff, Matrix.ofLp_toEuclideanCLM,
      WithLp.ofLp_smul]; exact hground, by simpa only [Complex.ofReal_zero, zero_smul, sub_zero]
        using hgap⟩
  exact ⟨hq, ManyBody.BondInteraction.gap_le_one_of_nonneg_of_le_one hL hq Φ h0 h1 hΩ hgap hspan⟩

end TNLean.MPS.AreaLaw

end FrustrationFreeGapBounds

section FrustrationFreeParameters

/-!
## Favorable scalar parameters for frustration-free exterior clipping

The existing favorable scalar theorem, applied at a fixed smaller gap, gives
parameters for the actual frustration-free cutoff `1024/g` and preserved gap
`g/2`. The window and logarithmic rank costs retain the inverse-gap logarithm.
No logarithmic absorption proof is duplicated.

Source: AKLV, arXiv:1301.1162v1, Section 4, proof of `t:ent`,
`1dfrustrated34.tex`, lines 810–846. This scalar auxiliary retains
`1 + log q + log(1/g)` rather than claiming the printed sharper rate with all
inverse-gap logarithms removed. It constructs neither a physical filter nor
an available chain window; those are separate applications.

**Scope restriction (rate):** The cost is proportional to
`(1 + log q + log(1/g))³/g`, retaining inverse-gap logarithms rather than
formalizing the printed `log³ q/g` rate. This restriction is recorded in
`docs/paper-gaps/aklv13_two_block_robustness.tex`.
-/

namespace Real

/-- One universal scalar choice gives a favorable tradeoff for the exact
frustration-free clipping cutoff and half-gap. The explicit window and rank
coefficients depend only on the universal `A`, before all physical parameters.

Source: AKLV, arXiv:1301.1162v1, proof of `t:ent`, lines 827–846, with the
inverse-gap logarithms retained. This specializes the existing scalar theorem
at `g/8192`; no actual first-excited-energy hypothesis is used. -/
lemma exists_aklv_frustrationFree_scalar_parameters :
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      ∀ (q : ℕ) (g : ℝ), 2 ≤ q → 0 < g → g ≤ 1 →
      let g0 : ℝ := g / 8192
      let u : ℝ := 1 + log (q : ℝ) + log (1 / g)
      let u0 : ℝ := 1 + log (q : ℝ) + log (1 / g0)
      let s : ℕ := ⌈A * u0 ^ 2 / g0⌉₊
      let ell : ℕ := s ^ 2
      let t : ℝ := 1024 / g
      let R : ℝ := 2 * t + (s : ℝ)
      let D : ℕ := (q * (s ^ 2 + 1)) ^ (32 * (2 * s + 1))
      let delta : ℝ := 4 * exp (-(4 * (ell : ℝ) * sqrt ((g / 2) / R)))
      21 ≤ s ∧ 1 / g ≤ (s : ℝ) ∧
      (s : ℝ) ≤ 8192 * (A + 1) * (1 + log 8192) ^ 2 / g * u ^ 2 ∧
      ell / s = s ∧ Nat.sqrt ell = s ∧
      0 < R ∧ 0 < delta ∧
      (D : ℝ) * delta ≤ 1 / 100000 ∧ (D : ℝ) * delta < 1 / 256 ∧
      log (D : ℝ) ≤
        (8192 * (198 * (A + 1) * (6 + 2 * log (A + 1))) *
          (1 + log 8192) ^ 3) / g * u ^ 3 := by
  obtain ⟨A, hA, hA21, hscalar⟩ := exists_aklv_favorable_scalar_parameters
  refine ⟨A, hA, hA21, ?_⟩
  intro q g hq hg hg1 g0 u u0 s ell t R D delta
  have hg0 : 0 < g0 := by dsimp only [g0]; positivity
  have hg01 : g0 ≤ 1 := by dsimp only [g0]; linarith
  have hg0g : g0 ≤ g := by dsimp only [g0]; linarith only [hg]
  let t0 := 1024 + 16 * log (1 / g0)
  let R0 := 2 * t0 + (s : ℝ)
  let delta0 := 4 * exp (-(4 * (ell : ℝ) * sqrt ((9 * g0 / 10) / R0)))
  obtain ⟨hsLower, hsUpper, hs21, _hslog, hdiv, hsqrt, hR0, _hR0up, _hDaux,
      _hdelta0, htrade0, _htradeSmall, hlogD⟩ := hscalar q g0 hq hg0 hg01
  change A * u0 ^ 2 / g0 ≤ (s : ℝ) at hsLower
  change (s : ℝ) ≤ (A + 1) * u0 ^ 2 / g0 at hsUpper
  change 21 ≤ s at hs21
  change ell / s = s at hdiv
  change Nat.sqrt ell = s at hsqrt
  change 0 < R0 at hR0
  change (D : ℝ) * delta0 ≤ 1 / 100000 at htrade0
  change log (D : ℝ) ≤ 198 * (A + 1) * (6 + 2 * log (A + 1)) / g0 * u0 ^ 3 at hlogD
  have hlogg : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogg0 : 0 ≤ log (1 / g0) := log_nonneg ((one_le_div hg0).mpr hg01)
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hu : 1 ≤ u := by dsimp only [u]; linarith only [hlogg, hlogq]
  have hu0 : 1 ≤ u0 := by dsimp only [u0]; linarith only [hlogg0, hlogq]
  have hL : 0 ≤ log (8192 : ℝ) := log_nonneg (by norm_num)
  have hu0eq : u0 = u + log 8192 := by
    have hfrac : 1 / g0 = 8192 * (1 / g) := by dsimp only [g0]; field_simp [hg.ne']
    dsimp only [u0, u]
    rw [hfrac, log_mul (by norm_num : (8192 : ℝ) ≠ 0) (one_div_ne_zero hg.ne')]
    ring
  have hu0le : u0 ≤ (1 + log 8192) * u := by
    rw [hu0eq]
    linarith only [mul_le_mul_of_nonneg_left hu hL, hu, hL]
  have hlarge : 1 ≤ A * u0 ^ 2 := by
    have hsquare : 1 ≤ u0 ^ 2 := by nlinarith only [hlogg0, hlogq]
    have hm := mul_le_mul_of_nonneg_left hsquare (by linarith only [hA21] : 0 ≤ A)
    nlinarith only [hA21, hm]
  have hsInv : 1 / g ≤ (s : ℝ) := by
    calc
      1 / g ≤ 1 / g0 := one_div_le_one_div_of_le hg0 hg0g
      _ ≤ A * u0 ^ 2 / g0 := div_le_div_of_nonneg_right hlarge hg0.le
      _ ≤ (s : ℝ) := hsLower
  have hR : 0 < R := by dsimp only [R, t]; positivity
  have hRbound : R ≤ 2049 * (s : ℝ) := by
    dsimp only [R, t]
    rw [show (1024 : ℝ) / g = 1024 * (1 / g) by ring]
    linarith only [hsInv]
  have hsR0 : (s : ℝ) ≤ R0 := by dsimp only [R0, t0]; linarith only [hlogg0]
  have hRcompare : R ≤ 2049 * R0 :=
    hRbound.trans (mul_le_mul_of_nonneg_left hsR0 (by norm_num))
  have hcoef : (9 * g0 / 10) * 2049 ≤ g / 2 := by dsimp only [g0]; linarith only [hg]
  have hcross : (9 * g0 / 10) * R ≤ (g / 2) * R0 := by
    have hm := mul_le_mul_of_nonneg_left hRcompare (by positivity : 0 ≤ 9 * g0 / 10)
    have hc := mul_le_mul_of_nonneg_right hcoef hR0.le
    linarith only [hm, hc]
  have hratio : (9 * g0 / 10) / R0 ≤ (g / 2) / R :=
    (div_le_div_iff₀ hR0 hR).mpr hcross
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have hdeltaLe : delta ≤ delta0 := by
    dsimp only [delta, delta0]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hratio) (by positivity)
  have htrade : (D : ℝ) * delta ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_left hdeltaLe (by positivity : 0 ≤ (D : ℝ))).trans htrade0
  have hsUpper' : (s : ℝ) ≤ 8192 * (A + 1) * (1 + log 8192) ^ 2 / g * u ^ 2 := by
    calc
      (s : ℝ) ≤ (A + 1) * u0 ^ 2 / g0 := hsUpper
      _ ≤ (A + 1) * ((1 + log 8192) * u) ^ 2 / g0 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (by linarith only [hg1, hg0, hlogg0, hlogq, hcoef] : (0 : ℝ) ≤ u0) hu0le 2)
            (by linarith only [hA21, hg1, hg0, hcoef] : 0 ≤ A + 1)) hg0.le
      _ = _ := by dsimp only [g0]; rw [div_div_eq_mul_div]; ring
  have hlogA : 0 ≤ log (A + 1) := log_nonneg (by linarith only [hA21, hg1, hg0, hcoef])
  have hC : 0 ≤ 198 * (A + 1) * (6 + 2 * log (A + 1)) / g0 := by positivity
  refine ⟨hs21, hsInv, hsUpper', hdiv, hsqrt, hR, hdelta, htrade,
    htrade.trans_lt (by norm_num), ?_⟩
  calc
    log (D : ℝ) ≤ 198 * (A + 1) * (6 + 2 * log (A + 1)) / g0 * u0 ^ 3 := hlogD
    _ ≤ 198 * (A + 1) * (6 + 2 * log (A + 1)) / g0 *
        ((1 + log 8192) * u) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by linarith only [hg1, hg0, hlogg0, hlogq, hcoef] : (0 : ℝ) ≤ u0) hu0le 3) hC
    _ = _ := by dsimp only [g0]; rw [div_div_eq_mul_div]; ring

end Real

end FrustrationFreeParameters
