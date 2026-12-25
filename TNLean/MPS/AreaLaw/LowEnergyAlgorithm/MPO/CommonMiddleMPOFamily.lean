/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.RegionalFactors.RegionalMiddleFactors
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.SelectedMiddleMPOFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.IntervalMPOTransfer

/-!
# A common prescribed-middle family over finite sampling nodes

The selected middle intervals and the prescribed central interval have a
nonempty overlap under the original two-window geometry. Moving the middle
factors to the prescribed interval multiplies their number by at most the
fourth-power configuration count of the window half-width.

A finite supplied family of ordinary weights gives a dependent sum of the
canonical node families. The resulting middle operators are fixed before
the supported exterior pair and every array of polynomial coefficients.
All terms share the open-boundary bond bound `(B + 2) ^ k` in increasing
site order. The low-frequency cardinal estimate is a separate numerical
consequence.

**Local fix (bond base):** Each prescribed-middle operator retains the
open-boundary bond `(B + 2) ^ k` inherited from the collar-projected blocks
rather than the printed `B ^ k`. Documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.

The family theorem requires positive local dimension, while virtual
dimension zero and degree zero are retained. The statement concerns the
supplied sampling nodes; coefficient recovery and computational estimates
of the cited proposition remain separate.

## References

Supporting algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333.
-/

@[expose] public section

open ManyBody (disjoint_interval_interval interval interval_mono mem_interval)

open Matrix WordMultiplicity
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- The selected middle and the central prescribed interval differ at no
more than twice the window half-width. The same nonempty regional core lies
inside both intervals. This is geometric support for changing intervals in
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
private theorem selected_middle_central_interval_geometry
    {L a b ell : ℕ}
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (p s : Fin (2 * ell)) :
    let E := interval L (a + p.val + 1) (b + s.val + 1)
    let J := interval L (a + ell) (b + ell + 1)
    let K := interval L (a + 2 * ell) (b + 1)
    (E \ J).card + (J \ E).card ≤ 2 * ell ∧
      K ⊆ E ∧ K ⊆ J ∧ K.Nonempty := by
  let E := interval L (a + p.val + 1) (b + s.val + 1)
  let J := interval L (a + ell) (b + ell + 1)
  let K := interval L (a + 2 * ell) (b + 1)
  have hp := p.isLt
  have hs := s.isLt
  have hdisjoint : Disjoint (E \ J) (J \ E) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  have hcount : (E \ J).card + (J \ E).card ≤ 2 * ell := by
    calc
      (E \ J).card + (J \ E).card = ((E \ J) ∪ (J \ E)).card :=
        (Finset.card_union_of_disjoint hdisjoint).symm
      _ ≤ 2 * ell := by
        simpa only [Fin.val_zero, Nat.add_zero, Finset.symmDiff_def] using
          ManyBody.card_two_window_middle_symmDiff_le (L := L) (a := a) (b := b) p s (0 : Fin 2)
  have hKE : K ⊆ E := interval_mono (by omega) (by omega)
  have hKJ : K ⊆ J := interval_mono (by omega) (by omega)
  have hstart : a + 2 * ell < L := by omega
  have hKnonempty : K.Nonempty :=
    ⟨⟨a + 2 * ell, hstart⟩, mem_interval.mpr ⟨le_rfl, Nat.lt_succ_of_le hab⟩⟩
  exact ⟨hcount, hKE, hKJ, hKnonempty⟩

/-- Transferring at most twice the window half-width sites multiplies a
family cardinality by at most q to the power four times that half-width.
Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1332–1333. -/
private theorem card_changingMiddle_configuration_index_le
    {V ι : Type*} [DecidableEq V] [Fintype ι]
    (A B : Finset V) {q ell : ℕ} (hq : 1 ≤ q)
    (hAB : A.card + B.card ≤ 2 * ell) :
    Fintype.card (ι × ((A → Fin q) × (A → Fin q)) ×
      ((B → Fin q) × (B → Fin q))) ≤ Fintype.card ι * q ^ (4 * ell) := by
  calc
    Fintype.card (ι × ((A → Fin q) × (A → Fin q)) ×
        ((B → Fin q) × (B → Fin q))) =
        Fintype.card ι * ((q ^ A.card * q ^ A.card) *
          (q ^ B.card * q ^ B.card)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    _ = Fintype.card ι * q ^ (A.card + A.card + (B.card + B.card)) := by
      rw [← pow_add, ← pow_add, ← pow_add]
    _ = Fintype.card ι * q ^ (2 * (A.card + B.card)) := by
      have h : A.card + A.card + (B.card + B.card) = 2 * (A.card + B.card) := by
        rw [two_mul]
        ac_rfl
      rw [h]
    _ ≤ Fintype.card ι * q ^ (4 * ell) := by
      have hexp : 2 * (A.card + B.card) ≤ 4 * ell := by
        calc
          2 * (A.card + B.card) ≤ 2 * (2 * ell) := Nat.mul_le_mul_left 2 hAB
          _ = 4 * ell := by rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (pow_le_pow_right' hq hexp)

/-- `X` is a sum of products of an operator on the complement of `J` with a member of the family
`W` of operators on `J`; the exterior factors are arbitrary.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
def IsMiddleCombination {L q : ℕ} (J : Finset (Fin L)) {ι : Type*} [Fintype ι]
    (W : ι → Matrix (J → Fin q) (J → Fin q) ℂ) (X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
    Prop :=
  ∃ M : ι → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ,
    X = (∑ r, M r ⊗ₖ W r).submatrix
      ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _))
      ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _))

/-- A finite sum of combinations of families is a combination of their union. -/
theorem IsMiddleCombination.sum_sigma {L q : ℕ} {J : Finset (Fin L)} {ζ : Type*} [Fintype ζ]
    {ι : ζ → Type*} [∀ u, Fintype (ι u)] {W : (u : ζ) → ι u → Matrix (J → Fin q) (J → Fin q) ℂ}
    {X : ζ → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (h : ∀ u, IsMiddleCombination J (W u) (X u)) :
    IsMiddleCombination J (fun r : Σ u, ι u ↦ W r.1 r.2) (∑ u, X u) := by
  choose M hM using h
  refine ⟨fun r ↦ M r.1 r.2, (Finset.sum_congr rfl fun u _ ↦ hM u).trans ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Fintype.sum_sigma]

/-- A multiple of a combination of a family is a combination of the family. -/
theorem IsMiddleCombination.smul {L q : ℕ} {J : Finset (Fin L)} {ι : Type*} [Fintype ι]
    {W : ι → Matrix (J → Fin q) (J → Fin q) ℂ} {X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (h : IsMiddleCombination J W X) (c : ℂ) : IsMiddleCombination J W (c • X) := by
  obtain ⟨M, rfl⟩ := h
  refine ⟨fun r ↦ c • M r, ?_⟩
  ext x y
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Finset.mul_sum, smul_eq_mul, mul_assoc]

/-- A combination of a family is a combination of the family relabelled by a bijection. -/
theorem IsMiddleCombination.comp_equiv {L q : ℕ} {J : Finset (Fin L)} {ι κ : Type*} [Fintype ι]
    [Fintype κ] {W : ι → Matrix (J → Fin q) (J → Fin q) ℂ}
    {X : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} (h : IsMiddleCombination J W X) (e : κ ≃ ι) :
    IsMiddleCombination J (W ∘ e) X := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨M ∘ e, by rw [← e.sum_comp]; rfl⟩

/-- The labels of a regional middle family moved from `E` to `J`: the original label and the matrix
units on the sites that leave and enter the region. -/
abbrev TransferIndex {L : ℕ} (q : ℕ) (E J : Finset (Fin L)) (ι : Type*) : Type _ :=
  ι × ((↥(E \ J) → Fin q) × (↥(E \ J) → Fin q)) × ((↥(J \ E) → Fin q) × (↥(J \ E) → Fin q))

/-- Matrices in the increasing coordinates of the interval `[c, d)`, given for each node, are read
on the interval and moved to the region `J` by the regional middle-family transfer.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
abbrev transferredFamily {L q c d : ℕ} (hcd : c ≤ d) (hd : d ≤ L) (J : Finset (Fin L))
    {ζ : Type*} {n : ζ → ℕ}
    (V : (u : ζ) → Fin (n u) → Matrix (Fin (d - c) → Fin q) (Fin (d - c) → Fin q) ℂ)
    (r : Σ u, TransferIndex q (interval L c d) J (Fin (n u))) :
    Matrix (J → Fin q) (J → Fin q) ℂ :=
  changingRegionalMiddleFamily (fun _ : Fin L ↦ Fin q) (interval L c d) J
    (fun t ↦ (V r.1 t).submatrix (fun σ v ↦ σ (intervalShiftOrderIso hcd hd v))
      (fun σ v ↦ σ (intervalShiftOrderIso hcd hd v))) r.2

/-- Under the original two-window geometry, the prescribed middle interval
has one fixed MPO family for all exterior coefficient families. The overlap
and all endpoint bounds are derived, rather than supplied as extra
hypotheses. The number of operators grows by at most `q ^ (4 * ell)`, and each
individual open-boundary bond bound becomes `max 1 (D t)`. Supporting ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1332–1333; this does not assert the
source-sharp bond bound or algorithmic conclusion. -/
private theorem selected_middle_fixed_mpo_family
    {L a b ell q : ℕ} {ι : Type*} [Fintype ι]
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1) (p s : Fin (2 * ell)) (hq : 0 < q)
    (V : ι → Matrix (interval L (a + p.val + 1) (b + s.val + 1) → Fin q)
      (interval L (a + p.val + 1) (b + s.val + 1) → Fin q) ℂ) (D : ι → ℕ)
    (hV : ∀ t, IsIntervalMPO (selected_middle_fixed_interval_bounds hab hb p s).1
      (selected_middle_fixed_interval_bounds hab hb p s).2.1 q (D t) (V t)) :
    let E := interval L (a + p.val + 1) (b + s.val + 1)
    let J := interval L (a + ell) (b + ell + 1)
    let W := changingRegionalMiddleFamily (fun _ : Fin L ↦ Fin q) E J V
    Fintype.card (TransferIndex q E J ι) ≤ Fintype.card ι * q ^ (4 * ell) ∧
      (∀ r, IsIntervalMPO (selected_middle_fixed_interval_bounds hab hb p s).2.2.1
        (selected_middle_fixed_interval_bounds hab hb p s).2.2.2.1 q (max 1 (D r.1)) (W r)) ∧
      ∀ X, IsMiddleCombination E V X → IsMiddleCombination J W X := by
  have hbounds := selected_middle_fixed_interval_bounds hab hb p s
  obtain ⟨-, hW, hglobal⟩ :=
    changingRegionalMiddleFamily_mpo_and_global_decomposition hq
      hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2.1 hbounds.2.2.2.2.le V D hV
  refine ⟨card_changingMiddle_configuration_index_le _ _ (Nat.succ_le_iff.mpr hq)
    (selected_middle_central_interval_geometry hab hb p s).1, hW, ?_⟩
  rintro X ⟨M, rfl⟩
  exact hglobal M

/-- The common-family bound after passage to the prescribed interval has an
explicit low-frequency estimate. The additional matrix-unit labels number
at most `q ^ (4 * ell)`. Positivity of the window length follows
from the selected crossing index. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1311–1333. -/
theorem actual_common_fixed_middle_mpo_card_low_frequency_le
    {L a b ell q k i j n : ℕ}
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (p s : Fin (2 * ell)) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hi : i ≤ k / (2 * ell)) (hj : j ≤ k / (2 * ell))
    (hcount : n ≤ Fintype.card (TwoMarkerMiddleIndex k i j (q * q) (q * q)) *
      Fintype.card (MPOTensor.actualAffineRetainedConfig
        ((b + s.val + 1) - (a + p.val + 1))
        (b - (a + 2 * ell + 1)) q
        ((a + 2 * ell + 1) - (a + p.val + 1))) ^ 2 * q ^ (4 * ell)) :
    n ≤ (q * k) ^ (24 * ell + 4 * (k / ell)) := by
  let oldBound := Fintype.card (TwoMarkerMiddleIndex k i j (q * q) (q * q)) *
    Fintype.card (MPOTensor.actualAffineRetainedConfig
      ((b + s.val + 1) - (a + p.val + 1))
      (b - (a + 2 * ell + 1)) q
      ((a + 2 * ell + 1) - (a + p.val + 1))) ^ 2
  have hell : 1 ≤ ell := by
    have hp := p.isLt
    omega
  have hold : oldBound ≤ (q * (k + 1)) ^ (8 * ell + 2 * (i + j) + 1) :=
    actual_common_physical_mpo_card_le (n := oldBound)
      hab hb p s (by omega) hk (le_refl _)
  have hlow : oldBound ≤ (q * k) ^ (20 * ell + 4 * (k / ell)) :=
    actual_common_physical_mpo_card_low_frequency_le hq hk hell hi hj hold
  have hbase : q ≤ q * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hk
  calc
    n ≤ oldBound * q ^ (4 * ell) := hcount
    _ ≤ (q * k) ^ (20 * ell + 4 * (k / ell)) * (q * k) ^ (4 * ell) :=
      Nat.mul_le_mul hlow (Nat.pow_le_pow_left hbase _)
    _ = (q * k) ^ (24 * ell + 4 * (k / ell)) := by
      rw [← pow_add]
      congr 1
      omega

/-- The finite union of the actual fixed-middle families is common to all
supported exterior Hamiltonians and all polynomial coefficient arrays. Its
carrier is the dependent sum of the canonical node carriers. The cardinal
bound grows by the number of nodes, while every term has the common bound
`(B + 2) ^ k`, including zero virtual dimension and degree zero.
Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
theorem exists_common_fixed_middle_grid_mpo_family
    {ζ : Type*} [Fintype ζ] {L q ell a b B : ℕ} (S : TwoWindowCore L q ell a b B)
    (p s : Fin (2 * ell)) (hq : 0 < q) (z : ζ → TwoWindowLabel ell → ℂ) (k i j : ℕ) :
    let E := interval L (a + p.val + 1) (b + s.val + 1)
    let J := interval L (a + ell) (b + ell + 1)
    let Nnat := (b + s.val + 1) - (a + p.val + 1)
    let hE := selected_middle_fixed_interval_bounds S.windows_le S.right_le p s
    ∃ (n : ζ → ℕ) (V : (u : ζ) → Fin (n u) → Matrix (Fin Nnat → Fin q) (Fin Nnat → Fin q) ℂ),
      let W := transferredFamily hE.1 hE.2.1 J V
      Fintype.card (Σ u, TransferIndex q E J (Fin (n u))) ≤
          Fintype.card ζ * (Fintype.card (TwoMarkerMiddleIndex k i j (q * q) (q * q)) *
            Fintype.card (MPOTensor.actualAffineRetainedConfig Nnat (b - (a + 2 * ell + 1)) q
              ((a + 2 * ell + 1) - (a + p.val + 1))) ^ 2) * q ^ (4 * ell) ∧
        (∀ r, IsIntervalMPO S.target_bounds.1 S.target_bounds.2 q ((B + 2) ^ k) (W r)) ∧
        ∀ (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ),
          ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
          ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
          ∀ c : ζ → Fin (k + 1) → ℂ, IsMiddleCombination J W
            (∑ u, ∑ r, c u r • twoMarkerCoefficient (S.ordinarySum p s (z u) PL PR)
              (S.leftWindow p) (S.rightWindow s) r.val i j) := by
  classical
  intro E J Nnat hE
  choose n V hcount hV hdecomp using fun u : ζ ↦
    exists_common_physical_twoMarkerCoefficient_mpo_family S p s (z u) k i j
  let eE := intervalShiftOrderIso hE.1 hE.2.1
  let Vphys := fun (u : ζ) t ↦ (V u t).submatrix (fun (σ : E → Fin q) v ↦ σ (eE v))
    (fun (σ : E → Fin q) v ↦ σ (eE v))
  have hVphys (u : ζ) (t : Fin (n u)) :
      IsIntervalMPO hE.1 hE.2.1 q ((B + 2) ^ k) (Vphys u t) := by
    have h : (Vphys u t).submatrix (fun σ v ↦ σ (eE.symm v)) (fun σ v ↦ σ (eE.symm v)) =
        V u t := by
      ext σ τ
      simp only [Vphys, Matrix.submatrix_apply, OrderIso.symm_apply_apply]
    unfold IsIntervalMPO
    exact h ▸ hV u t
  choose hcard hW hglobal using fun u : ζ ↦
    selected_middle_fixed_mpo_family S.windows_le S.right_le p s hq (Vphys u)
      (fun _ ↦ (B + 2) ^ k) (hVphys u)
  refine ⟨n, V, ?_, fun r ↦ ?_, fun PL PR hPL hPR c ↦ .sum_sigma fun u ↦ hglobal u _ ?_⟩
  · rw [Fintype.card_sigma, mul_assoc, ← smul_eq_mul (Fintype.card ζ), ← Finset.card_univ,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun u _ ↦ (hcard u).trans (Nat.mul_le_mul_right _
      ((Fintype.card_fin _).trans_le (hcount u)))
  · simpa only [max_eq_right (one_le_pow₀ (by omega : 1 ≤ B + 2))] using hW r.1 r.2
  · obtain ⟨B_out, hB_out⟩ := hdecomp u PL PR hPL hPR (c u)
    exact exists_regional_exterior_of_natural_threeCut_decomposition
      (interval L 0 (a + p.val + 1)) E (disjoint_interval_interval (L := L) 0 _ _)
      eE.toEquiv _ (V u) B_out hB_out

end TNLean.MPS.AreaLaw

end
