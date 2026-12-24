/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRStages
public import TNLean.MPS.MPU.Circuit.ControlledTargetQRControl
public import TNLean.MPS.MPU.Circuit.ControlledTargetQRFactors

/-!
# Exact product on the fixed QR schedule

The chronological list of stages includes all possible exchanges.
The exact schedule assigns the identity to each unselected exchange.
Multiplying the exact stages therefore recovers the QR factors
and the final diagonal phase.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix QuantumCircuit

namespace MPUCircuit


section QRData

open scoped Matrix.Norms.L2Operator

open ArctanCircuit

/-- The exact matrix just before a specified rotation of the shared schedule. -/
noncomputable def qrExactBeforeRotation {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (i : QRRotationIndex q) :
    Matrix (Fin q) (Fin q) ℂ :=
  let k := i.1
  let j := qrPivotIndex k (roundedQRPrefix f B k.val)
  givensColumn k k ((qrEliminatedRows k).take i.2.val)
    (rowExchange k (qrActiveRow k j) (exactQRPrefix f A B k.val))

/-- The recorded exchange flags select exactly the pivot used by the
exact sweep, every recorded pair satisfies a common entrywise error
bound, and the final rounded pivot is nonzero and approximates the
last exact diagonal entry. -/
theorem qrSweepRecordedEntries_correct {q w f : ℕ} (hq : 0 < q)
    (A : Matrix (Fin q) (Fin q) ℂ) (B : Matrix (Fin q) (Fin q) (ComplexWord w))
    (hA : ‖A‖ ≤ 3 / 2) {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (hgain : ∀ x : EuclideanSpace ℂ (Fin q), c * ‖x‖ ≤ ‖toEuclideanLin A x‖)
    (hw : 2 * f + 5 < w) (hidx : q ≤ 2 ^ w) :
    let s : ℝ := c / (2 * Real.sqrt (q : ℝ))
    let C : ℝ := 2 + 6 / s
    let E := C ^ (q * q) * u
    ‖(Matrix.of fun i j ↦ (B i j).decode f) - A‖ ≤ u →
    (2 ^ f : ℝ)⁻¹ ≤ s / 4 → (q : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ u →
    E ≤ min (s / 4) (1 / 2) →
    (∀ k j, qrRecordedFlag f B k j = decide (j = qrPivotIndex k (roundedQRPrefix f B k.val))) ∧
    (∀ i : QRRotationIndex q,
      let X := qrExactBeforeRotation f A B i
      let k := i.1
      let r := (qrEliminatedRows k)[i.2.val]
      let z := qrRecordedPair f B k i.2
      s ≤ ‖X k k‖ ∧
        ‖z.1.decode f - X k k‖ ≤ E ∧ ‖z.2.decode f - X r k‖ ≤ E ∧
        s / 2 ≤ ‖z.1.decode f‖ ∧ ‖z.1.decode f‖ ≤ 2 ∧ ‖z.2.decode f‖ ≤ 2) ∧
    ∀ a : Fin q,
      let z := exactQRPrefix f A B q a a
      let z' := (roundedQRPrefix f B q a a).decode f
      c ≤ ‖z‖ ∧ z' ≠ 0 ∧ ‖z'‖ ≤ 2 ∧ ‖z' - z‖ ≤ E := by
  intro s C E hstart hprec hround hsmall
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < s := div_pos hc (by positivity)
  have hC : 1 ≤ C := by dsimp [C]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hs.le]
  let E' (n : ℕ) := C ^ (q * n) * u
  have hE (n : ℕ) : 0 ≤ E' n := by positivity
  have huE (n : ℕ) : u ≤ E' n := le_mul_of_one_le_left hu (one_le_pow₀ hC)
  have hE_le (n : ℕ) (hn : n ≤ q) : E' n ≤ E :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.mul_le_mul_left q hn)) hu
  have hc' : s / 4 < c := by
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hroot : 1 ≤ Real.sqrt (q : ℝ) := Real.one_le_sqrt.mpr hq₁
    dsimp [s]
    rw [div_div]
    refine (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt (q : ℝ) * 4)).mpr ?_
    nlinarith only [hc, hroot]
  have hsweep :=
    exact_roundedQRPrefix_correct hq A B hA hc hu hgain hw hidx hstart hprec hround hsmall
  have hbefore (n : ℕ) (hn : n ≤ q) :
      let X := exactQRPrefix f A B n
      let M : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j ↦ (roundedQRPrefix f B n i j).decode f
      ‖X‖ ≤ 3 / 2 ∧ ‖M‖ ≤ 2 ∧ ‖M - X‖ ≤ E' n := by
    intro X M
    obtain ⟨⟨U, hU, hX⟩, _, _, _, _, herr⟩ := hsweep n hn
    have hXnorm : ‖X‖ ≤ 3 / 2 := by
      change X = U * A at hX
      rw [hX, CStarRing.norm_mem_unitary_mul _ hU]
      exact hA
    change ‖M - X‖ ≤ E' n at herr
    refine ⟨hXnorm, ?_, herr⟩
    calc
      ‖M‖ = ‖(M - X) + X‖ := by rw [sub_add_cancel]
      _ ≤ ‖M - X‖ + ‖X‖ := norm_add_le _ _
      _ ≤ 2 := by
        have h := (herr.trans ((hE_le n hn).trans hsmall)).trans (min_le_right _ _)
        linarith
  have hchoice (k : Fin q) :=
    qrPivotIndex_correct (f := f) k (roundedQRPrefix f B k.val)
      (fun i j ↦ (norm_apply_le_l2_opNorm _ i j).trans (hbefore k.val k.isLt.le).2.1)
      (by omega) hidx
  refine ⟨?_, ?_, ?_⟩
  · intro k j
    have hm : qrBelowCount k + 1 ≤ 2 ^ w := by
      unfold qrBelowCount
      have := k.isLt
      omega
    exact indexEqualityFlag_eq_decide _ _ j (hchoice k).1 hm
  · intro i
    let k := i.1
    let X := exactQRPrefix f A B k.val
    let Y := roundedQRPrefix f B k.val
    let l := qrEliminatedRows k
    let r := qrActiveRow k (qrPivotIndex k Y)
    obtain ⟨hX, _, herr⟩ := hbefore k.val k.isLt.le
    have hp := (hsweep q le_rfl).2.2.2.2.1 k k.isLt
    have hp' : s ≤ ‖rowExchange k r X k k‖ := by
      simpa [rowExchange, Equiv.swap_apply_left] using hp
    have hl : k ∉ l := fun hk ↦ (lt_irrefl k) ((mem_qrEliminatedRows_iff k k).mp hk)
    have hSw : Matrix.swap ℂ k r ∈ unitaryGroup (Fin q) ℂ :=
      (Equiv.swap k r).permMatrix_mem_unitaryGroup
    have hXE : ‖rowExchange k r X‖ ≤ 3 / 2 := by
      rw [rowExchange_eq_swap_mul, CStarRing.norm_mem_unitary_mul _ hSw]
      exact hX
    let M : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j ↦ (Y i j).decode f
    have heX : ‖(Matrix.of fun i j ↦ (rowExchange k r Y i j).decode f) - rowExchange k r X‖ ≤
        E' k.val :=
      (norm_rowExchange_sub k r M X).le.trans herr
    have hcost : (Fintype.card (Fin q) : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ E' k.val := by
      rw [Fintype.card_fin]
      exact hround.trans (huE k.val)
    have hC' : 2 + 4 * ‖rowExchange k r X‖ / s ≤ C := by
      dsimp [C]
      gcongr
      linarith
    have hlength : l.length ≤ q := by simp [l, qrEliminatedRows, qrBelowCount]
    have hlocal (m : ℕ) (hm : m ≤ q) : (2 + 4 * ‖rowExchange k r X‖ / s) ^ m * E' k.val ≤ E := by
      calc
        _ ≤ C ^ m * E' k.val :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC' _) (hE _)
        _ ≤ C ^ q * E' k.val := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hm) (hE _)
        _ = E' (k.val + 1) := by dsimp [E']; rw [Nat.mul_succ, pow_add]; ring
        _ ≤ E := hE_le _ k.isLt
    obtain ⟨hExact, he₁, he₂, hlow, hfirst, hsecond⟩ :=
      ComplexWord.roundedGivensColumnPair_correct k k l hl (rowExchange k r X) hXE
        (rowExchange k r Y) hs hp' (hE _) hw hprec hcost heX
        ((hlocal _ hlength).trans hsmall) i.2
    have hrecord : qrRecordedPair f B k i.2 =
        ComplexWord.roundedGivensColumnPair f k k l (rowExchange k r Y) i.2 := by
      unfold qrRecordedPair
      rw [(hchoice k).2.2]
    change s ≤ ‖qrExactBeforeRotation f A B i k k‖ ∧ _
    rw [hrecord]
    exact ⟨hExact, he₁.trans (hlocal _ (i.2.isLt.le.trans hlength)),
      he₂.trans (hlocal _ (i.2.isLt.le.trans hlength)), hlow, hfirst, hsecond⟩
  · intro a z z'
    let R := exactQRPrefix f A B q
    obtain ⟨⟨U, hU, hR⟩, htri, hdiag, _, _, herr⟩ := hsweep q le_rfl
    have hRgain (x : EuclideanSpace ℂ (Fin q)) : c * ‖x‖ ≤ ‖toEuclideanLin R x‖ := by
      have he : Uᴴ * U = (1 : Matrix (Fin q) (Fin q) ℂ)ᴴ * 1 := by
        rw [conjTranspose_one, one_mul]
        exact mem_unitaryGroup_iff'.mp hU
      change R = U * A at hR
      rw [hR, toEuclideanLin_mul_apply,
        norm_toEuclideanLin_apply_eq_of_conjTranspose_mul_eq he, toEuclideanLin_one_apply]
      exact hgain x
    have hz : c ≤ ‖z‖ := le_norm_diagonal_of_upperTriangular R
      (fun {i j} h ↦ htri i j j.isLt h) (fun j ↦ hdiag j j.isLt) hc.le hRgain a
    have he : ‖z' - z‖ ≤ E := (norm_apply_le_l2_opNorm _ a a).trans herr
    have hz' : z' ≠ 0 := by
      intro hzero
      rw [hzero, zero_sub, norm_neg] at he
      exact (not_lt_of_ge hz) ((he.trans (hsmall.trans (min_le_left _ _))).trans_lt hc')
    exact ⟨hz, hz', (norm_apply_le_l2_opNorm _ a a).trans (hbefore q le_rfl).2.1, he⟩

end QRData

open ArctanCircuit

/-- The selected exact swap, rotation or last-row phase in the fixed
list of stages. An exchange test other than the selected one acts by
identity. -/
noncomputable def qrExactStage {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (a : Fin q) :
    QRTargetStage q → Matrix (Fin q) (Fin q) ℂ
  | .exchange k j =>
    if j = qrPivotIndex k (roundedQRPrefix f B k.val) then Matrix.swap ℂ k (qrActiveRow k j) else 1
  | .rotation i =>
    let k := i.1
    let r := (qrEliminatedRows k)[i.2.val]
    let X := qrExactBeforeRotation f A B i
    twoLevel k r (givensPair (X k k) (X r k))
  | .phase => qrPivotPhase a (exactQRPrefix f A B q a a)

/-- Enumerate exact column factors by the length of the prefix before
the corresponding elimination row. -/
theorem givensColumnFactors_eq_finRange {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (p k : ρ) (rows : List ρ) (A : Matrix ρ ρ ℂ) :
    givensColumnFactors p k rows A = (List.finRange rows.length).map fun i ↦
      let X := givensColumn p k (rows.take i.val) A
      let r := rows[i.val]
      twoLevel p r (givensPair (X p k) (X r k)) := by
  induction rows generalizing A with
  | nil => simp [givensColumnFactors]
  | cons r rows ih =>
    simp only [givensColumnFactors, List.length_cons, List.finRange_succ, List.map_cons,
      List.map_map, Function.comp_def, ih]
    rfl

private theorem prod_map_single_ite {ι M : Type*} [DecidableEq ι] [Monoid M]
    (l : List ι) (j : ι) (hn : l.Nodup) (hj : j ∈ l) (x : M) :
    (l.map fun i ↦ if i = j then x else 1).prod = x := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    rcases List.mem_cons.mp hj with rfl | hj'
    · have hskip : ¬ j ∈ l := (List.nodup_cons.mp hn).1
      have hm : (l.map fun i ↦ if i = j then x else 1) = l.map fun _ ↦ 1 := by
        apply List.map_congr_left
        intro i hi
        have hne : i ≠ j := fun h ↦ hskip (h ▸ hi)
        simp [hne]
      simp [hm, List.prod_replicate]
    · have hne : i ≠ j := fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ hj')
      rw [List.map_cons, List.prod_cons, ite_eq_right hne, one_mul]
      exact ih (List.nodup_cons.mp hn).2 hj'

private theorem qrColumnStages_exact_prod {q w : ℕ} (f : ℕ)
    (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w))
    (a k : Fin q) :
    ((qrColumnStages k).reverse.map (qrExactStage f A B a)).prod =
      (givensColumnFactors k k (qrEliminatedRows k)
        (rowExchange k
          (qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B k.val)))
          (exactQRPrefix f A B k.val))).reverse.prod *
      Matrix.swap ℂ k (qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B k.val))) := by
  let j := qrPivotIndex k (roundedQRPrefix f B k.val)
  have he : ((List.finRange (qrBelowCount k + 1)).reverse.map fun i ↦
        if i = j then Matrix.swap ℂ k (qrActiveRow k i) else 1).prod =
      Matrix.swap ℂ k (qrActiveRow k j) := by
    have hm : ((List.finRange (qrBelowCount k + 1)).reverse.map fun i ↦
          if i = j then Matrix.swap ℂ k (qrActiveRow k i) else 1) =
        ((List.finRange (qrBelowCount k + 1)).reverse.map fun i ↦
          if i = j then Matrix.swap ℂ k (qrActiveRow k j) else 1) := by
      apply List.map_congr_left
      intro i _
      by_cases h : i = j <;> simp [h]
    rw [hm]
    exact prod_map_single_ite _ _ (List.nodup_reverse.mpr (List.nodup_finRange _)) (by simp) _
  have hr : ((List.finRange (qrEliminatedRows k).length).map fun i ↦
      qrExactStage f A B a (.rotation ⟨k, i⟩)) =
      givensColumnFactors k k (qrEliminatedRows k)
        (rowExchange k (qrActiveRow k j) (exactQRPrefix f A B k.val)) := by
    rw [givensColumnFactors_eq_finRange]
    rfl
  simp only [qrColumnStages, List.reverse_append, List.map_append, List.prod_append,
    List.map_reverse, List.map_map, Function.comp_def]
  rw [hr]
  congr 1
  rw [← List.map_reverse]
  exact he

private theorem qrPrefixStages_exact_prod {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (a : Fin q) (n : ℕ) (hn : n ≤ q) :
    (((List.finRange n).flatMap (qrColumnStages ∘ Fin.castLE hn)).reverse.map
      (qrExactStage f A B a)).prod = (exactQRFactors f A B n).reverse.prod := by
  induction n with
  | zero => simp [exactQRFactors]
  | succ n ih =>
    have hlt : n < q := Nat.lt_of_succ_le hn
    let k : Fin q := ⟨n, hlt⟩
    have hprefix : (List.finRange (n + 1)).flatMap (qrColumnStages ∘ Fin.castLE hn) =
        (List.finRange n).flatMap (qrColumnStages ∘ Fin.castLE hlt.le) ++ qrColumnStages k := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    rw [hprefix, List.reverse_append, List.map_append, List.prod_append, ih hlt.le,
      qrColumnStages_exact_prod, exactQRFactors, dite_eq_left hlt,
      List.reverse_append, List.reverse_cons]
    simp only [List.prod_append, List.prod_singleton, k]

/-- The physical schedule with exact rotations gives the ordered QR
elimination product, with the last-row phase on the left. -/
theorem qrTargetStages_exact_prod {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (a : Fin q) :
    (((qrTargetStages q).reverse.map (qrExactStage f A B a)).prod) =
      qrPivotPhase a (exactQRPrefix f A B q a a) * (exactQRFactors f A B q).reverse.prod := by
  rw [qrTargetStages, List.reverse_append, List.reverse_singleton, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton]
  change qrPivotPhase a (exactQRPrefix f A B q a a) *
      (((List.finRange q).flatMap (qrColumnStages ∘ Fin.castLE le_rfl)).reverse.map
        (qrExactStage f A B a)).prod = _
  rw [qrPrefixStages_exact_prod]

end MPUCircuit
