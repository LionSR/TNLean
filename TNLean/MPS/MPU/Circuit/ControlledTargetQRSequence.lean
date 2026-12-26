/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRColumn
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Adaptive pivoted QR sweep

The computed pivots determine the same row exchanges in the exact and
rounded sweeps. The leading triangular block supplies the residual
needed at the next pivot. A single error estimate controls all columns.
The Boolean graph retains each exchange flag and pre-update pair.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

/-- The number of rows strictly below the pivot of column `k`. -/
def qrBelowCount {q : ℕ} (k : Fin q) : ℕ := q - (k.val + 1)

/-- Enumerate the active rows, starting at the pivot position. -/
def qrActiveRow {q : ℕ} (k : Fin q) (i : Fin (qrBelowCount k + 1)) : Fin q :=
  ⟨k.val + i.val, by have := i.isLt; have := k.isLt; unfold qrBelowCount at *; omega⟩

/-- The active rows are the suffix of the row order. -/
theorem mem_range_qrActiveRow_iff {q : ℕ} (k i : Fin q) :
    i ∈ Set.range (qrActiveRow k) ↔ k ≤ i := by
  constructor
  · rintro ⟨j, rfl⟩
    exact Fin.le_def.mpr (by simp [qrActiveRow])
  · intro h
    have hi := i.isLt
    have hk := k.isLt
    refine ⟨⟨i.val - k.val, by unfold qrBelowCount; omega⟩, ?_⟩
    apply Fin.ext
    exact Nat.add_sub_of_le (Fin.le_def.mp h)

/-- The rows eliminated in a column, in increasing order. -/
def qrEliminatedRows {q : ℕ} (k : Fin q) : List (Fin q) :=
  (List.finRange (qrBelowCount k)).map (fun i ↦ qrActiveRow k i.succ)

/-- Precisely the strictly trailing rows are eliminated in a column. -/
theorem mem_qrEliminatedRows_iff {q : ℕ} (k i : Fin q) : i ∈ qrEliminatedRows k ↔ k < i := by
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact Fin.lt_def.mpr (by simp [qrActiveRow])
  · intro h
    have hi := i.isLt
    have hk := k.isLt
    let j : Fin (qrBelowCount k) := ⟨i.val - (k.val + 1), by unfold qrBelowCount; omega⟩
    refine List.mem_map.mpr ⟨j, List.mem_finRange _, ?_⟩
    apply Fin.ext
    simp only [qrActiveRow, Fin.val_succ, j]
    omega

/-- The index of the largest represented entry in the active column. -/
def qrIndexWord {q w : ℕ} (k : Fin q) (B : Matrix (Fin q) (Fin q) (ComplexWord w)) : BitVec w :=
  (largestScoreWord (qrBelowCount k) (fun j ↦ (B (qrActiveRow k j) k).modulusSqWord)).1

/-- Read the numerical pivot index as an active row. Reduction modulo the
number of candidates makes the definition total for arbitrary words. -/
def qrPivotIndex {q w : ℕ} (k : Fin q) (B : Matrix (Fin q) (Fin q) (ComplexWord w)) :
    Fin (qrBelowCount k + 1) :=
  ⟨(qrIndexWord k B).toNat % (qrBelowCount k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- The matrix following the numerical exchange of the pivot in column `k`. -/
def qrExchangeWords {q w : ℕ} (k : Fin q) (B : Matrix (Fin q) (Fin q) (ComplexWord w)) :
    Matrix (Fin q) (Fin q) (ComplexWord w) :=
  conditionalRowExchanges k (qrActiveRow k) (fun j ↦ qrIndexWord k B == BitVec.ofNat w j.val)
    (List.finRange (qrBelowCount k + 1)) B

/-- Under the word range assumptions, the numerical pivot index is valid,
maximizes the represented modulus, and gives the actual row exchange. -/
theorem qrPivotIndex_correct {q w f : ℕ} (k : Fin q) (B : Matrix (Fin q) (Fin q) (ComplexWord w))
    (hB : ∀ i j, ‖(B i j).decode f‖ ≤ 2) (hw : 2 * f + 2 < w) (hq : q ≤ 2 ^ w) :
    let i := qrPivotIndex k B
    (qrIndexWord k B).toNat = i.val ∧
      (∀ j, ‖(B (qrActiveRow k j) k).decode f‖ ≤ ‖(B (qrActiveRow k i) k).decode f‖) ∧
      qrExchangeWords k B = rowExchange k (qrActiveRow k i) B := by
  intro i
  have hk := k.isLt
  have hm : qrBelowCount k + 1 ≤ 2 ^ w := by unfold qrBelowCount; omega
  obtain ⟨j, hj, hmax⟩ := largestModulusWord_correct (qrBelowCount k)
    (fun j ↦ B (qrActiveRow k j) k) (fun j ↦ hB (qrActiveRow k j) k) hw hm
  change (qrIndexWord k B).toNat = j.val at hj
  have he : i = j := by
    apply Fin.ext
    change (qrIndexWord k B).toNat % (qrBelowCount k + 1) = j.val
    rw [hj, Nat.mod_eq_of_lt j.isLt]
  rw [← he] at hj hmax
  exact ⟨hj, hmax, conditionalRowExchanges_eq k (qrActiveRow k) _ i
    (fun j ↦ ArctanCircuit.indexEqualityFlag_eq_decide _ i j hj hm) B⟩

/-- Execute the first `n` columns of the rounded pivoted sweep. -/
def roundedQRPrefix {q w : ℕ} (f : ℕ) (B : Matrix (Fin q) (Fin q) (ComplexWord w)) :
    ℕ → Matrix (Fin q) (Fin q) (ComplexWord w)
  | 0 => B
  | n + 1 =>
    let X := roundedQRPrefix f B n
    if h : n < q then
      let k : Fin q := ⟨n, h⟩
      ComplexWord.roundedGivensColumn f k k (qrEliminatedRows k) (qrExchangeWords k X)
    else X

/-- Execute the exact sweep using the pivot decisions of the rounded
matrix at each column. -/
noncomputable def exactQRPrefix {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) : ℕ → Matrix (Fin q) (Fin q) ℂ
  | 0 => A
  | n + 1 =>
    let X := exactQRPrefix f A B n
    if h : n < q then
      let k : Fin q := ⟨n, h⟩
      let p := qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B n))
      givensColumn k k (qrEliminatedRows k) (rowExchange k p X)
    else X

private theorem norm_toEuclideanLin_of_unitary {q : ℕ} {U : Matrix (Fin q) (Fin q) ℂ}
    (hU : U ∈ unitaryGroup (Fin q) ℂ) (z : EuclideanSpace ℂ (Fin q)) :
    ‖toEuclideanLin U z‖ = ‖z‖ := by
  have hGram : Uᴴ * U = (1 : Matrix (Fin q) (Fin q) ℂ)ᴴ * 1 := by
    rw [conjTranspose_one, one_mul]
    exact mem_unitaryGroup_iff'.mp hU
  simpa using norm_toEuclideanLin_apply_eq_of_conjTranspose_mul_eq hGram z

/-- One precision suffices for all prefixes of the adaptive QR sweep. The
exact prefix uses the computed pivots and is a unitary left multiple of
the input. The leading block is triangular with positive diagonal at
each completed nonfinal position. The rounded operator error
is bounded by the same prescribed exponential at every prefix. -/
theorem exact_roundedQRPrefix_correct {q w f : ℕ} (hq : 0 < q)
    (A : Matrix (Fin q) (Fin q) ℂ) (B : Matrix (Fin q) (Fin q) (ComplexWord w))
    (hA : ‖A‖ ≤ 3 / 2) {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (hgain : ∀ x : EuclideanSpace ℂ (Fin q), c * ‖x‖ ≤ ‖toEuclideanLin A x‖)
    (hw : 2 * f + 5 < w) (hidx : q ≤ 2 ^ w) :
    let s : ℝ := c / (2 * Real.sqrt (q : ℝ))
    let C : ℝ := 2 + 6 / s
    ‖(Matrix.of fun i j ↦ (B i j).decode f) - A‖ ≤ u →
    (2 ^ f : ℝ)⁻¹ ≤ s / 4 → (q : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ u →
    C ^ (q * q) * u ≤ min (s / 4) (1 / 2) →
    ∀ n ≤ q,
      let X := exactQRPrefix f A B n
      let Y := roundedQRPrefix f B n
      (∃ U ∈ unitaryGroup (Fin q) ℂ, X = U * A) ∧
      (∀ i j : Fin q, j.val < n → j < i → X i j = 0) ∧
      (∀ j : Fin q, j.val < n → X j j ≠ 0) ∧
      (∀ j : Fin q, j.val < n → j.val + 1 < q →
        ∃ d : ℝ, 0 < d ∧ X j j = d) ∧
      (∀ j : Fin q, j.val < n →
        let Yj := roundedQRPrefix f B j.val
        let p := qrActiveRow j (qrPivotIndex j Yj)
        s ≤ ‖exactQRPrefix f A B j.val p j‖) ∧
      ‖(Matrix.of fun i j ↦ (Y i j).decode f) - X‖ ≤ C ^ (q * n) * u := by
  intro s C hstart hprec hround hsmall
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hroot : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq₀
  have hs : 0 < s := div_pos hc (by positivity)
  have hC : 1 ≤ C := by dsimp [C]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hs.le]
  let E (n : ℕ) := C ^ (q * n) * u
  have hE (n : ℕ) : 0 ≤ E n := by positivity
  have huE (n : ℕ) : u ≤ E n := le_mul_of_one_le_left hu (one_le_pow₀ hC)
  have hbound (n : ℕ) (hn : n ≤ q) : E n ≤ min (s / 4) (1 / 2) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.mul_le_mul_left q hn)) hu).trans hsmall
  have hs₂ : 2 * s = c / Real.sqrt (q : ℝ) := by dsimp [s]; ring
  intro n hn
  induction n with
  | zero =>
    exact ⟨⟨1, one_mem _, by simp [exactQRPrefix]⟩, fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h),
      fun _ h ↦ False.elim (Nat.not_lt_zero _ h), fun _ h ↦ False.elim (Nat.not_lt_zero _ h),
      fun _ h ↦ False.elim (Nat.not_lt_zero _ h),
      by simpa [roundedQRPrefix, exactQRPrefix] using hstart⟩
  | succ n ih =>
    let k : Fin q := ⟨n, by omega⟩
    let l := qrEliminatedRows k
    let X := exactQRPrefix f A B n
    let Y := roundedQRPrefix f B n
    let M : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j ↦ (Y i j).decode f
    obtain ⟨⟨U, hU, hX⟩, htri, hdiag, hposdiag, hpivots, herr⟩ := ih (by omega)
    change X = U * A at hX
    change ‖M - X‖ ≤ E n at herr
    have hXnorm : ‖X‖ ≤ 3 / 2 := by rw [hX, CStarRing.norm_mem_unitary_mul _ hU]; exact hA
    have hXgain (v : EuclideanSpace ℂ (Fin q)) : c * ‖v‖ ≤ ‖toEuclideanLin X v‖ := by
      rw [hX, toEuclideanLin_mul_apply, norm_toEuclideanLin_of_unitary hU]
      exact hgain v
    have hM : ‖M‖ ≤ 2 := by
      calc
        ‖M‖ = ‖(M - X) + X‖ := by rw [sub_add_cancel]
        _ ≤ ‖M - X‖ + ‖X‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [(herr.trans (hbound n (by omega))).trans (min_le_right _ _)]
    obtain ⟨_, hmax, hexch⟩ := qrPivotIndex_correct k Y
      (fun i j ↦ (norm_apply_le_l2_opNorm M i j).trans hM) (by omega) hidx
    let i := qrPivotIndex k Y
    let p := qrActiveRow k i
    let e := qrActiveRow k
    have hkp : k ≤ p := (mem_range_qrActiveRow_iff k p).mp ⟨i, rfl⟩
    obtain ⟨z, hz, hz₀, hzero⟩ :=
      exists_column_residual_of_leading_triangular (k := n) (by omega) X k
        (fun b i hbi ↦ htri i _ b.isLt (Fin.lt_def.mpr hbi)) (fun b ↦ hdiag _ b.isLt)
    have hz₀' (j : Fin (qrBelowCount k + 1)) : z (e j) = 0 :=
      hz₀ _ (Fin.le_def.mp ((mem_range_qrActiveRow_iff k (e j)).mp ⟨j, rfl⟩))
    have hzero' (j : Fin q) (hj : j ∉ Set.range e) : X j k = z j :=
      hzero j (Fin.lt_def.mp (lt_of_not_ge (fun h ↦ hj ((mem_range_qrActiveRow_iff k j).mpr h))))
    have hhgap : s + 2 * E n ≤ c / Real.sqrt (Fintype.card (Fin q)) := by
      rw [Fintype.card_fin]
      rw [← hs₂]
      linarith [(hbound n (by omega)).trans (min_le_left _ _)]
    have hp : s ≤ ‖X p k‖ := by
      have hp' := norm_pivot_after_rowExchange_ge X M e i k k hc hXgain
        (show k ∉ {j : Fin q | j.val < n} from Nat.lt_irrefl _) hz hz₀' hzero' hmax
      rw [rowExchange_eq_swap_mul, Matrix.swap_mul_apply_left] at hp'
      change _ ≤ ‖X p k‖ at hp'
      linarith
    have hl (j : Fin q) (hj : j ∈ l) : k < j := (mem_qrEliminatedRows_iff k j).mp hj
    have hk : k ∉ l := fun hk ↦ (lt_irrefl k) (hl k hk)
    have hcover (j : Fin q) (hj : k < j) : j ∈ l := (mem_qrEliminatedRows_iff k j).mpr hj
    have hExact : exactQRPrefix f A B (n + 1) = givensColumn k k l (rowExchange k p X) := by
      simp only [exactQRPrefix, dite_eq_left (show n < q by omega), k, l, p, X, i, Y]
    have hRounded : roundedQRPrefix f B (n + 1) =
        ComplexWord.roundedGivensColumn f k k l (rowExchange k p Y) := by
      simp only [roundedQRPrefix, dite_eq_left (show n < q by omega)]
      rw [hexch]
    obtain ⟨⟨V, hV, hFactor⟩, hTri, hDiag, hOld⟩ :=
      givensPivotedColumn_triangular X k p hkp l hl hcover
        (hs.trans_le hp) (fun i j hj hji ↦ htri i j hj hji) (fun j hj ↦ hdiag j hj)
    rw [← hExact] at hFactor hTri hDiag hOld
    have hjk (j : Fin q) (hj : j.val < n + 1) : j ≤ k := Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)
    refine ⟨⟨V * U, mul_mem hV hU, by rw [hFactor, hX, Matrix.mul_assoc]⟩,
      fun i j hj ↦ hTri i j (hjk j hj), fun j hj ↦ hDiag j (hjk j hj), ?_, ?_, ?_⟩
    · intro j hj hjq
      rcases lt_or_eq_of_le (hjk j hj) with hj' | rfl
      · rw [hOld j j hj']
        exact hposdiag j hj' hjq
      · have hlast : k < (⟨n + 1, hjq⟩ : Fin q) := Nat.lt_succ_self n
        have hne : l ≠ [] := by
          intro h
          have hm := hcover _ hlast
          rw [h] at hm
          exact List.not_mem_nil hm
        have hswap : rowExchange k p X k k = X p k := by
          simp [rowExchange, Equiv.swap_apply_left]
        obtain ⟨d, hd, he⟩ := givensColumn_pivot_posReal k k l hne hk (rowExchange k p X)
          (by rw [hswap]; exact hs.trans_le hp)
        rw [hswap] at hd
        exact ⟨d, (hs.trans_le hp).trans_le hd, hExact ▸ he⟩
    · intro j hj
      rcases lt_or_eq_of_le (hjk j hj) with hj' | rfl
      · exact hpivots j hj'
      · exact hp
    have hcost : (Fintype.card (Fin q) : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ E n := by
      rw [Fintype.card_fin]
      exact hround.trans (huE n)
    have hC' : 2 + 4 * ‖X‖ / s ≤ C := by
      dsimp [C]
      gcongr
      linarith
    have hlen : l.length ≤ q := by simp [l, qrEliminatedRows, qrBelowCount]
    have herr' : (2 + 4 * ‖X‖ / s) ^ l.length * E n ≤ E (n + 1) := by
      calc
        _ ≤ C ^ l.length * E n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC' _) (hE n)
        _ ≤ C ^ q * E n := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hlen) (hE n)
        _ = _ := by dsimp [E]; rw [Nat.mul_succ, pow_add]; ring
    have hstep := ComplexWord.norm_roundedPivotedColumn_sub_le k k l hk X hXnorm Y e i hc hs (hE n)
      hXgain (I := {j : Fin q | j.val < n}) (by exact Nat.lt_irrefl _) hz hz₀' hzero'
      hmax hhgap hw hprec hcost herr (herr'.trans (hbound (n + 1) hn))
    rw [hRounded, hExact]
    exact hstep.trans herr'

end MPUCircuit

namespace MPUCircuit.ArctanCircuit

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG

variable {α : Type} [Hashable α] [DecidableEq α] {q w : ℕ}

/-- The flag for exchanging a particular candidate with the pivot row. -/
def qrRecordedFlag (f : ℕ) (B : Matrix (Fin q) (Fin q) (ComplexWord w))
    (k : Fin q) (i : Fin (qrBelowCount k + 1)) : Bool :=
  qrIndexWord k (roundedQRPrefix f B k.val) == BitVec.ofNat w i.val

/-- The two represented entries used by a rotation in a given column. -/
def qrRecordedPair (f : ℕ) (B : Matrix (Fin q) (Fin q) (ComplexWord w))
    (k : Fin q) (i : Fin (qrEliminatedRows k).length) : ComplexWord w × ComplexWord w :=
  ComplexWord.roundedGivensColumnPair f k k (qrEliminatedRows k)
    (qrExchangeWords k (roundedQRPrefix f B k.val)) i

/-- A bound for the Boolean nodes added by any one column of the sweep. -/
def qrColumnNodeBound (q f w : ℕ) : ℕ :=
  q * (30 * w ^ 2 + 22 * w + q * (12 * w)) + q * (12 * w) +
    q * ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
      q * (384 * w ^ 2 + 532 * w))

private theorem qrColumn_cost_le (f w : ℕ) (k : Fin q) :
    (qrBelowCount k + 1) * (30 * w ^ 2 + 22 * w + Fintype.card (Fin q) * (12 * w)) +
      qrBelowCount k * (12 * w) + (qrEliminatedRows k).length *
        ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
          Fintype.card (Fin q) * (384 * w ^ 2 + 532 * w)) ≤ qrColumnNodeBound q f w := by
  have hactive : qrBelowCount k + 1 ≤ q := by
    unfold qrBelowCount
    have := k.isLt
    omega
  have hbelow : qrBelowCount k ≤ q := Nat.le_trans (Nat.le_succ _) hactive
  simp only [Fintype.card_fin, qrEliminatedRows, List.length_map, List.length_finRange,
    qrColumnNodeBound]
  gcongr

/-- References to the current rounded matrix and all values needed for
the row exchanges and rotations in the completed columns. -/
structure QRPrefixRefs (g : AIG α) (f : ℕ)
    (v : Fin q → Fin q → (α → Bool) → ComplexWord w) (n : ℕ) (hn : n ≤ q) where
  entries : ∀ i j, ComplexWordRef g (fun a ↦ roundedQRPrefix f (Matrix.of fun i j ↦ v i j a) n i j)
  flags : ∀ (k : Fin n) (i : Fin (qrBelowCount (k.castLE hn) + 1)),
    Bit g (fun a ↦ qrRecordedFlag f (Matrix.of fun i j ↦ v i j a) (k.castLE hn) i)
  pairs : ∀ (k : Fin n) (i : Fin (qrEliminatedRows (k.castLE hn)).length),
    ComplexWordRef g (fun a ↦ (qrRecordedPair f (Matrix.of fun i j ↦ v i j a) (k.castLE hn) i).1) ×
    ComplexWordRef g (fun a ↦ (qrRecordedPair f (Matrix.of fun i j ↦ v i j a) (k.castLE hn) i).2)

/-- Compile the adaptive sweep one column at a time in a single graph.
The recorded outputs remain available after each graph extension. -/
noncomputable def roundedQRPrefixCircuit {aig : AIG α} (f : ℕ) (hw : 0 < w)
    {v : Fin q → Fin q → (α → Bool) → ComplexWord w}
    (r : ∀ i j, ComplexWordRef aig (v i j)) :
    (n : ℕ) → (hn : n ≤ q) → Built aig (n * qrColumnNodeBound q f w)
      (fun g ↦ QRPrefixRefs g f v n hn)
  | 0, _ => ⟨aig, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, r, (fun k ↦ k.elim0), (fun k ↦ k.elim0)⟩
  | n + 1, hn => by
    have hk : n < q := Nat.lt_of_succ_le hn
    let k : Fin q := ⟨n, hk⟩
    let prev := roundedQRPrefixCircuit f hw r n (Nat.le_of_lt hk)
    let out := prev.bind fun _ vals ↦
      (pivotedGivensColumnCircuit f k k hw vals.entries (qrActiveRow k) (qrEliminatedRows k)).map
        fun {g} h (flags, entries, pairs) ↦
          (show QRPrefixRefs g f v (n + 1) hn from
            ⟨by
              intro i j
              simp only [roundedQRPrefix, dite_eq_left hk]
              exact entries i j,
            Fin.lastCases flags (fun j i ↦ (vals.flags j i).cast h),
            Fin.lastCases pairs (fun j i ↦
              ((vals.pairs j i).1.cast h, (vals.pairs j i).2.cast h))⟩)
    apply out.enlarge
    rw [show (n + 1) * qrColumnNodeBound q f w = _ from Nat.succ_mul n _]
    exact Nat.add_le_add_left (by exact qrColumn_cost_le f w k) _

/-- The circuit returns the entire rounded sweep and its recorded
intermediate controls, with at most one column budget per column. -/
theorem roundedQRPrefixCircuit_correct {aig : AIG α} (f : ℕ) (hw : 0 < w)
    {v : Fin q → Fin q → (α → Bool) → ComplexWord w}
    (r : ∀ i j, ComplexWordRef aig (v i j)) (n : ℕ) (hn : n ≤ q) :
    let out := roundedQRPrefixCircuit f hw r n hn
    let B (a : α → Bool) := Matrix.of fun i j ↦ v i j a
    out.graph.decls.size ≤ aig.decls.size + n * qrColumnNodeBound q f w ∧
    (∀ a i j, (evalRefs (out.output.entries i j).real.refs a,
      evalRefs (out.output.entries i j).imag.refs a) = roundedQRPrefix f (B a) n i j) ∧
    (∀ a k i, ⟦out.graph, (out.output.flags k i).ref, a⟧ = qrRecordedFlag f (B a) (k.castLE hn) i) ∧
    ∀ a k i, (evalRefs (out.output.pairs k i).1.real.refs a,
      evalRefs (out.output.pairs k i).1.imag.refs a) = (qrRecordedPair f (B a) (k.castLE hn) i).1 ∧
      (evalRefs (out.output.pairs k i).2.real.refs a,
        evalRefs (out.output.pairs k i).2.imag.refs a) =
          (qrRecordedPair f (B a) (k.castLE hn) i).2 := by
  intro out B
  exact ⟨out.size_le, fun a i j ↦ (out.output.entries i j).evalRefs_eq a,
    fun a k i ↦ (out.output.flags k i).correct a,
    fun a k i ↦ ⟨(out.output.pairs k i).1.evalRefs_eq a, (out.output.pairs k i).2.evalRefs_eq a⟩⟩

end MPUCircuit.ArctanCircuit
