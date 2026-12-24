/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Wielandt.KrausIterateChoi
public import QICLean.Analysis.Real.ComplexSqrt
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import QICLean.Channel.KrausMap.KrausMap
public import QICLean.Kraus.Transfer
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
public import TNLean.MPS.FundamentalTheorem.Refinement.RootIrreducibility
public import TNLean.MPS.Tensor.Physical.BlockingTransfer
public import QICLean.Kraus.IrreducibleAction

/-!
# A cyclic-reset channel whose square has smaller Kraus rank

Five sectors of dimensions \(1,2,2,1,1\) give a seven-dimensional channel.
Its Kraus operators are normalized matrix units from each sector to the next.
The channel has Kraus rank ten, whereas its square has Kraus rank nine.

**Scope restriction (arXiv:1708.00029, Theorem 4.1 converse):** This example
concerns a specified root. It does not rule out choosing a different root of
the same square with fewer Kraus operators. See
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.

It also contains the following results.

* `MPSTensor.CyclicResetCounterexample.square_map_apply`,
  `MPSTensor.CyclicResetCounterexample.transferMap_square_eq_pow`: square of the seven-dimensional
  cyclic-reset channel.
* `MPSTensor.CyclicResetCounterexample.square_isIrreducibleFamily`,
  `MPSTensor.CyclicResetCounterexample.root_isIrreducibleFamily`: irreducibility of the
  seven-dimensional cyclic-reset channel.
-/

@[expose] public section

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

section RootRankCounterexample

open scoped Matrix BigOperators

namespace MPSTensor.CyclicResetCounterexample

/-- The five cyclic sectors have dimensions \(1,2,2,1,1\). -/
def sector : Fin 7 → Fin 5 := ![0, 1, 1, 2, 2, 3, 4]

/-- Matrix-unit indices from a sector to its successor. -/
abbrev AdjacentPair := {p : Fin 7 × Fin 7 // sector p.1 = sector p.2 + 1}

/-- Matrix-unit indices from a sector to its second successor. -/
abbrev TwoStepPair := {p : Fin 7 × Fin 7 // sector p.1 = sector p.2 + 2}

private theorem card_adjacentPair : Fintype.card AdjacentPair = 10 := by
  decide

private theorem card_twoStepPair : Fintype.card TwoStepPair = 9 := by
  decide

/-- The chosen order of the ten adjacent-sector matrix units. -/
noncomputable def adjacentIndex : Fin 10 ≃ AdjacentPair :=
  (finCongr (by exact card_adjacentPair.symm)).trans (Fintype.equivFin AdjacentPair).symm

/-- The chosen order of the nine two-step matrix units. -/
noncomputable def twoStepIndex : Fin 9 ≃ TwoStepPair :=
  (finCongr (by exact card_twoStepPair.symm)).trans (Fintype.equivFin TwoStepPair).symm

/-- The normalization of a matrix unit with the given output row. -/
noncomputable def outputWeight (row : Fin 7) : ℂ :=
  if sector row = 1 ∨ sector row = 2 then Complex.invSqrtTwo else 1

/-- The seven-dimensional cyclic-reset root, on ten physical letters. -/
noncomputable def root : MPSTensor 10 7 := fun i ↦
  outputWeight (adjacentIndex i).val.1 •
    Matrix.stdBasis ℂ (Fin 7) (Fin 7) (adjacentIndex i).val

/-- The square of the cyclic-reset channel, on its minimal nine-letter alphabet. -/
noncomputable def square : MPSTensor 9 7 := fun i ↦
  outputWeight (twoStepIndex i).val.1 •
    Matrix.stdBasis ℂ (Fin 7) (Fin 7) (twoStepIndex i).val

theorem outputWeight_ne_zero (row : Fin 7) : outputWeight row ≠ 0 := by
  unfold outputWeight
  split_ifs <;> simp [Complex.invSqrtTwo_ne_zero]

private theorem weighted_matrixUnits_linearIndependent {n : ℕ}
    {P : (Fin 7 × Fin 7) → Prop}
    (e : Fin n ≃ {p : Fin 7 × Fin 7 // P p}) :
    LinearIndependent ℂ (fun i : Fin n ↦
      outputWeight (e i).val.1 • Matrix.stdBasis ℂ (Fin 7) (Fin 7) (e i).val) := by
  classical
  have hinj : Function.Injective (fun i : Fin n ↦ (e i).val) := by
    intro i j h
    apply e.injective
    exact Subtype.ext h
  have hli : LinearIndependent ℂ (fun i : Fin n ↦
      Matrix.stdBasis ℂ (Fin 7) (Fin 7) (e i).val) :=
    (Matrix.stdBasis ℂ (Fin 7) (Fin 7)).linearIndependent.comp _ hinj
  let w : Fin n → ℂˣ := fun i ↦ Units.mk0 _ (outputWeight_ne_zero (e i).val.1)
  convert hli.units_smul w using 1
  ext i
  simp [w, Pi.smul_apply']

/-- The root channel has Kraus rank ten. -/
theorem choiRank_root : Channel.choiRank (Kraus.mapLM root) = 10 := by
  rw [Channel.choiRank_mapLM_eq_finrank_span]
  have hli : LinearIndependent ℂ root := by
    exact weighted_matrixUnits_linearIndependent adjacentIndex
  simpa using finrank_span_eq_card hli

/-- The square channel has Kraus rank nine. -/
theorem choiRank_square : Channel.choiRank (Kraus.mapLM square) = 9 := by
  rw [Channel.choiRank_mapLM_eq_finrank_span]
  have hli : LinearIndependent ℂ square := by
    exact weighted_matrixUnits_linearIndependent twoStepIndex
  simpa using finrank_span_eq_card hli

private theorem weighted_matrixUnit_conj_mul (w : ℂ) (p : Fin 7 × Fin 7) :
    (w • Matrix.stdBasis ℂ (Fin 7) (Fin 7) p)ᴴ *
      (w • Matrix.stdBasis ℂ (Fin 7) (Fin 7) p) =
        (star w * w) • Matrix.stdBasis ℂ (Fin 7) (Fin 7) (p.2, p.2) := by
  rcases p with ⟨a, b⟩
  simp [Matrix.stdBasis_eq_single, Matrix.conjTranspose_single,
    Matrix.single_mul_single_same]

theorem outputWeight_norm (row : Fin 7) :
    star (outputWeight row) * outputWeight row =
      if sector row = 1 ∨ sector row = 2 then (2 : ℂ)⁻¹ else 1 := by
  unfold outputWeight
  split_ifs <;> simp [Complex.invSqrtTwo_mul_self]

/-- Column sums of the output weights over the pairs of sectors at cyclic distance `k`, reduced
to the integer statement obtained by doubling every weight. -/
private theorem sum_sector_weight (k : Fin 5)
    (hN : ∀ b : Fin 7, ∑ x : Fin 7, ∑ y : Fin 7, (if sector x = sector y + k then
      (if sector x = 1 ∨ sector x = 2 then 1 else 2) * (if y = b then 1 else 0) else 0) = 2)
    (b : Fin 7) :
    ∑ x : Fin 7, ∑ y : Fin 7, (if sector x = sector y + k then
      (if sector x = 1 ∨ sector x = 2 then (2 : ℂ)⁻¹ else 1) • (if y = b then (1 : ℂ) else 0)
        else 0) = 1 := by
  have h := congrArg (fun n : ℕ ↦ (2 : ℂ)⁻¹ * n) (hN b)
  simp only [Nat.cast_sum, Finset.mul_sum] at h
  refine Eq.trans (Finset.sum_congr₂ fun x _ y _ ↦ ?_) (h.trans (by norm_num))
  split_ifs <;> norm_num

/-- The cyclic-reset root is trace preserving. -/
theorem root_isTP : Kraus.IsTP root := by
  classical
  unfold Kraus.IsTP
  have hreindex :
      (∑ i : Fin 10, (root i)ᴴ * root i) =
        ∑ p : AdjacentPair,
          (outputWeight p.val.1 • Matrix.stdBasis ℂ (Fin 7) (Fin 7) p.val)ᴴ *
            (outputWeight p.val.1 • Matrix.stdBasis ℂ (Fin 7) (Fin 7) p.val) := by
    refine Fintype.sum_equiv adjacentIndex _ _ ?_
    intro i
    rfl
  rw [hreindex]
  simp only [weighted_matrixUnit_conj_mul, outputWeight_norm]
  ext b c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.stdBasis_eq_single,
    Matrix.single_apply, Matrix.one_apply]
  by_cases hbc : b = c
  · subst c
    simp only [and_self]
    rw [← Finset.sum_subtype
        (p := fun p : Fin 7 × Fin 7 ↦ sector p.1 = sector p.2 + 1)
        (s := Finset.univ.filter (fun p : Fin 7 × Fin 7 ↦
          sector p.1 = sector p.2 + 1))
        (h := by simp)
        (f := fun p ↦ (if sector p.1 = 1 ∨ sector p.1 = 2
          then (2 : ℂ)⁻¹ else 1) • if p.2 = b then (1 : ℂ) else 0)]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simpa only [ite_true] using sum_sector_weight 1 (by decide +kernel) b
  · have h : ∀ x : Fin 7, ¬(x = b ∧ x = c) := by
      intro x hx
      exact hbc (hx.1.symm.trans hx.2)
    simp only [h, ite_false, smul_zero, Finset.sum_const_zero, hbc]

/-- The nine-letter tensor for the square is trace preserving. -/
theorem square_isTP : Kraus.IsTP square := by
  classical
  unfold Kraus.IsTP
  have hreindex :
      (∑ i : Fin 9, (square i)ᴴ * square i) =
        ∑ p : TwoStepPair,
          (outputWeight p.val.1 • Matrix.stdBasis ℂ (Fin 7) (Fin 7) p.val)ᴴ *
            (outputWeight p.val.1 • Matrix.stdBasis ℂ (Fin 7) (Fin 7) p.val) := by
    refine Fintype.sum_equiv twoStepIndex _ _ ?_
    intro i
    rfl
  rw [hreindex]
  simp only [weighted_matrixUnit_conj_mul, outputWeight_norm]
  ext b c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.stdBasis_eq_single,
    Matrix.single_apply, Matrix.one_apply]
  by_cases hbc : b = c
  · subst c
    simp only [and_self]
    rw [← Finset.sum_subtype
        (p := fun p : Fin 7 × Fin 7 ↦ sector p.1 = sector p.2 + 2)
        (s := Finset.univ.filter (fun p : Fin 7 × Fin 7 ↦
          sector p.1 = sector p.2 + 2))
        (h := by simp)
        (f := fun p ↦ (if sector p.1 = 1 ∨ sector p.1 = 2
          then (2 : ℂ)⁻¹ else 1) • if p.2 = b then (1 : ℂ) else 0)]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simpa only [ite_true] using sum_sector_weight 2 (by decide +kernel) b
  · have h : ∀ x : Fin 7, ¬(x = b ∧ x = c) := by
      intro x hx
      exact hbc (hx.1.symm.trans hx.2)
    simp only [h, ite_false, smul_zero, Finset.sum_const_zero, hbc]

/-- The specified cyclic-reset root defines a quantum channel. -/
theorem root_isChannel : IsChannel (Kraus.mapLM root) :=
  Kraus.isChannel_mapLM root root_isTP

/-- The nine-letter tensor defines a quantum channel. -/
theorem square_isChannel : IsChannel (Kraus.mapLM square) :=
  Kraus.isChannel_mapLM square square_isTP

end MPSTensor.CyclicResetCounterexample

end RootRankCounterexample

section RootRankChannelSquare

/-!
## Square of the seven-dimensional cyclic-reset channel

Two successive reset steps discard the input within its sector and prepare
the normalized identity in the sector two positions later.

Source context: arXiv:1708.00029, Theorem 4.1 converse. This identity
concerns a specified channel root and makes no assertion about the rank of
all roots.
-/

open scoped Matrix BigOperators

namespace MPSTensor.CyclicResetCounterexample

private theorem weightedUnit_map_apply (w : ℂ) (r c a b : Fin 7)
    (X : Matrix (Fin 7) (Fin 7) ℂ) :
    ((w • Matrix.stdBasis ℂ (Fin 7) (Fin 7) (r, c)) * X *
      (w • Matrix.stdBasis ℂ (Fin 7) (Fin 7) (r, c))ᴴ) a b =
      if a = r ∧ b = r then (w * star w) * X c c else 0 := by
  simp only [Matrix.stdBasis_eq_single]
  by_cases ha : a = r <;> by_cases hb : b = r <;>
    simp [ha, hb, mul_comm, mul_left_comm, mul_assoc]

private theorem weightedUnits_map_apply {n : ℕ}
    {P : (Fin 7 × Fin 7) → Prop}
    [Fintype {p : Fin 7 × Fin 7 // P p}]
    (e : Fin n ≃ {p : Fin 7 × Fin 7 // P p})
    (X : Matrix (Fin 7) (Fin 7) ℂ) (a b : Fin 7) :
    (Kraus.mapLM (fun i : Fin n ↦
      outputWeight (e i).val.1 • Matrix.stdBasis ℂ (Fin 7) (Fin 7) (e i).val) X) a b =
      ∑ p : {p : Fin 7 × Fin 7 // P p},
        if a = p.val.1 ∧ b = p.val.1 then
          (outputWeight p.val.1 * star (outputWeight p.val.1)) * X p.val.2 p.val.2
        else 0 := by
  classical
  simp only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.sum_apply]
  rw [← Fintype.sum_equiv e]
  intro x
  exact weightedUnit_map_apply _ _ _ a b X

private theorem resetMap_apply {n : ℕ} (k : Fin 5)
    (e : Fin n ≃ {p : Fin 7 × Fin 7 // sector p.1 = sector p.2 + k})
    (X : Matrix (Fin 7) (Fin 7) ℂ) (a b : Fin 7) :
    (Kraus.mapLM (fun i : Fin n ↦
      outputWeight (e i).val.1 • Matrix.stdBasis ℂ (Fin 7) (Fin 7) (e i).val) X) a b =
      if a = b then
        (outputWeight a * star (outputWeight a)) *
          ∑ c : Fin 7, if sector a = sector c + k then X c c else 0
      else 0 := by
  classical
  rw [weightedUnits_map_apply e]
  let f : Fin 7 × Fin 7 → ℂ := fun p ↦
    if a = p.1 ∧ b = p.1 then
      (outputWeight p.1 * star (outputWeight p.1)) * X p.2 p.2 else 0
  change (∑ p : {p : Fin 7 × Fin 7 // sector p.1 = sector p.2 + k}, f p.val) = _
  rw [← Finset.subtype_univ (fun p : Fin 7 × Fin 7 => sector p.1 = sector p.2 + k)]
  rw [Finset.sum_subtype_eq_sum_filter]
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst b
    simp only [f, and_self, ↓reduceIte]
    rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    have hsum :
        (∑ r : Fin 7,
          if sector r = sector c + k then
            if a = r then outputWeight r * (star (outputWeight r) * X c c) else 0
          else 0) =
        (if sector a = sector c + k then
          if a = a then outputWeight a * (star (outputWeight a) * X c c) else 0
        else 0) := by
      apply Finset.sum_eq_single a
      · intro r _ hr
        simp [Ne.symm hr]
      · simp
    simpa only [mul_assoc, mul_ite, mul_zero, ite_true] using hsum
  · have hrow (r : Fin 7) : ¬(a = r ∧ b = r) := by
      rintro ⟨har, hbr⟩
      exact hab (har.trans hbr.symm)
    simp [f, hab, hrow]

private theorem root_map_diag (X : Matrix (Fin 7) (Fin 7) ℂ)
    (a b : Fin 7) :
    (Kraus.mapLM root X) a b =
      if a = b then
        (outputWeight a * star (outputWeight a)) *
          ∑ c : Fin 7, if sector a = sector c + 1 then X c c else 0
      else 0 := by
  change (Kraus.mapLM (fun i : Fin 10 ↦
    outputWeight (adjacentIndex i).val.1 •
      Matrix.stdBasis ℂ (Fin 7) (Fin 7) (adjacentIndex i).val) X) a b = _
  exact resetMap_apply 1 adjacentIndex X a b

/-- The two-step reset discards off-diagonal entries and prepares the
normalized identity in the sector two positions later. -/
theorem square_map_apply (X : Matrix (Fin 7) (Fin 7) ℂ)
    (a b : Fin 7) :
    (Kraus.mapLM square X) a b =
      if a = b then
        (outputWeight a * star (outputWeight a)) *
          ∑ c : Fin 7, if sector a = sector c + 2 then X c c else 0
      else 0 := by
  change (Kraus.mapLM (fun i : Fin 9 ↦
    outputWeight (twoStepIndex i).val.1 •
      Matrix.stdBasis ℂ (Fin 7) (Fin 7) (twoStepIndex i).val) X) a b = _
  exact resetMap_apply 2 twoStepIndex X a b

/-- Two successive cyclic resets equal the direct two-step reset channel.
Source context: arXiv:1708.00029, Theorem 4.1 converse. -/
theorem transferMap_square_eq_pow :
    Kraus.mapLM square = (Kraus.mapLM root) ^ 2 := by
  apply LinearMap.ext
  intro X
  ext a b
  rw [pow_two]
  change (Kraus.mapLM square X) a b =
    (Kraus.mapLM root (Kraus.mapLM root X)) a b
  rw [square_map_apply, root_map_diag]
  by_cases hab : a = b
  · subst b
    simp only [↓reduceIte]
    simp_rw [root_map_diag X]
    fin_cases a <;>
      simp [sector, outputWeight, Complex.invSqrtTwo_mul_self,
        Fin.sum_univ_succ] <;> ring
  · simp [hab]

end MPSTensor.CyclicResetCounterexample

end RootRankChannelSquare

section RootRankIrreducibility

/-!
## Irreducibility of the seven-dimensional cyclic-reset channel

The two-step matrix units act transitively on the five cyclic sectors.
Consequently the square channel, and hence its root, have no nontrivial
invariant subspace.

Source context: arXiv:1708.00029, Theorem 4.1. The example concerns the
rank of a specified channel root; it does not obstruct selecting another root.
-/

open scoped Matrix

namespace MPSTensor.CyclicResetCounterexample

private theorem square_unit_preserves
    (W : Submodule ℂ (Fin 7 → ℂ))
    (hW : Matrix.IsInvariantSubmodule square W)
    (a b : Fin 7) (hab : sector a = sector b + 2)
    (v : Fin 7 → ℂ) (hv : v ∈ W) :
    (Matrix.stdBasis ℂ (Fin 7) (Fin 7) (a, b)).mulVec v ∈ W := by
  let i : Fin 9 := twoStepIndex.symm ⟨(a,b),hab⟩
  have hi := hW i v hv
  have hi' : outputWeight a •
      (Matrix.stdBasis ℂ (Fin 7) (Fin 7) (a,b)).mulVec v ∈ W := by
    simpa only [square, i, Equiv.apply_symm_apply, Matrix.smul_mulVec] using hi
  have := W.smul_mem (outputWeight a)⁻¹ hi'
  simpa only [smul_smul, inv_mul_cancel₀ (outputWeight_ne_zero a), one_smul] using this

private def sectorRepresentative : Fin 5 → Fin 7 := ![0, 1, 3, 5, 6]

private theorem sector_sectorRepresentative (s : Fin 5) :
    sector (sectorRepresentative s) = s := by
  fin_cases s <;> decide

private theorem five_two_steps_cover (s t : Fin 5) :
    t = s + 2 ∨
    t = (s + 2) + 2 ∨
    t = ((s + 2) + 2) + 2 ∨
    t = (((s + 2) + 2) + 2) + 2 ∨
    t = ((((s + 2) + 2) + 2) + 2) + 2 := by
  fin_cases s <;> fin_cases t <;> decide

private theorem standardUnit_mulVec (a b : Fin 7) (v : Fin 7 → ℂ) :
    (Matrix.stdBasis ℂ (Fin 7) (Fin 7) (a, b)).mulVec v =
      v b • Pi.single a (1 : ℂ) := by
  ext x
  simp [Matrix.stdBasis_eq_single, Matrix.single_mulVec, Pi.single_apply,
    Function.update_apply]

/-- The nine two-step matrix units act irreducibly on the seven-dimensional
bond space. Source context: arXiv:1708.00029, Theorem 4.1 converse. -/
theorem square_isIrreducibleFamily : Kraus.IsIrreducibleFamily square := by
  classical
  apply Kraus.isIrreducibleFamily_of_isIrreducibleAction square
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.mp hbot
  obtain ⟨b, hb⟩ : ∃ b : Fin 7, v b ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  have hstep (a b : Fin 7) (hab : sector a = sector b + 2)
      (v : Fin 7 → ℂ) (hv : v ∈ W) (hvb : v b ≠ 0) :
      Pi.single a (1 : ℂ) ∈ W := by
    have h := square_unit_preserves W hW a b hab v hv
    rw [standardUnit_mulVec] at h
    have h' := W.smul_mem (v b)⁻¹ h
    simpa only [smul_smul, inv_mul_cancel₀ hvb, one_smul] using h'
  have hnext (s : Fin 5)
      (hs : ∀ a : Fin 7, sector a = s → Pi.single a (1 : ℂ) ∈ W) :
      ∀ a : Fin 7, sector a = s + 2 → Pi.single a (1 : ℂ) ∈ W := by
    intro a ha
    let b := sectorRepresentative s
    have hbW : Pi.single b (1 : ℂ) ∈ W :=
      hs b (sector_sectorRepresentative s)
    apply hstep a b (by simpa only [b, sector_sectorRepresentative] using ha)
      (Pi.single b (1 : ℂ)) hbW
    simp [b]
  let s := sector b
  have h1 : ∀ a : Fin 7, sector a = s + 2 → Pi.single a (1 : ℂ) ∈ W := by
    intro a ha
    exact hstep a b ha v hv hb
  have h2 := hnext (s + 2) h1
  have h3 := hnext ((s + 2) + 2) h2
  have h4 := hnext (((s + 2) + 2) + 2) h3
  have h5 := hnext ((((s + 2) + 2) + 2) + 2) h4
  have hall (a : Fin 7) : Pi.single a (1 : ℂ) ∈ W := by
    rcases five_two_steps_cover s (sector a) with h | h | h | h | h
    · exact h1 a h
    · exact h2 a h
    · exact h3 a h
    · exact h4 a h
    · exact h5 a h
  apply top_unique
  intro w _
  rw [← Finset.univ_sum_single w]
  apply Submodule.sum_mem
  intro a _
  have heq : Pi.single a (w a) = w a • Pi.single a (1 : ℂ) := by
    ext x
    by_cases h : x = a <;> simp [h]
  rw [heq]
  exact W.smul_mem (w a) (hall a)

/-- The original cyclic-reset root is irreducible because its square is.
Source context: arXiv:1708.00029, Theorem 4.1 converse. -/
theorem root_isIrreducibleFamily : Kraus.IsIrreducibleFamily root := by
  apply isIrreducibleFamily_of_transferMap_eq_block square root 2
    square_isIrreducibleFamily
  rw [Kraus.transferMap_block]
  exact transferMap_square_eq_pow

end MPSTensor.CyclicResetCounterexample

end RootRankIrreducibility

section SuppliedRootObstruction

/-!
## A supplied root need not fit the target's physical dimension

The seven-dimensional cyclic-reset channel has ten independent Kraus
operators, while its square has nine. The square's nine-letter tensor is
irreducible and trace preserving, so it is a single normalized periodic
block. Thus a root supplied by channel divisibility cannot always be
compressed to the target's physical alphabet.
-/

open scoped Matrix

namespace MPSTensor

/-- A periodic tensor is its own one-block irreducible form, with weight one.
Source: arXiv:1708.00029, equation `eq:irreducible-form`. -/
private noncomputable def oneBlockForm {d D m : ℕ}
    (B : MPSTensor d D) (hB : IsPeriodic m B) : IsIrreducibleForm B := by
  refine {
    r := 1
    dim := fun _ => D
    blocks := fun _ => B
    μ := fun _ => 1
    period := fun _ => m
    periodic := fun _ => hB
    weight_pos := ?_
    sameMPV := ?_ }
  · intro k
    norm_num
  · intro N σ
    rw [mpv_toTensorFromBlocks_eq_sum]
    simp

open CyclicResetCounterexample in
/-- A normalized irreducible nine-letter tensor has a supplied channel
square root of Kraus rank ten. That root has no nine-term Kraus
representation. This refutes the universal supplied-root bound, not the
existential root-selection claim in arXiv:1708.00029, Theorem 4.1,
lines 812--818. See `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem supplied_root_rank_counterexample :
    Nonempty (IsIrreducibleForm square) ∧
      (∃ m, IsPeriodic m square) ∧
      IsPDivisibleChannel (Kraus.mapLM square) 2 ∧
      IsChannel (Kraus.mapLM root) ∧
      Channel.choiRank (Kraus.mapLM square) = 9 ∧
      Channel.choiRank (Kraus.mapLM root) = 10 ∧
      Kraus.mapLM square = (Kraus.mapLM root) ^ 2 ∧
      ¬ Channel.HasKrausRankLE (Kraus.mapLM root) 9 := by
  obtain ⟨m, hm⟩ := exists_isPeriodic_of_irreducible_of_isLeftCanonical square
    square_isIrreducibleFamily square_isTP
  refine ⟨⟨oneBlockForm square hm⟩, ⟨m, hm⟩,
    ⟨Kraus.mapLM root, root_isChannel, transferMap_square_eq_pow⟩,
    root_isChannel, choiRank_square, choiRank_root, transferMap_square_eq_pow, ?_⟩
  intro hRank
  have hle := Channel.choiRank_le_of_hasKrausRankLE hRank
  rw [choiRank_root] at hle
  omega

end MPSTensor

end SuppliedRootObstruction
