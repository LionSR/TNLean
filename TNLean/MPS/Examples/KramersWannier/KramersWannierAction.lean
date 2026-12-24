/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.KramersWannier.KramersWannier
public import TNLean.MPS.Examples.KramersWannier.KramersWannierSource
public import TNLean.MPS.FundamentalTheorem.Compression.ExplicitGauge
public import TNLean.MPS.FundamentalTheorem.Compression.FlagGauge
public import TNLean.MPS.FundamentalTheorem.Compression.FusionTensors
public import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
public import TNLean.MPS.Operator.Product.ActionTensor

/-!
# Kramers–Wannier duality on product and GHZ states

For `L > 0`, the unnormalised periodic Ising kernel
`⟨s'|D~|s⟩ = ∏_j (-1)^{s'_j (s_j + s_{j+1})}` acts on the unnormalised states
`P_L = (|0⟩ + |1⟩)^{⊗ L}` and `G_L = |0…0⟩ + |1…1⟩` by
`D~ P_L = 2^L G_L` and `D~ G_L = 2 P_L`.
The word-trace identities below establish these coefficient formulas. Since
`P_L = 2^{L/2} |+⟩^{⊗ L}` for normalized `|+⟩`, converting the latter formula to
normalized product-state notation introduces a norm factor, not a new tensor weight.

These are the product-state and symmetry-broken GHZ examples of Ising duality.
Aasen–Mong–Fendley, arXiv:1601.07185, discuss the ordered/disordered interpretation;
their defect kernel has an additional factor `2^{-L/2}`. The explicit action tensors
and gauges here are recorded in `Notes/OpenProblemsTN/checks/p5_more_examples_data.md`, §2.
`kwTensor` is imported from `KramersWannier` with the raw normalization above.

For the action on `P_L`, the two GHZ targets each carry weight `2`, the remainder
vanishes, and both compression pairs are sitewise intertwiners. For the action on `G_L`,
the target is two unweighted copies of the product-state tensor. A nonzero right
intertwiner exists, but every left intertwiner vanishes, ruling out a biorthogonal
sitewise pair. The word-level compression still holds.

## Main definitions

* `KWExample.plusTensor`, `KWExample.ghz0`, `KWExample.ghz1`: the product-state tensor and the
  two Greenberger–Horne–Zeilinger sectors.
* `KWExample.kwPlus`, `KWExample.kwGHZ`: the two action tensors.
* `KWExample.plusCompression`, `KWExample.kwGHZCompression`: the multi-block compression data.

## Main results

* `KWExample.kwPlus_trace_evalWord_eq_sum`, `KWExample.kwGHZ_trace_evalWord_eq_two`: the
  word-trace identities.
* `KWExample.plus_remainder_eq_zero`: the split occurrence of part (a).
* `KWExample.kwGHZ_left_intertwiner_eq_zero`, `KWExample.kwGHZ_right_intertwiner`: the
  obstruction to a biorthogonal sitewise pair in part (b), and the one-sided witness that
  survives.
* `KWExample.mpv_plusTensor_eq_plusState`, `KWExample.mpv_ghz_eq_ghzState`: the periodic
  states of `plusTensor` and `ghz` are the states `plusState` and `ghzState` on which
  `KWExample.kwTensor_mpo_mulVec_plus` and `KWExample.kwTensor_mpo_mulVec_ghz` compute the
  action of the kernel directly.

## References

* `Notes/OpenProblemsTN/checks/p5_more_examples_data.md`, §2.
* Aasen–Mong–Fendley, arXiv:1601.07185 (topological defects on the lattice; the Kramers–Wannier
  duality defect of the Ising chain).
* Seiberg–Shao, arXiv:2307.02534 (Majorana chains and non-invertible symmetries).
-/

@[expose] public section

open MPTensor

noncomputable section

open scoped Matrix Kronecker BigOperators
open Matrix

namespace KWExample

open MPSTensor

/-! ### The Kramers–Wannier duality kernel -/

/-! The Kramers–Wannier tensor `kwTensor` is defined in `Examples/KramersWannier.lean`. -/

/-! ### Part (a): the duality on the product state -/

/-- The integer matrices of the bond-one product-state tensor `A^{s'} = 1`. -/
def plusIntTensor : Fin 2 → Matrix (Fin 1) (Fin 1) ℤ := fun _ => 1

/-- The product-state tensor generating the unnormalised paramagnetic state `∑_s |s⟩` (data
file §2.1). -/
def plusTensor : MPSTensor 2 1 := fun _ => 1

theorem plusTensor_eq : plusTensor = fun j => complexOfInt (plusIntTensor j) := by
  funext j
  simp [plusTensor, plusIntTensor, complexOfInt_one]

/-- The action tensor `Ãtilde = D~ · P_L` of part (a) (data file §2.1). -/
def kwPlus : MPSTensor 2 2 := MPOTensor.actTensor kwTensor plusTensor

theorem kwPlus_eq (i : Fin 2) :
    kwPlus i = complexOfInt (actTensorR kwIntTensor plusIntTensor i) := by
  rw [kwPlus, plusTensor_eq]
  exact actTensor_complexOfRing _ kwIntTensor plusIntTensor i

/-- The all-zero Greenberger–Horne–Zeilinger sector, `A_0^{s'} = δ_{s',0}` (data file §2.1). -/
def ghz0 : MPSTensor 2 1 := ![!![1], !![0]]

/-- The all-one Greenberger–Horne–Zeilinger sector, `A_1^{s'} = δ_{s',1}` (data file §2.1). -/
def ghz1 : MPSTensor 2 1 := ![!![0], !![1]]

/-- The target slots of part (a): both Greenberger–Horne–Zeilinger sectors. -/
abbrev PlusS : Finset (Fin 2) := Finset.univ

/-- The bond dimension of each target slot: both sectors are one-dimensional. -/
abbrev PlusD : Fin 2 → ℕ := fun _ => 1

/-- The weighted targets of part (a): each Greenberger–Horne–Zeilinger sector with weight `2`
(data file §2.1). -/
def plusTarget : (s : Fin 2) → MPSTensor 2 (PlusD s) := ![(2 : ℂ) • ghz0, (2 : ℂ) • ghz1]

/-- The integer targets of part (a): the weighted sectors `2 A_0`, `2 A_1`, with
`A_s^{s'} = δ_{s',s}`. -/
def plusTargetInt (s : Fin 2) (i : Fin 2) : Matrix (Fin 1) (Fin 1) ℤ :=
  !![if i = s then 2 else 0]

theorem plusTarget_eq (s : Fin 2) (i : Fin 2) :
    plusTarget s i = complexOfInt (plusTargetInt s i) := by
  ext p q
  fin_cases s <;> fin_cases i <;> simp [plusTarget, plusTargetInt, ghz0, ghz1, complexOfInt]

/-- The integer entries of the sectors' compressions: the vectors `(1, 1)` and `(1, -1)`, which are
both the compressions out of the bond space and twice those into it (data file §2.1). -/
def plusVector (s : Fin 2) : Fin 2 → ℤ := ![1, ![1, -1] s]

/-- **The multi-block asymmetric compression datum of part (a).** -/
def plusCompression : MultiBlockCompression kwPlus PlusS plusTarget :=
  .ofRingFusionTensors (Int.castRingHom ℂ) 0 rfl (actTensorR kwIntTensor plusIntTensor)
    kwPlus_eq plusTargetInt plusTarget_eq (fun s => Matrix.replicateCol (Fin 1) (plusVector s))
    (fun s => Matrix.replicateRow (Fin 1) (plusVector s)) 2 (by norm_num) (by decide) (by decide)

/-- **The word-trace identity of part (a)** (data file §2.1). -/
theorem kwPlus_trace_evalWord_eq_sum (w : List (Fin 2)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord kwPlus w) =
      Matrix.trace (Kraus.evalWord ((2 : ℂ) • ghz0) w) +
        Matrix.trace (Kraus.evalWord ((2 : ℂ) • ghz1) w) := by
  have h := plusCompression.trace_evalWord_eq_sum w hw
  simpa [plusTarget, Fin.sum_univ_two] using h

/-- **The dimension count of part (a)**: `2 = 1 + 1 + 0`. -/
theorem plus_dim_eq : (2 : ℕ) = ∑ s ∈ PlusS, PlusD s + 0 :=
  plusCompression.dim_eq

/-- **The residual of part (a) vanishes**: the extension splits (data file §2.1), and both
compression pairs are sitewise intertwiners
(`MPSTensor.MultiBlockCompression.mul_right_of_remainder_eq_zero`,
`MPSTensor.MultiBlockCompression.left_mul_of_remainder_eq_zero`). -/
theorem plus_remainder_eq_zero (i : Fin 2) : plusCompression.remainder i = 0 :=
  MultiBlockCompression.remainder_ofFusionTensors i

/-! ### Part (b): the duality on the Greenberger–Horne–Zeilinger state -/

/-- The integer matrices of the Greenberger–Horne–Zeilinger tensor, `A^0 = diag(1,0)`,
`A^1 = diag(0,1)` (data file §2.2). -/
def ghzIntTensor : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![1, 0; 0, 0]
  | 1 => !![0, 0; 0, 1]

/-- The Greenberger–Horne–Zeilinger tensor, generating `|0…0⟩ + |1…1⟩`. -/
def ghz : MPSTensor 2 2 := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]

theorem ghz_eq (i : Fin 2) : ghz i = complexOfInt (ghzIntTensor i) := by
  fin_cases i <;> ext p q <;> fin_cases p <;> fin_cases q <;>
    norm_num [ghz, ghzIntTensor, complexOfInt]

/-- The action tensor `B~ = D~ · (|0…0⟩ + |1…1⟩)` of part (b) (data file §2.2). -/
def kwGHZ : MPSTensor 2 4 := MPOTensor.actTensor kwTensor ghz

/-- The integer matrices of `kwGHZ` (data file §2.2). -/
def kwGHZInt : Fin 2 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![1, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 1]
  | 1 => !![1, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, -1, 0, 1]

theorem kwGHZ_eq (i : Fin 2) : kwGHZ i = complexOfInt (kwGHZInt i) := by
  have hi : actTensorR kwIntTensor ghzIntTensor i = kwGHZInt i := by revert i; decide
  change MPOTensor.actTensor kwTensor ghz i = _
  unfold kwTensor
  rw [show ghz = fun j => complexOfInt (ghzIntTensor j) from funext ghz_eq,
    actTensor_complexOfRing _ kwIntTensor ghzIntTensor i, hi]

/-- The target slots of part (b): two copies of the same paramagnetic product-state target
(data file §2.2, "multiplicity two"). -/
abbrev KWGHZS : Finset (Fin 2) := Finset.univ

/-- The bond dimension of each copy: the product-state tensor is one-dimensional. -/
abbrev KWGHZD : Fin 2 → ℕ := fun _ => 1

/-- The repeated target of part (b): two unweighted copies of `plusTensor` (data file §2.2). -/
def kwGHZTarget : (s : Fin 2) → MPSTensor 2 (KWGHZD s) := fun _ => plusTensor

/-- The permutation matrix with the columns `e₀, e₃, e₁, e₂`. In this order the letters of part (b)
are upper triangular: first the two product-state copies, then the two zero slots (data file
§2.2). -/
def kwGHZGaugeInvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0]

/-- **The multi-block asymmetric compression datum of part (b).** -/
def kwGHZCompression : MultiBlockCompression kwGHZ KWGHZS kwGHZTarget :=
  .ofRingFlag (Int.castRingHom ℂ) 2 (Sum.elim (fun s => s.val) fun t => 2 + t) (by decide)
    (by decide) kwGHZInt kwGHZ_eq (fun _ => plusIntTensor) (fun _ => congrFun plusTensor_eq)
    kwGHZGaugeInvIntᵀ kwGHZGaugeInvInt (by decide) (by decide)

/-- Every word evaluation of the constant product-state tensor is the identity, since every
letter's matrix is `1`. -/
theorem plusTensor_evalWord (w : List (Fin 2)) : Kraus.evalWord plusTensor w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [Kraus.evalWord, plusTensor, ih, Matrix.one_mul]

/-- **The word-trace identity of part (b)**: the generated coefficient family is constant
(data file §2.2). -/
theorem kwGHZ_trace_evalWord_eq_two (w : List (Fin 2)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord kwGHZ w) = 2 := by
  have h := kwGHZCompression.trace_evalWord_eq_sum w hw
  simp only [kwGHZTarget, Fin.sum_univ_two, plusTensor_evalWord, Matrix.trace_fin_one,
    Matrix.one_apply_eq] at h
  rw [h]
  norm_num

/-- **The dimension count of part (b)**: `4 = 1 + 1 + 2`. -/
theorem kwGHZ_dim_eq : (4 : ℕ) = ∑ s ∈ KWGHZS, KWGHZD s + 2 :=
  kwGHZCompression.dim_eq

/-- **Nilpotency of the residual of part (b)** at the theorem's bound `r = |S| + z = 4`. -/
theorem kwGHZ_evalWord_remainder_eq_zero (w : List (Fin 2)) (hw : 4 ≤ w.length) :
    Kraus.evalWord kwGHZCompression.remainder w = 0 := by
  refine kwGHZCompression.evalWord_remainder_eq_zero w ?_
  change 2 + 2 ≤ w.length
  omega

/-- The explicit residual matrices of part (b) (data file §2.2, `R^0`, `R^1`). -/
def kwGHZRemainderInt : Fin 2 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0]
  | 1 => !![0, 0, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, -1, 0, 0]

theorem kwGHZRemainder_eq (i : Fin 2) :
    kwGHZCompression.remainder i = complexOfInt (kwGHZRemainderInt i) :=
  (MultiBlockCompression.remainder_ofRingFlag i).trans
    (congrArg complexOfInt (by revert i; decide))

/-- **The sharpened nilpotency of part (b)**: the residual squares to zero directly, not merely
at the theorem's generic bound (data file §2.2, `R^i R^j = 0`). -/
theorem kwGHZ_remainder_mul_remainder (i j : Fin 2) :
    kwGHZCompression.remainder i * kwGHZCompression.remainder j = 0 := by
  rw [kwGHZRemainder_eq, kwGHZRemainder_eq, ← complexOfInt_mul]
  have hzero : kwGHZRemainderInt i * kwGHZRemainderInt j = 0 := by revert i j; decide
  rw [hzero]
  ext p q
  simp [complexOfInt]

/-- **The non-split obstruction of part (b)**: no nonzero left sitewise intertwiner exists for
the paramagnetic target, so the word-level compression is the strongest local relation available
(data file §2.2). -/
theorem kwGHZ_left_intertwiner_eq_zero (u : Fin 4 → ℂ)
    (h : ∀ i, u ᵥ* kwGHZ i = plusTensor i 0 0 • u) : u = 0 := by
  have h0 := h 0
  have h1 := h 1
  rw [kwGHZ_eq] at h0 h1
  simp only [plusTensor, Matrix.one_apply_eq] at h0 h1
  have e1 := congrFun h0 1
  have e2 := congrFun h0 2
  have f1 := congrFun h1 1
  have f2 := congrFun h1 2
  simp only [Matrix.vecMul_apply_eq_sum, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, Fin.sum_univ_four,
    kwGHZInt, complexOfInt_apply, Pi.smul_apply, smul_eq_mul, one_mul] at e1 e2 f1 f2
  push_cast at e1 e2 f1 f2
  have hu3 : u 3 = 0 := by linear_combination (e1 - f1) / 2
  have hu1 : u 1 = 0 := by linear_combination hu3 - e1
  have hu0 : u 0 = 0 := by linear_combination (e2 - f2) / 2
  have hu2 : u 2 = 0 := by linear_combination hu0 - e2
  funext k
  fin_cases k
  exacts [hu0, hu1, hu2, hu3]

/-- **A sitewise right intertwiner does exist for the paramagnetic target of part (b)**: the
first coordinate `e₀` (data file §2.2, the sitewise right intertwiner space is two-dimensional,
spanned by `e₀` and `e₃`). -/
theorem kwGHZ_right_intertwiner (i : Fin 2) :
    kwGHZ i *ᵥ (Pi.single (0 : Fin 4) (1 : ℂ)) =
      plusTensor i 0 0 • Pi.single (0 : Fin 4) (1 : ℂ) := by
  rw [kwGHZ_eq]
  simp only [plusTensor, Matrix.one_apply_eq, one_smul]
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, kwGHZInt, complexOfInt, Pi.single_apply]

theorem kwGHZ_right_intertwiner_ne_zero :
    (Pi.single (0 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

/-! ### The periodic states of the product-state and GHZ tensors -/

/-- Bridge: the periodic state of `plusTensor` is the unnormalized paramagnetic state
`plusState`, at every length. -/
theorem mpv_plusTensor_eq_plusState (N : ℕ) :
    (fun σ : Fin N → Fin 2 => mpv plusTensor σ) = plusState N := by
  funext σ
  simp [plusTensor_evalWord, plusState]

/-- Every word evaluation of `ghz` is diagonal, with entry `1` at `k` exactly when every letter
of the word is `k`. -/
theorem ghz_evalWord (w : List (Fin 2)) :
    Kraus.evalWord ghz w = Matrix.diagonal fun k => if ∀ x ∈ w, x = k then 1 else 0 := by
  induction w with
  | nil => simp [Kraus.evalWord]
  | cons i w ih =>
    have hi : ghz i = Matrix.diagonal fun k => if i = k then 1 else 0 := by
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [ghz]
    rw [Kraus.evalWord, ih, hi, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hk : i = k <;> simp [hk]

/-- Bridge: the periodic state of `ghz` is the unnormalized ferromagnetic state `ghzState`, at
every length (at length zero both equal `2`). -/
theorem mpv_ghz_eq_ghzState (N : ℕ) :
    (fun σ : Fin N → Fin 2 => mpv ghz σ) = ghzState N := by
  funext σ
  rw [mpv_eq, coeff_eq, ghz_evalWord, Matrix.trace_diagonal, Fin.sum_univ_two, ghzState]
  have h0 : (∀ x ∈ List.ofFn σ, x = 0) ↔ σ = 0 := by
    simp [funext_iff]
  have h1 : (∀ x ∈ List.ofFn σ, x = 1) ↔ σ = flipConfig 0 := by
    simp only [List.forall_mem_ofFn_iff, funext_iff, flipConfig, Pi.zero_apply]
    rfl
  rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]

/-- The action tensor `kwPlus` has the periodic states `2^N` times those of `ghz`, the
tensor-level reading of `kwTensor_mpo_mulVec_plus`. -/
theorem mpv_kwPlus_eq_smul_mpv_ghz (N : ℕ) [NeZero N] :
    (fun σ : Fin N → Fin 2 => mpv kwPlus σ) = (2 : ℂ) ^ N • fun σ => mpv ghz σ := by
  rw [kwPlus, ← MPOTensor.mpo_mulVec_mpv, mpv_plusTensor_eq_plusState, mpv_ghz_eq_ghzState,
    kwTensor_mpo_mulVec_plus]

/-- The action tensor `kwGHZ` has the periodic states twice those of `plusTensor`, the
tensor-level reading of `kwTensor_mpo_mulVec_ghz`. -/
theorem mpv_kwGHZ_eq_two_smul_mpv_plusTensor (N : ℕ) [NeZero N] :
    (fun σ : Fin N → Fin 2 => mpv kwGHZ σ) = (2 : ℂ) • fun σ => mpv plusTensor σ := by
  rw [kwGHZ, ← MPOTensor.mpo_mulVec_mpv, mpv_plusTensor_eq_plusState, mpv_ghz_eq_ghzState,
    kwTensor_mpo_mulVec_ghz]

end KWExample
