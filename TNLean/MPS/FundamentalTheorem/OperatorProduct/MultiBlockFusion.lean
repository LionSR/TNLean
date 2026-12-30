/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Arbitrary.BlockPartition
public import TNLean.MPS.Operator.PairAlphabet
public import TNLean.MPS.Operator.Product.ActionTensor
import QICLean.Kraus.IrreducibleAction
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalityChain
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Products of matrix product operators with several blocks

Matrix product operators act on matrix product states and on one another by stacking:
`O_L(T) O_L(S) = O_L(T · S)` and `O_L(T) ψ_L(A) = ψ_L(T · A)`. The fundamental theorem for
arbitrary tensors turns an equation between periodic operators or states at every length into a
statement about the bond spaces of the stacked tensors. All tensors may have several blocks, the
blocks may be repeated or periodic, and nothing is blocked or brought to a canonical form.

* `O(T) O(S) = O(U)`: let `T`, `S`, `U` have reductions onto `(C_s)`, `(C'_t)`, `(E_u)`. The
  equation holds at every positive length if and only if the blocks `E_u` can be distributed over
  the pairs `(s, t)` so that every `C_s · C'_t` has a reduction onto the blocks assigned to it.
  These reductions are the fusion tensors.
* `O(T) ψ(A) = ψ(A')`: the same statement for the action tensors.
* If `O(N) O(M) = 1` at every positive length, `M` permutes admissible blocks of states, and `M`
  itself has exactly one admissible block. So a matrix product operator with two or more blocks has
  no inverse that is a matrix product operator: its symmetry is non-invertible.

For one block in each factor these are the fusion and action tensors of arXiv:2203.12563,
equations `fusiontensorG2` and `mpoMPSsten`, obtained there for injective blocks.

## Main results

* `MPOTensor.mpo_mul_mpo_eq_iff_exists_fusion`, `MPOTensor.mpo_mulVec_mpv_eq_iff_exists_action`.
* `MPOTensor.exists_equiv_action_of_mpo_mul_mpo_eq_one`: invertible operators permute blocks.
* `MPOTensor.exists_isNormal_sameMPV₂Pos_actTensor`: invertible operators preserve normality.
* `MPOTensor.card_eq_one_of_mpo_mul_mpo_eq_one`: invertible operators have one block.
* `MPOTensor.exists_mpo_mul_mpo_ne_one`: an operator with two blocks has no inverse of finite bond
  dimension.
-/

@[expose] public section

open MPTensor MPSTensor

open scoped Matrix

namespace MPSTensor

variable {α J κ : Type*} [Fintype J] [Fintype κ] {DB : J → ℕ} {DE : κ → ℕ}

/-- A linear relation between periodic states at every positive length, in terms of word traces. -/
theorem forall_sum_mpv_eq_iff {B : ∀ j, MPTensor α (Fin (DB j))}
    {E : ∀ u, MPTensor α (Fin (DE u))} {c : κ → ℂ} :
    (∀ L, 0 < L → ∑ j, (fun σ : Fin L → α => mpv (B j) σ) = ∑ u, c u • fun σ => mpv (E u) σ) ↔
      ∀ w : List α, w ≠ [] →
        ∑ j, (Kraus.evalWord (B j) w).trace = ∑ u, c u * (Kraus.evalWord (E u) w).trace := by
  refine ⟨fun h w hw => ?_, fun h L hL => funext fun σ => ?_⟩
  · simpa [mpv, coeff, List.ofFn_get] using
      congrFun (h w.length (List.length_pos_of_ne_nil hw)) w.get
  · simpa [mpv, coeff] using h (List.ofFn σ) (by simpa using hL.ne')

/-- **Independence of the periodic states.** For admissible, pairwise not gauge related tensors, a
linear relation between the periodic states that holds with the same coefficients at every positive
length is trivial. -/
theorem eq_zero_of_forall_mpv_sum_eq_zero {E : ∀ u, MPTensor α (Fin (DE u))}
    (hE : ∀ u, IsAdmissible (E u)) (hne : Pairwise fun u v => ¬ IsGaugeRelated (E u) (E v))
    {c : κ → ℂ} (h : ∀ L, 0 < L → ∑ u, c u • (fun σ : Fin L → α => mpv (E u) σ) = 0) : c = 0 :=
  eq_zero_of_forall_sum_mul_trace_evalWord_eq_zero E hE hne c fun w hw => by
    simpa using ((forall_sum_mpv_eq_iff (J := Empty) (DB := Empty.elim) (B := fun j => j.elim)).1
      (fun L hL => by simpa using (h L hL).symm) w hw).symm

end MPSTensor

namespace MPOTensor

section Relations

variable {α J κ : Type*} [Fintype J] [Fintype κ] {DB : J → ℕ} {DE : κ → ℕ}

/-- A linear relation between periodic operators at every positive length, in terms of word
traces. -/
theorem forall_sum_mpo_eq_iff {B : ∀ j, MPTensor (α × α) (Fin (DB j))}
    {E : ∀ u, MPTensor (α × α) (Fin (DE u))} {c : κ → ℂ} :
    (∀ L, 0 < L → ∑ j, mpo (B j) L = ∑ u, c u • mpo (E u) L) ↔
      ∀ w : List (α × α), w ≠ [] →
        ∑ j, (Kraus.evalWord (B j) w).trace = ∑ u, c u * (Kraus.evalWord (E u) w).trace := by
  refine ⟨fun h w hw => ?_, fun h L hL => Matrix.ext fun σ τ => ?_⟩
  · simpa [-mpo_apply, mpo_apply_eq_trace_kraus_evalWord, Matrix.sum_apply, List.ofFn_get] using
      congrFun (congrFun (h w.length (List.length_pos_of_ne_nil hw)) fun k => (w.get k).1)
        fun k => (w.get k).2
  · simpa [-mpo_apply, mpo_apply_eq_trace_kraus_evalWord, Matrix.sum_apply] using
      h (List.ofFn fun k => (σ k, τ k)) (by simpa using hL.ne')

variable {D : ℕ}

/-- The periodic states of a tensor vanish exactly when its word traces do. -/
theorem forall_mpv_eq_zero_iff {B : MPTensor α (Fin D)} :
    (∀ L, 0 < L → (fun σ : Fin L → α => mpv B σ) = 0) ↔
      ∀ w : List α, w ≠ [] → (Kraus.evalWord B w).trace = 0 := by
  simpa using forall_sum_mpv_eq_iff (B := fun _ : Unit => B) (c := Empty.elim) (DE := Empty.elim)
    (E := fun u => u.elim)

/-- The periodic operators of a tensor vanish exactly when its word traces do. -/
theorem forall_mpo_eq_zero_iff {B : MPTensor (α × α) (Fin D)} :
    (∀ L, 0 < L → mpo B L = 0) ↔
      ∀ w : List (α × α), w ≠ [] → (Kraus.evalWord B w).trace = 0 := by
  simpa using forall_sum_mpo_eq_iff (B := fun _ : Unit => B) (c := Empty.elim) (DE := Empty.elim)
    (E := fun u => u.elim)

variable [DecidableEq κ]

/-- The periodic operator of a tensor is the sum of those of its blocks. -/
theorem mpo_eq_sum_of_multiBlockCompression {T : MPTensor (α × α) (Fin D)}
    {E : ∀ u, MPTensor (α × α) (Fin (DE u))}
    (h : Nonempty (MultiBlockCompression T Finset.univ E)) {L : ℕ} (hL : 0 < L) :
    mpo T L = ∑ u, mpo (E u) L := by
  simpa using (forall_sum_mpo_eq_iff (B := fun _ : Unit => T) (c := fun _ => 1)).2
    (by simpa using h.some.trace_evalWord_eq_sum) L hL

/-- The periodic state of a tensor is the sum of those of its blocks. -/
theorem mpv_eq_sum_of_multiBlockCompression {A : MPTensor α (Fin D)}
    {E : ∀ u, MPTensor α (Fin (DE u))}
    (h : Nonempty (MultiBlockCompression A Finset.univ E)) {L : ℕ} (hL : 0 < L) :
    (fun σ : Fin L → α => mpv A σ) = ∑ u, fun σ => mpv (E u) σ := by
  simpa using (forall_sum_mpv_eq_iff (B := fun _ : Unit => A) (c := fun _ => 1)).2
    (by simpa using h.some.trace_evalWord_eq_sum) L hL

end Relations

/-- Independence of the periodic operators of admissible, pairwise not gauge related tensors, as in
`MPSTensor.eq_zero_of_forall_mpv_sum_eq_zero`. -/
theorem eq_zero_of_forall_mpo_sum_eq_zero {α κ : Type*} [Fintype κ] {DE : κ → ℕ}
    {E : ∀ u, MPTensor (α × α) (Fin (DE u))} (hE : ∀ u, IsAdmissible (E u))
    (hne : Pairwise fun u v => ¬ IsGaugeRelated (E u) (E v)) {c : κ → ℂ}
    (h : ∀ L, 0 < L → ∑ u, c u • mpo (E u) L = 0) : c = 0 :=
  eq_zero_of_forall_sum_mul_trace_evalWord_eq_zero E hE hne c fun w hw => by
    simpa using ((forall_sum_mpo_eq_iff (J := Empty) (DB := Empty.elim) (B := fun j => j.elim)).1
      (fun L hL => by simpa using (h L hL).symm) w hw).symm

section Identity

variable {α : Type*} [DecidableEq α]

/-- The tensor of bond dimension one that generates the identity at every length. -/
private def oneTensor (α : Type*) [DecidableEq α] : MPTensor (α × α) (Fin 1) :=
  fun p => if p.1 = p.2 then 1 else 0

private theorem evalWord_oneTensor (w : List (α × α)) :
    Kraus.evalWord (oneTensor α) w = if ∀ p ∈ w, p.1 = p.2 then 1 else 0 := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [Kraus.evalWord_cons, ih, if_congr List.forall_mem_cons rfl rfl, ite_and]
    by_cases hp : p.1 = p.2 <;> simp [oneTensor, hp]

private theorem mpo_oneTensor (L : ℕ) : mpo (oneTensor α) L = 1 := by
  ext σ τ
  rw [mpo_apply_eq_trace_kraus_evalWord, evalWord_oneTensor, Matrix.one_apply]
  simp only [List.forall_mem_ofFn_iff, funext_iff]
  split_ifs <;> simp

private theorem isAdmissible_oneTensor [Nonempty α] :
    IsAdmissible (oneTensor α) :=
  .of_bondDim_one ⟨(Classical.arbitrary α, Classical.arbitrary α), by simp [oneTensor]⟩

end Identity

variable {α κ₁ κ₂ κ : Type*} [Fintype α] [Fintype κ₁] [Fintype κ₂] [Fintype κ] [DecidableEq κ₁]
  [DecidableEq κ₂] [DecidableEq κ] {DT DS DU : ℕ} {D₁ : κ₁ → ℕ} {D₂ : κ₂ → ℕ} {DE : κ → ℕ}

/-- **Fusion of matrix product operators with several blocks.** Let `T`, `S`, `U` have reductions
onto `(C_s)`, `(C'_t)` and the admissible family `(E_u)`. Then `O_L(T) O_L(S) = O_L(U)` at every
positive length if and only if a map `π` assigns a pair `(s, t)` to every `u` so that each product
`C_s · C'_t` has a reduction onto the blocks `E_u` with `π u = (s, t)`. -/
theorem mpo_mul_mpo_eq_iff_exists_fusion {T : MPTensor (α × α) (Fin DT)}
    {S : MPTensor (α × α) (Fin DS)} {U : MPTensor (α × α) (Fin DU)}
    {C : ∀ s, MPTensor (α × α) (Fin (D₁ s))} {C' : ∀ t, MPTensor (α × α) (Fin (D₂ t))}
    {E : ∀ u, MPTensor (α × α) (Fin (DE u))}
    (hT : Nonempty (MultiBlockCompression T Finset.univ C))
    (hS : Nonempty (MultiBlockCompression S Finset.univ C'))
    (hU : Nonempty (MultiBlockCompression U Finset.univ E)) (hE : ∀ u, IsAdmissible (E u)) :
    (∀ L, 0 < L → mpo T L * mpo S L = mpo U L) ↔
      ∃ π : κ → κ₁ × κ₂, ∀ p : κ₁ × κ₂,
        Nonempty (MultiBlockCompression (mulTensor (C p.1) (C' p.2)) {u | π u = p} E) := by
  rw [← sum_trace_eq_iff_exists_partition (B := fun p : κ₁ × κ₂ => mulTensor (C p.1) (C' p.2)) hE]
  have key := forall_sum_mpo_eq_iff (c := fun _ => 1) (E := E)
    (B := fun p : κ₁ × κ₂ => mulTensor (C p.1) (C' p.2))
  simp only [one_mul, one_smul] at key
  rw [← key]
  refine forall₂_congr fun L hL => ?_
  rw [mpo_eq_sum_of_multiBlockCompression hT hL, mpo_eq_sum_of_multiBlockCompression hS hL,
    mpo_eq_sum_of_multiBlockCompression hU hL, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp only [mpo_mulTensor]

/-- **Action of a matrix product operator with several blocks on a matrix product state with
several blocks.** Let `T`, `A`, `A'` have reductions onto `(C_s)`, `(C'_t)` and the admissible
family `(E_u)`. Then `O_L(T) ψ_L(A) = ψ_L(A')` at every positive length if and only if a map `π`
assigns a pair `(s, t)` to every `u` so that each action tensor `C_s · C'_t` has a reduction onto
the blocks `E_u` with `π u = (s, t)`. -/
theorem mpo_mulVec_mpv_eq_iff_exists_action {T : MPTensor (α × α) (Fin DT)}
    {A : MPTensor α (Fin DS)} {A' : MPTensor α (Fin DU)}
    {C : ∀ s, MPTensor (α × α) (Fin (D₁ s))} {C' : ∀ t, MPTensor α (Fin (D₂ t))}
    {E : ∀ u, MPTensor α (Fin (DE u))}
    (hT : Nonempty (MultiBlockCompression T Finset.univ C))
    (hA : Nonempty (MultiBlockCompression A Finset.univ C'))
    (hA' : Nonempty (MultiBlockCompression A' Finset.univ E)) (hE : ∀ u, IsAdmissible (E u)) :
    (∀ L, 0 < L →
        mpo T L *ᵥ (fun σ : Fin L → α => mpv A σ) = fun σ : Fin L → α => mpv A' σ) ↔
      ∃ π : κ → κ₁ × κ₂, ∀ p : κ₁ × κ₂,
        Nonempty (MultiBlockCompression (actTensor (C p.1) (C' p.2)) {u | π u = p} E) := by
  rw [← sum_trace_eq_iff_exists_partition (B := fun p : κ₁ × κ₂ => actTensor (C p.1) (C' p.2)) hE]
  have key := forall_sum_mpv_eq_iff (c := fun _ => 1) (E := E)
    (B := fun p : κ₁ × κ₂ => actTensor (C p.1) (C' p.2))
  simp only [one_mul, one_smul] at key
  rw [← key]
  refine forall₂_congr fun L hL => ?_
  rw [mpo_eq_sum_of_multiBlockCompression hT hL, mpv_eq_sum_of_multiBlockCompression hA hL,
    mpv_eq_sum_of_multiBlockCompression hA' hL, Matrix.sum_mulVec, Fintype.sum_prod_type]
  simp only [Matrix.mulVec_sum, mpo_mulVec_mpv]

/-! ### Invertible operators -/

section Invertible

variable {DN DM : ℕ} {N : MPTensor (α × α) (Fin DN)} {M : MPTensor (α × α) (Fin DM)}

private theorem exists_surjective_action [DecidableEq α]
    (hNM : ∀ L, 0 < L → mpo N L * mpo M L = 1)
    {C : ∀ k, MPTensor α (Fin (D₁ k))} {E : ∀ u, MPTensor α (Fin (DE u))}
    (hC : ∀ k, IsAdmissible (C k)) (hE : ∀ u, IsAdmissible (E u))
    (h : ∀ L, 0 < L → mpo M L *ᵥ ∑ k, (fun σ : Fin L → α => mpv (C k) σ) =
      ∑ u, fun σ : Fin L → α => mpv (E u) σ) :
    ∃ π : κ → κ₁, Function.Surjective π ∧
      ∀ k, Nonempty (MultiBlockCompression (actTensor M (C k)) {u | π u = k} E) := by
  obtain ⟨π, hπ⟩ := (sum_trace_eq_iff_exists_partition (B := fun k => actTensor M (C k)) hE).1 (by
    simpa using (forall_sum_mpv_eq_iff (c := fun _ => 1) (E := E)
      (B := fun k => actTensor M (C k))).1 fun L hL => by
        simpa only [Matrix.mulVec_sum, mpo_mulVec_mpv, one_smul] using h L hL)
  refine ⟨π, surjective_of_exists_trace_ne_zero hπ fun k => ?_, hπ⟩
  obtain ⟨w, hw, hne⟩ := exists_ne_nil_and_trace_evalWord_ne_zero (hC k)
  by_contra! h0
  refine hne ((forall_mpv_eq_zero_iff (B := C k)).1 (fun L hL => ?_) w hw)
  rw [← Matrix.one_mulVec (fun σ : Fin L → α => mpv (C k) σ), ← hNM L hL, ← Matrix.mulVec_mulVec,
    mpo_mulVec_mpv, forall_mpv_eq_zero_iff.2 h0 L hL, Matrix.mulVec_zero]

/-- **Invertible operators permute blocks.** Let `O_L(N) O_L(M) = 1` and `O_L(M) ψ_L(A) = ψ_L(A')`
at every positive length, and let `A` and `A'` have reductions onto admissible families `(C_k)` and
`(E_u)`. Then there is a bijection `σ` between the two families such that every action tensor
`M · C_k` has a reduction onto the single block `E_{σ k}`. -/
theorem exists_equiv_action_of_mpo_mul_mpo_eq_one [DecidableEq α]
    (hNM : ∀ L, 0 < L → mpo N L * mpo M L = 1)
    {A : MPTensor α (Fin DS)} {A' : MPTensor α (Fin DU)}
    {C : ∀ k, MPTensor α (Fin (D₁ k))} {E : ∀ u, MPTensor α (Fin (DE u))}
    (hC : ∀ k, IsAdmissible (C k)) (hE : ∀ u, IsAdmissible (E u))
    (hA : Nonempty (MultiBlockCompression A Finset.univ C))
    (hA' : Nonempty (MultiBlockCompression A' Finset.univ E))
    (h : ∀ L, 0 < L →
      mpo M L *ᵥ (fun σ : Fin L → α => mpv A σ) = fun σ : Fin L → α => mpv A' σ) :
    ∃ σ : κ₁ ≃ κ, ∀ k, Nonempty (MultiBlockCompression (actTensor M (C k)) {σ k} E) := by
  have h' : ∀ L, 0 < L → mpo M L *ᵥ ∑ k, (fun σ : Fin L → α => mpv (C k) σ) =
      ∑ u, fun σ : Fin L → α => mpv (E u) σ := fun L hL => by
    rw [← mpv_eq_sum_of_multiBlockCompression hA hL, h L hL,
      mpv_eq_sum_of_multiBlockCompression hA' hL]
  obtain ⟨π, hπ, hred⟩ := exists_surjective_action hNM hC hE h'
  obtain ⟨π', hπ', -⟩ := exists_surjective_action
    (fun L hL => mul_eq_one_comm.1 (hNM L hL)) hE hC fun L hL => by
      rw [← h' L hL, Matrix.mulVec_mulVec, hNM L hL, Matrix.one_mulVec]
  let e := Equiv.ofBijective π ((Fintype.bijective_iff_surjective_and_card π).2
    ⟨hπ, le_antisymm (Fintype.card_le_of_surjective π' hπ') (Fintype.card_le_of_surjective π hπ)⟩)
  refine ⟨e.symm, fun k => ?_⟩
  have : Finset.univ.filter (fun u => π u = k) = {e.symm k} := by
    ext u
    simp [Equiv.eq_symm_apply, e]
  exact this ▸ hred k

/-- **Invertible operators preserve normality.** Let `O_L(N) O_L(M) = 1` at every positive length,
and let `A` be a normal tensor of positive bond dimension `D`. Then the states `O_L(M) ψ_L(A)` are
generated by a normal tensor of positive bond dimension at most `D_M D`.

Since `M` permutes blocks, `M · A` has a reduction onto one admissible block `E`. If `E` had a
period `m > 1`, its states, and with them those of `A`, would vanish at every length that `m` does
not divide. -/
theorem exists_isNormal_sameMPV₂Pos_actTensor [DecidableEq α]
    (hNM : ∀ L, 0 < L → mpo N L * mpo M L = 1)
    {A : MPTensor α (Fin DS)} (hA : Kraus.IsNormal A) (hDS : 0 < DS) :
    ∃ (D : ℕ) (B : MPTensor α (Fin D)), 0 < D ∧ D ≤ DM * DS ∧ Kraus.IsNormal B ∧
      SameMPV₂Pos B (actTensor M A) := by
  obtain ⟨r, d, E, hE, hred⟩ := exists_isAdmissible_multiBlockCompression (actTensor M A)
  obtain ⟨τ, hτ⟩ := exists_equiv_action_of_mpo_mul_mpo_eq_one (κ₁ := Unit) (C := fun _ => A) hNM
    (fun _ => .of_isNormal hA hDS) hE
    ((nonempty_multiBlockCompression_iff fun _ _ => .of_isNormal hA hDS).2 fun w _ => by simp)
    hred fun L _ => mpo_mulVec_mpv M A L
  obtain ⟨P⟩ := hτ ()
  set u := τ ()
  have hEA : SameMPV₂Pos (E u) (actTensor M A) := sameMPV₂Pos_iff_forall_trace_evalWord_eq.2
    fun w hw => by simpa using (P.trace_evalWord_eq_sum w hw).symm
  have hd : 0 < d u := Nat.pos_of_ne_zero fun h => by
    obtain ⟨i, hi⟩ := (hE u).2
    have : IsEmpty (Fin (d u)) := Fin.isEmpty_iff.2 h
    exact hi (Subsingleton.elim _ _)
  have : NeZero (d u) := ⟨hd.ne'⟩
  have : NeZero DS := ⟨hDS.ne'⟩
  refine ⟨d u, E u, hd, by simpa using le_self_add.trans_eq P.dim_eq.symm, ?_, hEA⟩
  obtain ⟨B, ζ, m, hζ, hG, hB, hper⟩ := exists_leftCanonical_periodic_scale_of_irreducible
    ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily _).1 (hE u).1) (hE u).2
  obtain rfl : m = 1 := by
    by_contra hm
    obtain ⟨K, hK, hinj⟩ := hA
    have hN : 0 < K * m + 1 := Nat.succ_pos _
    have h0 : (fun σ : Fin (K * m + 1) → α => mpv (actTensor M A) σ) = 0 := funext fun σ => by
      have h := hper.isSpectrallyPeriodic.mpv_eq_zero_of_not_dvd (fun h =>
        hm (Nat.dvd_one.1 ((Nat.dvd_add_right (Nat.dvd_mul_left m K)).1 h))) σ
      rw [← hEA _ hN]
      exact (mul_eq_zero.1 ((hB _ σ).symm.trans h)).resolve_left (pow_ne_zero _ hζ)
    refine mpv_ne_zero_of_isNBlkInjective hinj hK
      ((Nat.le_mul_of_pos_right K hper.period_pos).trans (Nat.le_succ _)) ?_
    rw [← Matrix.one_mulVec (mpv A), ← hNM _ hN, ← Matrix.mulVec_mulVec, mpo_mulVec_mpv, h0,
      Matrix.mulVec_zero]
  obtain ⟨hirr, hleft, hprim⟩ := (IsPeriodic.one_iff_primitive B).1 hper
  exact (isNormal_smul_iff hζ _).1
    (isNormal_of_gaugeEquiv (isNormal_of_tp_primitive_irreducible B hleft hprim hirr) hG.symm)

/-- **An operator with a left inverse has one block.** Let `T` have a reduction onto an admissible
family `(C_s)`, and let `O_L(M) O_L(T) = O_L(P)` at every positive length, with `P` admissible. If
`O_L(N) O_L(M)` fixes every `O_L(C_s)`, the family has exactly one member. Here `P` may be the
identity or, in a fusion algebra, any block; the bond dimensions of `M` and `N` are arbitrary. -/
theorem card_eq_one_of_mpo_mul_mpo_eq {DP : ℕ} {P : MPTensor (α × α) (Fin DP)}
    (hP : IsAdmissible P) {T : MPTensor (α × α) (Fin DT)}
    {C : ∀ s, MPTensor (α × α) (Fin (D₁ s))} (hC : ∀ s, IsAdmissible (C s))
    (hT : Nonempty (MultiBlockCompression T Finset.univ C))
    (hMT : ∀ L, 0 < L → mpo M L * mpo T L = mpo P L)
    (hNM : ∀ s L, 0 < L → mpo N L * (mpo M L * mpo (C s) L) = mpo (C s) L) :
    Fintype.card κ₁ = 1 := by
  obtain ⟨π, hπ⟩ := (sum_trace_eq_iff_exists_partition (κ := Unit) (E := fun _ => P)
    (B := fun s => mulTensor M (C s)) fun _ => hP).1 (by
      simpa using (forall_sum_mpo_eq_iff (κ := Unit) (c := fun _ => 1) (E := fun _ => P)
        (B := fun s => mulTensor M (C s))).1 fun L hL => by
          simp only [mpo_mulTensor, ← Finset.mul_sum, ← mpo_eq_sum_of_multiBlockCompression hT hL,
            hMT L hL, one_smul, Finset.univ_unique, Finset.sum_singleton])
  have hsurj := surjective_of_exists_trace_ne_zero hπ fun s => by
    obtain ⟨w, hw, hne⟩ := exists_ne_nil_and_trace_evalWord_ne_zero (hC s)
    by_contra! h0
    refine hne ((forall_mpo_eq_zero_iff (B := C s)).1 (fun L hL => ?_) w hw)
    rw [← hNM s L hL, ← mpo_mulTensor, forall_mpo_eq_zero_iff.2 h0 L hL, Matrix.mul_zero]
  exact Fintype.card_eq_one_iff.2 ⟨π (), fun s => (hsurj s).elim fun _ hu => hu.symm⟩

/-- **An invertible operator has one block.** If `T` has a reduction onto an admissible family
and `O_L(T) O_L(N) = 1` at every positive length, for a tensor `N` of any bond dimension, then the
family has exactly one member. -/
theorem card_eq_one_of_mpo_mul_mpo_eq_one [DecidableEq α] [Nonempty α]
    {T : MPTensor (α × α) (Fin DT)} {C : ∀ s, MPTensor (α × α) (Fin (D₁ s))}
    (hC : ∀ s, IsAdmissible (C s)) (hT : Nonempty (MultiBlockCompression T Finset.univ C))
    (hTN : ∀ L, 0 < L → mpo T L * mpo N L = 1) : Fintype.card κ₁ = 1 :=
  card_eq_one_of_mpo_mul_mpo_eq (M := N) (N := T) isAdmissible_oneTensor hC hT
    (fun L hL => by rw [mpo_oneTensor, mul_eq_one_comm.1 (hTN L hL)])
    fun s L hL => by rw [← Matrix.mul_assoc, hTN L hL, Matrix.one_mul]

/-- **Two blocks obstruct invertibility.** If `T` has a reduction onto an admissible family with
at least two members, no tensor `N`, of any bond dimension, satisfies `O_L(T) O_L(N) = 1` at every
positive length. -/
theorem exists_mpo_mul_mpo_ne_one [DecidableEq α] [Nonempty α] [Nontrivial κ₁]
    {T : MPTensor (α × α) (Fin DT)} {C : ∀ s, MPTensor (α × α) (Fin (D₁ s))}
    (hC : ∀ s, IsAdmissible (C s)) (hT : Nonempty (MultiBlockCompression T Finset.univ C))
    (N : MPTensor (α × α) (Fin DN)) : ∃ L, 0 < L ∧ mpo T L * mpo N L ≠ 1 := by
  by_contra! h
  exact Fintype.one_lt_card.ne' (card_eq_one_of_mpo_mul_mpo_eq_one hC hT h)

end Invertible

end MPOTensor
