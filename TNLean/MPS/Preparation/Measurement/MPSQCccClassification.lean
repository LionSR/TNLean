/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Preparation.Measurement.ArbitraryOriginalSitePreparation
import QICLean.Circuit.Model.ProductPreparation
import QICLean.Circuit.Model.QCccOneRound

/-!
# Classification of translation-invariant matrix product states under `QCcc`

This module resolves `docs/paper-gaps/psc21_mps_classification_scope.tex` by proving the full
two-sided phase-classification theorem `MPS_classification` of Piroli, Styliaris, and Cirac
(arXiv:2103.13367, main text, paragraph "Phases of matter" and Theorem `MPS_classification`) in
the fixed-block `QCcc` phase relation `QuantumCircuit.IsQCccPhaseEquivalent` on the physical ring
`Geometry.ring N`:

> Every arbitrary translation-invariant matrix product state tensor `A : MPSTensor d D` (`d ≥ 1`)
> whose periodic states `mpvState A N` are eventually nonzero is `QCcc`-phase equivalent to the
> trivial product state `|0⟩⟨0|^{⊗ N}` on `Geometry.ring N`, with fixed non-environment dimension
> bound `d` and arbitrary environment site set `E N` (including `E N = ∅`, i.e., zero ancillas).

No canonical-form, normality, injectivity, or period assumption is imposed on `A`.

## Proof architecture

1. **Converse direction (`ρ ↦ |x₀⟩⟨x₀|`) on any finite geometry:**
   `exists_isQCccBlock_reset_basis` constructs a single depth-`0` `QCcc` block (with trivial
   one-dimensional environments, working for every environment set `D` including `D = ∅`) that
   measures every site sequentially in the computational basis along `Finset.univ.toList` and
   applies onsite permutation unitaries resetting each measured outcome to `x₀ s`. By trace
   preservation, the resulting channel maps every operator `ρ` to `ρ.trace • |x₀⟩⟨x₀|`. Hence every
   eventually trace-one family converts asymptotically into the trivial product state in `k = 1`
   block, depth `0`, and error `0` (`isQCccAsymptoticConversion_to_trivialProduct`).
2. **Forward direction (`|0⟩⟨0|^{⊗ N} ↦ |φ_N(A)⟩⟨φ_N(A)|`) for arbitrary `A`:**
   `isOneRoundConversion_single_of_prod` converts any one-round measurement conversion starting
   from an arbitrary nonzero product vector into one starting from `|x₀⟩` at no depth cost by
   absorbing onsite state-preparation unitaries into the pre-measurement circuit. Combining
   `exists_isOneRoundConversion_le_log_arbitrary` at accuracy `ε_N = 1 / N` with
   `QuantumCircuit.IsOneRoundConversion.exists_isQCccProtocol` and
   `Matrix.rectangularTraceNorm_vecMulVec_sub_le` yields an asymptotic `QCcc` conversion with fixed
   block count `k = 2`, per-block depth `O(log N)` (`p = 1`), and trace-norm error
   `2 √(2 / N) → 0` (`isQCccAsymptoticConversion_trivialProduct_to_normalizedMPVState`).
3. **Full two-sided `MPS_classification` and mutual equivalence:**
   Combining both directions proves `isQCccPhaseEquivalent_normalizedMPVState_trivialProduct`, and
   transitivity of `IsQCccPhaseEquivalent` implies that any two eventually nonvanishing
   translation-invariant MPS tensors of physical dimension `d` lie in the same `QCcc` phase
   (`isQCccPhaseEquivalent_normalizedMPVState`).

## Nonvanishing precondition

**Local fix (nonvanishing periodic states):** `∀ᶠ N in atTop, mpvState A N ≠ 0` is retained as the
definitional precondition required for `A` to define a sequence of normalized pure states
`{|φ_N(A)⟩}_{N ≥ N₀}`. See `docs/paper-gaps/psc21_mps_classification_scope.tex` and
`docs/paper-gaps/mswc24_depth_upper_bound_nonzero_state.tex`.

## Main results

* `MPSPreparation.isOneRoundConversion_single_of_prod` — replacing an arbitrary product input of a
  one-round conversion by any fixed computational basis vector `|x₀⟩` at zero depth cost.
* `MPSPreparation.exists_isQCccBlock_reset_basis` — depth-`0`, `1`-block `QCcc` reset channel
  sending every operator `ρ` to `ρ.trace • |x₀⟩⟨x₀|` on any finite geometry.
* `MPSPreparation.isQCccAsymptoticConversion_to_trivialProduct` — depth-`0`, `1`-block asymptotic
  `QCcc` conversion from any eventually trace-one sequence to `|0⟩⟨0|^{⊗ N}`.
* `MPSPreparation.isQCccAsymptoticConversion_trivialProduct_to_normalizedMPVState` —
  depth-`O(log N)`, `2`-block asymptotic `QCcc` conversion from `|0⟩⟨0|^{⊗ N}` to any eventually
  nonvanishing translation-invariant MPS.
* `MPSPreparation.isQCccPhaseEquivalent_normalizedMPVState_trivialProduct` — Theorem
  `MPS_classification` of arXiv:2103.13367 for arbitrary translation-invariant MPS.
* `MPSPreparation.isQCccPhaseEquivalent_normalizedMPVState` — mutual `QCcc` phase equivalence of
  any two eventually nonvanishing translation-invariant MPS of the same physical dimension.

## References

* L. Piroli, G. Styliaris, J. I. Cirac, *Quantum circuits assisted by local operations and classical
  communication: transformations and phases of matter*, arXiv:2103.13367, main text, paragraphs
  "State transformations with QC and LOCC" and "Phases of matter", and Theorem
  `MPS_classification`.
* D. Malz, G. Styliaris, Z.-Y. Wei, J. I. Cirac, *Preparation of matrix product states with
  log-depth quantum circuits*, arXiv:2307.01696, paragraph "Long-range MPS using measurements".
-/

open Filter Topology Matrix ManyBody MPSTensor QuantumCircuit
open scoped InnerProductSpace ComplexOrder

namespace MPSPreparation

/-! ### Basis-state inputs for one-round conversions -/

section ProductToBasis

private theorem vecMulVec_single_eq_single {α : Type*} [DecidableEq α] (x₀ : α) :
    vecMulVec (Pi.single x₀ (1 : ℂ)) (star (Pi.single x₀ (1 : ℂ))) = Matrix.single x₀ x₀ 1 := by
  ext y x
  simp only [vecMulVec_apply, Pi.star_apply, Pi.single_apply, Matrix.single_apply]
  by_cases hy : y = x₀
  · by_cases hx : x = x₀
    · simp [hy, hx]
    · simp [hy, hx, Ne.symm hx]
  · simp [hy, Ne.symm hy]

private theorem pi_single_eq_prod_single {S : Type} [Fintype S]
    {X : S → Type} [∀ s, DecidableEq (X s)] (x₀ : Config X) :
    (Pi.single x₀ (1 : ℂ) : Config X → ℂ) =
      fun σ ↦ ∏ s, (Pi.single (x₀ s) (1 : ℂ) : X s → ℂ) (σ s) := by
  funext σ
  by_cases h : σ = x₀
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Pi.single_eq_of_ne hs])).symm

private theorem norm_toLp_pi_single {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    ‖(WithLp.toLp 2 (Pi.single x₀ (1 : ℂ) : α → ℂ) : EuclideanSpace ℂ α)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single x₀ (1 : ℂ) : α → ℂ) : EuclideanSpace ℂ α)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single x₀ (1 : ℂ) : α → ℂ) : EuclideanSpace ℂ α)]

/-- **Replacing a product input by a computational basis vector in one round.** Every one-round
measurement conversion starting from a product vector `σ ↦ ∏ s, v s (σ s)` yields a one-round
conversion starting from any chosen computational basis vector `|x₀⟩` with the same pre- and
post-measurement depths `T₁` and `T₂`, by absorbing depth-`0` onsite state-preparation unitaries
into the initial unitary circuit.

Source: arXiv:2103.13367, main text, paragraph "State transformations with QC and LOCC" (onsite
unitaries have depth zero). -/
theorem isOneRoundConversion_single_of_prod {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {T₁ T₂ : ℕ} {v : (s : S) → X s → ℂ} {ψ : Config X → ℂ}
    (h : IsOneRoundConversion Γ T₁ T₂ (fun σ ↦ ∏ s, v s (σ s)) ψ) (x₀ : Config X) :
    IsOneRoundConversion Γ T₁ T₂ (Pi.single x₀ 1) ψ := by
  obtain ⟨hφ, U, U', M, V, hU, hU', hV, hact⟩ := h
  obtain ⟨u, hu, c, hc⟩ := exists_prod_eq_smul_piKronecker_mulVec x₀ hφ
  rw [← pi_single_eq_prod_single x₀] at hc
  have hc0 : c ≠ 0 := fun h0 ↦ hφ (by rw [hc, h0, zero_smul])
  have hx0 : (Pi.single x₀ (1 : ℂ) : Config X → ℂ) ≠ 0 := fun h0 ↦ by
    simpa using congrFun h0 x₀
  refine ⟨hx0, U * piKronecker u, U', M, V,
    hU.mul (IsUnitaryCircuit.piKronecker hu 0), hU', hV, fun m ↦ ?_⟩
  obtain ⟨z, hz⟩ := hact m
  refine ⟨c⁻¹ * z, ?_⟩
  have hmul :
      c • ((U' * piKronecker (V m) * place M (Matrix.single m m 1) * (U * piKronecker u)) *ᵥ
          Pi.single x₀ 1) = z • ψ := by
    calc
      c • ((U' * piKronecker (V m) * place M (Matrix.single m m 1) * (U * piKronecker u)) *ᵥ
            Pi.single x₀ 1)
        = (U' * piKronecker (V m) * place M (Matrix.single m m 1) * U) *ᵥ
            (c • (piKronecker u *ᵥ Pi.single x₀ 1)) := by
          rw [mulVec_smul, mulVec_mulVec]
          simp only [Matrix.mul_assoc]
      _ = z • ψ := by rw [← hc, hz]
  calc
    (U' * piKronecker (V m) * place M (Matrix.single m m 1) * (U * piKronecker u)) *ᵥ
        Pi.single x₀ 1
      = c⁻¹ • (c • ((U' * piKronecker (V m) * place M (Matrix.single m m 1) *
          (U * piKronecker u)) *ᵥ Pi.single x₀ 1)) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = (c⁻¹ * z) • ψ := by rw [hmul, smul_smul]

end ProductToBasis

/-! ### Depth-`0` `1`-block `QCcc` reset channel (converse direction) -/

section ResetBlock

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Onsite transposition matrix on `α × Unit` swapping `(a, ())` and `(b, ())`. -/
private def swapUnitMatrix {α : Type} [DecidableEq α] (a b : α) :
    Matrix (α × Unit) (α × Unit) ℂ :=
  Matrix.of fun y x ↦ if y.1 = Equiv.swap a b x.1 then 1 else 0

private theorem swapUnitMatrix_mem_unitaryGroup {α : Type} [Fintype α] [DecidableEq α] (a b : α) :
    swapUnitMatrix a b ∈ unitaryGroup (α × Unit) ℂ := by
  have hH : (swapUnitMatrix a b)ᴴ = swapUnitMatrix a b := by
    ext ⟨y, _⟩ ⟨x, _⟩
    simp only [conjTranspose_apply, swapUnitMatrix, of_apply]
    by_cases h : x = Equiv.swap a b y
    · have h' : y = Equiv.swap a b x := by rw [h, Equiv.swap_apply_self]
      rw [ite_eq_left h, ite_eq_left h', star_one]
    · have h' : y ≠ Equiv.swap a b x := fun he ↦ h (by rw [he, Equiv.swap_apply_self])
      rw [ite_eq_right h, ite_eq_right h', star_zero]
  have hsq : swapUnitMatrix a b * swapUnitMatrix a b = 1 := by
    ext ⟨y, ⟨⟩⟩ ⟨x, ⟨⟩⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Equiv.swap a b x, ())]
    · dsimp only [swapUnitMatrix, of_apply]
      rw [Equiv.swap_apply_self, ite_eq_left rfl, mul_one]
      simp only [Prod.mk.injEq, and_true]
    · intro z _ hne
      have hz : z.1 ≠ Equiv.swap a b x := fun h ↦ hne (Prod.ext h rfl)
      dsimp only [swapUnitMatrix, of_apply]
      rw [ite_eq_right hz, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hH, hsq]

private def branchSiteOutcome {Γ : Geometry S} {Y : S → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (s₀ : S) (i : (singleSiteMeasureLayer (Y := Y) Γ s₀).Index) : Y s₀ :=
  cast (by simp [singleSiteMeasureLayer, Layer.ofOnsite, KrausFamily.measure])
    (i.2 ⟨s₀, by simp [singleSiteMeasureLayer, Layer.ofOnsite]⟩)

/-- Sequential single-site measurement circuit along `sites` followed by outcome-conditioned onsite
unitaries `corr`, defined locally with `branchSiteOutcome` so its branch Kraus operators unfold
transparently. -/
private def resetSeqCircuit {Γ : Geometry S} {Y : S → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (sites : List S)
    (corr : ((s : S) → s ∈ sites → Y s) → (s : S) → Matrix (Y s) (Y s) ℂ) :
    Circuit Γ KrausGate Y Y :=
  match sites with
  | [] => Circuit.ofLayer (onsiteUnitaryLayer Γ (corr fun _ h ↦ absurd h List.not_mem_nil))
  | s₀ :: rest =>
    Circuit.step (onsiteUnitaryLayer Γ fun _ ↦ 1) fun _ ↦
      Circuit.step (singleSiteMeasureLayer (Y := Y) Γ s₀) fun i ↦
        let m₀ : Y s₀ := branchSiteOutcome (Γ := Γ) s₀ i
        resetSeqCircuit rest fun f ↦
          corr fun t ht ↦
            if h : t = s₀ then h ▸ m₀
            else f t ((List.mem_cons.mp ht).resolve_left h)

omit [Fintype S] in
private theorem isSequentialSiteLOCC_resetSeqCircuit {Γ : Geometry S} {Y : S → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (sites : List S) (hnodup : sites.Nodup)
    (corr : ((s : S) → s ∈ sites → Y s) → (s : S) → Matrix (Y s) (Y s) ℂ)
    (hcorr : ∀ f s, corr f s ∈ unitaryGroup (Y s) ℂ) :
    IsSequentialSiteLOCC Γ sites (resetSeqCircuit (Γ := Γ) sites corr) := by
  induction sites with
  | nil => exact IsSequentialSiteLOCC.nil _ (hcorr _)
  | cons s₀ rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hs₀, hrest⟩
    exact IsSequentialSiteLOCC.cons s₀ rest hs₀ hrest (fun _ ↦ 1) (fun _ ↦ one_mem _) _
      fun i ↦ ih hrest _ fun f s ↦ hcorr _ s

private theorem ite_measure_op_eq {α : Type} [Fintype α] [DecidableEq α]
    {p : Prop} [inst : Decidable p] (hp : p) (K : KrausFamily α α)
    (j : (if p then KrausFamily.measure α else K).Index) :
    (if p then KrausFamily.measure α else K).op j =
      Matrix.single (cast (by simp [hp, KrausFamily.measure]) j)
        (cast (by simp [hp, KrausFamily.measure]) j) (1 : ℂ) := by
  cases inst with
  | isFalse h => exact absurd hp h
  | isTrue h => rfl

private theorem ite_single_one_op_eq {α : Type} [DecidableEq α]
    {p : Prop} [inst : Decidable p] (hp : ¬ p) (K : KrausFamily α α)
    (j : (if p then K else KrausFamily.single (1 : Matrix α α ℂ)).Index) :
    (if p then K else KrausFamily.single (1 : Matrix α α ℂ)).op j = 1 := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse h => rfl

private theorem kraus_singleSiteMeasureLayer_apply {Γ : Geometry S} {Y : S → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] (s₀ : S)
    (i : (singleSiteMeasureLayer (Y := Y) Γ s₀).Index) (y x : Config Y) :
    (singleSiteMeasureLayer (Y := Y) Γ s₀).kraus KrausGate.ev i y x =
      if y = x ∧ x s₀ = branchSiteOutcome (Γ := Γ) s₀ i then 1 else 0 := by
  let m₀ : Y s₀ := branchSiteOutcome (Γ := Γ) s₀ i
  change (singleSiteMeasureLayer (Y := Y) Γ s₀).kraus KrausGate.ev i y x =
    if y = x ∧ x s₀ = m₀ then 1 else 0
  dsimp only [singleSiteMeasureLayer] at i ⊢
  rw [Layer.kraus_ofOnsite, piKronecker_apply]
  rcases i with ⟨_, i₂⟩
  dsimp only
  have hfactor : ∀ s : S,
      (if s = s₀ then KrausFamily.measure (Y s) else KrausFamily.single 1).op
          (i₂ ⟨s, by simp [Layer.ofOnsite]⟩) (y s) (x s) =
        if s = s₀ then (if m₀ = y s₀ ∧ m₀ = x s₀ then 1 else 0)
        else if y s = x s then 1 else 0 := fun s ↦ by
    let j : (if s = s₀ then KrausFamily.measure (Y s) else KrausFamily.single 1).Index :=
      i₂ ⟨s, by simp [Layer.ofOnsite]⟩
    change (if s = s₀ then KrausFamily.measure (Y s) else KrausFamily.single 1).op j (y s) (x s) = _
    by_cases hs : s = s₀
    · subst hs
      have hj : cast (by simp [KrausFamily.measure]) j = m₀ := rfl
      rw [ite_measure_op_eq (p := s = s) rfl, hj, Matrix.single_apply, ite_eq_left rfl]
    · rw [ite_single_one_op_eq (p := s = s₀) hs, Matrix.one_apply, ite_eq_right hs]
  by_cases hcond : y = x ∧ x s₀ = m₀
  · rcases hcond with ⟨rfl, hxm⟩
    rw [ite_eq_left ⟨rfl, hxm⟩]
    refine Finset.prod_eq_one fun s _ ↦ ?_
    rw [hfactor s]
    by_cases hs : s = s₀
    · subst hs; simp [hxm]
    · simp [hs]
  · rw [ite_eq_right hcond]
    by_cases hxy : y = x
    · subst hxy
      have hne : y s₀ ≠ m₀ := fun hm ↦ hcond ⟨rfl, hm⟩
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [hfactor s₀]
      simp [Ne.symm hne]
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp hxy
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      rw [hfactor s]
      by_cases hss₀ : s = s₀
      · subst hss₀
        have hne : ¬ (m₀ = y s ∧ m₀ = x s) := fun h ↦ hs (h.1.symm.trans h.2)
        simp [hne]
      · simp [hss₀, hs]

private theorem exists_outcome_kraus_resetSeqCircuit {Γ : Geometry S} {Y : S → Type}
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (sites : List S) (hsites : sites.Nodup)
    (corr : ((s : S) → s ∈ sites → Y s) → (s : S) → Matrix (Y s) (Y s) ℂ)
    (p : (resetSeqCircuit (Γ := Γ) sites corr).Index) :
    ∃ f : (s : S) → s ∈ sites → Y s,
      (resetSeqCircuit (Γ := Γ) sites corr).kraus KrausGate.ev p =
        piKronecker (corr f) *
          Matrix.of fun y x : Config Y ↦
            if y = x ∧ ∀ s (hs : s ∈ sites), x s = f s hs then 1 else 0 := by
  induction sites with
  | nil =>
    refine ⟨fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
    have hkr : (resetSeqCircuit (Γ := Γ) [] corr).kraus KrausGate.ev p =
        piKronecker (corr fun _ h ↦ absurd h List.not_mem_nil) := by
      dsimp only [resetSeqCircuit] at p ⊢
      rw [Circuit.kraus_ofLayer]
      dsimp only [onsiteUnitaryLayer]
      rw [Layer.kraus_ofOnsite]
      rfl
    rw [hkr]
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  | cons s₀ rest ih =>
    obtain ⟨hnotmem, hrest⟩ := List.nodup_cons.mp hsites
    dsimp only [resetSeqCircuit] at p ⊢
    rcases p with ⟨i₁, ⟨i₂, p_rest⟩⟩
    let next2 : (singleSiteMeasureLayer (Y := Y) Γ s₀).Index → Circuit Γ KrausGate Y Y :=
      fun i ↦ resetSeqCircuit rest fun f ↦
        corr fun t ht ↦
          if h : t = s₀ then h ▸ branchSiteOutcome (Γ := Γ) s₀ i
          else f t ((List.mem_cons.mp ht).resolve_left h)
    have hstep1 := Circuit.kraus_step KrausGate.ev (onsiteUnitaryLayer Γ fun _ ↦ 1)
      (fun _ ↦ Circuit.step (singleSiteMeasureLayer (Y := Y) Γ s₀) next2) i₁ ⟨i₂, p_rest⟩
    have hstep2 := Circuit.kraus_step KrausGate.ev (singleSiteMeasureLayer (Y := Y) Γ s₀)
      next2 i₂ p_rest
    let m₀ : Y s₀ := branchSiteOutcome (Γ := Γ) s₀ i₂
    let corr' : ((s : S) → s ∈ rest → Y s) → (s : S) → Matrix (Y s) (Y s) ℂ := fun f ↦
      corr fun t ht ↦
        if h : t = s₀ then h ▸ m₀
        else f t ((List.mem_cons.mp ht).resolve_left h)
    obtain ⟨f_rest, hf_rest⟩ := ih hrest corr' p_rest
    let f : (s : S) → s ∈ s₀ :: rest → Y s := fun t ht ↦
      if h : t = s₀ then h ▸ m₀ else f_rest t ((List.mem_cons.mp ht).resolve_left h)
    refine ⟨f, ?_⟩
    have hone : (onsiteUnitaryLayer Γ fun _ ↦ (1 : Matrix (Y _) (Y _) ℂ)).kraus KrausGate.ev i₁ =
        1 := by
      dsimp only [onsiteUnitaryLayer] at i₁ ⊢
      rw [Layer.kraus_ofOnsite]
      exact piKronecker_one
    rw [hstep1, hstep2, hone, Matrix.mul_one, hf_rest, Matrix.mul_assoc]
    congr 1
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply, kraus_singleSiteMeasureLayer_apply s₀ i₂]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : y = x
      · subst hxy
        have hiff : (∀ s (hs : s ∈ rest), y s = f_rest s hs) ∧ y s₀ = m₀ ↔
            ∀ s (hs : s ∈ s₀ :: rest), y s = f s hs := by
          constructor
          · rintro ⟨hr, h0⟩ t ht
            by_cases hts : t = s₀
            · subst hts; simpa [f] using h0
            · simpa [f, hts] using hr t ((List.mem_cons.mp ht).resolve_left hts)
          · intro hall
            refine ⟨fun t ht ↦ ?_, by simpa [f] using hall s₀ List.mem_cons_self⟩
            have hts : t ≠ s₀ := fun h ↦ hnotmem (h ▸ ht)
            simpa [f, hts] using hall t (List.mem_cons_of_mem s₀ ht)
        by_cases h1 : ∀ s (hs : s ∈ rest), y s = f_rest s hs <;>
          by_cases h2 : y s₀ = m₀
        · have h2' : y s₀ = branchSiteOutcome (Γ := Γ) s₀ i₂ := h2
          simp only [true_and, ite_eq_left h1, ite_eq_left h2', ite_eq_left (hiff.mp ⟨h1, h2⟩),
            mul_one]
        · have h2' : y s₀ ≠ branchSiteOutcome (Γ := Γ) s₀ i₂ := h2
          have hno : ¬ ∀ s (hs : s ∈ s₀ :: rest), y s = f s hs := fun hall ↦ h2 (hiff.mpr hall).2
          simp only [true_and, ite_eq_left h1, ite_eq_right h2', ite_eq_right hno, mul_zero]
        · have hno : ¬ ∀ s (hs : s ∈ s₀ :: rest), y s = f s hs := fun hall ↦ h1 (hiff.mpr hall).1
          simp only [true_and, ite_eq_right h1, ite_eq_right hno, zero_mul]
        · have hno : ¬ ∀ s (hs : s ∈ s₀ :: rest), y s = f s hs := fun hall ↦ h1 (hiff.mpr hall).1
          simp only [true_and, ite_eq_right h1, ite_eq_right hno, zero_mul]
      · simp [hxy]
    · intro z _ hzx
      simp [hzx]
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem single_mul_mul_single_conj {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ x : α) (ρ : Matrix α α ℂ) :
    Matrix.single x₀ x (1 : ℂ) * ρ * (Matrix.single x₀ x (1 : ℂ))ᴴ =
      ((Matrix.single x₀ x (1 : ℂ))ᴴ * Matrix.single x₀ x (1 : ℂ) * ρ).trace •
        Matrix.single x₀ x₀ 1 := by
  have htr : ((Matrix.single x₀ x (1 : ℂ))ᴴ * Matrix.single x₀ x (1 : ℂ) * ρ).trace = ρ x x := by
    rw [conjTranspose_single, star_one, single_mul_single_same, mul_one, Matrix.trace]
    rw [Finset.sum_eq_single x]
    · simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    · intro a _ ha
      simp [Matrix.diag_apply, Matrix.mul_apply, ha.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [htr]
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, conjTranspose_single, star_one]
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases ha : a = x₀
  · by_cases hb : b = x₀
    · subst ha; subst hb
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc; simp [hc.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [Ne.symm hb]
  · simp [Ne.symm ha]

/-- **Depth-`0`, `1`-block `QCcc` reset channel on any finite geometry.** Given any finite geometry
`Γ`, environment site set `D`, dimension bound `B` bounding `X s` outside `D`, and target basis
configuration `x₀ : Config X`, there is a single depth-`0` `QCcc` block `Φ` (using trivial
one-dimensional environments, hence valid for every `D`, including `D = ∅`) mapping every operator
`ρ` to `ρ.trace • |x₀⟩⟨x₀|`. In particular, `Φ` maps every trace-one operator (every density matrix)
exactly to `|x₀⟩⟨x₀|`.

The block measures every site sequentially in the computational basis along `Finset.univ.toList`
and applies onsite permutation unitaries resetting each measured outcome to `x₀ s`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter" and Theorem
`MPS_classification` (every state sequence maps to the trivial product state in depth zero). -/
theorem exists_isQCccBlock_reset_basis (Γ : Geometry S) (D : Finset S) (B : ℕ)
    {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (hX : ∀ s ∈ Dᶜ, 0 < Nat.card (X s) ∧ Nat.card (X s) ≤ B)
    (x₀ : Config X) :
    ∃ Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ,
      IsQCccBlock Γ D B 0 Φ ∧
      ∀ ρ : Matrix (Config X) (Config X) ℂ,
        Φ ρ = ρ.trace • vecMulVec (Pi.single x₀ 1) (star (Pi.single x₀ 1)) := by
  classical
  let sites : List S := Finset.univ.toList
  have hnodup : sites.Nodup := Finset.univ.nodup_toList
  let corr : ((s : S) → s ∈ sites → X s × Unit) →
      (s : S) → Matrix (X s × Unit) (X s × Unit) ℂ := fun f s ↦
    swapUnitMatrix (f s (Finset.mem_toList.mpr (Finset.mem_univ s))).1 (x₀ s)
  have hcorr : ∀ f s, corr f s ∈ unitaryGroup (X s × Unit) ℂ := fun f s ↦
    swapUnitMatrix_mem_unitaryGroup _ _
  let cLocc : Circuit Γ KrausGate (fun s ↦ X s × Unit) (fun s ↦ X s × Unit) :=
    resetSeqCircuit (Γ := Γ) sites corr
  have hcLocc : IsSequentialSiteLOCC Γ sites cLocc :=
    isSequentialSiteLOCC_resetSeqCircuit sites hnodup corr hcorr
  let u : Circuit Γ KrausGate (fun s ↦ X s × Unit) (fun s ↦ X s × Unit) :=
    Circuit.done (fun s ↦ X s × Unit)
  let Φ : Matrix (Config X) (Config X) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ :=
    (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).map KrausGate.ev ∘ₗ
      cLocc.map KrausGate.ev ∘ₗ u.map KrausGate.ev ∘ₗ
      (Circuit.ofLayer (qcccPrepareLayer Γ fun _ ↦ ())).map KrausGate.ev
  have hblock : IsQCccBlock Γ D B 0 Φ :=
    ⟨fun _ ↦ Unit, fun _ ↦ Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ ↦ (), u, sites, cLocc, fun _ _ ↦ ⟨inferInstance, inferInstance⟩,
      fun s hs ↦ by simpa [Nat.card_prod] using hX s hs, trivial, trivial, le_rfl, hnodup,
      hcLocc, rfl⟩
  refine ⟨Φ, hblock, fun ρ ↦ ?_⟩
  rw [vecMulVec_single_eq_single]
  let cTot := ((Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).comp u).comp
    (cLocc.comp (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))))
  have hΦ_eq : Φ = cTot.map KrausGate.ev := by
    simp only [Φ, cTot, Circuit.map_comp, LinearMap.comp_assoc]
  have hcTotTP : cTot.Forall KrausGate.ev KrausFamily.IsTP :=
    Circuit.Forall.comp KrausGate.ev
      (Circuit.Forall.comp KrausGate.ev ⟨forall_qcccPrepareLayer (fun _ ↦ ()), fun _ ↦ trivial⟩
        trivial)
      (Circuit.Forall.comp KrausGate.ev hcLocc.forall_isTP
        ⟨forall_qcccTraceLayer X (fun _ ↦ Unit), fun _ ↦ trivial⟩)
  let e : Config (fun s ↦ X s × Unit) ≃ Config X :=
    Equiv.piCongrRight fun _ ↦ Equiv.prodPUnit _
  have hprep_kr : ∀ q : (Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).Index,
      (Circuit.ofLayer (qcccPrepareLayer (X := X) Γ fun _ ↦ ())).kraus KrausGate.ev q =
        basisInclusion e.symm.toEmbedding := fun q ↦ by
    ext w x
    dsimp only [qcccPrepareLayer] at q ⊢
    rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite, piKronecker_apply]
    simp only [KrausFamily.embed, basisInclusion, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
      Equiv.toEmbedding_apply]
    by_cases h : w = e.symm x
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun s _ ↦ ite_eq_left (congrFun h s)
    · rw [ite_eq_right h]
      obtain ⟨s, hs⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)
  have htrace_kr : ∀ q : (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).Index,
      (Circuit.ofLayer (qcccTraceLayer Γ X (fun _ ↦ Unit))).kraus KrausGate.ev q =
        (basisInclusion e.symm.toEmbedding)ᴴ := fun q ↦ by
    ext x w
    dsimp only [qcccTraceLayer] at q ⊢
    rw [Circuit.kraus_ofLayer, Layer.kraus_ofOnsite, piKronecker_apply]
    simp only [Matrix.conjTranspose_apply, basisInclusion, Matrix.submatrix_apply, Matrix.one_apply,
      id_eq, Equiv.toEmbedding_apply]
    by_cases h : w = e.symm x
    · rw [ite_eq_left h, star_one]
      refine Finset.prod_eq_one fun s _ ↦ ?_
      have hs : w s = (x s, ()) := congrFun h s
      have hu : q.fst.2 ⟨s, by simp [Layer.ofOnsite]⟩ = () := Subsingleton.elim _ ()
      simp [Function.Embedding.sectL_apply, hs, hu]
    · rw [ite_eq_right h, star_zero]
      obtain ⟨s, hs⟩ := Function.ne_iff.mp h
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      have hne : w s ≠ (x s, ()) := hs
      have hu : q.fst.2 ⟨s, by simp [Layer.ofOnsite]⟩ = () := Subsingleton.elim _ ()
      simp [Function.Embedding.sectL_apply, hne, hu]
  have hkraus : ∀ p : cTot.Index, ∃ x : Config X,
      cTot.kraus KrausGate.ev p = Matrix.single x₀ x 1 := fun p ↦ by
    rw [Circuit.kraus_comp, Circuit.kraus_comp, Circuit.kraus_comp, hprep_kr, htrace_kr,
      Circuit.kraus_done, Matrix.one_mul]
    obtain ⟨f, hf⟩ := exists_outcome_kraus_resetSeqCircuit sites hnodup corr _
    rw [hf]
    let x : Config X := fun s ↦ (f s (Finset.mem_toList.mpr (Finset.mem_univ s))).1
    refine ⟨x, ?_⟩
    have hmid :
        piKronecker (corr f) *
            (Matrix.of fun y w : Config (fun s ↦ X s × Unit) ↦
              if y = w ∧ ∀ s (hs : s ∈ sites), w s = f s hs then (1 : ℂ) else 0) =
          Matrix.single (e.symm x₀) (e.symm x) 1 := by
      ext y w
      simp only [Matrix.mul_apply, piKronecker_apply, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single (e.symm x)]
      · have hiff : (∀ s (hs : s ∈ sites), w s = f s hs) ↔ w = e.symm x := by
          constructor
          · intro hall
            funext s
            exact Prod.ext (congrArg Prod.fst (hall s (Finset.mem_toList.mpr (Finset.mem_univ s))))
              rfl
          · intro hw s hs
            exact Prod.ext (congrArg Prod.fst (congrFun hw s)) (Subsingleton.elim _ _)
        by_cases hwx : w = e.symm x
        · subst hwx
          have hcond : e.symm x = e.symm x ∧ ∀ s (hs : s ∈ sites), (e.symm x) s = f s hs :=
            ⟨rfl, hiff.mpr rfl⟩
          rw [ite_eq_left hcond, mul_one]
          by_cases hy : y = e.symm x₀
          · subst hy
            rw [ite_eq_left ⟨rfl, rfl⟩]
            refine Finset.prod_eq_one fun s _ ↦ ?_
            simp [corr, swapUnitMatrix, e, x]
          · rw [ite_eq_right fun h ↦ hy h.1.symm]
            obtain ⟨s, hs⟩ := Function.ne_iff.mp hy
            refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
            have hne : (y s).1 ≠ x₀ s := fun h ↦ hs (Prod.ext h rfl)
            simp [corr, swapUnitMatrix, e, x, hne]
        · have hno : ¬ (e.symm x = w ∧ ∀ s (hs : s ∈ sites), w s = f s hs) := fun h ↦ hwx h.1.symm
          rw [ite_eq_right hno, mul_zero, ite_eq_right fun h ↦ hwx h.2.symm]
      · intro z _ hz
        have hno : ¬ (z = w ∧ ∀ s (hs : s ∈ sites), w s = f s hs) := fun h ↦
          hz (by
            rw [h.1]
            funext s
            exact Prod.ext (congrArg Prod.fst (h.2 s (Finset.mem_toList.mpr (Finset.mem_univ s))))
              rfl)
        rw [ite_eq_right hno, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hmid]
    ext y z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisInclusion, Matrix.submatrix_apply,
      Matrix.one_apply, id_eq, Matrix.single_apply, Equiv.toEmbedding_apply]
    rw [Finset.sum_eq_single (e.symm z)]
    · rw [Finset.sum_eq_single (e.symm y)]
      · simp [e.symm.injective.eq_iff]
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  choose x hx using hkraus
  have heff : ∑ p : cTot.Index, (cTot.kraus KrausGate.ev p)ᴴ * cTot.kraus KrausGate.ev p = 1 :=
    KrausFamily.isTP_iff_effect_eq_one.mp (cTot.isTP_krausFamily KrausGate.ev hcTotTP)
  rw [hΦ_eq, Circuit.map, KrausFamily.map_apply]
  calc
    ∑ p : cTot.Index, cTot.kraus KrausGate.ev p * ρ * (cTot.kraus KrausGate.ev p)ᴴ
      = ∑ p : cTot.Index,
          ((cTot.kraus KrausGate.ev p)ᴴ * cTot.kraus KrausGate.ev p * ρ).trace •
            Matrix.single x₀ x₀ 1 :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [hx p]
          exact single_mul_mul_single_conj x₀ (x p) ρ
    _ = (∑ p : cTot.Index,
          ((cTot.kraus KrausGate.ev p)ᴴ * cTot.kraus KrausGate.ev p * ρ).trace) •
            Matrix.single x₀ x₀ 1 := Finset.sum_smul.symm
    _ = ((∑ p : cTot.Index,
          (cTot.kraus KrausGate.ev p)ᴴ * cTot.kraus KrausGate.ev p) * ρ).trace •
            Matrix.single x₀ x₀ 1 := by rw [← Matrix.trace_sum, ← Matrix.sum_mul]
    _ = ρ.trace • Matrix.single x₀ x₀ 1 := by rw [heff, Matrix.one_mul]

/-- **Every eventually trace-one sequence converts to the trivial product state in depth `0`.**
On `Geometry.ring N` with local qudit dimension `d ≥ 1`, fixed non-environment dimension bound `d`,
and arbitrary environment set `E N` (including `E N = ∅`), any sequence `ρ N` with `(ρ N).trace = 1`
for all large `N` converts asymptotically to `|0⟩⟨0|^{⊗ N}` in `k = 1` `QCcc` block, depth `0`,
and trace-norm error `0`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter" and Theorem
`MPS_classification` (converse direction `Φ ↦ trivial`). -/
theorem isQCccAsymptoticConversion_to_trivialProduct {d : ℕ} [NeZero d]
    (E : ∀ N, Finset (Fin N))
    {ρ : ∀ N, Matrix (Config (Qudits (Fin N) d)) (Config (Qudits (Fin N) d)) ℂ}
    (htr : ∀ᶠ N in atTop, (ρ N).trace = 1) :
    IsQCccAsymptoticConversion (fun N ↦ Geometry.ring N) E d ρ
      (fun N ↦ vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
        (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1))) := by
  refine ⟨1, 0, 0, fun _ ↦ 0, le_rfl, tendsto_const_nhds, ?_⟩
  filter_upwards [htr] with N htrN
  obtain ⟨Φ, hΦ, hmap⟩ := exists_isQCccBlock_reset_basis (Geometry.ring N) (E N) d
    (X := Qudits (Fin N) d)
    (fun s _ ↦ ⟨by simpa using NeZero.pos d, by simp⟩) (0 : Config (Qudits (Fin N) d))
  refine ⟨0, by simp, Φ, hΦ.isQCccProtocol, ?_⟩
  rw [hmap (ρ N), htrN, one_smul, sub_self, rectangularTraceNorm_zero]

end ResetBlock

/-! ### Full two-sided `MPS_classification` in `IsQCccPhaseEquivalent` -/

section Classification

/-- **Forward direction of `MPS_classification` for an arbitrary translation-invariant MPS.**
For every tensor `A : MPSTensor d D` (`d ≥ 1`) with no canonical-form, normality, injectivity, or
period assumption whose periodic states `mpvState A N` are eventually nonzero, and every
environment site set `E N` (including `E N = ∅`), the trivial product state `|0⟩⟨0|^{⊗ N}` converts
asymptotically into the normalized periodic state `|φ_N(A)⟩⟨φ_N(A)|` in fixed-block `QCcc` on
`Geometry.ring N` with `k = 2` blocks, non-environment dimension bound `d`, and per-block depth
`O(log N)`.

Source: arXiv:2103.13367, main text, paragraph "Phases of matter" and Theorem `MPS_classification`
(direction `trivial ↦ MPS`); arXiv:2307.01696, paragraph "Long-range MPS using measurements". -/
theorem isQCccAsymptoticConversion_trivialProduct_to_normalizedMPVState
    {d D : ℕ} [NeZero d] (A : MPSTensor d D) (E : ∀ N, Finset (Fin N))
    (h0 : ∀ᶠ N in atTop, mpvState A N ≠ 0) :
    IsQCccAsymptoticConversion (fun N ↦ Geometry.ring N) E d
      (fun N ↦ vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
        (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1)))
      (fun N ↦ vecMulVec (WithLp.ofLp (normalizedMPVState A N))
        (star (WithLp.ofLp (normalizedMPVState A N)))) := by
  obtain ⟨c, hc⟩ := exists_isOneRoundConversion_le_log_arbitrary A
  have hlim : Tendsto (fun N : ℕ ↦ 2 * Real.sqrt (2 * (1 / (N : ℝ)))) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat.const_mul 2).sqrt).const_mul 2
  refine ⟨2, 1, max (2 * c) 0, fun N ↦ 2 * Real.sqrt (2 * (1 / (N : ℝ))),
    le_max_right _ _, hlim, ?_⟩
  filter_upwards [h0, eventually_ge_atTop 2] with N hN0 hN2
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε1 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨ψ, T, hψ1, hT, ⟨T₁, T₂, hT12, v, hconv⟩, herr⟩ :=
    hc (1 / (N : ℝ)) (by positivity) hε1 N hN2 hN0
  have hconv0 : IsOneRoundConversion (Geometry.ring N) T₁ T₂
      (Pi.single (0 : Config (Qudits (Fin N) d)) 1) (fun s ↦ ψ s) :=
    isOneRoundConversion_single_of_prod hconv (0 : Config (Qudits (Fin N) d))
  let φ₀ : EuclideanSpace ℂ (Config (Qudits (Fin N) d)) :=
    WithLp.toLp 2 (Pi.single (0 : Config (Qudits (Fin N) d)) (1 : ℂ))
  have hφ₀ : ‖φ₀‖ = 1 := norm_toLp_pi_single (0 : Config (Qudits (Fin N) d))
  obtain ⟨Φ, hΦ, hmap⟩ := hconv0.exists_isQCccProtocol (D := E N) (B := d) hφ₀ hψ1
    (fun s _ ↦ ⟨by simpa using NeZero.pos d, by simp⟩)
  refine ⟨max T₁ T₂, ?_, Φ, hΦ, ?_⟩
  · have hlog_eq : Real.log ((N : ℝ) / (1 / (N : ℝ))) = 2 * Real.log (N : ℝ) := by
      have hsq : (N : ℝ) / (1 / (N : ℝ)) = (N : ℝ) ^ 2 := by field_simp
      rw [hsq, Real.log_pow]
      norm_num
    have hlog_nonneg : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlog_le : Real.log (N : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
        Real.log_le_log hNpos (by linarith)
      linarith
    have hmax_le : ((max T₁ T₂ : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (max_le (by omega) (by omega) : max T₁ T₂ ≤ T)
    rw [pow_one]
    calc
      ((max T₁ T₂ : ℕ) : ℝ) ≤ (T : ℝ) := hmax_le
      _ ≤ c * Real.log ((N : ℝ) / (1 / (N : ℝ))) := hT
      _ = (2 * c) * Real.log (N : ℝ) := by rw [hlog_eq]; ring
      _ ≤ max (2 * c) 0 * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nonneg
      _ ≤ max (2 * c) 0 * (1 + Real.log ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hlog_le (le_max_right _ _)
  · rw [show Φ (vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
          (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1))) =
        vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) from hmap]
    calc
      rectangularTraceNorm
          (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) -
            vecMulVec (WithLp.ofLp (normalizedMPVState A N))
              (star (WithLp.ofLp (normalizedMPVState A N))))
        ≤ 2 * Real.sqrt (2 * (1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖)) :=
          rectangularTraceNorm_vecMulVec_sub_le hψ1 (norm_normalizedMPVState hN0)
      _ ≤ 2 * Real.sqrt (2 * (1 / (N : ℝ))) := by gcongr

/-- **Theorem `MPS_classification`: every translation-invariant MPS is in the trivial `QCcc`
phase.** For every arbitrary tensor `A : MPSTensor d D` (`d ≥ 1`) with no canonical-form,
normality, injectivity, or period assumption whose periodic states `mpvState A N` are eventually
nonzero, and every environment site set `E N` (including `E N = ∅`, i.e., zero ancillas), the
normalized periodic states `|φ_N(A)⟩⟨φ_N(A)|` are `IsQCccPhaseEquivalent` on `Geometry.ring N`
with fixed non-environment dimension bound `d` to the trivial product state `|0⟩⟨0|^{⊗ N}`.

The converse conversion `MPS ↦ trivial` uses `k = 1` block, depth `0`, and error `0`; the forward
conversion `trivial ↦ MPS` uses `k = 2` blocks, per-block depth `O(log N)`, and trace-norm error
`2 √(2 / N) → 0`.

Source: L. Piroli, G. Styliaris, J. I. Cirac, arXiv:2103.13367, main text, paragraph "Phases of
matter" and Theorem `MPS_classification` ("In 1D, all translational invariant MPS with fixed bond
dimension are in the same phase as the trivial state"). -/
theorem isQCccPhaseEquivalent_normalizedMPVState_trivialProduct
    {d D : ℕ} [NeZero d] (A : MPSTensor d D) (E : ∀ N, Finset (Fin N))
    (h0 : ∀ᶠ N in atTop, mpvState A N ≠ 0) :
    IsQCccPhaseEquivalent (fun N ↦ Geometry.ring N) E d
      (fun N ↦ vecMulVec (WithLp.ofLp (normalizedMPVState A N))
        (star (WithLp.ofLp (normalizedMPVState A N))))
      (fun N ↦ vecMulVec (Pi.single (0 : Config (Qudits (Fin N) d)) 1)
        (star (Pi.single (0 : Config (Qudits (Fin N) d)) 1))) := by
  refine ⟨isQCccAsymptoticConversion_to_trivialProduct E ?_,
    isQCccAsymptoticConversion_trivialProduct_to_normalizedMPVState A E h0⟩
  filter_upwards [h0] with N hN0
  rw [Matrix.trace_vecMulVec]
  have hinner : @inner ℂ _ _ (normalizedMPVState A N) (normalizedMPVState A N) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_normalizedMPVState hN0]
    norm_num
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
    using hinner

/-- **Mutual `QCcc` phase equivalence of any two translation-invariant MPS.** Any two arbitrary
translation-invariant MPS tensors `A : MPSTensor d D₁` and `B : MPSTensor d D₂` (`d ≥ 1`) whose
periodic states are eventually nonzero lie in the same fixed-block `QCcc` phase on
`Geometry.ring N` with non-environment dimension bound `d` and arbitrary environment set `E N`.

Source: L. Piroli, G. Styliaris, J. I. Cirac, arXiv:2103.13367, main text, paragraph "Phases of
matter" and Theorem `MPS_classification`. -/
theorem isQCccPhaseEquivalent_normalizedMPVState
    {d D₁ D₂ : ℕ} [NeZero d] (A : MPSTensor d D₁) (B : MPSTensor d D₂)
    (E : ∀ N, Finset (Fin N))
    (hA : ∀ᶠ N in atTop, mpvState A N ≠ 0)
    (hB : ∀ᶠ N in atTop, mpvState B N ≠ 0) :
    IsQCccPhaseEquivalent (fun N ↦ Geometry.ring N) E d
      (fun N ↦ vecMulVec (WithLp.ofLp (normalizedMPVState A N))
        (star (WithLp.ofLp (normalizedMPVState A N))))
      (fun N ↦ vecMulVec (WithLp.ofLp (normalizedMPVState B N))
        (star (WithLp.ofLp (normalizedMPVState B N)))) :=
  (isQCccPhaseEquivalent_equivalence (G := fun N ↦ Geometry.ring N) (D := E) (B := d)).trans
    (isQCccPhaseEquivalent_normalizedMPVState_trivialProduct A E hA)
    ((isQCccPhaseEquivalent_equivalence (G := fun N ↦ Geometry.ring N) (D := E) (B := d)).symm
      (isQCccPhaseEquivalent_normalizedMPVState_trivialProduct B E hB))

end Classification

end MPSPreparation
