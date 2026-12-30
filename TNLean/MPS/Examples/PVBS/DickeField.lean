/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeParent
public import TNLean.MPS.Examples.PVBS.DickeRowSums
public import TNLean.MPS.ParentHamiltonian.Gap.GroundSelection

/-!
# Selecting a Dicke ground state with a uniform local field

The Schmidt parent on any connected family of supports with maximum
size strictly larger than the minority count has only the desired weight
and possibly weights with fewer minority spins in its kernel. Adding
a suitable weak field on each site selects the desired weight. All
individual terms can be positive contractions.

These are project results on finite systems. The field strength may
depend on the volume. The new gap is determined exactly when an adjacent
weight belongs to the unperturbed ground space.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] {T : ι → Finset V}
  {L k : ℕ} {ε γ : ℝ}

/-- A uniform field charging `ε` for each particle if `b` is true,
or each empty site otherwise. -/
def uniformField (V : Type*) [Fintype V] [DecidableEq V] (b : Bool) (ε : ℝ) :
    Interaction (fun _ : V ↦ Fin 2) (fun i : V ↦ {i}) where
  term i := diagonal fun σ ↦ if (σ i = 1 ↔ b = true) then (ε : ℂ) else 0
  mem i := by
    rw [mem_supportedOperators_iff]
    constructor
    · rintro σ τ ⟨v, _, h⟩
      exact diagonal_apply_ne _ (fun e ↦ h (congrFun e v))
    · intro σ τ σ' τ' hs ht he he'
      have h : σ = τ ↔ σ' = τ' := by
        constructor
        · intro h
          funext v
          by_cases hv : v ∈ ({i} : Finset V)
          · exact (hs v hv).symm.trans ((congrFun h v).trans (ht v hv))
          exact he' v hv
        · intro h
          funext v
          by_cases hv : v ∈ ({i} : Finset V)
          · exact (hs v hv).trans ((congrFun h v).trans (ht v hv).symm)
          exact he v hv
      simp only [diagonal_apply, h, hs i (mem_singleton_self _)]

theorem uniformField_nonneg (b : Bool) (hε : 0 ≤ ε) (i : V) :
    0 ≤ (uniformField V b ε).term i := by
  rw [Matrix.nonneg_iff_posSemidef, uniformField, posSemidef_diagonal_iff]
  intro σ
  split <;> simp [Complex.nonneg_iff, hε]

theorem uniformField_le_one (b : Bool) (hε : ε ≤ 1) (i : V) :
    (uniformField V b ε).term i ≤ 1 := by
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, uniformField,
    ← Matrix.diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
  intro σ
  split
  · rw [Complex.nonneg_iff]
    exact ⟨by simpa only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] using
      sub_nonneg.mpr hε, by simp⟩
  · simp

omit [DecidableEq V] in
private theorem card_charged (b : Bool) (σ : V → Fin 2) :
    (univ.filter fun i ↦ (σ i = 1 ↔ b = true)).card =
      sectorWeight b (Fintype.card V) (weight σ) := by
  cases b
  · simp only [Bool.false_eq_true, iff_false, sectorWeight, ↓reduceIte, weight]
    have h := card_filter_add_card_filter_not (s := univ) fun i ↦ σ i = 1
    rw [card_univ] at h
    omega
  · simp [weight, sectorWeight]

/-- Each configuration pays exactly the field strength times the
charged population. -/
theorem hamiltonian_uniformField (V : Type*) [Fintype V] [DecidableEq V] (b : Bool) (ε : ℝ) :
    (uniformField V b ε).hamiltonian = diagonal fun σ ↦
      (ε : ℂ) * (sectorWeight b (Fintype.card V) (weight σ) : ℂ) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    simp only [LocalInteraction.hamiltonian, uniformField, Matrix.sum_apply,
      diagonal_apply_eq, ← sum_filter, sum_const, nsmul_eq_mul, card_charged, mul_comm]
  · simp [LocalInteraction.hamiltonian, uniformField, Matrix.sum_apply, diagonal_apply_ne _ h]

/-- The field direction charges the majority species, with ties
resolved by charging empty sites. -/
def chargeParticles (N k : ℕ) : Bool := decide (N - k < k)

/-- Number of sites charged on the weight-`j` state when targeting `k`. -/
def fieldCount (N k j : ℕ) : ℕ := sectorWeight (chargeParticles N k) N j

theorem fieldCount_self (N k : ℕ) : fieldCount N k k = max k (N - k) := by
  simp only [fieldCount, sectorWeight, chargeParticles, decide_eq_true_eq]
  split <;> omega

theorem fieldCount_lt_of_forced {N j : ℕ} (hk : k ≤ N) (hL : min k (N - k) < L)
    (hj : j ∈ forcedWeights N k L) (hne : j ≠ k) :
    max k (N - k) < fieldCount N k j := by
  simp only [forcedWeights, mem_Icc] at hj
  simp only [fieldCount, sectorWeight, chargeParticles, decide_eq_true_eq]
  split_ifs at * <;> omega

/-- The Schmidt projectors together with one positive field term per
site. The original supports and the individual sites index the terms. -/
def parentWithField (T : ι → Finset V) (k : ℕ) (ε : ℝ) :
    Interaction (fun _ : V ↦ Fin 2) (Sum.elim T (fun i : V ↦ {i})) :=
  (Interaction.schmidtParent T (amplitude V k)).append
    (uniformField V (chargeParticles (Fintype.card V) k) ε)

/-- The selecting Hamiltonian is a sum of positive contractions for
every field strength in the unit interval. -/
theorem parentWithField_term_bounds (T : ι → Finset V) (k : ℕ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (i : ι ⊕ V) :
    0 ≤ (parentWithField T k ε).term i ∧ (parentWithField T k ε).term i ≤ 1 := by
  cases i with
  | inl i =>
    have h := Interaction.isStarProjection_schmidtParent_term T (amplitude V k) i
    exact ⟨h.nonneg, h.le_one⟩
  | inr v => exact ⟨uniformField_nonneg _ hε v, uniformField_le_one _ hε' v⟩

variable [Fintype ι]

omit [Fintype ι] in
private theorem schmidt_psd (T : ι → Finset V) (k : ℕ) (i : ι) :
    ((Interaction.schmidtParent T (amplitude V k)).term i).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    (Interaction.isStarProjection_schmidtParent_term T (amplitude V k) i).nonneg

/-- The old zero-energy Dicke vectors retain their exact field
energies. -/
theorem state_mem_parentWithField {j : ℕ}
    (hj : state V j ∈ (Interaction.schmidtParent T (amplitude V k)).zeroSpace) (ε : ℝ) :
    state V j ∈ groundSpace (parentWithField T k ε).hamiltonian
      (ε * fieldCount (Fintype.card V) k j) := by
  rw [Interaction.zeroSpace_eq_groundSpace (schmidt_psd T k), mem_groundSpace_iff_mulVec,
    Complex.ofReal_zero, zero_smul] at hj
  rw [mem_groundSpace_iff_mulVec, parentWithField, Interaction.hamiltonian_append, add_mulVec,
    hj, zero_add, hamiltonian_uniformField]
  funext σ
  rw [mulVec_diagonal]
  by_cases h : weight σ = j <;> simp [state, amplitude, h, fieldCount]

omit [Fintype ι] [DecidableEq V] in
/-- Every physical Dicke weight gives a nonzero vector. -/
theorem state_ne_zero (V : Type*) [Fintype V] (hk : k ≤ Fintype.card V) :
    state V k ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_weight_eq V hk
  intro h
  have he := congrArg (fun ψ : EuclideanSpace ℂ (V → Fin 2) ↦ ψ σ) h
  simp [state, amplitude, hσ] at he

/-- **Field selection.** If the original gap is `γ` and the field
satisfies `0 < ε ≤ γ/(max(k,N-k)+1)`, the weight-`k` state is the
unique ground state and the new gap is at least `ε`. -/
theorem isGapped_parentWithField (hT : Connects T) (hk : k ≤ Fintype.card V)
    (ht : ∀ i, (T i).card ≤ L) (hmax : ∃ i, (T i).card = L)
    (hL : min k (Fintype.card V - k) < L)
    (hg : IsGapped (Interaction.schmidtParent T (amplitude V k)).hamiltonian 0 γ)
    (hε : 0 < ε) (hγ : ε * ((max k (Fintype.card V - k) : ℕ) + (1 : ℝ)) ≤ γ) :
    let H := (parentWithField T k ε).hamiltonian
    let E := ε * (max k (Fintype.card V - k) : ℕ)
    IsGapped H E ε ∧ groundSpace H E = Submodule.span ℂ {state V k} := by
  intro H E
  have hA := Interaction.posSemidef_hamiltonian (schmidt_psd T k)
  have hB := Interaction.posSemidef_hamiltonian
    (Φ := uniformField V (chargeParticles (Fintype.card V) k) ε)
    (fun i ↦ Matrix.nonneg_iff_posSemidef.mp (uniformField_nonneg _ hε.le i))
  have he : H = _ := Interaction.hamiltonian_append
    (Interaction.schmidtParent T (amplitude V k)) (uniformField V _ ε)
  have hH : H.IsHermitian := he.symm ▸ (hA.add hB).isHermitian
  refine hg.select_groundSpace hA.isHermitian hH ?_ hε ?_ ?_ ?_ ?_
  · rw [he]
    exact le_add_of_nonneg_right (Matrix.nonneg_iff_posSemidef.mpr hB)
  · unfold E
    linarith only [hγ]
  · exact mt Submodule.span_singleton_eq_bot.mp (state_ne_zero V hk)
  · rw [Submodule.span_singleton_le_iff_mem]
    have h := state_mem_parentWithField
      (j := k) (Interaction.mem_zeroSpace_schmidtParent T (amplitude V k)) ε
    rw [fieldCount_self] at h
    exact h
  rw [← Interaction.zeroSpace_eq_groundSpace (schmidt_psd T k),
    zeroSpace_schmidtParent_eq hT hk ht hmax, Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  change state V j ∈ Submodule.span ℂ {state V k} ⊔ ⨆ r : Set.Ici (E + ε), groundSpace H r.val
  by_cases hjk : j = k
  · rw [hjk]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hu : E + ε ≤ ε * fieldCount (Fintype.card V) k j := by
    have hi : (max k (Fintype.card V - k) : ℕ) + (1 : ℝ) ≤
        fieldCount (Fintype.card V) k j := by exact_mod_cast fieldCount_lt_of_forced hk hL hj hjk
    unfold E
    linarith only [mul_le_mul_of_nonneg_left hi hε.le]
  apply Submodule.mem_sup_right
  apply Submodule.mem_iSup_of_mem (⟨_, hu⟩ : Set.Ici (E + ε))
  apply state_mem_parentWithField
  exact state_mem_zeroSpace_of_mem_forcedWeights _ hk ht
    (Interaction.mem_zeroSpace_schmidtParent T (amplitude V k)) hj

/-- A field no stronger than a single projector always suffices in
finite volume. -/
theorem exists_isGapped_parentWithField (hT : Connects T) (hk : k ≤ Fintype.card V)
    (ht : ∀ i, (T i).card ≤ L) (hmax : ∃ i, (T i).card = L)
    (hL : min k (Fintype.card V - k) < L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      let H := (parentWithField T k ε).hamiltonian
      let E := ε * (max k (Fintype.card V - k) : ℕ)
      IsGapped H E ε ∧ groundSpace H E = Submodule.span ℂ {state V k} := by
  have hA := Interaction.posSemidef_hamiltonian (schmidt_psd T k)
  obtain ⟨γ, hγ, hg⟩ := exists_pos_forall_hasEigenvalue hA
  have hgap : IsGapped (Interaction.schmidtParent T (amplitude V k)).hamiltonian 0 γ := by
    rw [isGapped_zero_iff, ← Interaction.zeroSpace_eq_groundSpace (schmidt_psd T k)]
    exact ⟨(Submodule.ne_bot_iff _).mpr ⟨state V k, Interaction.mem_zeroSpace_schmidtParent
      T (amplitude V k), state_ne_zero V hk⟩, hg⟩
  let d : ℝ := (max k (Fintype.card V - k) : ℕ) + (1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hε := lt_min zero_lt_one (div_pos hγ hd)
  exact ⟨_, hε, min_le_left _ _, isGapped_parentWithField hT hk ht hmax hL hgap hε
    ((le_div_iff₀ hd).mp (min_le_right _ _))⟩

/-- When the parent leaves an adjacent weight in its kernel the field
strength is the exact many-body gap throughout the selection window. -/
theorem isGapped_parentWithField_iff (hT : Connects T)
    (hk : 0 < k) (hk' : k < Fintype.card V)
    (ht : ∀ i, (T i).card ≤ L) (hmax : ∃ i, (T i).card = L)
    (hL : min k (Fintype.card V - k) < L) (hu : L ≤ max k (Fintype.card V - k))
    (hg : IsGapped (Interaction.schmidtParent T (amplitude V k)).hamiltonian 0 γ)
    (hε : 0 < ε) (hγ : ε * ((max k (Fintype.card V - k) : ℕ) + (1 : ℝ)) ≤ γ)
    (δ : ℝ) :
    IsGapped (parentWithField T k ε).hamiltonian
      (ε * (max k (Fintype.card V - k) : ℕ)) δ ↔ δ ≤ ε := by
  refine ⟨fun hd ↦ ?_, (isGapped_parentWithField hT hk'.le ht hmax hL hg hε hγ).1.mono⟩
  let j := if k ≤ Fintype.card V - k then k - 1 else k + 1
  have hj : j ∈ forcedWeights (Fintype.card V) k L := by
    simp only [j, forcedWeights, mem_Icc]
    split_ifs <;> omega
  have he : fieldCount (Fintype.card V) k j = max k (Fintype.card V - k) + 1 := by
    simp only [j, fieldCount, sectorWeight, chargeParticles, decide_eq_true_eq]
    split_ifs <;> omega
  have h := state_mem_parentWithField (state_mem_zeroSpace_of_mem_forcedWeights _ hk'.le ht
    (Interaction.mem_zeroSpace_schmidtParent T (amplitude V k)) hj) ε
  rw [he, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
  have hj' : j ≤ Fintype.card V := by unfold j; split <;> omega
  rcases hd.2 _ (Module.End.hasEigenvalue_iff.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨_, h, state_ne_zero V hj'⟩)) with h' | h'
  · have := Complex.ofReal_injective h'
    linarith
  · have hr := (Complex.le_def.mp h').1
    simp only [Complex.ofReal_re] at hr
    linarith

end MPSTensor.Dicke
