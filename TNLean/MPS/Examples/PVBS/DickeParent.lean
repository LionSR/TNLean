/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeLocalSupport
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign

/-!
# Exact ground space of the Dicke parent on connected supports

For the Schmidt parent of the weight-`k` vector, each support forces
invariance under permutations of the sites it contains. If any pair of
sites can be joined by a path of such pairs, the full state is symmetric.
One largest support then gives both endpoints of the allowed weight
interval. Every remaining weight is present, by local support containment.

This project result applies to arbitrary finite hypergraphs. In particular
the lower bound for a unique frustration-free Dicke state is attained by
a connected family of the threshold size.
-/

@[expose] public section

noncomputable section

open ManyBody Equiv
open scoped BigOperators

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V]

/-- Permutations of the sites preserve the excitation count. -/
theorem weight_comp_equiv {U : Type*} [Fintype U] (σ : V → Fin 2) (e : U ≃ V) :
    weight (σ ∘ e) = weight σ := by
  rw [weight_eq_sum, weight_eq_sum]
  exact e.sum_comp (fun i ↦ if σ i = 1 then 1 else 0)

/-- Configurations of the same weight are related by a permutation. -/
theorem exists_perm_of_weight_eq {σ τ : V → Fin 2} (h : weight σ = weight τ) :
    ∃ e : Equiv.Perm V, τ ∘ e = σ := by
  classical
  have he : Fintype.card {i // σ i = 1} = Fintype.card {i // τ i = 1} := by
    simpa only [Fintype.card_subtype, weight] using h
  let f := Fintype.equivOfCardEq he
  let g : {i // σ i ≠ 1} ≃ {i // τ i ≠ 1} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, he])
  let u := Equiv.sumCompl (fun i ↦ σ i = 1)
  let v := Equiv.sumCompl (fun i ↦ τ i = 1)
  refine ⟨u.symm.trans ((Equiv.sumCongr f g).trans v), ?_⟩
  funext i
  obtain ⟨a | b, rfl⟩ := u.surjective i
  · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (f a).property.trans a.property.symm
  · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    change τ (g b).val = σ b.val
    have := (g b).property
    have := b.property
    omega

/-- The span of the selected Dicke vectors consists of functions constant
on each weight and supported on the specified weights. -/
theorem mem_span_amplitude_iff {ψ : (V → Fin 2) → ℂ} {t : Finset ℕ} :
    ψ ∈ Submodule.span ℂ (amplitude V '' ↑t) ↔
      Function.FactorsThrough ψ weight ∧ ∀ σ, ψ σ ≠ 0 → weight σ ∈ t := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨fun σ τ he ↦ by simp only [amplitude, he], fun σ hσ ↦ ?_⟩
      have he : weight σ = a := by_contra fun hn ↦ hσ (by simp [amplitude, hn])
      exact he.symm ▸ ha
    | zero => exact ⟨fun _ _ _ ↦ rfl, fun _ h ↦ False.elim (h rfl)⟩
    | add x y _ _ hx hy =>
      refine ⟨fun σ τ he ↦ by rw [Pi.add_apply, Pi.add_apply, hx.1 he, hy.1 he], ?_⟩
      intro σ hσ
      by_cases h : x σ = 0
      · exact hy.2 σ (fun hy ↦ hσ (by rw [Pi.add_apply, h, hy, add_zero]))
      · exact hx.2 σ h
    | smul c x _ hx =>
      exact ⟨fun σ τ he ↦ by rw [Pi.smul_apply, Pi.smul_apply, hx.1 he],
        fun σ h ↦ hx.2 σ fun he ↦ h (by rw [Pi.smul_apply, he, smul_zero])⟩
  · rintro ⟨hf, hψ⟩
    have he : ψ = ∑ a ∈ t, Function.extend weight ψ 0 a • amplitude V a := by
      funext σ
      rw [Finset.sum_apply, Finset.sum_eq_single (weight σ)]
      · simp [hf.extend_apply, amplitude]
      · intro b _ hb
        simp [amplitude, Ne.symm hb]
      · intro hn
        have hz : ψ σ = 0 := by_contra fun h ↦ hn (hψ σ h)
        simp [hf.extend_apply, hz]
    rw [he]
    exact Submodule.sum_mem _ fun a ha ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

variable [DecidableEq V] {T : ι → Finset V} {k L : ℕ}

/-- The supports connect the sites if one can walk between any two sites
by successive steps within some common support. -/
def Connects {V ι : Type*} (T : ι → Finset V) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun x y ↦ ∃ i, x ∈ T i ∧ y ∈ T i) x y

/-- The local support test in the computational basis. -/
theorem mem_parent_iff (ψ : EuclideanSpace ℂ (V → Fin 2)) :
    ψ ∈ (Interaction.schmidtParent T (amplitude V k)).zeroSpace ↔
      ∀ i τ, (cutMatrix (T i) ψ).col τ ∈ Submodule.span ℂ
        (amplitude (T i) '' ↑(sectors (T i).card (Fintype.card V - (T i).card) k)) := by
  rw [Interaction.mem_zeroSpace_schmidtParent_iff]
  refine forall_congr' fun i ↦ ?_
  rw [span_cutMatrix_col, Submodule.span_le, Set.range_subset_iff]
  rfl

private theorem swap_invariance_of_mem_parent {ψ : EuclideanSpace ℂ (V → Fin 2)}
    (hψ : ψ ∈ (Interaction.schmidtParent T (amplitude V k)).zeroSpace)
    (i : ι) {x y : V} (hx : x ∈ T i) (hy : y ∈ T i) (σ : V → Fin 2) :
    ψ (σ ∘ Equiv.swap x y) = ψ σ := by
  let e := cutEquiv (fun _ : V ↦ Fin 2) (T i)
  let σ' := σ ∘ Equiv.swap x y
  have hr : (e σ').2 = (e σ).2 := by
    funext j
    have hne : j.val ≠ x := fun he ↦ j.property (he.symm ▸ hx)
    have hne' : j.val ≠ y := fun he ↦ j.property (he.symm ▸ hy)
    exact congrArg σ (Equiv.swap_apply_of_ne_of_ne hne hne')
  have hw (w : V → Fin 2) : weight w = weight (e w).1 + weight (e w).2 := by
    simpa only [e, Prod.mk.eta, Equiv.symm_apply_apply] using
      weight_cutEquiv_symm (T i) (e w).1 (e w).2
  have he : weight (e σ').1 = weight (e σ).1 := by
    have ht := weight_comp_equiv σ (Equiv.swap x y)
    change weight σ' = weight σ at ht
    rw [hw σ', hw σ, hr] at ht
    exact Nat.add_right_cancel ht
  have h := (mem_span_amplitude_iff.mp ((mem_parent_iff ψ).mp hψ i (e σ).2)).1 he
  rw [← cutMatrix_cutEquiv (D := T i) ψ σ', ← cutMatrix_cutEquiv (D := T i) ψ σ]
  change cutMatrix (T i) ψ (e σ').1 (e σ').2 = cutMatrix (T i) ψ (e σ).1 (e σ).2
  rw [hr]
  exact h

/-- Connected local Dicke support constraints force permutation symmetry,
even when the collection of supports itself has no symmetry. -/
theorem factorsThrough_weight_of_mem_parent (hT : Connects T)
    {ψ : EuclideanSpace ℂ (V → Fin 2)}
    (hψ : ψ ∈ (Interaction.schmidtParent T (amplitude V k)).zeroSpace) :
    Function.FactorsThrough (WithLp.ofLp ψ) weight := by
  let M : Submonoid (Equiv.Perm V) :=
    { carrier := {e | ∀ σ : V → Fin 2, ψ (σ ∘ e) = ψ σ}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun {a b} ha hb σ ↦ (hb (σ ∘ a)).trans (ha σ) }
  have hswap (x y) : Equiv.swap x y ∈ M := by
    induction hT x y with
    | refl => rw [Equiv.swap_self]; exact M.one_mem
    | tail _ h ih =>
      obtain ⟨i, hx, hy⟩ := h
      exact SubmonoidClass.swap_mem_trans M ih (swap_invariance_of_mem_parent hψ i hx hy)
  have hperm (e : Equiv.Perm V) : e ∈ M := by
    induction e using Equiv.Perm.swap_induction_on' with
    | one => exact M.one_mem
    | mul_swap _ x y _ ih => exact M.mul_mem ih (hswap x y)
  intro σ τ h
  obtain ⟨e, rfl⟩ := exists_perm_of_weight_eq h
  exact hperm e τ

/-- Exact kernel of the canonical local projectors for a connected support
family. Only the largest support size enters the answer. -/
theorem zeroSpace_schmidtParent_eq (hT : Connects T) (hk : k ≤ Fintype.card V)
    (hL : ∀ i, (T i).card ≤ L) (hmax : ∃ i, (T i).card = L) :
    (Interaction.schmidtParent T (amplitude V k)).zeroSpace =
      (Submodule.span ℂ (amplitude V '' ↑(forcedWeights (Fintype.card V) k L))).map
        (WithLp.linearEquiv 2 ℂ ((V → Fin 2) → ℂ)).symm.toLinearMap := by
  apply le_antisymm
  · intro ψ hψ
    have hf := factorsThrough_weight_of_mem_parent hT hψ
    refine ⟨WithLp.ofLp ψ, mem_span_amplitude_iff.mpr ⟨hf, ?_⟩, rfl⟩
    intro σ hσ
    obtain ⟨i, rfl⟩ := hmax
    rw [← sectors_subset_iff_mem_forcedWeights hk (weight_le_card σ) (Finset.card_le_univ _)]
    intro a ha
    obtain ⟨haD, haj, has⟩ := mem_sectors.mp ha
    obtain ⟨x, hx⟩ := exists_weight_eq (T i) (k := a)
      (by rw [Fintype.card_coe]; exact haD)
    obtain ⟨y, hy⟩ := exists_weight_eq {j : V // j ∉ T i} (k := weight σ - a)
      (by rw [Fintype.card_subtype_compl, Fintype.card_coe]; exact has)
    have he := (mem_span_amplitude_iff.mp ((mem_parent_iff ψ).mp hψ i y)).2 x
    rw [hx] at he
    apply he
    rw [Matrix.col_apply, cutMatrix_apply]
    exact (hf (show weight ((cutEquiv (fun _ : V ↦ Fin 2) (T i)).symm (x, y)) = weight σ by
      rw [weight_cutEquiv_symm, hx, hy, Nat.add_sub_of_le haj])) ▸ hσ
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact state_mem_zeroSpace_of_mem_forcedWeights _ hk hL
      (Interaction.mem_zeroSpace_schmidtParent T (amplitude V k)) hj

/-- The multiplicity is independent of the shapes and overlaps once the
supports connect all sites and their largest size is known. -/
theorem finrank_zeroSpace_schmidtParent (hT : Connects T) (hk : k ≤ Fintype.card V)
    (hL : ∀ i, (T i).card ≤ L) (hmax : ∃ i, (T i).card = L) :
    Module.finrank ℂ (Interaction.schmidtParent T (amplitude V k)).zeroSpace =
      1 + (if L ≤ Fintype.card V - k then k else 0) +
        (if L ≤ k then Fintype.card V - k else 0) := by
  rw [zeroSpace_schmidtParent_eq hT hk hL hmax, LinearEquiv.finrank_map_eq,
    finrank_span_amplitude, card_forcedWeights hk]
  intro j hj
  simp only [forcedWeights, Finset.mem_Icc] at hj
  split_ifs at hj <;> omega

/-- Sharp locality threshold for a unique, nontrivial Dicke state. -/
theorem finrank_zeroSpace_schmidtParent_eq_one_iff (hT : Connects T)
    (hk : 0 < k) (hkN : k < Fintype.card V)
    (hL : ∀ i, (T i).card ≤ L) (hmax : ∃ i, (T i).card = L) :
    Module.finrank ℂ (Interaction.schmidtParent T (amplitude V k)).zeroSpace = 1 ↔
      max k (Fintype.card V - k) < L := by
  rw [finrank_zeroSpace_schmidtParent hT hkN.le hL hmax]
  split_ifs <;> omega

/-- Two overlapping regions already attain the optimal locality. Choose
one region of size `max k (N-k) + 1` and add a single shared site to its
complement for the other region. No additional terms are required. -/
theorem exists_two_projector_parent_iff (V : Type*) [Fintype V] [DecidableEq V]
    (hk : 0 < k) (hkN : k < Fintype.card V) :
    (∃ (T : Bool → Finset V) (Φ : Interaction (fun _ : V ↦ Fin 2) T),
      (∀ i, (T i).card ≤ L) ∧ (∀ i, IsStarProjection (Φ.term i)) ∧
      state V k ∈ Φ.zeroSpace ∧ Module.finrank ℂ Φ.zeroSpace = 1) ↔
      max k (Fintype.card V - k) < L := by
  constructor
  · rintro ⟨T, Φ, hT, -, hψ, h1⟩
    obtain ⟨i, hi⟩ := exists_large_support_of_finrank_zeroSpace_eq_one Φ hk hkN hψ h1
    exact hi.trans_le (hT i)
  · intro h
    let R := max k (Fintype.card V - k) + 1
    have hR : R ≤ Fintype.card V := by dsimp [R]; omega
    obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq
      (show R ≤ (Finset.univ : Finset V).card by simpa)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < D.card by rw [hD]; exact Nat.succ_pos _)
    let T : Bool → Finset V := fun b ↦ if b then D else insert z Dᶜ
    have hT (i) : (T i).card ≤ R := by
      cases i
      · apply (Finset.card_insert_le z Dᶜ).trans
        rw [Finset.card_compl, hD]
        dsimp only [R]
        omega
      · exact hD.le
    have hpair (x : V) : ∃ i, x ∈ T i ∧ z ∈ T i := by
      by_cases hx : x ∈ D
      · exact ⟨true, hx, hz⟩
      · exact ⟨false, Finset.mem_insert_of_mem (Finset.mem_compl.mpr hx),
          Finset.mem_insert_self _ _⟩
    have hconn : Connects T := by
      intro x y
      obtain ⟨i, hy, hzi⟩ := hpair y
      exact (Relation.ReflTransGen.single (hpair x)).tail ⟨i, hzi, hy⟩
    refine ⟨T, Interaction.schmidtParent T (amplitude V k),
      fun i ↦ (hT i).trans h, Interaction.isStarProjection_schmidtParent_term _ _,
      Interaction.mem_zeroSpace_schmidtParent _ _, ?_⟩
    exact (finrank_zeroSpace_schmidtParent_eq_one_iff hconn hk hkN hT
      ⟨true, hD⟩).mpr (Nat.lt_succ_self _)

end MPSTensor.Dicke
