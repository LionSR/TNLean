/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Canonical
public import TNLean.MPS.FundamentalTheorem.Refinement.Prescribed
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
import TNLean.MPS.FundamentalTheorem.Refinement.LayerRings
import TNLean.MPS.Examples.LayerRefinement.Rank
import QICLean.Channel.KrausMap.KrausMap
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.FundamentalTheorem.Refinement.IsometryTensor
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod
import Mathlib.Tactic.FinCases

/-!
# Which physical isometries can refine a reflection and shift stack?

Only a regrouping of the qubits into equal time slots is possible, up to
one phase gate per unmarked qubit and the same local encoding on every
slot. The refining tensor may have arbitrary bond and physical dimension.
The result concerns the isometry on the full physical space.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1, Eq. (13).
-/

@[expose] public section

open Matrix Finset MPTensor

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι]

local notation "Cfg" => (ι → Fin 4)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat
local notation "code" => layerEquiv ι 4

open LayerCycles

variable [DecidableEq ι] {t : ι → ℝ} {p : ℕ} [NeZero p]

local notation "Letter" => Fin (2 ^ Fintype.card ι)

variable (s : Schedule t p) {f : ℕ}

local notation "Fine" => Fin (2 ^ Fintype.card s.marks)
local notation "Phase" => AddChar ({i // i ∉ s.marks} → Fin 4) ℂ

omit [NeZero p] in
/-- The phases on the unmarked bits of a physical basis label. -/
noncomputable def letterPhase (ψ : Phase) (c : Letter) : ℂ :=
  ψ (fun j ↦ -((layerEquiv ι 2).symm c j.val).castSucc.castSucc)

omit [NeZero p] in
theorem letterPhase_pow_four (ψ : Phase) (c : Letter) : letterPhase s ψ c ^ 4 = 1 :=
  character_pow_four _ _

omit [NeZero p] [DecidableEq ι] in
private theorem local_displacement (u : ℝ) (a : Fin 2) (x y : Fin 4)
    (h : tensor u a x y ≠ 0) : x - y = -a.castSucc.castSucc := by
  fin_cases a
  · by_cases hxy : x = y
    · subst y
      simp [Fin.castSucc]
    · simp [tensor, hxy] at h
  · by_cases hxy : x + 1 = y
    · subst y
      simp [Fin.castSucc]
    · simp [tensor, hxy] at h

omit [NeZero p] in
theorem gaugeMatrix_stack (ψ : Phase) (c : Letter) :
    gaugeMatrix s.marks ψ * stack t c * (gaugeMatrix s.marks ψ)ᴴ =
      letterPhase s ψ c • stack t c := by
  ext i j
  obtain ⟨x, rfl⟩ := (code).surjective i
  obtain ⟨y, rfl⟩ := (code).surjective j
  rw [gaugeMatrix_conjugate_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : stack t c (code x) (code y) = 0
  · simp [h]
  simp only [stack, layerProduct, layerMatrix_apply, Equiv.symm_apply_apply] at h
  apply congrArg (· * _)
  apply congrArg ψ
  funext a
  exact local_displacement _ _ _ _ (prod_ne_zero_iff.mp h a.val (mem_univ _))

theorem block_gaugedTensor (ψ : Phase) (w : Fin p → Fine) :
    Kraus.block (gaugedTensor s ψ) p w =
      letterPhase s ψ (labels s.slots.symm 2 w) • stack t (labels s.slots.symm 2 w) := by
  have hne : List.ofFn w ≠ [] :=
    fun h ↦ NeZero.ne p (by simpa using congrArg List.length h)
  have h := evalWord_eq_coisometry_reconstruction_of_ne_nil (gaugeMatrix s.marks ψ)ᴴ
    (by rw [conjTranspose_conjTranspose, gaugeMatrix_unitary]) (A := gaugedTensor s ψ)
    (B := minimalTensor s) (fun i ↦ by rw [conjTranspose_conjTranspose]; rfl) (List.ofFn w) hne
  rw [conjTranspose_conjTranspose] at h
  change _ = gaugeMatrix s.marks ψ * Kraus.block (minimalTensor s) p w * _ at h
  rw [block_minimalTensor] at h
  exact h.trans (gaugeMatrix_stack s ψ _)

/-- Regroup the qubits into \(p\) slots after applying the character phase,
then use the same encoding \(V\) in every slot. -/
noncomputable def layerIsometry (ψ : Phase) (V : Matrix (Fin f) Fine ℂ) :
    Matrix (Fin p → Fin f) Letter ℂ :=
  (piKronecker fun _ : Fin p ↦ V).submatrix id (labels s.slots.symm 2).symm *
    diagonal (letterPhase s ψ)

theorem layerIsometry_apply (ψ : Phase) (V : Matrix (Fin f) Fine ℂ)
    (w : Fin p → Fin f) (c : Letter) :
    layerIsometry s ψ V w c =
      (∏ r, V (w r) ((labels s.slots.symm 2).symm c r)) * letterPhase s ψ c := by
  rw [layerIsometry, Matrix.mul_diagonal]
  rfl

theorem layerIsometry_isometry (ψ : Phase) {V : Matrix (Fin f) Fine ℂ} (hV : Vᴴ * V = 1) :
    (layerIsometry s ψ V)ᴴ * layerIsometry s ψ V = 1 := by
  let W := (piKronecker fun _ : Fin p ↦ V).submatrix id (labels s.slots.symm 2).symm
  have hW : Wᴴ * W = 1 := by
    unfold W
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      conjTranspose_piKronecker, piKronecker_mul]
    simp only [hV, piKronecker_one, submatrix_one_equiv]
  have h (c : Letter) : star (letterPhase s ψ c) * letterPhase s ψ c = 1 := by
    rw [mul_comm, letterPhase, ← character_sub, sub_self, AddChar.map_zero_eq_one]
  change (W * diagonal _)ᴴ * (W * diagonal _) = _
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul,
    diagonal_conjTranspose, diagonal_mul_diagonal]
  simp only [Pi.star_apply, h, diagonal_one]

/-- Blocking an encoded minimal tensor realizes exactly the regrouping. -/
theorem block_mixed_gaugedTensor (ψ : Phase) (V : Matrix (Fin f) Fine ℂ) :
    Kraus.block (fun a ↦ ∑ j, V a j • gaugedTensor s ψ j) p =
      fun w ↦ ∑ c, layerIsometry s ψ V w c • stack t c := by
  funext w
  rw [Kraus.block_apply, evalWord_sum_smul_ofFn]
  refine Fintype.sum_equiv (labels s.slots.symm 2) _ _ fun u ↦ ?_
  rw [layerIsometry_apply, Equiv.symm_apply_apply, mul_smul, ← block_gaugedTensor]
  rfl

/-- A virtual change of basis disappears from all positive-length fine
vectors, including lengths outside the blocking sequence. -/
theorem sameMPV₂Pos_mixed_gaugedTensor (ψ : Phase) (V : Matrix (Fin f) Fine ℂ) :
    SameMPV₂Pos (fun a ↦ ∑ j, V a j • gaugedTensor s ψ j)
      (fun a ↦ ∑ j, V a j • minimalTensor s j) := by
  refine sameMPV₂Pos_of_coisometry_reconstruction _ _ (gaugeMatrix s.marks ψ)ᴴ
    (by rw [conjTranspose_conjTranspose, gaugeMatrix_unitary]) fun a ↦ ?_
  simp only [gaugedTensor, conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **Classification of refinement pairs.** A fine tensor of any bond and
an isometry give the required blocked vectors exactly when the isometry
has the stated product form and the fine tensor gives the encoded cyclic
vectors at every positive length. -/
theorem refinement_pair_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) {D : ℕ}
    (A : MPSTensor f D) (W : Matrix (Fin p → Fin f) Letter ℂ) :
    Wᴴ * W = 1 ∧ SameMPV₂Pos (Kraus.block A p) (fun w ↦ ∑ j, W w j • stack t j) ↔
      ∃ (s : Schedule t p) (ψ : AddChar ({i // i ∉ s.marks} → Fin 4) ℂ)
        (V : Matrix (Fin f) (Fin (2 ^ Fintype.card s.marks)) ℂ),
        Vᴴ * V = 1 ∧ W = layerIsometry s ψ V ∧
          SameMPV₂Pos A (fun a ↦ ∑ j, V a j • minimalTensor s j) := by
  constructor
  · rintro ⟨hW, h⟩
    obtain ⟨_, R, hA, hR⟩ :=
      exact_refinement_of_isPeriodic (isPeriodic_stack ht) A (NeZero.pos p) hW h
    have hE : Kraus.mapLM R ^ p = Kraus.mapLM (stack t) := by
      rw [← Kraus.transferMap_block, hR, transferMap_kraus_isometry _ _ hW]
    obtain ⟨s, ψ, V, hV, rfl⟩ := exists_gaugedTensor ht hE
    rw [block_mixed_gaugedTensor] at hR
    refine ⟨s, ψ, V, hV, ?_, hA.trans (sameMPV₂Pos_mixed_gaugedTensor s ψ V)⟩
    ext w c
    exact (linearIndependent_stack ht).eq_coords_of_eq (congrFun hR w).symm c
  · rintro ⟨s, ψ, V, hV, rfl, hA⟩
    refine ⟨layerIsometry_isometry s ψ hV, ?_⟩
    rw [← block_mixed_gaugedTensor]
    exact sameMPV₂Pos_block _ _ (hA.trans (sameMPV₂Pos_mixed_gaugedTensor s ψ V).symm)
      p (NeZero.pos p)

/-- **All physical refinement isometries.** The number of fine letters and
the bond dimension of a putative refining tensor are unrestricted. -/
theorem isRefinementIsometry_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1)
    (W : Matrix (Fin p → Fin f) Letter ℂ) :
    IsRefinementIsometry (stack t) W ↔
      ∃ (s : Schedule t p) (ψ : AddChar ({i // i ∉ s.marks} → Fin 4) ℂ)
        (V : Matrix (Fin f) (Fin (2 ^ Fintype.card s.marks)) ℂ),
        Vᴴ * V = 1 ∧ W = layerIsometry s ψ V := by
  constructor
  · rintro ⟨hW, _, A, hA⟩
    obtain ⟨s, ψ, V, hV, he, _⟩ := (refinement_pair_iff ht A W).mp
      ⟨hW, (refinement_coeff_iff _ _ _).mp hA⟩
    exact ⟨s, ψ, V, hV, he⟩
  · rintro ⟨s, ψ, V, hV, rfl⟩
    exact (isRefinementIsometry_iff_block_eq (isPeriodic_stack ht) (NeZero.pos p) _).mpr
      ⟨layerIsometry_isometry s ψ hV, _, block_mixed_gaugedTensor s ψ V⟩

omit [NeZero p] [DecidableEq ι] in
/-- Both obstructions are sharp. An arbitrary fine alphabet works exactly
when each parameter group splits into cycles and the alphabet fits one
qubit per cycle. -/
theorem exists_refinementIsometry_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) (f : ℕ) :
    (∃ W : Matrix (Fin p → Fin f) Letter ℂ, IsRefinementIsometry (stack t) W) ↔
      (∀ u, p ∣ Nat.card {i // t i = u}) ∧ 2 ^ (Fintype.card ι / p) ≤ f := by
  rw [exists_refinementIsometry_iff_exists_cp_root (isPeriodic_stack ht) hp]
  constructor
  · rintro ⟨_, F, hF, he, hr⟩
    rw [choiRank_root ht hp hF he] at hr
    exact ⟨dvd_multiplicity_of_positive_root ht hp hF.isPositiveMap he, hr⟩
  · rintro ⟨hd, hf⟩
    obtain ⟨F, hF, he⟩ := (isPDivisibleChannel_iff ht hp).mpr hd
    have hr := choiRank_root ht hp hF.cp he.symm
    refine ⟨?_, F, hF.cp, he.symm, hr.le.trans hf⟩
    classical
    have hg : LayerCut.HasProductGrid ι (F ^ p) := he ▸ hasProductGrid_stack ht
    rw [← hg.choiRank_pow hF.cp, hr]
    exact Nat.pow_le_pow_left hf p

/-- **A single fine family up to an on-site isometry.** Fix any one
admissible schedule. All refinements, including those with a different
schedule, are obtained from its minimal fine vectors by applying a
fixed isometry at every fine site and at every positive length. -/
theorem fine_family_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) {D : ℕ} (A : MPSTensor f D) :
    (∃ W : Matrix (Fin p → Fin f) Letter ℂ,
      Wᴴ * W = 1 ∧ SameMPV₂Pos (Kraus.block A p) (rotatePhysical W (stack t))) ↔
    ∃ V : Matrix (Fin f) Fine ℂ, Vᴴ * V = 1 ∧
      SameMPV₂Pos A (rotatePhysical V (minimalTensor s)) := by
  constructor
  · rintro ⟨W, h⟩
    obtain ⟨s', _, V, hV, _, hA⟩ := (refinement_pair_iff ht A W).mp h
    obtain ⟨g, hg⟩ := s.exists_matching s'
    obtain ⟨e, he⟩ := sameMPV₂Pos_root_of_equiv s.slots.symm (fun a ↦ tensor (t a.val))
      s'.slots.symm (fun a ↦ tensor (t a.val)) g (fun a ↦ congrArg tensor (hg a))
    refine ⟨V.submatrix id e, ?_, hA.trans ?_⟩
    · rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
        hV, submatrix_one_equiv]
    intro N hN w
    change mpv (rotatePhysical V (minimalTensor s')) w = _
    rw [mpv_rotatePhysical, mpv_rotatePhysical]
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin N)) e) _ _ fun u ↦ ?_
    have hu : mpv (minimalTensor s) u = mpv (minimalTensor s') (fun n ↦ e (u n)) :=
      (he N hN u).trans (mpv_reindexPhysical e _ _)
    rw [hu]
    rfl
  · rintro ⟨V, hV, hA⟩
    exact ⟨_, (refinement_pair_iff ht A _).mpr ⟨s, 1, V, hV, rfl, hA⟩⟩

end MPSTensor.ReflectionShift
