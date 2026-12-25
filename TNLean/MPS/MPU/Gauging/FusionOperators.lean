/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Representation.GroupIndex
public import TNLean.MPS.MPU.Representation.StringEnd
public import TNLean.MPS.MPU.Simple.StaircaseUnitarity
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.Associator
import TNLean.MPS.FundamentalTheorem.OperatorGroup.AssociatorToolkit
import TNLean.MPS.MPU.DomainWall.DetectorCentralWindow
import TNLean.MPS.Tensor.Reduction.ReductionUniqueness
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.Tensor.Reduction.ReductionResidual

/-!
# Fusion operators of a matrix product unitary representation

Let `U_g` be a representation of a group by matrix product unitaries, with fusion tensors
`W_{g,h}` and anomaly three-cocycle `ω`. Two ends of truncated strings `U_g` and `U_h` on
neighbouring sites are fused by the operator `λ^R_{g,h}` of arXiv:2502.20257, `eq:lambda_R`.
This file proves the two facts on which the Gauss laws of that paper rest.

*Associativity* (Appendix `app:associativity`, lines 6040--6962). Three neighbouring ends can be
fused in two ways, and the two resulting operators on three sites differ exactly by `ω`
(`FusionData.fusion_assoc`): the closing fusion tensors of the two ways differ by `ω` behind a long
word of tensors, and behind the end of a string no long word is needed.

*Gauge* (Proposition `prop:unitarity_and_gauges`, lines 3248--3330). For a finite group, the scalar
freedom of the fusion tensors can be used to make every `λ^R_{g,h}` unitary with `λ^R_{e,g} = 1` and
`λ^R_{g,e} = w_R^g` (`IsRepresentation.exists_fusion_gauge`).
-/

@[expose] public section

open scoped Matrix
open Matrix MPTensor

namespace MPOTensor.GroupFamily

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Type} [Group G] {F : GroupFamily G α}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace FusionData

variable (fd : FusionData F) (E : ∀ g, StringEnd (F.tensor g) ι)

/-- The fusion operator `λ^R_{g,h}` of arXiv:2502.20257, `eq:lambda_R`. Its input is the pair of
ends; its output is the first site and the end of the fused string. -/
noncomputable def fusion (g h : G) : Matrix (α × ι) (ι × ι) ℂ :=
  StringEnd.fuse (E g) (E h) (E (g * h)) (fd.W g h)

theorem fusion_rescale (β : ScalarCocycle G) (g h : G) :
    (fd.rescale β).fusion E g h = (β (g, h) : ℂ) • fd.fusion E g h :=
  StringEnd.fuse_smul _ _ _ _

omit [DecidableEq α] [Fintype ι] [DecidableEq ι] in
/-- The right boundaries of the two fusion trees differ by `ω` behind long words.
Source: arXiv:2502.20257, display preceding `eq:3-cocycle`, `main.tex` lines 1506--1535. -/
theorem exists_evalWord_mul_rightW (hF : F.IsNormalRepresentation) (g h k : G) :
    ∃ n, ∀ w : List (α × α), w.length = n →
      Kraus.evalWord (F.tripleTensor g h k) w * fd.rightW g h k =
        (fd.omega (g, h, k) : ℂ) • (Kraus.evalWord (F.tripleTensor g h k) w * fd.leftW g h k) := by
  have hS := hF.sameMPV₂Pos_tripleTensor g h k
  obtain ⟨z, hz, hw⟩ := (fd.isReduction_left g h k).exists_boundary_dressed_proportional
    (fd.isReduction_right g h k) (hF.isNormal _)
    ((fd.isReduction_left g h k).bondDim_isReductionResidualNilpotencyBound hS)
    ((fd.isReduction_right g h k).bondDim_isReductionResidualNilpotencyBound hS)
  have hzω : z = fd.omega (g, h, k) :=
    eq_omega_of_isAssociator hF ⟨2 * (F.bondDim g * F.bondDim h * F.bondDim k) + 1,
      fun w hlen ↦ (hw w hlen).1⟩
  refine ⟨2 * (F.bondDim g * F.bondDim h * F.bondDim k) + 1, fun w hlen ↦ ?_⟩
  rw [(hw w hlen.ge).2, smul_smul, ← hzω, mul_inv_cancel₀ hz, one_smul]

/-- **The fusion operators associate up to the anomaly.** Fusing the ends of `U_g`, `U_h`, `U_k`
as `g(hk)`, which requires moving the first end by one site, gives `ω(g,h,k)` times the result of
fusing them as `(gh)k`. Source: arXiv:2502.20257, `eq:assoc` (lines 3607--3646) and Appendix
`app:associativity` (lines 6040--6962). -/
theorem fusion_assoc (hF : F.IsNormalRepresentation) (g h k : G) (a b c t : ι) (l m : α) :
    ∑ j, ∑ p : ι × ι, (E g).move (l, p.1) (a, j) * fd.fusion E h k (j, p.2) (b, c) *
        fd.fusion E g (h * k) (m, t) p =
      fd.omega (g, h, k) *
        ∑ s, fd.fusion E g h (l, s) (a, b) * fd.fusion E (g * h) k (m, t) (s, c) := by
  let y : (ι × α × ι) → α → Fin (F.bondDim g * F.bondDim h) → ℂ :=
    (E h).stack (F.tensor g) (E g).vec
  let x : α → Fin (F.bondDim g * F.bondDim h * F.bondDim k) → ℂ :=
    (E k).stack (mulTensor (F.tensor g) (F.tensor h)) y ((a, l, b), m, c)
  have hy : IsReachable (F.tripleTensor g h k)
      ((E k).stack (mulTensor (F.tensor g) (F.tensor h)) y) :=
    (E k).isReachable_stack ((E h).isReachable_stack (E g).isReachable)
  have hLR : ∀ i, x i ᵥ* fd.rightW g h k =
      (fd.omega (g, h, k) : ℂ) • (x i ᵥ* fd.leftW g h k) := fun i ↦ by
    obtain ⟨n, hn⟩ := fd.exists_evalWord_mul_rightW hF g h k
    rw [← sub_eq_zero, ← Matrix.vecMul_smul, ← Matrix.vecMul_sub]
    refine hy.vecMul_eq_zero (n := n) _ (fun w hw ↦ ?_) _ i
    rw [Matrix.mul_sub, Matrix.mul_smul, hn w hw, sub_self]
  have hL : ∀ i, x i ᵥ* fd.leftW g h k = ∑ t, (∑ s, fd.fusion E g h (l, s) (a, b) *
      fd.fusion E (g * h) k (m, t) (s, c)) • (E (g * h * k)).vec t i := fun i ↦ by
    rw [leftW, ← Matrix.vecMul_vecMul, StringEnd.stack_stack_vecMul_kronId (E g) (E h) (E k)
      (E (g * h)) (fd.isReduction g h) (hF.sameMPV₂Pos_mulTensor g h), Matrix.sum_vecMul]
    simp only [Matrix.smul_vecMul, StringEnd.fuse_spec (E (g * h)) (E k) (E (g * h * k))
      (fd.isReduction (g * h) k) (hF.sameMPV₂Pos_mulTensor (g * h) k), Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_comm
  have hcast : ∀ {u v : G} (e : u = v) (W : Matrix (Fin (F.bondDim g * F.bondDim (h * k)))
      (Fin (F.bondDim u)) ℂ), StringEnd.fuse (E g) (E (h * k)) (E v) (W * F.castMat e.symm) =
        StringEnd.fuse (E g) (E (h * k)) (E u) W := by
    rintro u _ rfl W
    simp
  have hcast' := hcast (mul_assoc g h k).symm (fd.W g (h * k))
  have hR : ∀ i, x i ᵥ* fd.rightW g h k = ∑ t, (∑ j, ∑ p : ι × ι, (E g).move (l, p.1) (a, j) *
      fd.fusion E h k (j, p.2) (b, c) * fd.fusion E g (h * k) (m, t) p) •
        (E (g * h * k)).vec t i := fun i ↦ by
    have hr := isReduction_castMat (fd.isReduction g (h * k)) (mul_assoc g h k).symm
    have hS : SameMPV₂Pos (mulTensor (F.tensor g) (F.tensor (h * k))) (F.tensor (g * h * k)) :=
      mul_assoc g h k ▸ hF.sameMPV₂Pos_mulTensor g (h * k)
    rw [rightW, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, StringEnd.stack_stack_vecMul_idKron (E g) (E h) (E k)
      (E (h * k)) (fd.isReduction h k) (hF.sameMPV₂Pos_mulTensor h k)]
    simp only [Matrix.sum_vecMul, Matrix.smul_vecMul, StringEnd.fuse_spec (E g) (E (h * k))
      (E (g * h * k)) hr hS, hcast', Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [(E (g * h * k)).coeff_eq (fun i ↦ (hR i)) t]
  simp_rw [hLR, dotProduct_smul]
  rw [← Finset.smul_sum, smul_eq_mul]
  rw [← (E (g * h * k)).coeff_eq (fun i ↦ (hL i)) t]

end FusionData

/-! ### Gauge -/

omit [Fintype ι] [DecidableEq ι] in
/-- The scalar of a single fusion tensor, normalized at the unit of the group. -/
private theorem exists_scalar (hF : F.IsRepresentation) (fd : FusionData F)
    (E : ∀ g, StringEnd (F.tensor g) α) (hD : F.bondDim 1 = 1)
    (hone : ∀ i j, F.tensor 1 (i, j) = if i = j then 1 else 0)
    (hE : E 1 = StringEnd.identity (F.tensor 1) hD hone) (g h : G) :
    ∃ z : ℂˣ, ((z : ℂ) • fd.fusion E g h) * ((z : ℂ) • fd.fusion E g h)ᴴ = 1 ∧
      (h = 1 → (z : ℂ) • fd.fusion E g h = (E g).move) ∧
      (g = 1 → (z : ℂ) • fd.fusion E g h = 1) := by
  have hN := hF.isNormalRepresentation
  have hright : ∀ g k, k = g → ∀ (V W), IsReduction (mulTensor (F.tensor g) (F.tensor 1))
      (F.tensor k) V W → ∃ z : ℂˣ,
        (z : ℂ) • StringEnd.fuse (E g) (E 1) (E k) W = (E g).move := by
    rintro _ g rfl V W h
    have hS : SameMPV₂Pos (mulTensor (F.tensor g) (F.tensor 1)) (F.tensor g) :=
      sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by rw [mpo_mulTensor, hF.operator_one N hN, mul_one]
    obtain ⟨z, hz, hW⟩ := StringEnd.exists_fuse_eq_smul_fuse (E g) (E 1) (E g) (hN.isNormal g) h hS
      (StringEnd.isReduction_unitRight hD hone)
    refine ⟨(Units.mk0 z hz)⁻¹, ?_⟩
    rw [hW, hE, StringEnd.fuse_identity_right]
    simp [smul_smul, hz]
  have hleft : ∀ g k, k = g → ∀ (V W), IsReduction (mulTensor (F.tensor 1) (F.tensor g))
      (F.tensor k) V W → ∃ z : ℂˣ,
        (z : ℂ) • StringEnd.fuse (E 1) (E g) (E k) W = 1 := by
    rintro _ g rfl V W h
    have hS : SameMPV₂Pos (mulTensor (F.tensor 1) (F.tensor g)) (F.tensor g) :=
      sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by rw [mpo_mulTensor, hF.operator_one N hN, one_mul]
    obtain ⟨z, hz, hW⟩ := StringEnd.exists_fuse_eq_smul_fuse (E 1) (E g) (E g) (hN.isNormal g) h hS
      (StringEnd.isReduction_unitLeft hD hone)
    refine ⟨(Units.mk0 z hz)⁻¹, ?_⟩
    rw [hW, hE, StringEnd.fuse_identity_left]
    simp [smul_smul, hz]
  by_cases h1 : h = 1
  · subst h1
    obtain ⟨z, hz⟩ := hright g (g * 1) (mul_one g) _ _ (fd.isReduction g 1)
    refine ⟨z, ?_, fun _ ↦ hz, ?_⟩
    · rw [FusionData.fusion, hz, (E g).move_mul_conjTranspose]
    · rintro rfl
      rw [FusionData.fusion, hz, hE, StringEnd.move_identity]
  · by_cases hg : g = 1
    · subst hg
      obtain ⟨z, hz⟩ := hleft h (1 * h) (one_mul h) _ _ (fd.isReduction 1 h)
      exact ⟨z, by rw [FusionData.fusion, hz]; simp, fun h' ↦ absurd h' h1, fun _ ↦ hz⟩
    · obtain ⟨z, hz, hu⟩ := StringEnd.exists_smul_fuse_mul_conjTranspose_eq_one (E g) (E h)
        (E (g * h)) (F.bondDim_pos _) (hF.isInjective _) (fd.isReduction g h)
        (hN.sameMPV₂Pos_mulTensor g h)
      exact ⟨Units.mk0 z hz, hu, fun h' ↦ absurd h' h1, fun h' ↦ absurd h' hg⟩

/-- **The gauge of the fusion tensors.** The scalar freedom of the fusion tensors makes all fusion
operators unitary, with `λ^R_{e,g} = 1` and `λ^R_{g,e} = w_R^g`.
Source: arXiv:2502.20257, Proposition `prop:unitarity_and_gauges`, lines 3248--3330. -/
theorem IsRepresentation.exists_fusion_gauge (hF : F.IsRepresentation) (fd : FusionData F)
    (E : ∀ g, StringEnd (F.tensor g) α) (hD : F.bondDim 1 = 1)
    (hone : ∀ i j, F.tensor 1 (i, j) = if i = j then 1 else 0)
    (hE : E 1 = StringEnd.identity (F.tensor 1) hD hone) :
    ∃ β : ScalarCocycle G,
      (∀ g h, (fd.rescale β).fusion E g h ∈ Matrix.unitaryGroup (α × α) ℂ) ∧
      (∀ g, (fd.rescale β).fusion E g 1 = (E g).move) ∧
      ∀ g, (fd.rescale β).fusion E 1 g = 1 := by
  choose z hz using exists_scalar hF fd E hD hone hE
  refine ⟨fun p ↦ z p.1 p.2, fun g h ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩ <;>
    rw [FusionData.fusion_rescale]
  · exact Matrix.mem_unitaryGroup_iff.2 (hz g h).1
  · exact (hz g 1).2.1 rfl
  · exact (hz 1 g).2.2 rfl

/-- **Ends of the strings of a representation.** For a representation of a finite group by simple
injective matrix product unitaries in canonical form II, the source factor `X₁` of every `U_g` is
an end whose input space is the space of one site; for the unit it is the end of the identity
string. Source: arXiv:2502.20257, lines 1531--1547 and 1933--1937. -/
theorem IsRepresentation.exists_stringEnds [Finite G] {d : ℕ} {F : GroupFamily G (Fin d)}
    (hF : F.IsRepresentation) (hU : ∀ g, IsMPUCanonicalFormII (F.tensor g)) :
    ∃ (hD : F.bondDim 1 = 1) (hone : ∀ i j, F.tensor 1 (i, j) = if i = j then 1 else 0)
      (E : ∀ g, StringEnd (F.tensor g) (Fin d)), E 1 = StringEnd.identity (F.tensor 1) hD hone ∧
        ∀ g, g ≠ 1 → E g = (StringEnd.ofSourceFactors
          (sourceFactors (F.tensor g) (hU g).ρ (hU g).ρ_posDef)
          ((hU g).sourceWL_sourceWR_isUnitaryBetween (hF.isSimple g)).2).reindex
            (finCongr (hF.sourceRanks_eq_physDim F g).1.symm) := by
  classical
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr (hU 1).nonempty_phys
  have hD := hF.isNormalRepresentation.bondDim_one_eq_one hd hF.operator_one
  have hone := hF.isNormalRepresentation.tensor_one_apply_eq_ite hd hF.operator_one
  exact ⟨hD, hone, Function.update _ 1 (StringEnd.identity (F.tensor 1) hD hone),
    Function.update_self .., fun g hg ↦ Function.update_of_ne hg ..⟩

end MPOTensor.GroupFamily
