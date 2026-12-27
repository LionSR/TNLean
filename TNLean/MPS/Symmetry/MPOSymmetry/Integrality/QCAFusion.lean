/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.RegularTensor
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.NormBound

/-!
# Matrix product operator symmetries mixing with quantum cellular automata

The operators `O_a` of a noninvertible symmetry on a tensor-product Hilbert space may close only up
to quantum cellular automata, that is, matrix product unitaries:

`O_a O_b = ∑_c ∑_{j < N_{ab}^c} U_{ab}^c(j) O_c` and `O_a† = V_a O_{a*}`.

The tensors `O_a` are then regular. Let `ρ_a` and `λ_a` be the rank densities of `O_a` and of
`O_a†`. The rank density is additive and multiplicative, and the ratio `ρ / λ` is homogeneous over
the fusion channels, so `√(ρ_a λ_a)` is a positive character of the fusion ring:

`d_a = √(ρ_a λ_a)`.

## Main definitions

* `MPOTensor.IsMPOFusionUpToQCA`.

## Main results

* `MPOTensor.IsMPOFusionUpToQCA.isRegular`.
* `MPOTensor.IsMPOFusionUpToQCA.index_mul`: the index is multiplicative over all channels.
* `MPOTensor.IsMPOFusionUpToQCA.sq_perronFrobeniusDim_eq`: `d_a² = ρ_a λ_a`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology

open scoped Matrix

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A matrix product operator symmetry with fusion up to quantum cellular automata.** The
operators `O_a` of finitely many admissible tensors satisfy
`O_a O_b = ∑_c ∑_{j < N_{ab}^c} U_{ab}^c(j) O_c` and `O_a† = V_a O_{a*}` at every positive length,
where `N` is a fusion ring with unit `e`, `O_e = 1`, and the `U_{ab}^c(j)` and `V_a` are matrix
product unitaries. -/
structure IsMPOFusionUpToQCA {d : ℕ} {χ : ι → ℕ} (O : ∀ a, MPOTensor d (χ a))
    (N : ι → ι → ι → ℕ) (e : ι) (dual : ι → ι) {χU : ∀ a b c, Fin (N a b c) → ℕ}
    (U : ∀ a b c j, MPOTensor d (χU a b c j)) {χV : ι → ℕ} (V : ∀ a, MPOTensor d (χV a)) :
    Prop where
  /-- the multiplicities form a fusion ring -/
  isFusionRing : IsFusionRing N e dual
  /-- every tensor is admissible -/
  isAdmissible : ∀ a, (O a).IsAdmissible
  /-- the automata of the fusion channels -/
  isMPUPos_channel : ∀ a b c j, IsMPUPos (U a b c j)
  /-- the automata of the adjoints -/
  isMPUPos_adjoint : ∀ a, IsMPUPos (V a)
  /-- `O_e = 1` -/
  mpo_unit : ∀ L, 0 < L → mpo (O e) L = 1
  /-- fusion up to quantum cellular automata -/
  mpo_mul_mpo : ∀ a b L, 0 < L → mpo (O a) L * mpo (O b) L =
    ∑ c, ∑ j, mpo (U a b c j) L * mpo (O c) L
  /-- adjoints up to quantum cellular automata -/
  conjTranspose_mpo : ∀ a L, 0 < L → (mpo (O a) L)ᴴ = mpo (V a) L * mpo (O (dual a)) L

/-- A product of two matrix product unitaries has nonvanishing density. -/
theorem not_hasVanishingDensity_of_mpo_eq_mul {d D D₁ D₂ : ℕ} [NeZero d]
    {C : MPOTensor d D} {U : MPOTensor d D₁} {V : MPOTensor d D₂} (hU : IsMPUPos U)
    (hV : IsMPUPos V) (h : ∀ L, 0 < L → mpo C L = mpo U L * mpo V L) :
    ¬ HasVanishingDensity C := fun h0 => by
  have h1 : HasVanishingDensity (idTensor d) := h0.of_mpo_eq_mul_mul hU hV fun L hL => by
    rw [mpo_idTensor, Matrix.mul_one, h L hL]
  refine zero_ne_one (tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun L => ?_))
  have hd : (d : ℝ) ^ L ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne d)
  rw [mpo_idTensor]
  simp [Matrix.one_apply, apply_ite, hd]

namespace IsMPOFusionUpToQCA

variable {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)} {N : ι → ι → ι → ℕ} {e : ι}
  {dual : ι → ι} {χU : ∀ a b c, Fin (N a b c) → ℕ} {U : ∀ a b c j, MPOTensor d (χU a b c j)}
  {χV : ι → ℕ} {V : ∀ a, MPOTensor d (χV a)}

/-- The automaton of the adjoint may also be placed on the right: `O_a† = O_{a*} V_{a*}`. -/
theorem conjTranspose_mpo' (h : IsMPOFusionUpToQCA O N e dual U V) (a : ι) {L : ℕ} (hL : 0 < L) :
    (mpo (O a) L)ᴴ = mpo (O (dual a)) L * mpo (V (dual a)) L := by
  have h1 := h.conjTranspose_mpo (dual a) L hL
  rw [h.isFusionRing.dual_dual] at h1
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul] at h2
  rw [h2, Matrix.mul_assoc, (h.isMPUPos_adjoint _).conjTranspose_mul_self hL, Matrix.mul_one]

open scoped Matrix.Norms.L2Operator in
/-- The norm of `O_a` is at most `d_a`. -/
theorem norm_mpo_le (h : IsMPOFusionUpToQCA O N e dual U V) (a : ι) {L : ℕ} (hL : 0 < L) :
    ‖mpo (O a) L‖ ≤ perronFrobeniusDim N a := by
  refine h.isFusionRing.le_perronFrobeniusDim_of_sq_le (t := fun a => ‖mpo (O a) L‖)
    (fun _ => norm_nonneg _) (fun a => ?_) a
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, h.conjTranspose_mpo a L hL, Matrix.mul_assoc,
    CStarRing.norm_mem_unitary_mul _ (h.isMPUPos_adjoint a L hL), h.mpo_mul_mpo _ _ L hL]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans ?_)
  simp only [CStarRing.norm_mem_unitary_mul _ (h.isMPUPos_channel _ _ _ _ L hL)]
  simp

variable [NeZero d]

theorem not_hasVanishingDensity (h : IsMPOFusionUpToQCA O N e dual U V) (a : ι) :
    ¬ HasVanishingDensity (O a) := by
  classical
  let s₀ : Fin (N a (dual a) e) := ⟨0, by rw [h.isFusionRing.apply_unit]; simp⟩
  choose D' C hC hCA using fun s : (c : ι) × Fin (N a (dual a) c) =>
    exists_isAdmissible_mpo_eq_mul_mul (h.isAdmissible s.1) (h.isMPUPos_channel a (dual a) s.1 s.2)
      (h.isMPUPos_adjoint (dual a))
  obtain ⟨c, hc⟩ := exists_opNorm_openOp_le (h.isAdmissible a) fun L hL => h.norm_mpo_le a hL
  obtain ⟨P⟩ := (nonempty_multiBlockCompression_iff (S := Finset.univ)
    (B := mulTensor (O a) (physicalAdjointTensor (O a))) fun s _ => hC s).2 fun w hw => by
      have hL := List.length_pos_iff.2 hw
      simp only [trace_evalWord_eq_mpo, mpo_mulTensor,
        mpo_physicalAdjointTensor_eq_conjTranspose, h.conjTranspose_mpo' a hL,
        ← Matrix.mul_assoc, h.mpo_mul_mpo _ _ _ hL, hCA _ _ hL, Finset.sum_mul, Matrix.sum_apply,
        Fintype.sum_sigma]
  refine not_hasVanishingDensity_of_mulTensor (h.isAdmissible a) hc P ⟨⟨e, s₀⟩, by simp⟩ ?_
  refine not_hasVanishingDensity_of_mpo_eq_mul (h.isMPUPos_channel a (dual a) e s₀)
    (h.isMPUPos_adjoint (dual a)) fun L hL => ?_
  rw [hCA _ _ hL, h.mpo_unit L hL, Matrix.mul_one]

/-- **The tensors of the symmetry are regular.** -/
theorem isRegular (h : IsMPOFusionUpToQCA O N e dual U V) (a : ι) : IsRegular (O a) where
  isAdmissible := h.isAdmissible a
  exists_norm_le := ⟨_, fun _ hL => h.norm_mpo_le a hL⟩
  not_hasVanishingDensity := h.not_hasVanishingDensity a
  left := .of_sum (κ := (c : ι) × Fin (N a (dual a) c)) (fun s => h.isAdmissible s.1)
    (fun s => h.not_hasVanishingDensity s.1) (fun s => h.isMPUPos_channel _ _ _ s.2)
    (fun _ => h.isMPUPos_adjoint (dual a)) fun L hL => by
      rw [h.conjTranspose_mpo' a hL, ← Matrix.mul_assoc, h.mpo_mul_mpo _ _ L hL,
        Fintype.sum_sigma]
      simp only [Finset.sum_mul]
  right := by
    have h1 : HasRegularBlocks fun L => mpo (O (dual a)) L * mpo (O a) L :=
      .of_sum (κ := (c : ι) × Fin (N (dual a) a c)) (fun s => h.isAdmissible s.1)
        (fun s => h.not_hasVanishingDensity s.1) (fun s => h.isMPUPos_channel _ _ _ s.2)
        (V := fun _ => idTensor d) (fun _ L _ => by rw [mpo_idTensor]; exact one_mem _)
        fun L hL => by
          simp only [h.mpo_mul_mpo _ _ L hL, Fintype.sum_sigma, mpo_idTensor, Matrix.mul_one]
    obtain ⟨r, D', C, hC, hd, hsum⟩ := h1.mul_mul (h.isMPUPos_adjoint a) (V := idTensor d)
      fun L _ => by rw [mpo_idTensor]; exact one_mem _
    refine ⟨r, D', C, hC, hd, fun L hL => ?_⟩
    rw [← hsum L hL]
    beta_reduce
    rw [h.conjTranspose_mpo a L hL, mpo_idTensor, Matrix.mul_one, Matrix.mul_assoc]

omit [NeZero d] in
/-- **Automata on the right.** If instead `O_a O_b = ∑_c ∑_j O_c U_{ab}^c(j)`, then the operators
`O_{a*}†` have the same fusion ring, with the automata on the left. -/
theorem of_mul_right (hN : IsFusionRing N e dual) (hA : ∀ a, (O a).IsAdmissible)
    (hU : ∀ a b c j, IsMPUPos (U a b c j)) (hV : ∀ a, IsMPUPos (V a))
    (hunit : ∀ L, 0 < L → mpo (O e) L = 1)
    (hmul : ∀ a b L, 0 < L → mpo (O a) L * mpo (O b) L =
      ∑ c, ∑ j, mpo (O c) L * mpo (U a b c j) L)
    (hadj : ∀ a L, 0 < L → (mpo (O a) L)ᴴ = mpo (V a) L * mpo (O (dual a)) L) :
    IsMPOFusionUpToQCA (fun a => physicalAdjointTensor (O (dual a))) N e dual
      (fun a b c j => physicalAdjointTensor
        (U (dual b) (dual a) (dual c) (Fin.cast (hN.dual_anti a b c).symm j)))
      fun a => physicalAdjointTensor (V a) where
  isFusionRing := hN
  isAdmissible a := (hA _).physicalAdjointTensor
  isMPUPos_channel a b c j := (hU _ _ _ _).physicalAdjointTensor
  isMPUPos_adjoint a := (hV a).physicalAdjointTensor
  mpo_unit L hL := by
    rw [mpo_physicalAdjointTensor_eq_conjTranspose, hN.dual_unit, hunit L hL,
      Matrix.conjTranspose_one]
  mpo_mul_mpo a b L hL := by
    simp only [mpo_physicalAdjointTensor_eq_conjTranspose]
    rw [← Matrix.conjTranspose_mul, hmul _ _ L hL, Matrix.conjTranspose_sum]
    refine (Function.Bijective.sum_comp (Function.Involutive.bijective hN.dual_dual) _).symm.trans
      (Finset.sum_congr rfl fun c _ => ?_)
    rw [Matrix.conjTranspose_sum]
    refine ((finCongr (hN.dual_anti a b c).symm).sum_comp _).symm.trans
      (Finset.sum_congr rfl fun j _ => Matrix.conjTranspose_mul _ _)
  conjTranspose_mpo a L hL := by
    simp only [mpo_physicalAdjointTensor_eq_conjTranspose]
    rw [Matrix.conjTranspose_conjTranspose, hN.dual_dual, hadj a L hL, ← Matrix.mul_assoc,
      (hV a).conjTranspose_mul_self hL, Matrix.one_mul]

/-! ### The index of the symmetry operators -/

/-- Each corrected channel has a regular representative with exactly the
same periodic operators at all positive lengths. -/
theorem exists_regular_channels (h : IsMPOFusionUpToQCA O N e dual U V) (a b : ι) :
    ∃ (δ : ((c : ι) × Fin (N a b c)) → ℕ) (C : ∀ s, MPOTensor d (δ s)),
      (∀ s, IsRegular (C s)) ∧
      ∀ s L, 0 < L → mpo (C s) L = mpo (U a b s.1 s.2) L * mpo (O s.1) L := by
  choose D' C hC hCA using fun s : (c : ι) × Fin (N a b c) =>
    (h.isRegular s.1).exists_mpo_eq_mul_mul (h.isMPUPos_channel a b s.1 s.2) (V := idTensor d)
      fun L _ => by rw [mpo_idTensor]; exact one_mem _
  simp only [mpo_idTensor, Matrix.mul_one] at hCA
  exact ⟨D', C, hC, hCA⟩

/-- **The index is multiplicative over all channels.** For the rank densities `ρ` of the operators
and `λ` of their adjoints, `ρ(U) ρ_c λ_a λ_b = λ(U) λ_c ρ_a ρ_b` for every channel `U O_c` of
`O_a O_b`. -/
theorem index_mul (h : IsMPOFusionUpToQCA O N e dual U V) {a b c : ι} (j : Fin (N a b c)) :
    rankDensity (U a b c j) * rankDensity (O c) *
        (rankDensity (physicalAdjointTensor (O a)) * rankDensity (physicalAdjointTensor (O b))) =
      rankDensity (physicalAdjointTensor (U a b c j)) * rankDensity (physicalAdjointTensor (O c)) *
        (rankDensity (O a) * rankDensity (O b)) := by
  classical
  obtain ⟨D', C, hC, hCA⟩ := h.exists_regular_channels a b
  obtain ⟨P⟩ := (nonempty_multiBlockCompression_iff (S := Finset.univ)
    (B := mulTensor (O a) (O b)) fun s _ => (hC s).isAdmissible).2 fun w hw => by
      have hL := List.length_pos_iff.2 hw
      simp only [trace_evalWord_eq_mpo, mpo_mulTensor, h.mpo_mul_mpo _ _ _ hL, hCA _ _ hL,
        Matrix.sum_apply, Fintype.sum_sigma]
  let s : (c : ι) × Fin (N a b c) := ⟨c, j⟩
  have key := (h.isRegular a).rankDensity_mul_eq (h.isRegular b) (hC s)
    (P.left_mul_evalWord_mul_right ⟨s, Finset.mem_univ s⟩)
  have h1 : rankDensity (C s) = rankDensity (U a b c j) * rankDensity (O c) := by
    rw [← rankDensity_mulTensor]
    exact rankDensity_eq_of_forall_mpo_eq fun L hL => by rw [hCA _ _ hL, mpo_mulTensor]
  have h2 : rankDensity (physicalAdjointTensor (C s)) =
      rankDensity (physicalAdjointTensor (U a b c j)) *
        rankDensity (physicalAdjointTensor (O c)) := by
    rw [mul_comm, ← rankDensity_mulTensor]
    exact rankDensity_eq_of_forall_mpo_eq fun L hL => by
      simp only [mpo_mulTensor, mpo_physicalAdjointTensor_eq_conjTranspose, hCA _ _ hL,
        Matrix.conjTranspose_mul, s]
  rwa [h1, h2] at key

/-- The rank densities are additive over the channels: `ρ_a ρ_b = ∑_c ∑_j ρ(U_j) ρ_c`. -/
theorem rankDensity_mul (h : IsMPOFusionUpToQCA O N e dual U V) (a b : ι) :
    rankDensity (O a) * rankDensity (O b) =
      ∑ c, ∑ j, rankDensity (U a b c j) * rankDensity (O c) := by
  rw [← rankDensity_mulTensor, rankDensity_eq_sum_of_forall_mpo_eq_sum
    (C := fun s : (c : ι) × Fin (N a b c) => mulTensor (U a b s.1 s.2) (O s.1)) fun L hL => by
      simp only [mpo_mulTensor, h.mpo_mul_mpo a b L hL, Fintype.sum_sigma]]
  simp only [rankDensity_mulTensor, Fintype.sum_sigma]

/-- **The quantum dimension is the geometric mean of the two rank densities**:
`d_a = √(ρ_a λ_a)`. -/
theorem perronFrobeniusDim_eq_sqrt (h : IsMPOFusionUpToQCA O N e dual U V) (a : ι) :
    perronFrobeniusDim N a =
      √(rankDensity (O a) * rankDensity (physicalAdjointTensor (O a))) := by
  have hρ : ∀ a, 0 < rankDensity (O a) := fun a => (h.isRegular a).rankDensity_pos
  have hl : ∀ a, 0 < rankDensity (physicalAdjointTensor (O a)) := fun a =>
    (h.isRegular a).physicalAdjointTensor.rankDensity_pos
  set ρ : ι → ℝ := fun a => rankDensity (O a)
  set l : ι → ℝ := fun a => rankDensity (physicalAdjointTensor (O a))
  refine perronFrobeniusDim_eq_of_isFusionCharacter (e := e) (χ := fun a => √(ρ a * l a))
    ⟨?_, fun a b => ?_⟩ (fun b => Real.sqrt_pos.2 (mul_pos (hρ b) (hl b))) a
  · have h1 : ρ e = 1 := rankDensity_idTensor (d := d) ▸
      rankDensity_eq_of_forall_mpo_eq fun L hL => by rw [h.mpo_unit L hL, mpo_idTensor]
    have h2 : l e = 1 := rankDensity_idTensor (d := d) ▸
      rankDensity_eq_of_forall_mpo_eq fun L hL => by
        rw [mpo_physicalAdjointTensor_eq_conjTranspose, h.mpo_unit L hL, mpo_idTensor,
          Matrix.conjTranspose_one]
    simp [h1, h2]
  · -- by homogeneity all summands of `ρ_a ρ_b` are proportional to the claimed dimensions
    have hx : 0 < ρ a * ρ b := mul_pos (hρ a) (hρ b)
    have hy : 0 < l a * l b := mul_pos (hl a) (hl b)
    have key : ∀ c (j : Fin (N a b c)), rankDensity (U a b c j) * ρ c * √(l a * l b) =
        √(ρ c * l c) * √(ρ a * ρ b) := fun c j => by
      have hu := (h.isMPUPos_channel a b c j).rankDensity_mul_eq_one
      have h1 := h.index_mul j
      rw [← Real.sqrt_mul (mul_pos (hρ c) (hl c)).le, eq_comm,
        Real.sqrt_eq_iff_mul_self_eq (mul_pos (mul_pos (hρ c) (hl c)) hx).le
          (mul_nonneg (mul_nonneg (rankDensity_nonneg _) (hρ c).le) (Real.sqrt_nonneg _))]
      linear_combination -(rankDensity (U a b c j) * ρ c) * h1 - ρ c * l c * (ρ a * ρ b) * hu -
        (rankDensity (U a b c j) * ρ c) ^ 2 * Real.mul_self_sqrt hy.le
    have hsum := congrArg (· * √(l a * l b)) (h.rankDensity_mul a b)
    simp only [Finset.sum_mul] at hsum
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => key c j] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ← Finset.sum_mul] at hsum
    refine mul_right_cancel₀ (Real.sqrt_pos.2 hx).ne' (Eq.trans ?_ hsum)
    rw [← Real.sqrt_mul (mul_pos (hρ a) (hl a)).le,
      show ρ a * l a * (ρ b * l b) = ρ a * ρ b * (l a * l b) by ring, Real.sqrt_mul hx.le,
      mul_right_comm, Real.mul_self_sqrt hx.le]

/-- `d_a² = ρ_a λ_a`. -/
theorem sq_perronFrobeniusDim_eq (h : IsMPOFusionUpToQCA O N e dual U V) (a : ι) :
    perronFrobeniusDim N a ^ 2 =
      rankDensity (O a) * rankDensity (physicalAdjointTensor (O a)) := by
  rw [h.perronFrobeniusDim_eq_sqrt, Real.sq_sqrt]
  exact mul_nonneg (rankDensity_nonneg _) (rankDensity_nonneg _)

end IsMPOFusionUpToQCA

end MPOTensor
