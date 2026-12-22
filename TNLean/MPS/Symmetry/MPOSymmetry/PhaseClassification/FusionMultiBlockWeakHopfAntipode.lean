/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockWeakHopfCoproduct

/-!
# Antipode Algebra and Pivotal Conjugation for Multi-Block Coupled-Pentagon Data

Constructs the weak-Hopf antipode `S` on the multi-block algebra `MultiBlockWeakHopfAlg M`
associated with any invertible solution `L` of `MultiBlockCoupledPentagon F` over a fusion ring
(Böhm–Nill–Szlachányi 1999; Etingof–Nikshych–Ostrik 2005, Thm. 2.3):

* `MultiBlockWeakHopfData.antipode`: `S(X)_a((x₁, y₁), (x₂, y₂)) =
  (λ_{y₁} / λ_{y₂}) C_{a,y₁,x₁} (X_{ā,(y₂,x₂),(y₁,x₁)})ᵀ C_{a,y₂,x₂}⁻¹`, realized via
  invertible block-diagonal intertwining matrices so linearity, unitality, anti-multiplicativity
  (`antipode_mul`), and `S²(X) = G * X * G⁻¹` (`antipode_sq`) follow directly from matrix
  identities.
* `MultiBlockWeakHopfData.pivotalElem`, `pivotalElemInv`, `pivotalMat_dual_conj`,
  `pivotalMatInv_dual_conj`, `pivotalMat_conj_pairC`, `antipode_pivotalElem`,
  `antipode_pivotalElemInv`, and `antipodeInv`: block-diagonal pivotal element `G`, conjugation
  relations with `C_{a,y,x}`, `S(G) = G⁻¹`, and inverse antipode `S⁻¹(X) = G⁻¹ * S(X) * G`.
-/

open scoped BigOperators Matrix

noncomputable section

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

namespace MultiBlockWeakHopfData

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
variable {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

/-- Equal indices have equal first block labels. -/
theorem whIdx_fst_eq {a : Fin r} {p q : MultiBlockWeakHopfIdx M a} (h : p = q) :
    p.1 = q.1 := congrArg Sigma.fst h

/-- Equal indices have equal second block labels. -/
theorem whIdx_snd_fst_eq {a : Fin r} {p q : MultiBlockWeakHopfIdx M a} (h : p = q) :
    p.2.1 = q.2.1 := congrArg (fun u ↦ u.2.1) h

private def antipodeLeft (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) :
    Matrix (MultiBlockWeakHopfIdx M a) (MultiBlockWeakHopfIdx M (dual a)) ℂ :=
  fun ⟨x₁, y₁, i₁⟩ ⟨u, v, j₁⟩ ↦
    if hu : u = y₁ then if hv : v = x₁ then
      hd.lam y₁ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ (hu ▸ hv ▸ j₁) else 0 else 0

private def antipodeRight (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) :
    Matrix (MultiBlockWeakHopfIdx M (dual a)) (MultiBlockWeakHopfIdx M a) ℂ :=
  fun ⟨u, v, j₂⟩ ⟨x₂, y₂, i₂⟩ ↦
    if hu : u = y₂ then if hv : v = x₂ then
      (hd.lam y₂)⁻¹ * hd.Ci a y₂ x₂ (hu ▸ hv ▸ j₂) i₂ else 0 else 0

private theorem antipodeLeft_mul_right (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) :
    hd.antipodeLeft a *ₘ hd.antipodeRight a = 1 := by
  ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, antipodeLeft, antipodeRight, Matrix.one_apply]
  rw [Finset.sum_eq_single y₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceDIte, zero_mul])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single x₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _))]
  by_cases hy : y₁ = y₂
  · subst hy; by_cases hx : x₁ = x₂
    · subst hx; simp only [↓reduceDIte]
      have h : (∑ j : Fin (M (dual a) y₁ x₁),
          hd.lam y₁ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j *
            ((hd.lam y₁)⁻¹ * hd.Ci a y₁ x₁ j i₂)) =
          ∑ j : Fin (M (dual a) y₁ x₁),
            multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j * hd.Ci a y₁ x₁ j i₂ :=
        Finset.sum_congr rfl fun j _ ↦ by
          have h1 : hd.lam y₁ * (hd.lam y₁)⁻¹ = 1 := mul_inv_cancel₀ (hd.hlam y₁)
          linear_combination multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j * hd.Ci a y₁ x₁ j i₂ * h1
      rw [h]
      have hCC := congrFun (congrFun (hd.hCCi a y₁ x₁) i₁) i₂
      rw [Matrix.mul_apply, Matrix.one_apply] at hCC; rw [hCC]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · simp only [↓reduceDIte, hx, mul_zero, Finset.sum_const_zero]
      have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₂, y₁, i₂⟩ :=
        fun h ↦ hx (whIdx_fst_eq h)
      simp [hne]
  · simp only [↓reduceDIte, hy, mul_zero, Finset.sum_const_zero]
    have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₂, y₂, i₂⟩ :=
      fun h ↦ hy (whIdx_snd_fst_eq h)
    simp [hne]

private theorem antipodeRight_mul_left (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) :
    hd.antipodeRight a *ₘ hd.antipodeLeft a = 1 := by
  ext ⟨u₁, v₁, j₁⟩ ⟨u₂, v₂, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, antipodeLeft, antipodeRight, Matrix.one_apply]
  rw [Finset.sum_eq_single v₁ (fun _ _ h ↦ Finset.sum_eq_zero fun y _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          by_cases hu : u₁ = y
          · simp only [hu, Ne.symm h, ↓reduceDIte, zero_mul]
          · simp only [hu, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single u₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Ne.symm h, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _))]
  by_cases hu : u₂ = u₁
  · subst hu; by_cases hv : v₂ = v₁
    · subst hv; simp only [↓reduceDIte]
      have h : (∑ i : Fin (M a v₂ u₂),
          (hd.lam u₂)⁻¹ * hd.Ci a u₂ v₂ j₁ i *
            (hd.lam u₂ * multiBlockPairC hd.hN hd.hMe L a u₂ v₂ i j₂)) =
          ∑ i : Fin (M a v₂ u₂),
            hd.Ci a u₂ v₂ j₁ i * multiBlockPairC hd.hN hd.hMe L a u₂ v₂ i j₂ :=
        Finset.sum_congr rfl fun i _ ↦ by
          have h1 : (hd.lam u₂)⁻¹ * hd.lam u₂ = 1 := inv_mul_cancel₀ (hd.hlam u₂)
          linear_combination hd.Ci a u₂ v₂ j₁ i * multiBlockPairC hd.hN hd.hMe L a u₂ v₂ i j₂ * h1
      rw [h]
      have hCiC := congrFun (congrFun (hd.hCiC a u₂ v₂) j₁) j₂
      rw [Matrix.mul_apply, Matrix.one_apply] at hCiC; rw [hCiC]
      by_cases hj : j₁ = j₂ <;> simp [hj]
    · simp only [↓reduceDIte, hv, mul_zero, Finset.sum_const_zero]
      have hne : (⟨u₂, v₁, j₁⟩ : MultiBlockWeakHopfIdx M (dual a)) ≠ ⟨u₂, v₂, j₂⟩ :=
        fun h ↦ hv (whIdx_snd_fst_eq h).symm
      simp [hne]
  · simp only [↓reduceDIte, hu, mul_zero, Finset.sum_const_zero]
    have hne : (⟨u₁, v₁, j₁⟩ : MultiBlockWeakHopfIdx M (dual a)) ≠ ⟨u₂, v₂, j₂⟩ :=
      fun h ↦ hu (whIdx_fst_eq h).symm
    simp [hne]

/-- Weak-Hopf antipode `S : H → H`, defined on each block by
`(λ_{y₁} / λ_{y₂}) C_{a,y₁,x₁} (X_{ā,(y₂,x₂),(y₁,x₁)})ᵀ C_{a,y₂,x₂}⁻¹`. -/
def antipode (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) : MultiBlockWeakHopfAlg M :=
  fun a ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩ ↦ hd.lam y₁ * (hd.lam y₂)⁻¹ *
    ∑ j₁ : Fin (M (dual a) y₁ x₁), ∑ j₂ : Fin (M (dual a) y₂ x₂),
      multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
        X (dual a) ⟨y₂, x₂, j₂⟩ ⟨y₁, x₁, j₁⟩ *
        hd.Ci a y₂ x₂ j₂ i₂

private theorem antipode_eq_mul_transpose_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a : Fin r) :
    hd.antipode X a = hd.antipodeLeft a *ₘ (X (dual a))ᵀ *ₘ hd.antipodeRight a := by
  ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma, antipodeLeft,
    antipodeRight, antipode]
  rw [Finset.sum_eq_single y₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceDIte, mul_zero])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single x₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, mul_zero]) (absurd (Finset.mem_univ _))]
  have h1 : ∀ j₂ : Fin (M (dual a) y₂ x₂),
      (∑ u, ∑ v, ∑ j₁ : Fin (M (dual a) u v),
        (if hu : u = y₁ then if hv : v = x₁ then
          hd.lam y₁ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ (hu ▸ hv ▸ j₁) else 0 else 0) *
        X (dual a) ⟨y₂, x₂, j₂⟩ ⟨u, v, j₁⟩) =
      ∑ j₁ : Fin (M (dual a) y₁ x₁),
        hd.lam y₁ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
          X (dual a) ⟨y₂, x₂, j₂⟩ ⟨y₁, x₁, j₁⟩ := fun j₂ ↦ by
    rw [Finset.sum_eq_single y₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceDIte, zero_mul])
            (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single x₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp only [h, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _))]
    simp only [↓reduceDIte]
  simp only [↓reduceDIte]
  simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring).trans Finset.sum_comm

theorem antipode_zero (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    hd.antipode 0 = 0 := by
  funext a; simp [hd.antipode_eq_mul_transpose_mul]

theorem antipode_add (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X Y : MultiBlockWeakHopfAlg M) : hd.antipode (X + Y) = hd.antipode X + hd.antipode Y := by
  funext a; simp [hd.antipode_eq_mul_transpose_mul, Matrix.mul_add, Matrix.add_mul]

theorem antipode_smul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (α : ℂ) (X : MultiBlockWeakHopfAlg M) : hd.antipode (α • X) = α • hd.antipode X := by
  funext a; simp [hd.antipode_eq_mul_transpose_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem antipode_sum {ι : Type*} (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (S : Finset ι) (f : ι → MultiBlockWeakHopfAlg M) :
    hd.antipode (∑ i ∈ S, f i) = ∑ i ∈ S, hd.antipode (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hd.antipode_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hd.antipode_add, ih]

theorem antipode_one (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    hd.antipode 1 = 1 := by
  funext a
  simp only [hd.antipode_eq_mul_transpose_mul, Pi.one_apply, Matrix.transpose_one, Matrix.mul_one,
    hd.antipodeLeft_mul_right]

/-- Anti-multiplicativity `S(X * Y) = S(Y) * S(X)`. -/
theorem antipode_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X Y : MultiBlockWeakHopfAlg M) :
    hd.antipode (X * Y) = hd.antipode Y * hd.antipode X := by
  funext a
  simp only [Pi.mul_apply, hd.antipode_eq_mul_transpose_mul, Matrix.transpose_mul]
  calc hd.antipodeLeft a *ₘ ((Y (dual a))ᵀ *ₘ (X (dual a))ᵀ) *ₘ hd.antipodeRight a
      = hd.antipodeLeft a *ₘ (Y (dual a))ᵀ *ₘ (1 *ₘ (X (dual a))ᵀ) *ₘ hd.antipodeRight a := by
        simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = hd.antipodeLeft a *ₘ (Y (dual a))ᵀ *ₘ ((hd.antipodeRight a *ₘ hd.antipodeLeft a) *ₘ
          (X (dual a))ᵀ) *ₘ hd.antipodeRight a := by rw [hd.antipodeRight_mul_left]
    _ = (hd.antipodeLeft a *ₘ (Y (dual a))ᵀ *ₘ hd.antipodeRight a) *ₘ
          (hd.antipodeLeft a *ₘ (X (dual a))ᵀ *ₘ hd.antipodeRight a) := by
        simp only [Matrix.mul_assoc]

/-- Block-diagonal pivotal element `G ∈ MultiBlockWeakHopfAlg M`. -/
def pivotalElem (hd : MultiBlockWeakHopfData Nf M e dual F L K) : MultiBlockWeakHopfAlg M :=
  fun a ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩ ↦
    if hx : x₁ = x₂ then if hy : y₁ = y₂ then
      hd.pivotalMat a x₁ y₁ i₁ (hx ▸ hy ▸ i₂) else 0 else 0

/-- Block-diagonal inverse pivotal element `G⁻¹ ∈ MultiBlockWeakHopfAlg M`. -/
def pivotalElemInv (hd : MultiBlockWeakHopfData Nf M e dual F L K) : MultiBlockWeakHopfAlg M :=
  fun a ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩ ↦
    if hx : x₁ = x₂ then if hy : y₁ = y₂ then
      hd.pivotalMatInv a x₁ y₁ i₁ (hx ▸ hy ▸ i₂) else 0 else 0

theorem pivotalElem_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    hd.pivotalElem * hd.pivotalElemInv = 1 := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  simp only [Pi.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, pivotalElem, pivotalElemInv,
    Pi.one_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [Ne.symm h, ↓reduceDIte, zero_mul])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single y₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Ne.symm h, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _))]
  by_cases hx : x₁ = x₂
  · subst hx; by_cases hy : y₁ = y₂
    · subst hy; simp only [↓reduceDIte]
      have h := congrFun (congrFun (hd.pivotalMat_mul_inv a x₁ y₁) i₁) i₂
      rw [Matrix.mul_apply, Matrix.one_apply] at h; rw [h]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · simp only [hy, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₁, y₂, i₂⟩ :=
        fun h ↦ hy (whIdx_snd_fst_eq h)
      simp [hne]
  · simp only [hx, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
    have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₂, y₂, i₂⟩ :=
      fun h ↦ hx (whIdx_fst_eq h)
    simp [hne]

theorem pivotalElemInv_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    hd.pivotalElemInv * hd.pivotalElem = 1 := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  simp only [Pi.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, pivotalElem, pivotalElemInv,
    Pi.one_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [Ne.symm h, ↓reduceDIte, zero_mul])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single y₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Ne.symm h, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _))]
  by_cases hx : x₁ = x₂
  · subst hx; by_cases hy : y₁ = y₂
    · subst hy; simp only [↓reduceDIte]
      have h := congrFun (congrFun (hd.pivotalMatInv_mul a x₁ y₁) i₁) i₂
      rw [Matrix.mul_apply, Matrix.one_apply] at h; rw [h]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · simp only [hy, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₁, y₂, i₂⟩ :=
        fun h ↦ hy (whIdx_snd_fst_eq h)
      simp [hne]
  · simp only [hx, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
    have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₂, y₂, i₂⟩ :=
      fun h ↦ hx (whIdx_fst_eq h)
    simp [hne]

private def dualDualReidx (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) :
    Matrix (MultiBlockWeakHopfIdx M (dual (dual a))) (MultiBlockWeakHopfIdx M a) ℂ :=
  fun ⟨x₁, y₁, k₁⟩ ⟨x₂, y₂, k₂⟩ ↦
    if hx : x₁ = x₂ then if hy : y₁ = y₂ then
      if k₁ = hx ▸ hy ▸ multiBlockDualCast hd.hN a x₂ y₂ k₂ then 1 else 0 else 0 else 0

private def dualDualReidxInv (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) :
    Matrix (MultiBlockWeakHopfIdx M a) (MultiBlockWeakHopfIdx M (dual (dual a))) ℂ :=
  fun ⟨x₁, y₁, k₁⟩ ⟨x₂, y₂, k₂⟩ ↦
    if hx : x₁ = x₂ then if hy : y₁ = y₂ then
      if k₂ = hx ▸ hy ▸ multiBlockDualCast hd.hN a x₁ y₁ k₁ then 1 else 0 else 0 else 0

private theorem antipode_sq_hXdd (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a : Fin r) :
    X (dual (dual a)) = hd.dualDualReidx a *ₘ X a *ₘ hd.dualDualReidxInv a := by
  ext ⟨x₁, y₁, k₁⟩ ⟨x₂, y₂, k₂⟩
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  simp only [Fintype.sum_sigma, dualDualReidx, dualDualReidxInv]
  rw [Finset.sum_eq_single x₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceDIte, mul_zero])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single y₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, mul_zero]) (absurd (Finset.mem_univ _))]
  rw [Finset.sum_eq_single ((multiBlockDualCast hd.hN a x₂ y₂).symm k₂)
    (fun k _ hk ↦ by
      simp only [↓reduceDIte]
      have hne : k₂ ≠ multiBlockDualCast hd.hN a x₂ y₂ k := fun h ↦
        hk ((multiBlockDualCast hd.hN a x₂ y₂).symm_apply_eq.mpr h).symm
      simp only [hne, ↓reduceIte, mul_zero]) (absurd (Finset.mem_univ _))]
  simp only [↓reduceDIte]
  rw [Finset.sum_eq_single x₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [Ne.symm h, ↓reduceDIte, zero_mul])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single y₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Ne.symm h, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _))]
  rw [Finset.sum_eq_single ((multiBlockDualCast hd.hN a x₁ y₁).symm k₁)
    (fun k _ hk ↦ by
      simp only [↓reduceDIte]
      have hne : k₁ ≠ multiBlockDualCast hd.hN a x₁ y₁ k := fun h ↦
        hk ((multiBlockDualCast hd.hN a x₁ y₁).symm_apply_eq.mpr h).symm
      simp only [hne, ↓reduceIte, zero_mul]) (absurd (Finset.mem_univ _))]
  simp only [↓reduceDIte]
  have haux : ∀ (a' : Fin r) (ha : a' = a) (p₁ : Fin (M a' x₁ y₁)) (p₂ : Fin (M a' x₂ y₂)),
      X a' ⟨x₁, y₁, p₁⟩ ⟨x₂, y₂, p₂⟩ =
        X a ⟨x₁, y₁, finCongr (congrArg (fun d ↦ M d x₁ y₁) ha) p₁⟩
          ⟨x₂, y₂, finCongr (congrArg (fun d ↦ M d x₂ y₂) ha) p₂⟩ := by
    intro a' ha; subst ha; intro _ _; rfl
  simpa [multiBlockDualCast] using haux (dual (dual a)) (hd.hN.dual_dual a) k₁ k₂

private theorem antipode_sq_hL (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) :
    hd.antipodeLeft a *ₘ (hd.antipodeRight (dual a))ᵀ *ₘ hd.dualDualReidx a =
      hd.pivotalElem a := by
  ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, k₂⟩
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Fintype.sum_sigma, antipodeLeft, antipodeRight, dualDualReidx,
    pivotalElem, pivotalMat, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceDIte, mul_zero])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single y₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, mul_zero]) (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single (multiBlockDualCast hd.hN a x₂ y₂ k₂) (fun _ _ h ↦ by
        simp only [↓reduceDIte, h, ↓reduceIte, mul_zero]) (absurd (Finset.mem_univ _))]
  simp only [↓reduceDIte, ↓reduceIte, mul_one]
  rw [Finset.sum_eq_single y₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceDIte, zero_mul])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single x₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _))]
  by_cases hx : x₁ = x₂
  · subst hx; by_cases hy : y₁ = y₂
    · subst hy
      simp only [↓reduceDIte, Matrix.mul_apply, Matrix.transpose_apply, pairCDualInv,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [hy, Ne.symm hy, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
  · simp only [hx, Ne.symm hx, ↓reduceDIte, mul_zero, Finset.sum_const_zero]

private theorem antipode_sq_hR (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) :
    hd.dualDualReidxInv a *ₘ (hd.antipodeLeft (dual a))ᵀ *ₘ hd.antipodeRight a =
      hd.pivotalElemInv a := by
  ext ⟨x₁, y₁, k₁⟩ ⟨x₂, y₂, i₂⟩
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Fintype.sum_sigma, antipodeLeft, antipodeRight,
    dualDualReidxInv, pivotalElemInv, pivotalMatInv, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceDIte, mul_zero])
          (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single x₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, mul_zero]) (absurd (Finset.mem_univ _))]
  simp only [↓reduceDIte]
  have hinner : ∀ j : Fin (M (dual a) y₂ x₂),
      (∑ u, ∑ v, ∑ k' : Fin (M (dual (dual a)) u v),
        (if hx : x₁ = u then if hy : y₁ = v then
          if k' = hx ▸ hy ▸ multiBlockDualCast hd.hN a x₁ y₁ k₁ then (1 : ℂ) else 0 else 0
          else 0) *
        (if hu : u = x₂ then if hv : v = y₂ then
          hd.lam x₂ * multiBlockPairC hd.hN hd.hMe L (dual a) x₂ y₂ j (hu ▸ hv ▸ k') else 0
          else 0)) =
      if hx : x₁ = x₂ then if hy : y₁ = y₂ then
        hd.lam x₂ * multiBlockPairC hd.hN hd.hMe L (dual a) x₂ y₂ j
          (hx ▸ hy ▸ multiBlockDualCast hd.hN a x₁ y₁ k₁) else 0 else 0 := fun j ↦ by
    rw [Finset.sum_eq_single x₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp only [Ne.symm h, ↓reduceDIte, zero_mul])
            (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single y₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp only [Ne.symm h, ↓reduceDIte, zero_mul]) (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single (multiBlockDualCast hd.hN a x₁ y₁ k₁)
        (fun _ _ h ↦ by simp only [↓reduceDIte, h, ↓reduceIte, zero_mul])
          (absurd (Finset.mem_univ _))]
    by_cases hx : x₁ = x₂
    · subst hx; by_cases hy : y₁ = y₂
      · subst hy; simp only [↓reduceDIte, ↓reduceIte, one_mul]
      · simp only [hy, ↓reduceDIte, mul_zero]
    · simp only [hx, ↓reduceDIte, mul_zero]
  simp_rw [hinner]
  by_cases hx : x₁ = x₂
  · subst hx; by_cases hy : y₁ = y₂
    · subst hy
      simp only [↓reduceDIte, Matrix.mul_apply, Matrix.transpose_apply, pairCDual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [hy, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
  · simp only [hx, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

/-- **Pivotal conjugation identity:** `S²(X) = G * X * G⁻¹`. -/
theorem antipode_sq (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) :
    hd.antipode (hd.antipode X) = hd.pivotalElem * X * hd.pivotalElemInv := by
  funext a
  rw [hd.antipode_eq_mul_transpose_mul, hd.antipode_eq_mul_transpose_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Pi.mul_apply]
  rw [hd.antipode_sq_hXdd X a, ← hd.antipode_sq_hL a, ← hd.antipode_sq_hR a]
  simp only [Matrix.mul_assoc]

/-- Conjugation of `(G_{ā, y, x})ᵀ` by `C_{a, y, x}` yields `G_{a, x, y}⁻¹`. -/
theorem pivotalMat_dual_conj (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) :
    multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMat (dual a) y x)ᵀ *ₘ hd.Ci a y x =
      hd.pivotalMatInv a x y := by
  have hT : (hd.pivotalMat (dual a) y x)ᵀ =
      (hd.lam x * (hd.lam y)⁻¹) • (hd.Ci a y x *ₘ (hd.pairCDual a x y)ᵀ) := by
    ext j₁ j₂
    simp only [pivotalMat, Matrix.transpose_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, pairCDualInv, pairCDual]
    refine congrArg _ ((Equiv.sum_comp (multiBlockDualCast hd.hN a x y) (fun t ↦
      multiBlockPairC hd.hN hd.hMe L (dual a) x y j₂ t *
        hd.Ci (dual (dual a)) y x (multiBlockDualCast hd.hN (dual a) y x j₁) t)).symm.trans ?_)
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hCi : hd.Ci (dual (dual a)) y x (multiBlockDualCast hd.hN (dual a) y x j₁)
        (multiBlockDualCast hd.hN a x y t) = hd.Ci a y x j₁ t := by
      have haux : ∀ (a' : Fin r) (ha : a' = a) (j' : Fin (M (dual a') y x)) (t' : Fin (M a' x y)),
          hd.Ci a' y x j' t' = hd.Ci a y x (finCongr (congrArg (fun d ↦ M (dual d) y x) ha) j')
            (finCongr (congrArg (fun d ↦ M d x y) ha) t') := by
        intro a' ha; subst ha; intro _ _; rfl
      simpa [multiBlockDualCast] using haux (dual (dual a)) (hd.hN.dual_dual a)
        (multiBlockDualCast hd.hN (dual a) y x j₁) (multiBlockDualCast hd.hN a x y t)
    rw [hCi, mul_comm]
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hd.hCCi a y x, Matrix.one_mul]
  rfl

/-- Conjugation of `(G_{ā, y, x}⁻¹)ᵀ` by `C_{a, y, x}` yields `G_{a, x, y}`. -/
theorem pivotalMatInv_dual_conj (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) :
    multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ hd.Ci a y x =
      hd.pivotalMat a x y := by
  have h1 : (multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ
      hd.Ci a y x) *ₘ hd.pivotalMatInv a x y = 1 := by
    rw [← hd.pivotalMat_dual_conj a x y]
    calc multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ hd.Ci a y x *ₘ
            (multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMat (dual a) y x)ᵀ *ₘ hd.Ci a y x)
        = multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ
            (hd.Ci a y x *ₘ multiBlockPairC hd.hN hd.hMe L a y x) *ₘ
            (hd.pivotalMat (dual a) y x)ᵀ *ₘ hd.Ci a y x := by simp only [Matrix.mul_assoc]
      _ = multiBlockPairC hd.hN hd.hMe L a y x *ₘ
            ((hd.pivotalMat (dual a) y x *ₘ hd.pivotalMatInv (dual a) y x)ᵀ) *ₘ hd.Ci a y x := by
          rw [hd.hCiC a y x, Matrix.mul_one, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          have hmul : hd.pivotalMat (dual a) y x *ₘ hd.pivotalMatInv (dual a) y x = 1 :=
            hd.pivotalMat_mul_inv (dual a) y x
          rw [hmul, Matrix.transpose_one, Matrix.mul_one, hd.hCCi a y x]
  calc multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ hd.Ci a y x
      = (multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ
          hd.Ci a y x) *ₘ (hd.pivotalMatInv a x y *ₘ hd.pivotalMat a x y) := by
        have hmul : hd.pivotalMatInv a x y *ₘ hd.pivotalMat a x y = 1 := hd.pivotalMatInv_mul a x y
        rw [hmul, Matrix.mul_one]
    _ = ((multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ
          hd.Ci a y x) *ₘ hd.pivotalMatInv a x y) *ₘ hd.pivotalMat a x y := by
        rw [← Matrix.mul_assoc]
    _ = hd.pivotalMat a x y := by rw [h1, Matrix.one_mul]

/-- Inverse conjugation of `G_{a, x, y}` by `C_{a, y, x}⁻¹` yields `(G_{ā, y, x}⁻¹)ᵀ`. -/
theorem pivotalMat_conj_pairC (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) :
    hd.Ci a y x *ₘ hd.pivotalMat a x y *ₘ multiBlockPairC hd.hN hd.hMe L a y x =
      (hd.pivotalMatInv (dual a) y x)ᵀ := by
  rw [← hd.pivotalMatInv_dual_conj a x y]
  calc hd.Ci a y x *ₘ (multiBlockPairC hd.hN hd.hMe L a y x *ₘ
          (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ hd.Ci a y x) *ₘ
          multiBlockPairC hd.hN hd.hMe L a y x
      = (hd.Ci a y x *ₘ multiBlockPairC hd.hN hd.hMe L a y x) *ₘ
          (hd.pivotalMatInv (dual a) y x)ᵀ *ₘ
          (hd.Ci a y x *ₘ multiBlockPairC hd.hN hd.hMe L a y x) := by
        simp only [Matrix.mul_assoc]
    _ = (hd.pivotalMatInv (dual a) y x)ᵀ := by
        rw [hd.hCiC a y x, Matrix.one_mul, Matrix.mul_one]

/-- The antipode inverts the pivotal element: `S(G) = G⁻¹`. -/
theorem antipode_pivotalElem (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    hd.antipode hd.pivotalElem = hd.pivotalElemInv := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  simp only [antipode, pivotalElem, pivotalElemInv]
  by_cases hx : x₁ = x₂
  · subst hx; by_cases hy : y₁ = y₂
    · subst hy
      rw [mul_inv_cancel₀ (hd.hlam y₁), one_mul]
      simp only [↓reduceDIte]
      have h := congrFun (congrFun (hd.pivotalMat_dual_conj a x₁ y₁) i₁) i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
      rw [← h]; exact Finset.sum_comm
    · simp only [hy, ↓reduceDIte]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Ne.symm hy])
  · simp only [hx, ↓reduceDIte]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      by_cases hy : y₂ = y₁ <;> simp [hy, Ne.symm hx])

/-- `S(G⁻¹) = G`. -/
theorem antipode_pivotalElemInv (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    hd.antipode hd.pivotalElemInv = hd.pivotalElem := by
  rw [← hd.antipode_pivotalElem, hd.antipode_sq, mul_assoc, hd.pivotalElem_mul_inv, mul_one]

/-- Inverse antipode `S⁻¹(X) = G⁻¹ * S(X) * G`. -/
def antipodeInv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) : MultiBlockWeakHopfAlg M :=
  hd.pivotalElemInv * hd.antipode X * hd.pivotalElem

theorem antipodeInv_antipode (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) : hd.antipodeInv (hd.antipode X) = X := by
  simp only [antipodeInv, hd.antipode_sq]
  rw [← mul_assoc, ← mul_assoc, hd.pivotalElemInv_mul, one_mul, mul_assoc,
    hd.pivotalElemInv_mul, mul_one]

theorem antipode_antipodeInv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) : hd.antipode (hd.antipodeInv X) = X := by
  simp only [antipodeInv, hd.antipode_mul, hd.antipode_pivotalElem, hd.antipode_pivotalElemInv,
    hd.antipode_sq]
  calc hd.pivotalElemInv * (hd.pivotalElem * X * hd.pivotalElemInv * hd.pivotalElem)
      = (hd.pivotalElemInv * hd.pivotalElem) * X * (hd.pivotalElemInv * hd.pivotalElem) := by
        simp only [mul_assoc]
    _ = X := by rw [hd.pivotalElemInv_mul, one_mul, mul_one]

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
