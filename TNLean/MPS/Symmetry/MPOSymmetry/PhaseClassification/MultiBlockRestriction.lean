/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockCoupledPentagon

/-!
# Restriction of `L`-symbols and change of the fusion bases

Two operations on solutions of the coupled pentagon equation.

* If a set of labels is closed under fusion and a set of blocks is invariant under the action of
  these labels, the `L`-symbols of a solution with all indices in these sets solve the coupled
  pentagon equation for the `F`-symbols with all labels in the set
  (`restrict_mem_multiBlockCoupledPentagonLocus`).
* A change of basis of the fusion multiplicity spaces acts on the `F`-symbols and on the
  `L`-symbols, and carries solutions to solutions
  (`changeFusionBasis_mem_multiBlockCoupledPentagonLocus`).

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (lines 554–605) and §6.1, where the
`L`-symbols of `Rep(S₃)` are obtained by restricting those of `su(2)₄` (lines 1927–1972).
-/

@[expose] public section

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

/-! ### Restriction to a subset of labels and blocks -/

section Restriction

variable {r s r' s' : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  {Nf' : Fin r' → Fin r' → Fin r' → ℕ} {M' : Fin r' → Fin s' → Fin s' → ℕ}

/-- The `F`-symbols with all labels in the image of `ι`. -/
def restrictFSymbols (ι : Fin r' → Fin r) (hN : ∀ a b c, Nf' a b c = Nf (ι a) (ι b) (ι c))
    (F : FusionFSymbols Nf) : FusionFSymbols Nf' :=
  fun a b c e p q ↦ F (ι a) (ι b) (ι c) (ι e)
    ⟨ι p.1, Fin.cast (hN _ _ _) p.2.1, Fin.cast (hN _ _ _) p.2.2⟩
    ⟨ι q.1, Fin.cast (hN _ _ _) q.2.1, Fin.cast (hN _ _ _) q.2.2⟩

/-- The `L`-symbols with all labels in the image of `ι` and all blocks in the image of `κ`
(arXiv:2203.12563, lines 1927–1972). -/
def restrictLSymbols (ι : Fin r' → Fin r) (κ : Fin s' → Fin s)
    (hN : ∀ a b c, Nf' a b c = Nf (ι a) (ι b) (ι c)) (hM : ∀ a x y, M' a x y = M (ι a) (κ x) (κ y))
    (L : MultiBlockLSymbols Nf M) : MultiBlockLSymbols Nf' M' :=
  fun a b x y p q ↦ L (ι a) (ι b) (κ x) (κ y)
    ⟨κ p.1, Fin.cast (hM _ _ _) p.2.1, Fin.cast (hM _ _ _) p.2.2⟩
    ⟨ι q.1, Fin.cast (hM _ _ _) q.2.1, Fin.cast (hN _ _ _) q.2.2⟩

/-- **Restriction of a solution of the coupled pentagon equation.** Let the labels `ι a` be closed
under fusion and let the blocks `κ x` be invariant under their action. Then the `L`-symbols with
labels `ι a` and blocks `κ x` solve the coupled pentagon equation for the `F`-symbols with labels
`ι a`: the intermediate labels and blocks outside the two sets have multiplicity zero.
Source: arXiv:2203.12563, lines 1927–1972. -/
theorem restrict_mem_multiBlockCoupledPentagonLocus {ι : Fin r' → Fin r} {κ : Fin s' → Fin s}
    (hι : Function.Injective ι) (hκ : Function.Injective κ)
    (hN : ∀ a b c, Nf' a b c = Nf (ι a) (ι b) (ι c)) (hM : ∀ a x y, M' a x y = M (ι a) (κ x) (κ y))
    (hNι : ∀ a b, ∀ c ∉ Set.range ι, Nf (ι a) (ι b) c = 0)
    (hMκ : ∀ a x, ∀ y ∉ Set.range κ, M (ι a) (κ x) y = 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    restrictLSymbols ι κ hN hM L ∈ MultiBlockCoupledPentagonLocus (restrictFSymbols ι hN F) := by
  obtain rfl : Nf' = fun a b c ↦ Nf (ι a) (ι b) (ι c) := funext₃ hN
  obtain rfl : M' = fun a x y ↦ M (ι a) (κ x) (κ y) := funext₃ hM
  constructor
  · intro a b x y
    let eS : SequentialActionMultiplicity (fun a x y ↦ M (ι a) (κ x) (κ y)) a b x y →
        SequentialActionMultiplicity M (ι a) (ι b) (κ x) (κ y) := fun p ↦ ⟨κ p.1, p.2⟩
    let eF : FusionActionMultiplicity (fun a b c ↦ Nf (ι a) (ι b) (ι c))
        (fun a x y ↦ M (ι a) (κ x) (κ y)) a b x y →
        FusionActionMultiplicity Nf M (ι a) (ι b) (κ x) (κ y) := fun q ↦ ⟨ι q.1, q.2⟩
    have hS : Function.Bijective eS := by
      constructor
      · rintro ⟨z, p⟩ ⟨z', p'⟩ h
        obtain ⟨hz, hp⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl := hκ hz
        exact congrArg _ (eq_of_heq hp)
      · rintro ⟨z, i, j⟩
        by_cases hz : z ∈ Set.range κ
        · obtain ⟨z, rfl⟩ := hz
          exact ⟨⟨z, i, j⟩, rfl⟩
        · exact (Fin.cast (hMκ b x z hz) j).elim0
    have hF : Function.Bijective eF := by
      constructor
      · rintro ⟨c, p⟩ ⟨c', p'⟩ h
        obtain ⟨hc, hp⟩ := Sigma.mk.inj_iff.1 h
        obtain rfl := hι hc
        exact congrArg _ (eq_of_heq hp)
      · rintro ⟨c, k, μ⟩
        by_cases hc : c ∈ Set.range ι
        · obtain ⟨c, rfl⟩ := hc
          exact ⟨⟨c, k, μ⟩, rfl⟩
        · exact (Fin.cast (hNι a b c hc) μ).elim0
    obtain ⟨K, hLK, hKL⟩ := hL.1 (ι a) (ι b) (κ x) (κ y)
    refine ⟨K.submatrix eF eS, ?_, ?_⟩
    · change (L (ι a) (ι b) (κ x) (κ y)).submatrix eS eF * K.submatrix eF eS = 1
      rw [← Matrix.submatrix_mul _ _ _ _ _ hF, hLK,
        Matrix.submatrix_one _ hS.1]
    · change K.submatrix eF eS * (L (ι a) (ι b) (κ x) (κ y)).submatrix eS eF = 1
      rw [← Matrix.submatrix_mul _ _ _ _ _ hS, hKL,
        Matrix.submatrix_one _ hF.1]
  · intro a b c e f x y z w i j k l' μ ν
    refine Eq.trans ?_ (hL.2 (ι a) (ι b) (ι c) (ι e) (ι f) (κ x) (κ y) (κ z) (κ w) i j k l' μ ν)
    refine Fintype.sum_of_injective ι hι _ _ (fun v hv ↦ ?_) fun v ↦ rfl
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun η _ ↦ ?_
    exact (Fin.cast (hNι a b v hv) η).elim0

end Restriction

/-! ### Change of basis of the fusion multiplicity spaces -/

section FusionBasis

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- The change of basis of the spaces `(a × b) × c → e` induced by `H`. -/
def fusionLeftBasis (H : ∀ a b c, Matrix (Fin (Nf a b c)) (Fin (Nf a b c)) ℂ) (a b c e : Fin r) :
    Matrix (FusionLeftMultiplicity Nf a b c e) (FusionLeftMultiplicity Nf a b c e) ℂ :=
  Matrix.blockDiagonal' fun v ↦ H a b v ⊗ₖ H v c e

/-- The change of basis of the spaces `a × (b × c) → e` induced by `H`. -/
def fusionRightBasis (H : ∀ a b c, Matrix (Fin (Nf a b c)) (Fin (Nf a b c)) ℂ) (a b c e : Fin r) :
    Matrix (FusionRightMultiplicity Nf a b c e) (FusionRightMultiplicity Nf a b c e) ℂ :=
  Matrix.blockDiagonal' fun f ↦ H b c f ⊗ₖ H a f e

/-- The `F`-symbols in the bases of the fusion multiplicity spaces changed by `H`. -/
def changeFusionBasisF (H : ∀ a b c, GL (Fin (Nf a b c)) ℂ) (F : FusionFSymbols Nf) :
    FusionFSymbols Nf :=
  fun a b c e ↦ fusionLeftBasis (fun a b c ↦ ((H a b c)⁻¹ : GL _ ℂ).val) a b c e * F a b c e *
    fusionRightBasis (fun a b c ↦ (H a b c).val) a b c e

/-- The `L`-symbols in the bases of the fusion multiplicity spaces changed by `H`. -/
def changeFusionBasisL (H : ∀ a b c, GL (Fin (Nf a b c)) ℂ) (L : MultiBlockLSymbols Nf M) :
    MultiBlockLSymbols Nf M :=
  fun a b x y ↦ L a b x y *
    Matrix.blockDiagonal' fun c ↦ (1 : Matrix (Fin (M c x y)) _ ℂ) ⊗ₖ (H a b c).val

theorem changeFusionBasisL_apply (H : ∀ a b c, GL (Fin (Nf a b c)) ℂ) (L : MultiBlockLSymbols Nf M)
    (a b : Fin r) (x y : Fin s) (p : SequentialActionMultiplicity M a b x y) (c : Fin r)
    (k : Fin (M c x y)) (μ : Fin (Nf a b c)) :
    changeFusionBasisL H L a b x y p ⟨c, k, μ⟩ =
      ∑ μ', L a b x y p ⟨c, k, μ'⟩ * (H a b c).val μ' μ := by
  rw [changeFusionBasisL, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single c (fun c' _ hc ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc, mul_zero]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single k (fun k' _ hk ↦ Finset.sum_eq_zero fun μ' _ ↦ by
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply, Matrix.one_apply_ne hk]
      simp) (by simp)]
  exact Finset.sum_congr rfl fun μ' _ ↦ by
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]

theorem fusionLeftBasis_mul_apply (H : ∀ a b c, Matrix (Fin (Nf a b c)) (Fin (Nf a b c)) ℂ)
    (a b c e : Fin r) {β : Type*} (F : Matrix (FusionLeftMultiplicity Nf a b c e) β ℂ)
    (v : Fin r) (η : Fin (Nf a b v)) (χ : Fin (Nf v c e)) (q : β) :
    (fusionLeftBasis H a b c e * F) ⟨v, η, χ⟩ q =
      ∑ η', ∑ χ', H a b v η η' * H v c e χ χ' * F ⟨v, η', χ'⟩ q := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single v
    (fun v' _ hv ↦ Finset.sum_eq_zero fun p _ ↦ by
      rw [fusionLeftBasis, Matrix.blockDiagonal'_apply_ne _ _ _ hv.symm, zero_mul]) (by simp),
    Fintype.sum_prod_type]
  simp only [fusionLeftBasis, Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply]

theorem mul_fusionRightBasis_apply (H : ∀ a b c, Matrix (Fin (Nf a b c)) (Fin (Nf a b c)) ℂ)
    (a b c e : Fin r) {β : Type*} (F : Matrix β (FusionRightMultiplicity Nf a b c e) ℂ)
    (f : Fin r) (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e)) (p : β) :
    (F * fusionRightBasis H a b c e) p ⟨f, μ, ν⟩ =
      ∑ μ', ∑ ν', F p ⟨f, μ', ν'⟩ * (H b c f μ' μ * H a f e ν' ν) := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single f
    (fun f' _ hf ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [fusionRightBasis, Matrix.blockDiagonal'_apply_ne _ _ _ hf, mul_zero]) (by simp),
    Fintype.sum_prod_type]
  simp only [fusionRightBasis, Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply]

theorem fusionLeftBasis_mul_inv (H : ∀ a b c, GL (Fin (Nf a b c)) ℂ) (a b c e : Fin r) :
    fusionLeftBasis (fun a b c ↦ (H a b c).val) a b c e *
      fusionLeftBasis (fun a b c ↦ ((H a b c)⁻¹ : GL _ ℂ).val) a b c e = 1 := by
  rw [fusionLeftBasis, fusionLeftBasis, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
  congr 1
  funext v
  rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv, Matrix.one_kronecker_one]
  rfl

/-- The changed `F`-symbols are the only ones for which the two changes of basis intertwine. -/
theorem changeFusionBasisF_eq_iff (H : ∀ a b c, GL (Fin (Nf a b c)) ℂ) (F F' : FusionFSymbols Nf) :
    changeFusionBasisF H F = F' ↔ ∀ a b c e,
      fusionLeftBasis (fun a b c ↦ (H a b c).val) a b c e * F' a b c e =
        F a b c e * fusionRightBasis (fun a b c ↦ (H a b c).val) a b c e := by
  constructor
  · rintro rfl a b c e
    simp only [changeFusionBasisF, ← Matrix.mul_assoc]
    rw [fusionLeftBasis_mul_inv, Matrix.one_mul]
  · intro h
    funext a b c e
    rw [changeFusionBasisF, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 (fusionLeftBasis_mul_inv H a b c e), Matrix.one_mul]

/-- **Solutions in changed fusion bases.** A change of basis `H` of the fusion multiplicity spaces
carries a solution of the coupled pentagon equation for `F` to one for the `F`-symbols in the
changed bases. Source: arXiv:2203.12563, lines 554–605. -/
theorem changeFusionBasis_mem_multiBlockCoupledPentagonLocus
    (H : ∀ a b c, GL (Fin (Nf a b c)) ℂ) {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    changeFusionBasisL H L ∈ MultiBlockCoupledPentagonLocus (changeFusionBasisF H F) := by
  constructor
  · intro a b x y
    obtain ⟨K, hLK, hKL⟩ := hL.1 a b x y
    let D (H : ∀ a b c, GL (Fin (Nf a b c)) ℂ) :
        Matrix (FusionActionMultiplicity Nf M a b x y) (FusionActionMultiplicity Nf M a b x y) ℂ :=
      Matrix.blockDiagonal' fun c ↦ (1 : Matrix (Fin (M c x y)) _ ℂ) ⊗ₖ (H a b c).val
    have hD : D H * D (fun a b c ↦ (H a b c)⁻¹) = 1 := by
      simp only [D]
      rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
      congr 1
      funext c
      rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Matrix.one_mul, Matrix.one_kronecker_one]
      rfl
    refine ⟨D (fun a b c ↦ (H a b c)⁻¹) * K, ?_, ?_⟩
    · change L a b x y * D H * (D (fun a b c ↦ (H a b c)⁻¹) * K) = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D H), hD, Matrix.one_mul, hLK]
    · change D (fun a b c ↦ (H a b c)⁻¹) * K * (L a b x y * D H) = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc K, hKL, Matrix.one_mul,
        mul_eq_one_comm.1 hD]
  · intro a b c e f x y z w i j k l' μ ν
    have hF := (changeFusionBasisF_eq_iff H F _).1 rfl a b c e
    set F' := changeFusionBasisF H F
    have hleft (v : Fin r) (n : Fin (M v w y)) :
        (∑ η, ∑ χ, changeFusionBasisL H L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
          changeFusionBasisL H L v c x y ⟨w, n, k⟩ ⟨e, l', χ⟩ *
            F' a b c e ⟨v, η, χ⟩ ⟨f, μ, ν⟩) =
          ∑ μ', ∑ ν', (∑ η, ∑ χ, L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
            L v c x y ⟨w, n, k⟩ ⟨e, l', χ⟩ * F a b c e ⟨v, η, χ⟩ ⟨f, μ', ν'⟩) *
              ((H b c f).val μ' μ * (H a f e).val ν' ν) := by
      calc _ = ∑ η', ∑ χ', L a b w y ⟨z, i, j⟩ ⟨v, n, η'⟩ * L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
            (fusionLeftBasis (fun a b c ↦ (H a b c).val) a b c e * F' a b c e)
              ⟨v, η', χ'⟩ ⟨f, μ, ν⟩ := by
            simp only [changeFusionBasisL_apply, fusionLeftBasis_mul_apply, Finset.sum_mul,
              Finset.mul_sum]
            rw [sum_pull3, sum_pull3, Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by
            simp only [hF, mul_fusionRightBasis_apply, Finset.sum_mul, Finset.mul_sum]
            rw [sum_pull3, sum_pull3]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hright (l : Fin (M f x z)) :
        changeFusionBasisL H L b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
          changeFusionBasisL H L a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩ =
          ∑ μ', ∑ ν', L b c x z ⟨w, j, k⟩ ⟨f, l, μ'⟩ * L a f x y ⟨z, i, l⟩ ⟨e, l', ν'⟩ *
            ((H b c f).val μ' μ * (H a f e).val ν' ν) := by
      simp only [changeFusionBasisL_apply, Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hleft, hright]
    refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm_cycle.symm).trans
      (Finset.sum_comm_cycle.symm.trans (Eq.trans ?_ Finset.sum_comm_cycle))
    refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun ν' _ ↦ ?_
    simp only [← Finset.sum_mul]
    rw [hL.2 a b c e f x y z w i j k l' μ' ν']

end FusionBasis

end MPSTensor.MPOSymmetry
