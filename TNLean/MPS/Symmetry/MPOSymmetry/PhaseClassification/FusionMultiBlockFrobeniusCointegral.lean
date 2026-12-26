/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockFrobeniusReciprocity
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockWeightedHaar

/-!
# The canonical multi-block matrix cointegral

For an invertible solution `L` of the coupled pentagon equation over a fusion ring, with no
unitarity, positivity, or Haar-cointegral assumption, the canonical matrix weight
`\widetilde U_{c,x,t}(L)` is a cointegral:

* `multiBlockMatPartialTraceRight_coprod_integral_canonical`: its partial trace of the coproduct
  of the unit-channel integral is the identity.
* `multiBlockMatPartialTraceRight_coprod_canonical`:
  `P_R^{\widetilde U(L)}(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (z ↦ λ_z^{\widetilde U(L)}(X))`.
* `canonicalMultiBlockGlobalDim_eq_of_pos`: `λ_t(L) = λ_z(L)` along every active transition
  `0 < M b t z`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–605);
Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
-/

@[expose] public section

noncomputable section
open MPOTensor
open scoped BigOperators Matrix
namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section CanonicalCointegralProperties
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- Exact Fourier inversion at the integral: `P_R^{\widetilde U(L)}(Δ^{ext}_{L,K}(Λ)) = 1`. -/
theorem multiBlockMatPartialTraceRight_coprod_integral_canonical (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) :
    multiBlockMatPartialTraceRight (canonicalMultiBlockCointegralWeight hN hMe L)
        (multiBlockExtCoprod L K (multiBlockIntegral e M)) = 1 := by
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun a b u v ↦ ⟨K a b u v, hLK a b u v, hKL a b u v⟩, hPent⟩
  funext a t; ext ⟨z₁, i₁⟩ ⟨z₂, i₂⟩
  simp only [multiBlockMatPartialTraceRight, Pi.one_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single (dual a) (fun c hc ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [hc])]
  rcases eq_or_ne z₁ z₂ with rfl | hz
  · rw [Fintype.sum_eq_single z₁ (fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [Ne.symm hx])]
    obtain ⟨Ci, hCCi, _⟩ := exists_multiBlockPairC_inv hN hMe hL a z₁ t
    obtain ⟨Bi, hBBi, hBiB⟩ := exists_multiBlockPairB_inv hN hMe hLK hKL hPent a z₁ t
    calc _ = (multiBlockPairC hN hMe L a z₁ t *ₘ
              (canonicalMultiBlockCointegralWeight hN hMe L (dual a) z₁ t)ᵀ *ₘ
              multiBlockPairB hN hMe K a z₁ t) i₁ i₂ := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp only [↓reduceDIte]; ring
      _ = _ := by
          rw [canonicalMultiBlockCointegralWeight_dual_transpose hN hMe hLK hKL hPent a z₁ t hCCi
            hBBi, ← Matrix.mul_assoc (multiBlockPairC hN hMe L a z₁ t) Ci Bi, hCCi,
            Matrix.one_mul, hBiB, Matrix.one_apply]
          by_cases hi : i₁ = i₂ <;> simp [hi]
  · have hne : (⟨z₁, i₁⟩ : MultiBlockExtIdx M a t) ≠ ⟨z₂, i₂⟩ :=
      fun h0 ↦ hz (Sigma.mk.inj_iff.mp h0).1
    simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [multiBlockExtCoprod_integral_apply hN hMe L K]
        rcases eq_or_ne z₁ x with rfl | h1 <;> simp [*, Ne.symm hz]

/-- **Exact canonical matrix cointegral identity on the entire coupled-pentagon locus:**
for every fusion ring `(Nf, e, dual)` with `M e x y = δ_{x,y}` and every invertible
coupled-pentagon solution `L ∈ MultiBlockCoupledPentagonLocus F` with inverse `K`,
`P_R^{\widetilde U(L)}(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (z ↦ λ_z^{\widetilde U(L)}(X))`. -/
theorem multiBlockMatPartialTraceRight_coprod_canonical (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (X : MultiBlockExtAlg M) :
    multiBlockMatPartialTraceRight (canonicalMultiBlockCointegralWeight hN hMe L)
        (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦
        multiBlockMatBlockTrace (canonicalMultiBlockCointegralWeight hN hMe L) z X) := by
  let U := canonicalMultiBlockCointegralWeight hN hMe L
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun a b u v ↦ ⟨K a b u v, hLK a b u v, hKL a b u v⟩, hPent⟩
  have hQ_eq : ∀ (a b : Fin r) (x y z₁ z₂ : Fin s)
      (j₁ : Fin (M b x z₁)) (j₂ : Fin (M b x z₂))
      (l₁ : Fin (M (dual a) y z₁)) (l₂ : Fin (M (dual a) y z₂)),
      (∑ c : Fin r, ∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
        ∑ μ : Fin (Nf b c (dual a)),
          L b c y z₁ ⟨x, j₁, k₁⟩ ⟨dual a, l₁, μ⟩ *
            K b c y z₂ ⟨dual a, l₂, μ⟩ ⟨x, j₂, k₂⟩) =
      if hz : z₁ = z₂ then if j₁ = hz ▸ j₂ then
        U (dual a) y z₁ (hz ▸ l₂) l₁ else 0 else 0 := by
    intro a b x y z₁ z₂ j₁ j₂ l₁ l₂
    let Q : Matrix (Fin (M (dual a) y z₁)) (Fin (M (dual a) y z₂)) ℂ := fun u₁ u₂ ↦
      ∑ c : Fin r, ∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
        ∑ μ : Fin (Nf b c (dual a)),
          L b c y z₁ ⟨x, j₁, k₁⟩ ⟨dual a, u₁, μ⟩ *
            K b c y z₂ ⟨dual a, u₂, μ⟩ ⟨x, j₂, k₂⟩
    have hCQB : multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ multiBlockPairB hN hMe K a y z₂ =
        fun i₁ i₂ ↦ if hz : z₁ = z₂ then
          if i₁ = hz ▸ i₂ ∧ j₁ = hz ▸ j₂ then 1 else 0 else 0 := by
      ext i₁ i₂
      have hco := congrFun (congrFun (congrFun (congrFun (congrFun
        (congrArg (multiBlockMatTriplePartialTraceRight U)
          (multiBlockExtCoprod_coassoc hLK hKL hPent (multiBlockIntegral e M)))
        a) b) x) ⟨y, ⟨z₁, i₁, j₁⟩⟩) ⟨y, ⟨z₂, i₂, j₂⟩⟩
      rw [multiBlockMatTriplePartialTraceRight_coprodLeft,
        multiBlockMatPartialTraceRight_coprod_integral_canonical hN hMe hLK hKL hPent,
        multiBlockExtCoprod_one hLK] at hco
      have hRHS : multiBlockMatTriplePartialTraceRight U
            (multiBlockExtCoprodRight L K (multiBlockExtCoprod L K (multiBlockIntegral e M)))
            a b x ⟨y, ⟨z₁, i₁, j₁⟩⟩ ⟨y, ⟨z₂, i₂, j₂⟩⟩ =
          (multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
            multiBlockPairB hN hMe K a y z₂) i₁ i₂ := by
        simp only [multiBlockMatTriplePartialTraceRight, multiBlockExtCoprodRight]
        calc _ = ∑ c, ∑ u₂ : Fin (M (dual a) y z₂), ∑ u₁ : Fin (M (dual a) y z₁),
              multiBlockPairC hN hMe L a y z₁ i₁ u₁ *
                (∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
                  ∑ μ : Fin (Nf b c (dual a)),
                    L b c y z₁ ⟨x, j₁, k₁⟩ ⟨dual a, u₁, μ⟩ *
                      K b c y z₂ ⟨dual a, u₂, μ⟩ ⟨x, j₂, k₂⟩) *
                multiBlockPairB hN hMe K a y z₂ u₂ i₂ := Finset.sum_congr rfl fun c _ ↦ by
              rw [Fintype.sum_eq_single y (fun w hw ↦ Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
                  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
                    Finset.sum_eq_zero fun _ _ ↦ by
                      rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [Ne.symm hw]))]
              have hfa : ∀ k₁ k₂,
                  (∑ f, ∑ μ, ∑ u₁, ∑ u₂, L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, u₁, μ⟩ *
                    multiBlockExtCoprod L K (multiBlockIntegral e M) a f y
                      ⟨y, ⟨z₁, i₁, u₁⟩⟩ ⟨y, ⟨z₂, i₂, u₂⟩⟩ *
                    K b c y z₂ ⟨f, u₂, μ⟩ ⟨x, j₂, k₂⟩) =
                  ∑ u₂, ∑ u₁, multiBlockPairC hN hMe L a y z₁ i₁ u₁ *
                    (∑ μ, L b c y z₁ ⟨x, j₁, k₁⟩ ⟨dual a, u₁, μ⟩ *
                      K b c y z₂ ⟨dual a, u₂, μ⟩ ⟨x, j₂, k₂⟩) *
                    multiBlockPairB hN hMe K a y z₂ u₂ i₂ := fun k₁ k₂ ↦ by
                rw [Fintype.sum_eq_single (dual a) (fun f hf ↦ Finset.sum_eq_zero fun _ _ ↦
                  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                    rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [hf])]
                rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
                refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
                  (Finset.sum_congr rfl fun _ _ ↦ by
                    simp_rw [multiBlockExtCoprod_integral_apply hN hMe L K]
                    simp only [↓reduceDIte, Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
              refine (Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
                congrArg _ (hfa k₁ k₂)).trans ?_
              simp only [Finset.mul_sum]
              rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by
              rw [Finset.sum_comm]; simp only [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
              rw [Finset.sum_comm, Finset.sum_mul]
              exact Finset.sum_congr rfl fun u₁ _ ↦ by
                simp only [Q, Finset.mul_sum, Finset.sum_mul]
      rw [← hRHS, ← hco, Matrix.one_apply]
      rcases eq_or_ne z₁ z₂ with rfl | hz
      · simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
      · simp [hz]
    obtain ⟨Ci, hCCi, hCiC⟩ := exists_multiBlockPairC_inv hN hMe hL a y z₁
    obtain ⟨Bi, hBBi, _⟩ := exists_multiBlockPairB_inv hN hMe hLK hKL hPent a y z₂
    have hQ : Q = Ci *ₘ (multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
        multiBlockPairB hN hMe K a y z₂) *ₘ Bi := by
      simp only [Matrix.mul_assoc, hBBi, Matrix.mul_one]
      rw [← Matrix.mul_assoc Ci, hCiC, Matrix.one_mul]
    rcases eq_or_ne z₁ z₂ with rfl | hz
    · simp only [↓reduceDIte]
      rcases eq_or_ne j₁ j₂ with rfl | hj
      · simp only [↓reduceIte]
        have h1 : multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
            multiBlockPairB hN hMe K a y z₁ = 1 := by
          rw [hCQB]; ext i₁ i₂; simp [Matrix.one_apply]
        have hUT := canonicalMultiBlockCointegralWeight_dual_transpose hN hMe hLK hKL hPent
          a y z₁ hCCi hBBi
        exact congrFun (congrFun ((by rw [hQ, h1, Matrix.mul_one] : Q = Ci *ₘ Bi).trans hUT.symm)
          l₁) l₂
      · simp only [hj, ↓reduceIte]
        have h0 : multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
            multiBlockPairB hN hMe K a y z₁ = 0 := by
          rw [hCQB]; ext i₁ i₂; simp [hj]
        change Q l₁ l₂ = 0; rw [hQ, h0, Matrix.mul_zero, Matrix.zero_mul]; rfl
    · simp only [hz, ↓reduceDIte]
      have h0 : multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
          multiBlockPairB hN hMe K a y z₂ = 0 := by
        rw [hCQB]; ext i₁ i₂; simp [hz]
      change Q l₁ l₂ = 0; rw [hQ, h0, Matrix.mul_zero, Matrix.zero_mul]; rfl
  funext b x; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  simp only [multiBlockMatPartialTraceRight, multiBlockExtCoprod_apply]
  have hLHS : (∑ c, ∑ y, ∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
        ∑ f, ∑ μ, ∑ l₁ : Fin (M f y z₁), ∑ l₂ : Fin (M f y z₂),
          L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, l₁, μ⟩ * X f y ⟨z₁, l₁⟩ ⟨z₂, l₂⟩ *
            K b c y z₂ ⟨f, l₂, μ⟩ ⟨x, j₂, k₂⟩) =
      ∑ f : Fin r, ∑ y : Fin s, ∑ l₁ : Fin (M f y z₁), ∑ l₂ : Fin (M f y z₂),
        X f y ⟨z₁, l₁⟩ ⟨z₂, l₂⟩ *
          (∑ c, ∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
            ∑ μ : Fin (Nf b c f), L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, l₁, μ⟩ *
              K b c y z₂ ⟨f, l₂, μ⟩ ⟨x, j₂, k₂⟩) := by
    have hpull3 : ∀ {κ α : Type} {β γ : α → Type} [Fintype κ] [Fintype α]
        [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)] (f : κ → (a : α) → β a → γ a → ℂ),
        (∑ k, ∑ a, ∑ b, ∑ c, f k a b c) = ∑ a, ∑ b, ∑ c, ∑ k, f k a b c :=
      fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
    have hpull : ∀ (c : Fin r) (y : Fin s),
        (∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
          ∑ f, ∑ μ, ∑ l₁ : Fin (M f y z₁), ∑ l₂ : Fin (M f y z₂),
            L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, l₁, μ⟩ * X f y ⟨z₁, l₁⟩ ⟨z₂, l₂⟩ *
              K b c y z₂ ⟨f, l₂, μ⟩ ⟨x, j₂, k₂⟩) =
        ∑ f, ∑ l₁ : Fin (M f y z₁), ∑ l₂ : Fin (M f y z₂), X f y ⟨z₁, l₁⟩ ⟨z₂, l₂⟩ *
          (∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
            ∑ μ : Fin (Nf b c f), L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, l₁, μ⟩ *
              K b c y z₂ ⟨f, l₂, μ⟩ ⟨x, j₂, k₂⟩) := fun c y ↦ by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm)]
      rw [Finset.sum_congr rfl fun _ _ ↦ hpull3 _, hpull3]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    refine (Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun y _ ↦ hpull c y).trans ?_
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ hpull3 _, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hLHS]
  let dPerm : Equiv.Perm (Fin r) := ⟨dual, dual, hN.dual_dual, hN.dual_dual⟩
  rw [← Equiv.sum_comp dPerm]
  simp only [dPerm, Equiv.coe_fn_mk, hQ_eq, multiBlockDiagScalar]
  rcases eq_or_ne z₁ z₂ with rfl | hz
  · simp only [↓reduceDIte]
    rcases eq_or_ne j₁ j₂ with rfl | hj
    · simp only [↓reduceIte, multiBlockMatBlockTrace]
      conv_rhs => rw [← Equiv.sum_comp dPerm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · simp [hj]
  · simp [hz]

/-- **Automatic constancy of `canonicalMultiBlockGlobalDim` along active transitions:**
whenever `0 < M b t z` for `L ∈ MultiBlockCoupledPentagonLocus F`, `λ_t(L) = λ_z(L)`. -/
theorem canonicalMultiBlockGlobalDim_eq_of_pos (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) {b : Fin r} {t z : Fin s} (hpos : 0 < M b t z) :
    canonicalMultiBlockGlobalDim hN hMe L t = canonicalMultiBlockGlobalDim hN hMe L z := by
  choose K hLK hKL using hL.1; let j₀ : Fin (M b t z) := ⟨0, hpos⟩
  have h := congrFun (congrFun (congrFun (congrFun
    (multiBlockMatPartialTraceRight_coprod_canonical hN hMe hLK hKL hL.2 1) b) t)
    ⟨z, j₀⟩) ⟨z, j₀⟩
  rw [show multiBlockExtCoprod L K 1 = 1 from
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ multiBlockExtCoprod_one hLK _ _ _] at h
  have hLHS : multiBlockMatPartialTraceRight (canonicalMultiBlockCointegralWeight hN hMe L)
        (1 : MultiBlockExtPairAlg M) b t ⟨z, j₀⟩ ⟨z, j₀⟩ =
      canonicalMultiBlockGlobalDim hN hMe L t := by
    simp only [multiBlockMatPartialTraceRight, canonicalMultiBlockGlobalDim, Pi.one_apply,
      Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ by
        rw [Fintype.sum_eq_single k₁ (fun _ hk ↦ by simp [Ne.symm hk])]; simp
  have hRHS : multiBlockDiagScalar (fun u ↦
        multiBlockMatBlockTrace (canonicalMultiBlockCointegralWeight hN hMe L) u 1)
        b t ⟨z, j₀⟩ ⟨z, j₀⟩ =
      canonicalMultiBlockGlobalDim hN hMe L z := by
    simp only [multiBlockDiagScalar, multiBlockMatBlockTrace, canonicalMultiBlockGlobalDim,
      Pi.one_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply, ↓reduceDIte, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun l₁ _ ↦ by
        rw [Fintype.sum_eq_single l₁ (fun _ hl ↦ by simp [Ne.symm hl])]; simp
  exact hLHS.symm.trans (h.trans hRHS)
end CanonicalCointegralProperties
end MPSTensor.MPOSymmetry
