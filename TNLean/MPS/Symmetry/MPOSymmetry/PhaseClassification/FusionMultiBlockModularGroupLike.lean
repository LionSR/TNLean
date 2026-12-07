/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockCoalgebraAntipode

/-!
# Weak-Hopf Cointegrals, Fourier Transform, and Modular Group-Like Element

Constructs the dual convolution algebra, canonical right and left weak-Hopf cointegrals, right
Fourier transform `θ_R`, and modular group-like element `A_{u → z}` for any invertible solution `L`
of `MultiBlockCoupledPentagon F` over a fusion ring (Böhm–Nill–Szlachányi 1999;
Etingof–Nikshych–Ostrik 2005, Thm. 2.3):

* `MultiBlockWeakHopfData.dualConv`, `dualConv_assoc`, `dualConv_comp_antipode`: associative dual
  convolution on `H*` with anti-multiplicative dual antipode `(f * g) ∘ S = (g ∘ S) * (f ∘ S)`.
* `MultiBlockWeakHopfData.rightCoint`, `leftCoint`, `leftCoint_eq_trace_pivotalMatInv`,
  `dualConv_rightCoint`, `leftCoint_dualConv`: canonical right cointegral (lifting
  `multiBlockMatPartialTraceRight_coprod_canonical`) and mirror left cointegral
  `ρ^L_{t, u}(X) = ρ^R_{u, t}(S(X)) = ∑_a γ_{ā}⁻¹ Tr(G_{a, t, u}⁻¹ X_{a, (t, u), (t, u)})`.
* `MultiBlockWeakHopfData.weakHopfIntegral`, `thetaR`, `thetaRInv`, `thetaR_thetaRInv`,
  `modularBlock`, `thetaR_leftCoint`, `dualConv_leftCoint`, `coprod_modularBlock`,
  `modularGroupLike_coprod`: the two-sided integral `Λ_e`, surjective Fourier transform `θ_R`,
  `θ_R(ρ^L_{z, u}) = A_{u → z}` with `A_{a, u, z} = (γ_{ā} / γ_a) G_{a, u, z}²`, and
  group-likeness `Δ_H(A_{u → z}) = ∑_w kron(A_{w → z}, A_{u → w})`.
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

/-- Dual convolution `(f * g)(X) = ∑ c^X_{p,q} f(E_p) g(E_q)`. -/
def dualConv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (f g : MultiBlockWeakHopfAlg M → ℂ) (X : MultiBlockWeakHopfAlg M) : ℂ :=
  ∑ p, ∑ q, hd.coprodCoeff X p q * f (mbWeakHopfUnit p) * g (mbWeakHopfUnit q)

theorem dualConv_assoc (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (f g h : MultiBlockWeakHopfAlg M → ℂ) (X : MultiBlockWeakHopfAlg M) :
    hd.dualConv (hd.dualConv f g) h X = hd.dualConv f (hd.dualConv g h) X := by
  dsimp only [dualConv]
  have hL : (∑ u, ∑ w, hd.coprodCoeff X u w *
      (∑ p, ∑ q, hd.coprodCoeff (mbWeakHopfUnit u) p q * f (mbWeakHopfUnit p) *
        g (mbWeakHopfUnit q)) * h (mbWeakHopfUnit w)) =
      ∑ p, ∑ q, ∑ w, (∑ u, hd.coprodCoeff X u w * hd.coprodCoeff (mbWeakHopfUnit u) p q) *
        (f (mbWeakHopfUnit p) * g (mbWeakHopfUnit q) * h (mbWeakHopfUnit w)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    have h1 : ∀ u, (∑ w, ∑ p, ∑ q,
        hd.coprodCoeff X u w * (hd.coprodCoeff (mbWeakHopfUnit u) p q * f (mbWeakHopfUnit p) *
          g (mbWeakHopfUnit q)) * h (mbWeakHopfUnit w)) =
        ∑ p, ∑ q, ∑ w,
        hd.coprodCoeff X u w * hd.coprodCoeff (mbWeakHopfUnit u) p q *
          (f (mbWeakHopfUnit p) * g (mbWeakHopfUnit q) * h (mbWeakHopfUnit w)) := fun u ↦ by
      refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [h1]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  have hR : (∑ p, ∑ v, hd.coprodCoeff X p v * f (mbWeakHopfUnit p) *
      ∑ q, ∑ w, hd.coprodCoeff (mbWeakHopfUnit v) q w * g (mbWeakHopfUnit q) *
        h (mbWeakHopfUnit w)) =
      ∑ p, ∑ q, ∑ w, (∑ v, hd.coprodCoeff X p v * hd.coprodCoeff (mbWeakHopfUnit v) q w) *
        (f (mbWeakHopfUnit p) * g (mbWeakHopfUnit q) * h (mbWeakHopfUnit w)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL, hR]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun w _ ↦ by rw [hd.coprodCoeff_coassoc X p q w]

/-- Anti-multiplicativity of `S*` on dual convolution: `(f * g)(S(X)) = ((g ∘ S) * (f ∘ S))(X)`. -/
theorem dualConv_comp_antipode (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    {f g : MultiBlockWeakHopfAlg M → ℂ}
    (hf : ∀ X, f X = ∑ u, mbWeakHopfDual u X * f (mbWeakHopfUnit u))
    (hg : ∀ X, g X = ∑ u, mbWeakHopfDual u X * g (mbWeakHopfUnit u))
    (X : MultiBlockWeakHopfAlg M) :
    hd.dualConv f g (hd.antipode X) =
      hd.dualConv (fun Y ↦ g (hd.antipode Y)) (fun Y ↦ f (hd.antipode Y)) X := by
  dsimp only [dualConv]
  have hcoeff : ∀ p q, hd.coprodCoeff (hd.antipode X) p q =
      ∑ u, ∑ v, hd.coprodCoeff X u v *
        mbWeakHopfDual p (hd.antipode (mbWeakHopfUnit v)) *
        mbWeakHopfDual q (hd.antipode (mbWeakHopfUnit u)) := fun p q ↦ by
    have h := congrFun (congrFun (hd.coprod_antipode X p.1 q.1) (p.2.1, q.2.1)) (p.2.2, q.2.2)
    simpa [coprodCoeff, antipodeSwapCoprod, Matrix.sum_apply, Matrix.smul_apply, mbWeakHopfKron,
      mbWeakHopfDual, mul_assoc] using h
  simp_rw [hcoeff, Finset.sum_mul]
  have hsw : (∑ p, ∑ q, ∑ u, ∑ v,
      hd.coprodCoeff X u v * mbWeakHopfDual p (hd.antipode (mbWeakHopfUnit v)) *
        mbWeakHopfDual q (hd.antipode (mbWeakHopfUnit u)) * f (mbWeakHopfUnit p) *
        g (mbWeakHopfUnit q)) =
      ∑ u, ∑ v, hd.coprodCoeff X u v *
        (∑ q, mbWeakHopfDual q (hd.antipode (mbWeakHopfUnit u)) * g (mbWeakHopfUnit q)) *
        (∑ p, mbWeakHopfDual p (hd.antipode (mbWeakHopfUnit v)) * f (mbWeakHopfUnit p)) := by
    have h1 : ∀ p, (∑ q, ∑ u, ∑ v,
        hd.coprodCoeff X u v * mbWeakHopfDual p (hd.antipode (mbWeakHopfUnit v)) *
          mbWeakHopfDual q (hd.antipode (mbWeakHopfUnit u)) * f (mbWeakHopfUnit p) *
          g (mbWeakHopfUnit q)) =
        ∑ u, ∑ v, ∑ q,
        hd.coprodCoeff X u v * mbWeakHopfDual p (hd.antipode (mbWeakHopfUnit v)) *
          mbWeakHopfDual q (hd.antipode (mbWeakHopfUnit u)) * f (mbWeakHopfUnit p) *
          g (mbWeakHopfUnit q) := fun p ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    simp_rw [h1]
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Finset.mul_sum]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsw]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    rw [← hf, ← hg]

/-- Canonical right cointegral functional `ρ^R_{u, t}(X) = ∑_c Tr(Ũ_{c,u,t} X_{c,(u,t),(u,t)})`. -/
def rightCoint (hd : MultiBlockWeakHopfData Nf M e dual F L K) (u t : Fin s)
    (X : MultiBlockWeakHopfAlg M) : ℂ :=
  ∑ c : Fin r, ∑ k₁ : Fin (M c u t), ∑ k₂ : Fin (M c u t),
    canonicalMultiBlockCointegralWeight hd.hN hd.hMe L c u t k₂ k₁ * X c ⟨u, t, k₁⟩ ⟨u, t, k₂⟩

/-- Mirror left cointegral functional `ρ^L_{t, u}(X) = ρ^R_{u, t}(S(X))`. -/
def leftCoint (hd : MultiBlockWeakHopfData Nf M e dual F L K) (t u : Fin s)
    (X : MultiBlockWeakHopfAlg M) : ℂ :=
  hd.rightCoint u t (hd.antipode X)

private theorem rightCoint_linear (hd : MultiBlockWeakHopfData Nf M e dual F L K) (u t : Fin s)
    (X : MultiBlockWeakHopfAlg M) :
    hd.rightCoint u t X = ∑ p, mbWeakHopfDual p X * hd.rightCoint u t (mbWeakHopfUnit p) := by
  dsimp only [rightCoint]
  simp_rw [Finset.mul_sum]
  have h1 : (∑ p : MultiBlockWeakHopfBasisIdx M, ∑ c : Fin r, ∑ k₁ : Fin (M c u t),
      ∑ k₂ : Fin (M c u t), mbWeakHopfDual p X *
        (canonicalMultiBlockCointegralWeight hd.hN hd.hMe L c u t k₂ k₁ *
          mbWeakHopfUnit p c ⟨u, t, k₁⟩ ⟨u, t, k₂⟩)) =
      ∑ c : Fin r, ∑ k₁ : Fin (M c u t), ∑ k₂ : Fin (M c u t),
        ∑ p : MultiBlockWeakHopfBasisIdx M, mbWeakHopfDual p X *
          (canonicalMultiBlockCointegralWeight hd.hN hd.hMe L c u t k₂ k₁ *
            mbWeakHopfUnit p c ⟨u, t, k₁⟩ ⟨u, t, k₂⟩) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  rw [h1]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k₁ _ ↦
    Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [Finset.sum_eq_single (⟨c, ⟨u, t, k₁⟩, ⟨u, t, k₂⟩⟩ : MultiBlockWeakHopfBasisIdx M)
    (fun p _ hp ↦ by simp [mbWeakHopfUnit_apply, hp]) (by simp)]
  simp only [mbWeakHopfUnit_apply, ↓reduceIte, mbWeakHopfDual]; ring

/-- Explicit trace formula for `leftCoint`:
`ρ^L_{t, u}(X) = ∑_a γ_{ā}⁻¹ Tr(G_{a, t, u}⁻¹ X_{a, (t, u), (t, u)})`. -/
theorem leftCoint_eq_trace_pivotalMatInv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (t u : Fin s) (X : MultiBlockWeakHopfAlg M) :
    hd.leftCoint t u X = ∑ a : Fin r, (hd.γ (dual a))⁻¹ *
      ∑ k₁ : Fin (M a t u), ∑ k₂ : Fin (M a t u),
        hd.pivotalMatInv a t u k₂ k₁ * X a ⟨t, u, k₁⟩ ⟨t, u, k₂⟩ := by
  dsimp only [leftCoint, rightCoint]
  have h1 : ∀ c : Fin r, (∑ k₁ : Fin (M c u t), ∑ k₂ : Fin (M c u t),
      canonicalMultiBlockCointegralWeight hd.hN hd.hMe L c u t k₂ k₁ *
        hd.antipode X c ⟨u, t, k₁⟩ ⟨u, t, k₂⟩) =
      (hd.γ c)⁻¹ * ∑ j₁ : Fin (M (dual c) t u), ∑ j₂ : Fin (M (dual c) t u),
        hd.pivotalMatInv (dual c) t u j₂ j₁ * X (dual c) ⟨t, u, j₁⟩ ⟨t, u, j₂⟩ := fun c ↦ by
    have hconj : hd.Ci c t u *ₘ hd.pivotalMat c u t *ₘ multiBlockPairC hd.hN hd.hMe L c t u =
        (hd.pivotalMatInv (dual c) t u)ᵀ := by
      rw [← hd.pivotalMatInv_dual_conj c u t]
      calc hd.Ci c t u *ₘ (multiBlockPairC hd.hN hd.hMe L c t u *ₘ
              (hd.pivotalMatInv (dual c) t u)ᵀ *ₘ hd.Ci c t u) *ₘ
              multiBlockPairC hd.hN hd.hMe L c t u
          = (hd.Ci c t u *ₘ multiBlockPairC hd.hN hd.hMe L c t u) *ₘ
              (hd.pivotalMatInv (dual c) t u)ᵀ *ₘ
              (hd.Ci c t u *ₘ multiBlockPairC hd.hN hd.hMe L c t u) := by
            simp only [Matrix.mul_assoc]
        _ = (hd.pivotalMatInv (dual c) t u)ᵀ := by
            rw [hd.hCiC c t u, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hd.canonicalMultiBlockCointegralWeight_eq_pivotalMat c u t, Matrix.smul_apply,
      smul_eq_mul, antipode, mul_inv_cancel₀ (hd.hlam t), one_mul]
    simp only [Finset.mul_sum]
    have hsw : (∑ k₁ : Fin (M c u t), ∑ k₂ : Fin (M c u t),
        ∑ j₁ : Fin (M (dual c) t u), ∑ j₂ : Fin (M (dual c) t u),
          (hd.γ c)⁻¹ * hd.pivotalMat c u t k₂ k₁ *
            (multiBlockPairC hd.hN hd.hMe L c t u k₁ j₁ *
              X (dual c) ⟨t, u, j₂⟩ ⟨t, u, j₁⟩ * hd.Ci c t u j₂ k₂)) =
        ∑ j₂ : Fin (M (dual c) t u), ∑ j₁ : Fin (M (dual c) t u),
          (hd.γ c)⁻¹ * ((hd.Ci c t u *ₘ hd.pivotalMat c u t *ₘ
            multiBlockPairC hd.hN hd.hMe L c t u) j₂ j₁ * X (dual c) ⟨t, u, j₂⟩ ⟨t, u, j₁⟩) := by
      have ha : ∀ k₁ k₂, (∑ j₁ : Fin (M (dual c) t u), ∑ j₂ : Fin (M (dual c) t u),
          (hd.γ c)⁻¹ * hd.pivotalMat c u t k₂ k₁ *
            (multiBlockPairC hd.hN hd.hMe L c t u k₁ j₁ *
              X (dual c) ⟨t, u, j₂⟩ ⟨t, u, j₁⟩ * hd.Ci c t u j₂ k₂)) =
          ∑ j₂ : Fin (M (dual c) t u), ∑ j₁ : Fin (M (dual c) t u),
          (hd.γ c)⁻¹ * (hd.Ci c t u j₂ k₂ * hd.pivotalMat c u t k₂ k₁ *
            multiBlockPairC hd.hN hd.hMe L c t u k₁ j₁ * X (dual c) ⟨t, u, j₂⟩ ⟨t, u, j₁⟩) :=
        fun k₁ k₂ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring)
      simp_rw [ha]
      have hb : ∀ k₁, (∑ k₂, ∑ j₂, ∑ j₁, (hd.γ c)⁻¹ * (hd.Ci c t u j₂ k₂ *
          hd.pivotalMat c u t k₂ k₁ * multiBlockPairC hd.hN hd.hMe L c t u k₁ j₁ *
          X (dual c) ⟨t, u, j₂⟩ ⟨t, u, j₁⟩)) =
          ∑ j₂, ∑ j₁, ∑ k₂, (hd.γ c)⁻¹ * (hd.Ci c t u j₂ k₂ * hd.pivotalMat c u t k₂ k₁ *
          multiBlockPairC hd.hN hd.hMe L c t u k₁ j₁ * X (dual c) ⟨t, u, j₂⟩ ⟨t, u, j₁⟩) :=
        fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
      simp_rw [hb]
      refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
      refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hsw]; simp_rw [hconj, Matrix.transpose_apply]
  simp_rw [h1]
  have hbij : Function.Bijective dual :=
    Function.Involutive.bijective hd.hN.dual_dual
  refine (Fintype.sum_bijective dual hbij _ _ fun a ↦ ?_).symm
  have haux : ∀ (a' : Fin r) (ha : a' = a),
      (∑ j₁ : Fin (M a' t u), ∑ j₂ : Fin (M a' t u),
        hd.pivotalMatInv a' t u j₂ j₁ * X a' ⟨t, u, j₁⟩ ⟨t, u, j₂⟩) =
      ∑ k₁ : Fin (M a t u), ∑ k₂ : Fin (M a t u),
        hd.pivotalMatInv a t u k₂ k₁ * X a ⟨t, u, k₁⟩ ⟨t, u, k₂⟩ := by
    intro a' ha; subst ha; rfl
  rw [haux (dual (dual a)) (hd.hN.dual_dual a)]

private theorem leftCoint_linear (hd : MultiBlockWeakHopfData Nf M e dual F L K) (t u : Fin s)
    (X : MultiBlockWeakHopfAlg M) :
    hd.leftCoint t u X = ∑ p, mbWeakHopfDual p X * hd.leftCoint t u (mbWeakHopfUnit p) := by
  simp_rw [hd.leftCoint_eq_trace_pivotalMatInv, Finset.mul_sum]
  have h1 : (∑ p : MultiBlockWeakHopfBasisIdx M, ∑ a : Fin r, ∑ k₁ : Fin (M a t u),
      ∑ k₂ : Fin (M a t u), mbWeakHopfDual p X * ((hd.γ (dual a))⁻¹ *
        (hd.pivotalMatInv a t u k₂ k₁ * mbWeakHopfUnit p a ⟨t, u, k₁⟩ ⟨t, u, k₂⟩))) =
      ∑ a : Fin r, ∑ k₁ : Fin (M a t u), ∑ k₂ : Fin (M a t u),
        ∑ p : MultiBlockWeakHopfBasisIdx M, mbWeakHopfDual p X * ((hd.γ (dual a))⁻¹ *
          (hd.pivotalMatInv a t u k₂ k₁ * mbWeakHopfUnit p a ⟨t, u, k₁⟩ ⟨t, u, k₂⟩)) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  rw [h1]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k₁ _ ↦
    Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [Finset.sum_eq_single (⟨a, ⟨t, u, k₁⟩, ⟨t, u, k₂⟩⟩ : MultiBlockWeakHopfBasisIdx M)
    (fun p _ hp ↦ by simp [mbWeakHopfUnit_apply, hp]) (by simp)]
  simp only [mbWeakHopfUnit_apply, ↓reduceIte, mbWeakHopfDual]; ring

/-- Right cointegral convolution property, directly from
`multiBlockMatPartialTraceRight_coprod_canonical`. -/
theorem dualConv_rightCoint (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    {f : MultiBlockWeakHopfAlg M → ℂ}
    (hf : ∀ X, f X = ∑ p, mbWeakHopfDual p X * f (mbWeakHopfUnit p))
    (u t : Fin s) (Y : MultiBlockWeakHopfAlg M) :
    hd.dualConv f (hd.rightCoint u t) Y =
      ∑ z : Fin s, f (mbWeakHopfBlockProj M t z) * hd.rightCoint u z Y := by
  let U := canonicalMultiBlockCointegralWeight hd.hN hd.hMe L
  let Xu : MultiBlockExtAlg M := fun c x p q ↦
    if hx : x = u then Y c ⟨u, p.1, hx ▸ p.2⟩ ⟨u, q.1, hx ▸ q.2⟩ else 0
  have hPT := multiBlockMatPartialTraceRight_coprod_canonical hd.hN hd.hMe hd.hLK hd.hKL hd.hPent Xu
  let W : MultiBlockWeakHopfAlg M :=
    fun b p₁ p₂ ↦ ∑ q, hd.coprodCoeff Y ⟨b, p₁, p₂⟩ q * hd.rightCoint u t (mbWeakHopfUnit q)
  have hW : W = ∑ z : Fin s, hd.rightCoint u z Y • mbWeakHopfBlockProj M t z := by
    funext b; ext ⟨z₁, y₁, j₁⟩ ⟨z₂, y₂, j₂⟩
    have hLHS : W b ⟨z₁, y₁, j₁⟩ ⟨z₂, y₂, j₂⟩ =
        ∑ c : Fin r, ∑ k₁ : Fin (M c u t), ∑ k₂ : Fin (M c u t),
          U c u t k₂ k₁ *
            hd.coprod Y b c (⟨z₁, y₁, j₁⟩, ⟨u, t, k₁⟩) (⟨z₂, y₂, j₂⟩, ⟨u, t, k₂⟩) := by
      dsimp only [W, rightCoint]
      simp_rw [Finset.mul_sum]
      refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))).trans ?_
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k₁ _ ↦
        Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Finset.sum_eq_single (⟨c, ⟨u, t, k₁⟩, ⟨u, t, k₂⟩⟩ : MultiBlockWeakHopfBasisIdx M)
        (fun q _ hq ↦ by simp [mbWeakHopfUnit_apply, hq]) (by simp)]
      simp only [mbWeakHopfUnit_apply, ↓reduceIte, coprodCoeff]; ring
    rw [hLHS]
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      mbWeakHopfBlockProj]
    by_cases hz₁ : z₁ = t
    · subst hz₁; by_cases hz₂ : z₁ = z₂
      · subst hz₂
        have hEq := congrFun (congrFun (congrFun (congrFun hPT b) z₁) ⟨y₁, j₁⟩) ⟨y₂, j₂⟩
        dsimp only [multiBlockMatPartialTraceRight, multiBlockDiagScalar] at hEq
        have hsumU : (∑ c, ∑ x, ∑ k₁ : Fin (M c x z₁), ∑ k₂ : Fin (M c x z₁),
            U c x z₁ k₂ k₁ * multiBlockExtCoprod L K Xu b c x ⟨y₁, ⟨z₁, j₁, k₁⟩⟩
              ⟨y₂, ⟨z₁, j₂, k₂⟩⟩) =
            ∑ c, ∑ k₁ : Fin (M c u z₁), ∑ k₂ : Fin (M c u z₁),
              U c u z₁ k₂ k₁ *
                hd.coprod Y b c (⟨z₁, y₁, j₁⟩, ⟨u, z₁, k₁⟩) (⟨z₁, y₂, j₂⟩, ⟨u, z₁, k₂⟩) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_eq_single u (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by
              rw [multiBlockExtCoprod_apply]; simp [Xu, hx]) (by simp)]
          refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ congrArg _ ?_
          rw [multiBlockExtCoprod_apply]; simp only [Xu, coprod, ↓reduceDIte]
        rw [← hsumU, hEq]
        by_cases hy : y₁ = y₂
        · subst hy; by_cases hj : j₁ = j₂
          · subst hj; simp only [↓reduceDIte, ↓reduceIte]
            rw [Finset.sum_eq_single y₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
            simp only [and_self, ↓reduceIte, mul_one, multiBlockMatBlockTrace, rightCoint]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_eq_single u (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by simp [Xu, hx]) (by simp)]
            simp only [Xu, ↓reduceDIte]
          · simp only [↓reduceDIte, hj, ↓reduceIte]
            exact (Finset.sum_eq_zero fun _ _ ↦ by simp [hj]).symm
        · simp only [hy, ↓reduceDIte]
          have hne : (⟨z₁, y₁, j₁⟩ : MultiBlockWeakHopfIdx M b) ≠ ⟨z₁, y₂, j₂⟩ :=
            fun h ↦ hy (congrArg (fun u ↦ u.2.1) h)
          exact (Finset.sum_eq_zero fun _ _ ↦ by simp [hne]).symm
      · rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [coprod, Ne.symm hz₂]]
        have hne : (⟨z₁, y₁, j₁⟩ : MultiBlockWeakHopfIdx M b) ≠ ⟨z₂, y₂, j₂⟩ :=
          fun h ↦ hz₂ (congrArg Sigma.fst h)
        exact (Finset.sum_eq_zero fun _ _ ↦ by simp [hne]).symm
    · rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [coprod, hz₁]]
      exact (Finset.sum_eq_zero fun _ _ ↦ by simp [hz₁]).symm
  have hfW : hd.dualConv f (hd.rightCoint u t) Y = f W := by
    rw [hf W]; dsimp only [dualConv, W, mbWeakHopfDual]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfW, hW, hf]
  simp only [mbWeakHopfDual, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  conv_rhs => rw [hf (mbWeakHopfBlockProj M t z), Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [mbWeakHopfDual]; ring

/-- Mirror left cointegral convolution property:
`(ρ^L_{t, u} * g)(Y) = ∑_x g(P_{x → t}) ρ^L_{x, u}(Y)`. -/
theorem leftCoint_dualConv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    {g : MultiBlockWeakHopfAlg M → ℂ}
    (hg : ∀ X, g X = ∑ p, mbWeakHopfDual p X * g (mbWeakHopfUnit p))
    (t u : Fin s) (Y : MultiBlockWeakHopfAlg M) :
    hd.dualConv (hd.leftCoint t u) g Y =
      ∑ x : Fin s, g (mbWeakHopfBlockProj M x t) * hd.leftCoint x u Y := by
  let g' : MultiBlockWeakHopfAlg M → ℂ := fun Z ↦ g (hd.antipodeInv Z)
  have hg' : ∀ Z, g' Z = ∑ p, mbWeakHopfDual p Z * g' (mbWeakHopfUnit p) := fun Z ↦ by
    have hlin : hd.antipodeInv Z = ∑ p, mbWeakHopfDual p Z • hd.antipodeInv (mbWeakHopfUnit p) := by
      conv_lhs => rw [mbWeakHopfAlg_eq_sum_unit Z]
      dsimp only [antipodeInv]
      rw [hd.antipode_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hd.antipode_smul, mul_smul_comm, smul_mul_assoc]
    dsimp only [g']; rw [hlin, hg]
    simp only [mbWeakHopfDual, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_rhs => rw [hg (hd.antipodeInv (mbWeakHopfUnit p)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [mbWeakHopfDual]; ring
  have h1 := hd.dualConv_comp_antipode hg' (hd.rightCoint_linear u t) Y
  have h2 : (fun Z ↦ g' (hd.antipode Z)) = g := funext fun Z ↦ by
    dsimp only [g']; rw [hd.antipodeInv_antipode]
  have h3 : (fun Z ↦ hd.rightCoint u t (hd.antipode Z)) = hd.leftCoint t u := rfl
  rw [h2, h3] at h1
  rw [← h1, hd.dualConv_rightCoint hg' u t (hd.antipode Y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hP : hd.antipodeInv (mbWeakHopfBlockProj M t x) = mbWeakHopfBlockProj M x t := by
    rw [← hd.antipode_blockProj x t, hd.antipodeInv_antipode]
  dsimp only [g', leftCoint]; rw [hP]

/-- Two-sided weak-Hopf integral `Λ_e`, supported on channel `e` with entries `λ_{x₁} / λ_{x₂}`. -/
def weakHopfIntegral (hd : MultiBlockWeakHopfData Nf M e dual F L K) : MultiBlockWeakHopfAlg M :=
  fun f ⟨x₁, _, _⟩ ⟨x₂, _, _⟩ ↦ if f = e then hd.lam x₁ * (hd.lam x₂)⁻¹ else 0

/-- Explicit formula for `Δ_H(Λ_e)`. -/
theorem coprod_weakHopfIntegral (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (z₁ y₁ x₁ z₁' z₂ y₂ x₂ z₂' : Fin s)
    (i₁ : Fin (M a z₁ y₁)) (j₁ : Fin (M b x₁ z₁'))
    (i₂ : Fin (M a z₂ y₂)) (j₂ : Fin (M b x₂ z₂')) :
    hd.coprod hd.weakHopfIntegral a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩)
        (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) =
      if hz₁ : z₁ = z₁' then if hz₂ : z₂ = z₂' then
        if hb : b = dual a then if hx₁ : x₁ = y₁ then if hx₂ : x₂ = y₂ then
          hd.lam x₁ * (hd.lam x₂)⁻¹ *
            multiBlockPairC hd.hN hd.hMe L a x₁ z₁ (hx₁ ▸ i₁) (hb ▸ hz₁ ▸ j₁) *
            multiBlockPairB hd.hN hd.hMe K a x₂ z₂ (hb ▸ hz₂ ▸ j₂) (hx₂ ▸ i₂)
        else 0 else 0 else 0 else 0 else 0 := by
  dsimp only [coprod]
  by_cases hz₁ : z₁ = z₁'
  · subst hz₁; by_cases hz₂ : z₂ = z₂'
    · subst hz₂; simp only [↓reduceDIte]
      rw [Finset.sum_eq_single e (fun f _ hf ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [weakHopfIntegral, hf]) (by simp)]
      by_cases hb : b = dual a
      · subst hb; by_cases hx₁ : x₁ = y₁
        · subst hx₁; by_cases hx₂ : x₂ = y₂
          · subst hx₂; simp only [↓reduceDIte]
            have hN1 : Nf a (dual a) e = 1 := by rw [hd.hN.apply_unit]; simp
            have hM1 : M e x₁ x₁ = 1 := by rw [hd.hMe]; simp
            have hM2 : M e x₂ x₂ = 1 := by rw [hd.hMe]; simp
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (Nf a (dual a) e))
              (fun μ _ hμ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
                absurd (Fin.ext (by have := μ.isLt; omega)) hμ) (by simp)]
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (M e x₁ x₁))
              (fun l _ hl ↦ Finset.sum_eq_zero fun _ _ ↦
                absurd (Fin.ext (by have := l.isLt; omega)) hl) (by simp)]
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (M e x₂ x₂))
              (fun l _ hl ↦ absurd (Fin.ext (by have := l.isLt; omega)) hl) (by simp)]
            simp only [weakHopfIntegral, ↓reduceIte, multiBlockPairC, multiBlockPairB]; ring
          · simp only [↓reduceDIte, hx₂]
            refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun l₂ _ ↦ ?_
            have h0 : M e x₂ y₂ = 0 := by rw [hd.hMe]; simp [hx₂]
            exact absurd l₂.isLt (by omega)
        · simp only [↓reduceDIte, hx₁]
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l₁ _ ↦ ?_
          have h0 : M e x₁ y₁ = 0 := by rw [hd.hMe]; simp [hx₁]
          exact absurd l₁.isLt (by omega)
      · simp only [hb, ↓reduceDIte]
        refine Finset.sum_eq_zero fun μ _ ↦ ?_
        have h0 : Nf a b e = 0 := by rw [hd.hN.apply_unit]; simp [hb]
        exact absurd μ.isLt (by omega)
    · simp [hz₂]
  · simp [hz₁]

/-- Normalization `ρ^L_{w, z}(Λ_e) = δ_{w, z}`. -/
theorem leftCoint_weakHopfIntegral (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (w z : Fin s) : hd.leftCoint w z hd.weakHopfIntegral = if w = z then 1 else 0 := by
  rw [hd.leftCoint_eq_trace_pivotalMatInv]
  rw [Finset.sum_eq_single e (fun a _ ha ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [weakHopfIntegral, ha])) (by simp)]
  by_cases hw : w = z
  · subst hw; simp only [↓reduceIte, hd.hN.dual_unit, hd.hγe, inv_one, one_mul]
    have hM : M e w w = 1 := by rw [hd.hMe]; simp
    let i0 : Fin (M e w w) := ⟨0, by omega⟩
    have hi0 : ∀ l : Fin (M e w w), l = i0 := fun l ↦ Fin.ext (by have := l.isLt; omega)
    rw [Finset.sum_eq_single i0 (fun l _ hl ↦ Finset.sum_eq_zero fun _ _ ↦
      absurd (hi0 l) hl) (by simp)]
    rw [Finset.sum_eq_single i0 (fun l _ hl ↦ absurd (hi0 l) hl) (by simp)]
    simp only [weakHopfIntegral, ↓reduceIte, mul_inv_cancel₀ (hd.hlam w), mul_one]
    have hGe : hd.pivotalMat e w w i0 i0 = 1 := by
      have h1 := hd.sum_trace_pivotalMat e w
      rw [hd.hN.dual_unit, hd.hγe, inv_one] at h1
      rw [Finset.sum_eq_single w (fun x _ hx ↦ by
        simp only [Matrix.trace, Matrix.diag]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have h0 : M e x w = 0 := by rw [hd.hMe]; simp [hx]
        exact absurd l.isLt (by omega)) (by simp)] at h1
      simp only [Matrix.trace, Matrix.diag] at h1
      rw [Finset.sum_eq_single i0 (fun l _ hl ↦ absurd (hi0 l) hl) (by simp)] at h1
      exact h1
    have hmul := congrFun (congrFun (hd.pivotalMatInv_mul e w w) i0) i0
    rw [Matrix.mul_apply, Finset.sum_eq_single i0 (fun l _ hl ↦ absurd (hi0 l) hl) (by simp)]
      at hmul
    simpa [hGe] using hmul
  · simp only [hw, ↓reduceIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
    have h0 : M e w z = 0 := by rw [hd.hMe]; simp [hw]
    exact absurd l.isLt (by omega)

/-- Right Fourier transform `θ_R(g) = (id ⊗ g)(Δ_H(Λ_e))`. -/
def thetaR (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (g : MultiBlockWeakHopfAlg M → ℂ) : MultiBlockWeakHopfAlg M :=
  fun a p₁ p₂ ↦ ∑ q, hd.coprodCoeff hd.weakHopfIntegral ⟨a, p₁, p₂⟩ q * g (mbWeakHopfUnit q)

private theorem thetaR_apply (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (g : MultiBlockWeakHopfAlg M → ℂ) (a : Fin r) (z₁ y₁ : Fin s) (i₁ : Fin (M a z₁ y₁))
    (z₂ y₂ : Fin s) (i₂ : Fin (M a z₂ y₂)) :
    hd.thetaR g a ⟨z₁, y₁, i₁⟩ ⟨z₂, y₂, i₂⟩ =
      hd.lam y₁ * (hd.lam y₂)⁻¹ *
        ∑ j₁ : Fin (M (dual a) y₁ z₁), ∑ j₂ : Fin (M (dual a) y₂ z₂),
          multiBlockPairC hd.hN hd.hMe L a y₁ z₁ i₁ j₁ *
            multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂ *
            g (mbWeakHopfUnit ⟨dual a, ⟨y₁, z₁, j₁⟩, ⟨y₂, z₂, j₂⟩⟩) := by
  dsimp only [thetaR]
  rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (dual a) (fun b _ hb ↦ Finset.sum_eq_zero fun ⟨_, _, _⟩ _ ↦
    Finset.sum_eq_zero fun ⟨_, _, _⟩ _ ↦ by
      simp [coprodCoeff, hd.coprod_weakHopfIntegral, hb]) (by simp)]
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_eq_single y₁ (fun x₁ _ hx₁ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [coprodCoeff, hd.coprod_weakHopfIntegral, hx₁]) (by simp),
    Finset.sum_eq_single z₁ (fun z₁' _ hz₁ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by
            simp [coprodCoeff, hd.coprod_weakHopfIntegral, Ne.symm hz₁]) (by simp)]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_eq_single y₂ (fun x₂ _ hx₂ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          simp [coprodCoeff, hd.coprod_weakHopfIntegral, hx₂]) (by simp),
    Finset.sum_eq_single z₂ (fun z₂' _ hz₂ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [coprodCoeff, hd.coprod_weakHopfIntegral, Ne.symm hz₂]) (by simp)]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  simp only [coprodCoeff, hd.coprod_weakHopfIntegral, ↓reduceDIte]; ring

/-- Explicit right-inverse functional `thetaRInv X : H → ℂ` satisfying `θ_R(thetaRInv X) = X`. -/
def thetaRInv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X Y : MultiBlockWeakHopfAlg M) : ℂ :=
  ∑ p : MultiBlockWeakHopfBasisIdx M,
    hd.lam p.2.2.1 * (hd.lam p.2.1.1)⁻¹ *
      (∑ i₁ : Fin (M (dual p.1) p.2.1.2.1 p.2.1.1),
        ∑ i₂ : Fin (M (dual p.1) p.2.2.2.1 p.2.2.1),
          hd.Ci (dual p.1) p.2.1.1 p.2.1.2.1
            (multiBlockDualCast hd.hN p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2) i₁ *
            X (dual p.1) ⟨p.2.1.2.1, p.2.1.1, i₁⟩ ⟨p.2.2.2.1, p.2.2.1, i₂⟩ *
            hd.Bi (dual p.1) p.2.2.1 p.2.2.2.1 i₂
              (multiBlockDualCast hd.hN p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) *
      mbWeakHopfDual p Y

private theorem thetaRInv_linear (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X Y : MultiBlockWeakHopfAlg M) :
    hd.thetaRInv X Y = ∑ p, mbWeakHopfDual p Y * hd.thetaRInv X (mbWeakHopfUnit p) := by
  dsimp only [thetaRInv]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by
    simp [mbWeakHopfDual, mbWeakHopfUnit_apply, hq.symm]) (by simp)]
  simp only [mbWeakHopfDual, mbWeakHopfUnit_apply, ↓reduceIte]; ring

/-- Surjectivity of `θ_R`: `θ_R(thetaRInv X) = X`. -/
theorem thetaR_thetaRInv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) : hd.thetaR (hd.thetaRInv X) = X := by
  funext a; ext ⟨z₁, y₁, i₁⟩ ⟨z₂, y₂, i₂⟩
  rw [hd.thetaR_apply]
  have hval : ∀ (j₁ : Fin (M (dual a) y₁ z₁)) (j₂ : Fin (M (dual a) y₂ z₂)),
      hd.thetaRInv X (mbWeakHopfUnit ⟨dual a, ⟨y₁, z₁, j₁⟩, ⟨y₂, z₂, j₂⟩⟩) =
        hd.lam y₂ * (hd.lam y₁)⁻¹ * ∑ k₁ : Fin (M a z₁ y₁), ∑ k₂ : Fin (M a z₂ y₂),
          hd.Ci a y₁ z₁ j₁ k₁ * X a ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ * hd.Bi a y₂ z₂ k₂ j₂ := by
    intro j₁ j₂; dsimp only [thetaRInv]
    rw [Finset.sum_eq_single (⟨dual a, ⟨y₁, z₁, j₁⟩, ⟨y₂, z₂, j₂⟩⟩ : MultiBlockWeakHopfBasisIdx M)
      (fun p _ hp ↦ by simp [mbWeakHopfDual, mbWeakHopfUnit_apply, hp.symm]) (by simp)]
    simp only [mbWeakHopfDual, mbWeakHopfUnit_apply, ↓reduceIte, mul_one]
    refine congrArg (hd.lam y₂ * (hd.lam y₁)⁻¹ * ·) ?_
    have haux : ∀ (a' : Fin r) (ha : a' = a)
        (j₁' : Fin (M (dual a') y₁ z₁)) (j₂' : Fin (M (dual a') y₂ z₂)),
        (∑ k₁ : Fin (M a' z₁ y₁), ∑ k₂ : Fin (M a' z₂ y₂),
          hd.Ci a' y₁ z₁ j₁' k₁ * X a' ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ * hd.Bi a' y₂ z₂ k₂ j₂') =
        ∑ k₁ : Fin (M a z₁ y₁), ∑ k₂ : Fin (M a z₂ y₂),
          hd.Ci a y₁ z₁ (finCongr (congrArg (fun d ↦ M (dual d) y₁ z₁) ha) j₁') k₁ *
            X a ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ *
            hd.Bi a y₂ z₂ k₂ (finCongr (congrArg (fun d ↦ M (dual d) y₂ z₂) ha) j₂') := by
      intro a' ha; subst ha; intro _ _; rfl
    simpa [multiBlockDualCast] using haux (dual (dual a)) (hd.hN.dual_dual a)
      (multiBlockDualCast hd.hN (dual a) y₁ z₁ j₁) (multiBlockDualCast hd.hN (dual a) y₂ z₂ j₂)
  simp_rw [hval]
  have hlam_c : ∀ u : ℂ, hd.lam y₁ * (hd.lam y₂)⁻¹ * (hd.lam y₂ * (hd.lam y₁)⁻¹ * u) = u :=
    fun u ↦ by
      have h1 : hd.lam y₁ * (hd.lam y₁)⁻¹ = 1 := mul_inv_cancel₀ (hd.hlam y₁)
      have h2 : (hd.lam y₂)⁻¹ * hd.lam y₂ = 1 := inv_mul_cancel₀ (hd.hlam y₂)
      linear_combination hd.lam y₁ * (hd.lam y₁)⁻¹ * u * h2 + u * h1
  have hmat : (∑ j₁ : Fin (M (dual a) y₁ z₁), ∑ j₂ : Fin (M (dual a) y₂ z₂),
      multiBlockPairC hd.hN hd.hMe L a y₁ z₁ i₁ j₁ *
        multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂ *
        (hd.lam y₂ * (hd.lam y₁)⁻¹ * ∑ k₁ : Fin (M a z₁ y₁), ∑ k₂ : Fin (M a z₂ y₂),
          hd.Ci a y₁ z₁ j₁ k₁ * X a ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ * hd.Bi a y₂ z₂ k₂ j₂)) =
      hd.lam y₂ * (hd.lam y₁)⁻¹ *
        ∑ k₁ : Fin (M a z₁ y₁), ∑ k₂ : Fin (M a z₂ y₂),
          (∑ j₁, multiBlockPairC hd.hN hd.hMe L a y₁ z₁ i₁ j₁ * hd.Ci a y₁ z₁ j₁ k₁) *
          X a ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ *
          (∑ j₂, hd.Bi a y₂ z₂ k₂ j₂ * multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂) := by
    have hinner : ∀ j₁ j₂, multiBlockPairC hd.hN hd.hMe L a y₁ z₁ i₁ j₁ *
        multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂ *
        (hd.lam y₂ * (hd.lam y₁)⁻¹ * ∑ k₁ : Fin (M a z₁ y₁), ∑ k₂ : Fin (M a z₂ y₂),
          hd.Ci a y₁ z₁ j₁ k₁ * X a ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ * hd.Bi a y₂ z₂ k₂ j₂) =
        ∑ k₁ : Fin (M a z₁ y₁), ∑ k₂ : Fin (M a z₂ y₂),
          hd.lam y₂ * (hd.lam y₁)⁻¹ *
            ((multiBlockPairC hd.hN hd.hMe L a y₁ z₁ i₁ j₁ * hd.Ci a y₁ z₁ j₁ k₁) *
              X a ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ *
              (hd.Bi a y₂ z₂ k₂ j₂ * multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂)) :=
      fun j₁ j₂ ↦ by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]
    have h1 : ∀ j₁, (∑ j₂, ∑ k₁, ∑ k₂, hd.lam y₂ * (hd.lam y₁)⁻¹ *
        ((multiBlockPairC hd.hN hd.hMe L a y₁ z₁ i₁ j₁ * hd.Ci a y₁ z₁ j₁ k₁) *
          X a ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ *
          (hd.Bi a y₂ z₂ k₂ j₂ * multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂))) =
        ∑ k₁, ∑ k₂, ∑ j₂, hd.lam y₂ * (hd.lam y₁)⁻¹ *
        ((multiBlockPairC hd.hN hd.hMe L a y₁ z₁ i₁ j₁ * hd.Ci a y₁ z₁ j₁ k₁) *
          X a ⟨z₁, y₁, k₁⟩ ⟨z₂, y₂, k₂⟩ *
          (hd.Bi a y₂ z₂ k₂ j₂ * multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂)) :=
      fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    simp_rw [h1]
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hmat, hlam_c]
  have hCC : ∀ k₁, (∑ j₁, multiBlockPairC hd.hN hd.hMe L a y₁ z₁ i₁ j₁ * hd.Ci a y₁ z₁ j₁ k₁) =
      if i₁ = k₁ then 1 else 0 := fun k₁ ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hd.hCCi a y₁ z₁) i₁) k₁
  have hBiB : ∀ k₂, (∑ j₂, hd.Bi a y₂ z₂ k₂ j₂ * multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂) =
      if k₂ = i₂ then 1 else 0 := fun k₂ ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hd.hBiB a y₂ z₂) k₂) i₂
  simp_rw [hCC, hBiB]
  rw [Finset.sum_eq_single i₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
        (by simp),
    Finset.sum_eq_single i₂ (fun _ _ h ↦ by simp [h]) (by simp)]
  simp

/-- Intertwining of `θ_R` with dual convolution: `θ_R(f * g) = (id ⊗ f)(Δ_H(θ_R(g)))`. -/
theorem thetaR_dualConv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (f g : MultiBlockWeakHopfAlg M → ℂ) (a : Fin r) (p₁ p₂ : MultiBlockWeakHopfIdx M a) :
    hd.thetaR (hd.dualConv f g) a p₁ p₂ =
      ∑ u, hd.coprodCoeff (hd.thetaR g) ⟨a, p₁, p₂⟩ u * f (mbWeakHopfUnit u) := by
  dsimp only [thetaR, dualConv]
  have h1 : (∑ q, hd.coprodCoeff hd.weakHopfIntegral ⟨a, p₁, p₂⟩ q *
      ∑ u, ∑ v, hd.coprodCoeff (mbWeakHopfUnit q) u v * f (mbWeakHopfUnit u) *
        g (mbWeakHopfUnit v)) =
      ∑ u, ∑ v, (∑ q, hd.coprodCoeff hd.weakHopfIntegral ⟨a, p₁, p₂⟩ q *
        hd.coprodCoeff (mbWeakHopfUnit q) u v) * f (mbWeakHopfUnit u) * g (mbWeakHopfUnit v) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]; simp_rw [← hd.coprodCoeff_coassoc hd.weakHopfIntegral]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hd.coprodCoeff_eq_sum (hd.thetaR g)]
  simp only [mbWeakHopfDual, thetaR, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Modular group-like element `A_{u → z} ∈ H`, supported on `(u → z)` with block
`(γ_{ā} / γ_a) G_{a, u, z}²`. -/
def modularBlock (hd : MultiBlockWeakHopfData Nf M e dual F L K) (u z : Fin s) :
    MultiBlockWeakHopfAlg M :=
  fun a ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩ ↦
    if h : x₁ = u ∧ y₁ = z ∧ x₂ = u ∧ y₂ = z then
      hd.γ (dual a) * (hd.γ a)⁻¹ *
        (hd.pivotalMat a u z *ₘ hd.pivotalMat a u z)
          (h.1 ▸ h.2.1 ▸ i₁) (h.2.2.1 ▸ h.2.2.2 ▸ i₂)
    else 0

/-- Exact Fourier image of the left cointegral: `θ_R(ρ^L_{z, u}) = A_{u → z}`. -/
theorem thetaR_leftCoint (hd : MultiBlockWeakHopfData Nf M e dual F L K) (z u : Fin s) :
    hd.thetaR (hd.leftCoint z u) = hd.modularBlock u z := by
  funext a; ext ⟨z₁, y₁, i₁⟩ ⟨z₂, y₂, i₂⟩
  rw [hd.thetaR_apply]; dsimp only [modularBlock]
  have hval : ∀ (j₁ : Fin (M (dual a) y₁ z₁)) (j₂ : Fin (M (dual a) y₂ z₂)),
      hd.leftCoint z u (mbWeakHopfUnit ⟨dual a, ⟨y₁, z₁, j₁⟩, ⟨y₂, z₂, j₂⟩⟩) =
        if h : z₁ = u ∧ y₁ = z ∧ z₂ = u ∧ y₂ = z then
          (hd.γ a)⁻¹ * (hd.pivotalMatInv (dual a) z u)ᵀ
            (h.2.1 ▸ h.1 ▸ j₁) (h.2.2.2 ▸ h.2.2.1 ▸ j₂) else 0 := fun j₁ j₂ ↦ by
    rw [hd.leftCoint_eq_trace_pivotalMatInv]
    rw [Finset.sum_eq_single (dual a) (fun b _ hb ↦ mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [mbWeakHopfUnit_apply, hb.symm])) (by simp)]
    rw [hd.hN.dual_dual]
    by_cases h : z₁ = u ∧ y₁ = z ∧ z₂ = u ∧ y₂ = z
    · rcases h with ⟨h1, h2, h3, h4⟩; subst h1 h2 h3 h4; simp only [and_self, ↓reduceDIte]
      rw [Finset.sum_eq_single j₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [mbWeakHopfUnit_apply, Ne.symm h]) (by simp),
        Finset.sum_eq_single j₂ (fun _ _ h ↦ by simp [mbWeakHopfUnit_apply, Ne.symm h]) (by simp)]
      simp [mbWeakHopfUnit_apply, Matrix.transpose_apply]
    · simp only [h, ↓reduceDIte]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k₁ _ ↦
        Finset.sum_eq_zero fun k₂ _ ↦ ?_)
      have hne : (⟨dual a, ⟨y₁, z₁, j₁⟩, ⟨y₂, z₂, j₂⟩⟩ : MultiBlockWeakHopfBasisIdx M) ≠
          ⟨dual a, ⟨z, u, k₁⟩, ⟨z, u, k₂⟩⟩ := fun heq ↦ h <| by
        have h1 := congrArg (fun t : MultiBlockWeakHopfBasisIdx M ↦ t.2.1.1) heq
        have h2 := congrArg (fun t : MultiBlockWeakHopfBasisIdx M ↦ t.2.1.2.1) heq
        have h3 := congrArg (fun t : MultiBlockWeakHopfBasisIdx M ↦ t.2.2.1) heq
        have h4 := congrArg (fun t : MultiBlockWeakHopfBasisIdx M ↦ t.2.2.2.1) heq
        exact ⟨h2, h1, h4, h3⟩
      simp [mbWeakHopfUnit_apply, hne]
  simp_rw [hval]
  by_cases h : z₁ = u ∧ y₁ = z ∧ z₂ = u ∧ y₂ = z
  · rcases h with ⟨h1, h2, h3, h4⟩; subst h1 h2 h3 h4
    simp only [and_self, ↓reduceDIte, mul_inv_cancel₀ (hd.hlam y₂), one_mul]
    have hmat : multiBlockPairC hd.hN hd.hMe L a y₂ z₂ *ₘ
        (hd.pivotalMatInv (dual a) y₂ z₂)ᵀ *ₘ multiBlockPairB hd.hN hd.hMe K a y₂ z₂ =
        hd.γ (dual a) • (hd.pivotalMat a z₂ y₂ *ₘ hd.pivotalMat a z₂ y₂) := by
      have hC : multiBlockPairC hd.hN hd.hMe L a y₂ z₂ *ₘ
          (hd.pivotalMatInv (dual a) y₂ z₂)ᵀ =
          hd.pivotalMat a z₂ y₂ *ₘ multiBlockPairC hd.hN hd.hMe L a y₂ z₂ := by
        calc multiBlockPairC hd.hN hd.hMe L a y₂ z₂ *ₘ (hd.pivotalMatInv (dual a) y₂ z₂)ᵀ
            = multiBlockPairC hd.hN hd.hMe L a y₂ z₂ *ₘ (hd.pivotalMatInv (dual a) y₂ z₂)ᵀ *ₘ
                (hd.Ci a y₂ z₂ *ₘ multiBlockPairC hd.hN hd.hMe L a y₂ z₂) := by
              rw [hd.hCiC, Matrix.mul_one]
          _ = (multiBlockPairC hd.hN hd.hMe L a y₂ z₂ *ₘ (hd.pivotalMatInv (dual a) y₂ z₂)ᵀ *ₘ
                hd.Ci a y₂ z₂) *ₘ multiBlockPairC hd.hN hd.hMe L a y₂ z₂ := by
              simp only [Matrix.mul_assoc]
          _ = hd.pivotalMat a z₂ y₂ *ₘ multiBlockPairC hd.hN hd.hMe L a y₂ z₂ := by
              rw [hd.pivotalMatInv_dual_conj]
      rw [hC, hd.pairB_eq_smul_pairCDualInv_transpose a z₂ y₂, Matrix.mul_smul, Matrix.mul_assoc]
      have hG : (hd.lam y₂ * (hd.lam z₂)⁻¹ * hd.γ (dual a)) •
          (hd.pivotalMat a z₂ y₂ *ₘ (multiBlockPairC hd.hN hd.hMe L a y₂ z₂ *ₘ
            (hd.pairCDualInv a z₂ y₂)ᵀ)) =
          hd.γ (dual a) • (hd.pivotalMat a z₂ y₂ *ₘ hd.pivotalMat a z₂ y₂) := by
        conv_rhs => rhs; arg 2; rw [pivotalMat]
        rw [Matrix.mul_smul, smul_smul]; congr 1; ring
      exact hG
    have hent := congrFun (congrFun hmat i₁) i₂
    rw [Matrix.mul_apply] at hent; simp_rw [Matrix.mul_apply] at hent
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.sum_mul] at hent
    calc (∑ j₁, ∑ j₂, multiBlockPairC hd.hN hd.hMe L a y₂ z₂ i₁ j₁ *
            multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂ *
            ((hd.γ a)⁻¹ * (hd.pivotalMatInv (dual a) y₂ z₂)ᵀ j₁ j₂))
        = (hd.γ a)⁻¹ * ∑ j₂, ∑ j₁, multiBlockPairC hd.hN hd.hMe L a y₂ z₂ i₁ j₁ *
            (hd.pivotalMatInv (dual a) y₂ z₂)ᵀ j₁ j₂ *
            multiBlockPairB hd.hN hd.hMe K a y₂ z₂ j₂ i₂ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (hd.γ a)⁻¹ * (hd.γ (dual a) * (hd.pivotalMat a z₂ y₂ *ₘ hd.pivotalMat a z₂ y₂) i₁ i₂) :=
          congrArg _ hent
      _ = _ := by ring
  · simp [h]

/-- Right convolution with `leftCoint`: `(f * ρ^L_{z, u})(X) = ∑_x f(A_{u → x}) ρ^L_{z, x}(X)`. -/
theorem dualConv_leftCoint (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    {f : MultiBlockWeakHopfAlg M → ℂ}
    (hf : ∀ X, f X = ∑ p, mbWeakHopfDual p X * f (mbWeakHopfUnit p))
    (z u : Fin s) (X : MultiBlockWeakHopfAlg M) :
    hd.dualConv f (hd.leftCoint z u) X =
      ∑ x : Fin s, f (hd.modularBlock u x) * hd.leftCoint z x X := by
  let g := hd.thetaRInv X
  have hg : ∀ Y, g Y = ∑ p, mbWeakHopfDual p Y * g (mbWeakHopfUnit p) := hd.thetaRInv_linear X
  have hX : hd.thetaR g = X := hd.thetaR_thetaRInv X
  have hEval : ∀ x : Fin s, hd.leftCoint z x X = g (mbWeakHopfBlockProj M x z) := fun x ↦ by
    have h1 : hd.leftCoint z x X = hd.dualConv (hd.leftCoint z x) g hd.weakHopfIntegral := by
      rw [← hX, hd.leftCoint_linear z x]
      dsimp only [dualConv, mbWeakHopfDual, thetaR]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hd.leftCoint_dualConv hg z x hd.weakHopfIntegral]
    simp_rw [hd.leftCoint_weakHopfIntegral]
    rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  have hConv : hd.thetaR (hd.dualConv (hd.leftCoint z u) g) =
      ∑ x : Fin s, g (mbWeakHopfBlockProj M x z) • hd.modularBlock u x := by
    have hfn : hd.dualConv (hd.leftCoint z u) g =
        fun Y ↦ ∑ x : Fin s, g (mbWeakHopfBlockProj M x z) * hd.leftCoint x u Y :=
      funext (hd.leftCoint_dualConv hg z u)
    funext a; ext p₁ p₂
    dsimp only [thetaR]; rw [hfn]
    simp only [Finset.mul_sum, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hd.thetaR_leftCoint x u]; dsimp only [thetaR]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hLHS : hd.dualConv f (hd.leftCoint z u) X =
      f (hd.thetaR (hd.dualConv (hd.leftCoint z u) g)) := by
    rw [hf (hd.thetaR _)]; dsimp only [dualConv, mbWeakHopfDual]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hd.thetaR_dualConv, hX, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS, hConv, hf]
  simp only [mbWeakHopfDual, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hEval x]; conv_rhs => rw [hf (hd.modularBlock u x), Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [mbWeakHopfDual]; ring

/-- **Group-likeness of the modular element:**
`Δ_H(A_{u → z}) = ∑_w kron(A_{w → z}, A_{u → w})`. -/
theorem coprod_modularBlock (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (u z : Fin s) (a b : Fin r) :
    hd.coprod (hd.modularBlock u z) a b =
      ∑ w : Fin s, mbWeakHopfKron (hd.modularBlock w z) (hd.modularBlock u w) a b := by
  ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
  let f : MultiBlockWeakHopfAlg M → ℂ := mbWeakHopfDual ⟨a, p₁, p₂⟩
  let g : MultiBlockWeakHopfAlg M → ℂ := mbWeakHopfDual ⟨b, q₁, q₂⟩
  have hf : ∀ X, f X = ∑ p, mbWeakHopfDual p X * f (mbWeakHopfUnit p) := fun X ↦ by
    rw [Finset.sum_eq_single (⟨a, p₁, p₂⟩ : MultiBlockWeakHopfBasisIdx M)
      (fun p _ hp ↦ by simp [f, mbWeakHopfDual, mbWeakHopfUnit_apply, hp]) (by simp)]
    simp [f, mbWeakHopfDual, mbWeakHopfUnit_apply]
  have hg : ∀ X, g X = ∑ q, mbWeakHopfDual q X * g (mbWeakHopfUnit q) := fun X ↦ by
    rw [Finset.sum_eq_single (⟨b, q₁, q₂⟩ : MultiBlockWeakHopfBasisIdx M)
      (fun q _ hq ↦ by simp [g, mbWeakHopfDual, mbWeakHopfUnit_apply, hq]) (by simp)]
    simp [g, mbWeakHopfDual, mbWeakHopfUnit_apply]
  have hfg : ∀ X, hd.dualConv f g X = hd.coprod X a b (p₁, q₁) (p₂, q₂) := fun X ↦ by
    dsimp only [dualConv]
    rw [Finset.sum_eq_single (⟨a, p₁, p₂⟩ : MultiBlockWeakHopfBasisIdx M)
      (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [f, mbWeakHopfDual, mbWeakHopfUnit_apply, hp]) (by simp),
      Finset.sum_eq_single (⟨b, q₁, q₂⟩ : MultiBlockWeakHopfBasisIdx M)
      (fun q _ hq ↦ by simp [g, mbWeakHopfDual, mbWeakHopfUnit_apply, hq]) (by simp)]
    simp [f, g, mbWeakHopfDual, mbWeakHopfUnit_apply, coprodCoeff]
  have hfg_lin : ∀ X, hd.dualConv f g X =
      ∑ p, mbWeakHopfDual p X * hd.dualConv f g (mbWeakHopfUnit p) := fun X ↦ by
    simp_rw [hfg]
    have h1 := hd.coprodCoeff_eq_sum X ⟨a, p₁, p₂⟩ ⟨b, q₁, q₂⟩
    simpa [coprodCoeff] using h1
  have hassoc := hd.dualConv_assoc f g (hd.leftCoint z u) hd.weakHopfIntegral
  rw [hd.dualConv_leftCoint hfg_lin z u hd.weakHopfIntegral] at hassoc
  simp_rw [hd.leftCoint_weakHopfIntegral] at hassoc
  rw [Finset.sum_eq_single z (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)] at hassoc
  simp only [↓reduceIte, mul_one, hfg] at hassoc
  have hRHS : hd.dualConv f (hd.dualConv g (hd.leftCoint z u)) hd.weakHopfIntegral =
      ∑ w : Fin s, hd.modularBlock w z a p₁ p₂ * hd.modularBlock u w b q₁ q₂ := by
    have hfn : hd.dualConv g (hd.leftCoint z u) =
        fun Y ↦ ∑ w : Fin s, g (hd.modularBlock u w) * hd.leftCoint z w Y :=
      funext (hd.dualConv_leftCoint hg z u)
    rw [hfn]; dsimp only [dualConv]
    simp_rw [Finset.mul_sum]
    have hsw : (∑ p, ∑ q, ∑ w : Fin s, hd.coprodCoeff hd.weakHopfIntegral p q *
        f (mbWeakHopfUnit p) * (g (hd.modularBlock u w) * hd.leftCoint z w (mbWeakHopfUnit q))) =
        ∑ w : Fin s, g (hd.modularBlock u w) *
          hd.dualConv f (hd.leftCoint z w) hd.weakHopfIntegral := by
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [dualConv]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsw]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hd.dualConv_leftCoint hf z w hd.weakHopfIntegral]
    simp_rw [hd.leftCoint_weakHopfIntegral]
    rw [Finset.sum_eq_single z (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
    simp only [↓reduceIte, mul_one, f, g, mbWeakHopfDual]; ring
  rw [hassoc, hRHS]; simp [Matrix.sum_apply, mbWeakHopfKron]

/-- Matrix form of modular group-likeness on `(a, b, u, z)`:
`L^{a,b}_{u,z} (⊕_c ((γ_{c*} / γ_c) G_{c,u,z}²) ⊗ I) K^{a,b}_{u,z} =
⊕_w (((γ_{a*} / γ_a) G_{a,w,z}²) ⊗ ((γ_{b*} / γ_b) G_{b,u,w}²))`. -/
theorem modularGroupLike_coprod (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a b : Fin r) (u z : Fin s)
    (w₁ w₂ : Fin s) (i₁ : Fin (M a w₁ z)) (j₁ : Fin (M b u w₁))
    (i₂ : Fin (M a w₂ z)) (j₂ : Fin (M b u w₂)) :
    (∑ c : Fin r, ∑ μ : Fin (Nf a b c), ∑ l₁ : Fin (M c u z), ∑ l₂ : Fin (M c u z),
      L a b u z ⟨w₁, i₁, j₁⟩ ⟨c, l₁, μ⟩ *
        (hd.γ (dual c) * (hd.γ c)⁻¹ * (hd.pivotalMat c u z *ₘ hd.pivotalMat c u z) l₁ l₂) *
        K a b u z ⟨c, l₂, μ⟩ ⟨w₂, i₂, j₂⟩) =
      if hw : w₁ = w₂ then
        (hd.γ (dual a) * (hd.γ a)⁻¹ *
          (hd.pivotalMat a w₁ z *ₘ hd.pivotalMat a w₁ z) i₁ (hw ▸ i₂)) *
        (hd.γ (dual b) * (hd.γ b)⁻¹ *
          (hd.pivotalMat b u w₁ *ₘ hd.pivotalMat b u w₁) j₁ (hw ▸ j₂))
      else 0 := by
  have h := congrFun (congrFun (hd.coprod_modularBlock u z a b)
    (⟨w₁, z, i₁⟩, ⟨u, w₁, j₁⟩)) (⟨w₂, z, i₂⟩, ⟨u, w₂, j₂⟩)
  simp only [coprod, ↓reduceDIte, modularBlock, and_self, Matrix.sum_apply, mbWeakHopfKron] at h
  rw [h]
  by_cases hw : w₁ = w₂
  · subst hw; simp only [↓reduceDIte]
    rw [Finset.sum_eq_single w₁ (fun w _ hne ↦ by simp [Ne.symm hne]) (by simp)]
    simp
  · simp only [hw, ↓reduceDIte]
    exact Finset.sum_eq_zero fun w _ ↦ by
      by_cases h1 : w₁ = w
      · subst h1; simp [Ne.symm hw]
      · simp [h1]

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
