/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockWeakHopfAntipode

/-!
# Coalgebra Anti-Homomorphism of the Multi-Block Weak-Hopf Antipode

Proves that the antipode `S` on the multi-block weak-Hopf algebra `MultiBlockWeakHopfAlg M`
is a coalgebra anti-homomorphism (Böhm–Nill–Szlachányi 1999; Etingof–Nikshych–Ostrik 2005,
Thm. 2.3):

* `MultiBlockWeakHopfData.coprod_zero`, `coprod_sum`, `coprod_smul_apply`:
  linearity helpers for the multi-block weak-Hopf coproduct.
* `MultiBlockWeakHopfData.coprod_srcProj`, `coprod_tgtProj`, `coprod_counitLeft`,
  `coprod_counitRight`: coproduct action on source/target projections and counit maps.
* `MultiBlockWeakHopfData.antipodeSwapCoprod` and `MultiBlockWeakHopfData.coprod_antipode`:
  `Δ_H(S(X)) = ∑ c^X_{p,q} kron(S(E_q), S(E_p))`, established via convolution associativity.
-/

open scoped BigOperators Matrix

noncomputable section

namespace MPSTensor.MPOSymmetry

namespace MultiBlockWeakHopfData

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
variable {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

theorem coprod_zero (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    hd.coprod 0 = 0 := by
  funext a b; ext p q; simp [coprod]

theorem coprod_smul_apply (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (α : ℂ) (X : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.coprod (α • X) a b = α • hd.coprod X a b := by
  rw [hd.coprod_smul]; rfl

theorem coprod_sum {ι : Type*} (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (S : Finset ι) (f : ι → MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.coprod (∑ i ∈ S, f i) a b = ∑ i ∈ S, hd.coprod (f i) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hd.coprod_zero]
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, hd.coprod_add,
        Pi.add_apply, Pi.add_apply, ih]

private theorem mul_srcProj_apply (X : MultiBlockWeakHopfAlg M) (x : Fin s) (a : Fin r)
    (p₁ p₂ : MultiBlockWeakHopfIdx M a) :
    (mbWeakHopfSrcProj M x * X) a p₁ p₂ = if p₁.1 = x then X a p₁ p₂ else 0 := by
  simp only [Pi.mul_apply, Matrix.mul_apply, mbWeakHopfSrcProj]
  rw [Finset.sum_eq_single p₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
  by_cases h : p₁.1 = x <;> simp [h]

private theorem mul_tgtProj_apply (X : MultiBlockWeakHopfAlg M) (y : Fin s) (a : Fin r)
    (p₁ p₂ : MultiBlockWeakHopfIdx M a) :
    (X * mbWeakHopfTgtProj M y) a p₁ p₂ = if p₂.2.1 = y then X a p₁ p₂ else 0 := by
  simp only [Pi.mul_apply, Matrix.mul_apply, mbWeakHopfTgtProj]
  rw [Finset.sum_eq_single p₂ (fun _ _ h ↦ by simp [h]) (by simp)]
  by_cases h : p₂.2.1 = y <;> simp [h]

private theorem sum_srcProj_eq_one : (∑ x : Fin s, mbWeakHopfSrcProj M x) = 1 := by
  funext f; ext p q
  simp only [Finset.sum_apply, Matrix.sum_apply, mbWeakHopfSrcProj, Pi.one_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]

private theorem sum_tgtProj_eq_one : (∑ y : Fin s, mbWeakHopfTgtProj M y) = 1 := by
  funext f; ext p q
  simp only [Finset.sum_apply, Matrix.sum_apply, mbWeakHopfTgtProj, Pi.one_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]

theorem coprod_srcProj (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (x : Fin s) (a b : Fin r) :
    hd.coprod (mbWeakHopfSrcProj M x) a b =
      hd.coprod 1 a b * mbWeakHopfKron 1 (mbWeakHopfSrcProj M x) a b := by
  ext ⟨⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩⟩ ⟨⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩⟩
  have hLHS : hd.coprod (mbWeakHopfSrcProj M x) a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩)
      (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) =
      if x₁ = x then hd.coprod 1 a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩)
        (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) else 0 := by
    dsimp only [coprod]
    by_cases h1 : z₁ = z₁'
    · by_cases h2 : z₂ = z₂'
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hx : x₁ = x
        · subst hx; simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [mbWeakHopfSrcProj, Pi.one_apply, Matrix.one_apply, and_true]
        · simp only [hx, ↓reduceIte]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
              simp [mbWeakHopfSrcProj, hx]
      · simp [h1, h2]
    · simp [h1]
  have hRHS : (hd.coprod 1 a b * mbWeakHopfKron 1 (mbWeakHopfSrcProj M x) a b)
      (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩) (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) =
      if x₂ = x then hd.coprod 1 a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩)
        (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (⟨z₂, y₂, i₂⟩ : MultiBlockWeakHopfIdx M a)
      (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [mbWeakHopfKron, hp]) (by simp)]
    rw [Finset.sum_eq_single (⟨x₂, z₂', j₂⟩ : MultiBlockWeakHopfIdx M b)
      (fun q _ hq ↦ by simp [mbWeakHopfKron, mbWeakHopfSrcProj, hq]) (by simp)]
    by_cases hx : x₂ = x <;> simp [mbWeakHopfKron, mbWeakHopfSrcProj, hx]
  rw [hLHS, hRHS]
  by_cases hx12 : x₁ = x₂
  · subst hx12; rfl
  · have h0 : hd.coprod 1 a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩) (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) = 0 := by
      rw [hd.coprod_one]; simp only [Matrix.sum_apply, mbWeakHopfKron, mbWeakHopfTgtProj]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      have hne : (⟨x₁, z₁', j₁⟩ : MultiBlockWeakHopfIdx M b) ≠ ⟨x₂, z₂', j₂⟩ :=
        fun h ↦ hx12 (congrArg Sigma.fst h)
      simp [hne]
    simp [h0]

theorem coprod_tgtProj (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (y : Fin s) (a b : Fin r) :
    hd.coprod (mbWeakHopfTgtProj M y) a b =
      hd.coprod 1 a b * mbWeakHopfKron (mbWeakHopfTgtProj M y) 1 a b := by
  ext ⟨⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩⟩ ⟨⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩⟩
  have hLHS : hd.coprod (mbWeakHopfTgtProj M y) a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩)
      (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) =
      if y₁ = y then hd.coprod 1 a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩)
        (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) else 0 := by
    dsimp only [coprod]
    by_cases h1 : z₁ = z₁'
    · by_cases h2 : z₂ = z₂'
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hy : y₁ = y
        · subst hy; simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [mbWeakHopfTgtProj, Pi.one_apply, Matrix.one_apply, and_true]
        · simp only [hy, ↓reduceIte]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
              simp [mbWeakHopfTgtProj, hy]
      · simp [h1, h2]
    · simp [h1]
  have hRHS : (hd.coprod 1 a b * mbWeakHopfKron (mbWeakHopfTgtProj M y) 1 a b)
      (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩) (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) =
      if y₂ = y then hd.coprod 1 a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩)
        (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (⟨z₂, y₂, i₂⟩ : MultiBlockWeakHopfIdx M a)
      (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [mbWeakHopfKron, mbWeakHopfTgtProj, hp]) (by simp)]
    rw [Finset.sum_eq_single (⟨x₂, z₂', j₂⟩ : MultiBlockWeakHopfIdx M b)
      (fun q _ hq ↦ by simp [mbWeakHopfKron, hq]) (by simp)]
    by_cases hy : y₂ = y <;> simp [mbWeakHopfKron, mbWeakHopfTgtProj, hy]
  rw [hLHS, hRHS]
  by_cases hy12 : y₁ = y₂
  · subst hy12; rfl
  · have h0 : hd.coprod 1 a b (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩) (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) = 0 := by
      rw [hd.coprod_one]; simp only [Matrix.sum_apply, mbWeakHopfKron, mbWeakHopfSrcProj]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      have hne : (⟨z₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨z₂, y₂, i₂⟩ :=
        fun h ↦ hy12 (congrArg (fun u ↦ u.2.1) h)
      simp [hne]
    simp [h0]

theorem coprod_counitLeft (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.coprod (hd.counitLeft X) a b =
      hd.coprod 1 a b * mbWeakHopfKron (hd.counitLeft X) 1 a b := by
  dsimp only [counitLeft]; rw [hd.coprod_sum]
  have h1 : mbWeakHopfKron (∑ y : Fin s, hd.counitLeftCoeff y X • mbWeakHopfTgtProj M y) 1 a b =
      ∑ y : Fin s, hd.counitLeftCoeff y X • mbWeakHopfKron (mbWeakHopfTgtProj M y) 1 a b := by
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    simp only [mbWeakHopfKron, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hd.coprod_smul_apply, hd.coprod_tgtProj, Matrix.mul_smul]

theorem coprod_counitRight (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.coprod (hd.counitRight X) a b =
      hd.coprod 1 a b * mbWeakHopfKron 1 (hd.counitRight X) a b := by
  dsimp only [counitRight]; rw [hd.coprod_sum]
  have h1 : mbWeakHopfKron 1 (∑ x : Fin s, hd.counitRightCoeff x X • mbWeakHopfSrcProj M x) a b =
      ∑ x : Fin s, hd.counitRightCoeff x X • mbWeakHopfKron 1 (mbWeakHopfSrcProj M x) a b := by
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    simp only [mbWeakHopfKron, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hd.coprod_smul_apply, hd.coprod_srcProj, Matrix.mul_smul]

private theorem sum_coprodCoeff_counitRightCoeff (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (x : Fin s) (q : MultiBlockWeakHopfBasisIdx M) :
    (∑ p, hd.coprodCoeff X p q * hd.counitRightCoeff x (mbWeakHopfUnit p)) =
      mbWeakHopfDual q (X * mbWeakHopfTgtProj M x) := by
  rcases q with ⟨b, q₁, q₂⟩
  simp only [counitRightCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u : Fin s, (∑ p : MultiBlockWeakHopfBasisIdx M,
      hd.coprodCoeff X p ⟨b, q₁, q₂⟩ * (hd.lam x * (hd.lam u)⁻¹ *
        mbWeakHopfUnit p e ⟨u, u, ⟨0, by rw [hd.hMe]; simp⟩⟩
          ⟨x, x, ⟨0, by rw [hd.hMe]; simp⟩⟩)) =
      hd.lam x * (hd.lam u)⁻¹ * hd.coprod X e b
        (⟨u, u, ⟨0, by rw [hd.hMe]; simp⟩⟩, q₁) (⟨x, x, ⟨0, by rw [hd.hMe]; simp⟩⟩, q₂) := by
    intro u
    rw [Finset.sum_eq_single (⟨e, ⟨u, u, ⟨0, by rw [hd.hMe]; simp⟩⟩,
        ⟨x, x, ⟨0, by rw [hd.hMe]; simp⟩⟩⟩ : MultiBlockWeakHopfBasisIdx M)
      (fun p _ hp ↦ by simp [mbWeakHopfUnit_apply, hp]) (by simp)]
    simp only [mbWeakHopfUnit_apply, ↓reduceIte, coprodCoeff]; ring
  simp_rw [hinner, hd.coprod_counit_left]
  rw [Finset.sum_eq_single q₁.2.1 (fun u _ hu ↦ by simp [hu]) (by simp)]
  simp only [mbWeakHopfDual, mul_tgtProj_apply]
  by_cases hq : q₂.2.1 = x
  · subst hq; simp only [and_self, ↓reduceIte]; field_simp [hd.hlam q₁.2.1, hd.hlam q₂.2.1]
  · simp [hq, Ne.symm hq]

private theorem sum_coprodCoeff_counitLeftCoeff (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (y : Fin s) (p : MultiBlockWeakHopfBasisIdx M) :
    (∑ q, hd.coprodCoeff X p q * hd.counitLeftCoeff y (mbWeakHopfUnit q)) =
      mbWeakHopfDual p (mbWeakHopfSrcProj M y * X) := by
  rcases p with ⟨a, p₁, p₂⟩
  simp only [counitLeftCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ v : Fin s, (∑ q : MultiBlockWeakHopfBasisIdx M,
      hd.coprodCoeff X ⟨a, p₁, p₂⟩ q * (hd.lam v * (hd.lam y)⁻¹ *
        mbWeakHopfUnit q e ⟨y, y, ⟨0, by rw [hd.hMe]; simp⟩⟩
          ⟨v, v, ⟨0, by rw [hd.hMe]; simp⟩⟩)) =
      hd.lam v * (hd.lam y)⁻¹ * hd.coprod X a e
        (p₁, ⟨y, y, ⟨0, by rw [hd.hMe]; simp⟩⟩) (p₂, ⟨v, v, ⟨0, by rw [hd.hMe]; simp⟩⟩) := by
    intro v
    rw [Finset.sum_eq_single (⟨e, ⟨y, y, ⟨0, by rw [hd.hMe]; simp⟩⟩,
        ⟨v, v, ⟨0, by rw [hd.hMe]; simp⟩⟩⟩ : MultiBlockWeakHopfBasisIdx M)
      (fun q _ hq ↦ by simp [mbWeakHopfUnit_apply, hq]) (by simp)]
    simp only [mbWeakHopfUnit_apply, ↓reduceIte, coprodCoeff]; ring
  simp_rw [hinner, hd.coprod_counit_right]
  rw [Finset.sum_eq_single p₂.1 (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
  simp only [mbWeakHopfDual, mul_srcProj_apply]
  by_cases hp : p₁.1 = y
  · subst hp; simp only [and_self, ↓reduceIte]; field_simp [hd.hlam p₂.1, hd.hlam p₁.1]
  · simp [hp]

private def pairConv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (Φ Ψ : MultiBlockWeakHopfAlg M → MultiBlockWeakHopfPairAlg M)
    (X : MultiBlockWeakHopfAlg M) : MultiBlockWeakHopfPairAlg M :=
  fun a b ↦ ∑ p, ∑ q, hd.coprodCoeff X p q • (Φ (mbWeakHopfUnit p) a b * Ψ (mbWeakHopfUnit q) a b)

private theorem pairConv_assoc (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (Φ Ψ Θ : MultiBlockWeakHopfAlg M → MultiBlockWeakHopfPairAlg M)
    (X : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.pairConv (hd.pairConv Φ Ψ) Θ X a b = hd.pairConv Φ (hd.pairConv Ψ Θ) X a b := by
  dsimp only [pairConv]
  have hL : (∑ u, ∑ w, hd.coprodCoeff X u w •
      ((∑ p, ∑ q, hd.coprodCoeff (mbWeakHopfUnit u) p q •
          (Φ (mbWeakHopfUnit p) a b * Ψ (mbWeakHopfUnit q) a b)) * Θ (mbWeakHopfUnit w) a b)) =
      ∑ p, ∑ q, ∑ w, (∑ u, hd.coprodCoeff X u w * hd.coprodCoeff (mbWeakHopfUnit u) p q) •
        (Φ (mbWeakHopfUnit p) a b * Ψ (mbWeakHopfUnit q) a b * Θ (mbWeakHopfUnit w) a b) := by
    simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul, Finset.sum_smul]
    have h1 : ∀ u, (∑ w, ∑ p, ∑ q,
        (hd.coprodCoeff X u w * hd.coprodCoeff (mbWeakHopfUnit u) p q) •
          (Φ (mbWeakHopfUnit p) a b * Ψ (mbWeakHopfUnit q) a b * Θ (mbWeakHopfUnit w) a b)) =
        ∑ p, ∑ q, ∑ w,
        (hd.coprodCoeff X u w * hd.coprodCoeff (mbWeakHopfUnit u) p q) •
          (Φ (mbWeakHopfUnit p) a b * Ψ (mbWeakHopfUnit q) a b * Θ (mbWeakHopfUnit w) a b) :=
      fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    simp_rw [h1]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  have hR : (∑ p, ∑ v, hd.coprodCoeff X p v •
      (Φ (mbWeakHopfUnit p) a b * ∑ q, ∑ w, hd.coprodCoeff (mbWeakHopfUnit v) q w •
          (Ψ (mbWeakHopfUnit q) a b * Θ (mbWeakHopfUnit w) a b))) =
      ∑ p, ∑ q, ∑ w, (∑ v, hd.coprodCoeff X p v * hd.coprodCoeff (mbWeakHopfUnit v) q w) •
        (Φ (mbWeakHopfUnit p) a b * Ψ (mbWeakHopfUnit q) a b * Θ (mbWeakHopfUnit w) a b) := by
    simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, Matrix.mul_assoc,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  rw [hL, hR]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun w _ ↦ by rw [hd.coprodCoeff_coassoc X p q w]

/-- Swapped antipode coproduct `F₂(X) = ∑ c^X_{p,q} kron(S(E_q), S(E_p))`. -/
def antipodeSwapCoprod (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) : MultiBlockWeakHopfPairAlg M :=
  fun a b ↦ ∑ p, ∑ q, hd.coprodCoeff X p q •
    mbWeakHopfKron (hd.antipode (mbWeakHopfUnit q)) (hd.antipode (mbWeakHopfUnit p)) a b

private theorem antipodeSwapCoprod_mul_coprod_one (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.antipodeSwapCoprod X a b * hd.coprod 1 a b = hd.antipodeSwapCoprod X a b := by
  dsimp only [antipodeSwapCoprod]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_mul_assoc]
  by_cases h0 : hd.coprodCoeff X p q = 0
  · simp [h0]
  · refine congrArg (hd.coprodCoeff X p q • ·) ?_
    have hmid : p.2.1.1 = q.2.1.2.1 := by
      rcases p with ⟨c, ⟨z₁, y₁, i₁⟩, ⟨z₂, y₂, i₂⟩⟩
      rcases q with ⟨d, ⟨x₁, z₁', j₁⟩, ⟨x₂, z₂', j₂⟩⟩
      by_contra hne; exact h0 (by simp [coprodCoeff, coprod, hne])
    rw [hd.coprod_one, Finset.mul_sum]
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    simp only [Matrix.sum_apply, mbWeakHopfKron_mul, mbWeakHopfKron, mul_tgtProj_apply]
    have hS : ∀ z : Fin s, (hd.antipode (mbWeakHopfUnit q) * mbWeakHopfSrcProj M z) a r₁ r₂ =
        if r₂.1 = z then hd.antipode (mbWeakHopfUnit q) a r₁ r₂ else 0 := fun z ↦ by
      simp only [Pi.mul_apply, Matrix.mul_apply, mbWeakHopfSrcProj]
      rw [Finset.sum_eq_single r₂ (fun _ _ h ↦ by simp [h]) (by simp)]
      by_cases hz : r₂.1 = z <;> simp [hz]
    simp_rw [hS]
    rw [Finset.sum_eq_single r₂.1 (fun z _ hz ↦ by simp [Ne.symm hz]) (by simp)]
    simp only [↓reduceIte]
    by_cases hrs : s₂.2.1 = r₂.1
    · simp [hrs]
    · simp only [hrs, ↓reduceIte]
      by_cases h1 : r₂.1 = q.2.1.2.1
      · have h2 : s₂.2.1 ≠ p.2.1.1 := by rw [hmid, ← h1]; exact hrs
        have hSp0 : hd.antipode (mbWeakHopfUnit p) b s₁ s₂ = 0 := by
          rcases s₁ with ⟨u₁, v₁, k₁⟩; rcases s₂ with ⟨u₂, v₂, k₂⟩
          dsimp only [antipode]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j₁ _ ↦
            Finset.sum_eq_zero fun j₂ _ ↦ ?_)
          have hne : (⟨dual b, ⟨v₂, u₂, j₂⟩, ⟨v₁, u₁, j₁⟩⟩ : MultiBlockWeakHopfBasisIdx M) ≠ p :=
            fun h ↦ h2 (by simpa using congrArg (fun t : MultiBlockWeakHopfBasisIdx M ↦ t.2.1.1) h)
          simp [mbWeakHopfUnit_apply, hne.symm]
        simp [hSp0]
      · have hSq0 : hd.antipode (mbWeakHopfUnit q) a r₁ r₂ = 0 := by
          rcases r₁ with ⟨u₁, v₁, k₁⟩; rcases r₂ with ⟨u₂, v₂, k₂⟩
          dsimp only [antipode]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j₁ _ ↦
            Finset.sum_eq_zero fun j₂ _ ↦ ?_)
          have hne : (⟨dual a, ⟨v₂, u₂, j₂⟩, ⟨v₁, u₁, j₁⟩⟩ : MultiBlockWeakHopfBasisIdx M) ≠ q :=
            fun h ↦ h1 (by
              simpa using congrArg (fun t : MultiBlockWeakHopfBasisIdx M ↦ t.2.1.2.1) h)
          simp [mbWeakHopfUnit_apply, hne.symm]
        simp [hSq0]

private theorem sum_push_in5 {ι α β γ δ ε M : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [Fintype ε] [AddCommMonoid M]
    (f : ι → α → β → γ → δ → ε → M) :
    (∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f i a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ i, f i a b c d e :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))))

private theorem sum_pull_out4 {α β γ δ ι M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ι] [AddCommMonoid M] (f : α → β → γ → δ → ι → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, f a b c d i) =
      ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d i :=
  (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      Finset.sum_comm).trans Finset.sum_comm

private theorem pairConv_antipodeSwap_coprod_step (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (Y : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    (∑ u, ∑ w, hd.coprodCoeff Y u w •
      ((∑ p, ∑ q, hd.coprodCoeff (mbWeakHopfUnit u) p q •
          mbWeakHopfKron (hd.antipode (mbWeakHopfUnit q)) (hd.antipode (mbWeakHopfUnit p)) a b) *
        hd.coprod (mbWeakHopfUnit w) a b)) =
      ∑ p, ∑ v, hd.coprodCoeff Y p v •
        ∑ z, ∑ t, hd.coprodCoeff (mbWeakHopfUnit v) z t •
          mbWeakHopfKron (hd.counitRight (mbWeakHopfUnit z))
            (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b := by
  have h1 : (∑ u, ∑ w, hd.coprodCoeff Y u w •
      ((∑ p, ∑ q, hd.coprodCoeff (mbWeakHopfUnit u) p q •
          mbWeakHopfKron (hd.antipode (mbWeakHopfUnit q)) (hd.antipode (mbWeakHopfUnit p)) a b) *
        (∑ r', ∑ t, hd.coprodCoeff (mbWeakHopfUnit w) r' t •
          mbWeakHopfKron (mbWeakHopfUnit r') (mbWeakHopfUnit t) a b))) =
      ∑ p, ∑ q, ∑ w, ∑ r', ∑ t,
        (∑ u, hd.coprodCoeff Y u w * hd.coprodCoeff (mbWeakHopfUnit u) p q) •
        (hd.coprodCoeff (mbWeakHopfUnit w) r' t •
          mbWeakHopfKron (hd.antipode (mbWeakHopfUnit q) * mbWeakHopfUnit r')
            (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b) := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
      mbWeakHopfKron_mul, Finset.sum_mul, Finset.sum_smul]
    refine (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
    rw [sum_push_in5]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  conv_lhs =>
    arg 2; ext u; arg 2; ext w; arg 2; arg 2; rw [hd.coprod_eq_sum_kron]
  rw [h1]; simp_rw [hd.coprodCoeff_coassoc Y]
  have h2 : (∑ p, ∑ q, ∑ w, ∑ r', ∑ t,
      (∑ v, hd.coprodCoeff Y p v * hd.coprodCoeff (mbWeakHopfUnit v) q w) •
      (hd.coprodCoeff (mbWeakHopfUnit w) r' t •
        mbWeakHopfKron (hd.antipode (mbWeakHopfUnit q) * mbWeakHopfUnit r')
          (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b)) =
      ∑ p, ∑ v, hd.coprodCoeff Y p v • ∑ q, ∑ r', ∑ t,
        (∑ w, hd.coprodCoeff (mbWeakHopfUnit v) q w *
          hd.coprodCoeff (mbWeakHopfUnit w) r' t) •
        mbWeakHopfKron (hd.antipode (mbWeakHopfUnit q) * mbWeakHopfUnit r')
          (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [smul_smul, Finset.sum_mul, Finset.sum_smul, Finset.smul_sum]
    rw [sum_pull_out4]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]
  rw [h2]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine Finset.sum_congr rfl fun v _ ↦ congrArg _ ?_
  simp_rw [← hd.coprodCoeff_coassoc (mbWeakHopfUnit v)]
  have h3 : (∑ q, ∑ r', ∑ t,
      (∑ z, hd.coprodCoeff (mbWeakHopfUnit v) z t *
        hd.coprodCoeff (mbWeakHopfUnit z) q r') •
      mbWeakHopfKron (hd.antipode (mbWeakHopfUnit q) * mbWeakHopfUnit r')
        (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b) =
      ∑ z, ∑ t, hd.coprodCoeff (mbWeakHopfUnit v) z t •
        ∑ q, ∑ r', hd.coprodCoeff (mbWeakHopfUnit z) q r' •
          mbWeakHopfKron (hd.antipode (mbWeakHopfUnit q) * mbWeakHopfUnit r')
            (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b := by
    simp only [Finset.sum_smul, smul_smul, Finset.smul_sum]
    refine (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm))).trans ?_
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  rw [h3]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  refine Finset.sum_congr rfl fun t _ ↦ congrArg _ ?_
  rw [← hd.antipode_left_axiom (mbWeakHopfUnit z)]
  ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mbWeakHopfKron,
    Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem pairConv_antipodeSwap_coprod (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (Y : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.pairConv hd.antipodeSwapCoprod hd.coprod Y a b = hd.coprod (hd.counitRight Y) a b := by
  dsimp only [pairConv, antipodeSwapCoprod]
  rw [hd.pairConv_antipodeSwap_coprod_step]
  have hzt : ∀ p v, (∑ z, ∑ t, hd.coprodCoeff (mbWeakHopfUnit v) z t •
      mbWeakHopfKron (hd.counitRight (mbWeakHopfUnit z))
        (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b) =
      ∑ x : Fin s, mbWeakHopfKron (mbWeakHopfSrcProj M x)
        (hd.antipode (mbWeakHopfUnit p) * (mbWeakHopfUnit v * mbWeakHopfTgtProj M x)) a b := by
    intro p v
    have hexp : ∀ z t, mbWeakHopfKron (hd.counitRight (mbWeakHopfUnit z))
        (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b =
        ∑ x : Fin s, hd.counitRightCoeff x (mbWeakHopfUnit z) •
          mbWeakHopfKron (mbWeakHopfSrcProj M x)
            (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b := fun z t ↦ by
      ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
      simp only [counitRight, mbWeakHopfKron, Finset.sum_apply, Matrix.sum_apply,
        Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp, Finset.smul_sum, smul_smul]
    have hsw1 : (∑ z, ∑ t, ∑ x : Fin s,
        (hd.coprodCoeff (mbWeakHopfUnit v) z t * hd.counitRightCoeff x (mbWeakHopfUnit z)) •
        mbWeakHopfKron (mbWeakHopfSrcProj M x)
          (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b) =
        ∑ x : Fin s, ∑ t, (∑ z, hd.coprodCoeff (mbWeakHopfUnit v) z t *
          hd.counitRightCoeff x (mbWeakHopfUnit z)) •
        mbWeakHopfKron (mbWeakHopfSrcProj M x)
          (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit t) a b := by
      simp_rw [Finset.sum_smul]
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
    rw [hsw1]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [hd.sum_coprodCoeff_counitRightCoeff]
    conv_rhs =>
      rw [mbWeakHopfAlg_eq_sum_unit (mbWeakHopfUnit v * mbWeakHopfTgtProj M x), Finset.mul_sum]
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    simp only [mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mbWeakHopfKron,
      Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hzt, Finset.smul_sum]
  refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans ?_
  rw [hd.coprod_counitRight, hd.coprod_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcomm : mbWeakHopfTgtProj M x * hd.counitRight Y =
      hd.counitRight Y * mbWeakHopfTgtProj M x := by
    funext f; ext p₁ p₂
    simp only [counitRight, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg _ ?_
    rw [mul_tgtProj_apply]
    simp only [Pi.mul_apply, Matrix.mul_apply, mbWeakHopfTgtProj, mbWeakHopfSrcProj]
    rw [Finset.sum_eq_single p₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
    by_cases hp : p₁ = p₂
    · subst hp; by_cases h1 : p₁.1 = u <;> by_cases h2 : p₁.2.1 = x <;> simp [h1, h2]
    · simp [hp]
  rw [mbWeakHopfKron_mul, mul_one, hcomm, ← hd.antipode_left_axiom Y]
  ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
  have h1 : ∀ p, (∑ v, hd.coprodCoeff Y p v •
      mbWeakHopfKron (mbWeakHopfSrcProj M x)
        (hd.antipode (mbWeakHopfUnit p) * (mbWeakHopfUnit v * mbWeakHopfTgtProj M x)) a b)
      (r₁, s₁) (r₂, s₂) =
      mbWeakHopfSrcProj M x a r₁ r₂ *
        ((∑ v, hd.coprodCoeff Y p v • (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit v)) *
          mbWeakHopfTgtProj M x) b s₁ s₂ := fun p ↦ by
    simp only [← mul_assoc, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mbWeakHopfKron, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Matrix.sum_apply, h1, ← Finset.mul_sum, mbWeakHopfKron, Finset.sum_mul,
    Finset.sum_apply]

/-- **Coalgebra anti-homomorphism** `Δ_H(S(X)) = ∑ c^X_{p,q} kron(S(E_q), S(E_p))`. -/
theorem coprod_antipode (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.coprod (hd.antipode X) a b = hd.antipodeSwapCoprod X a b := by
  let Δ := hd.coprod
  let F₁ : MultiBlockWeakHopfAlg M → MultiBlockWeakHopfPairAlg M :=
    fun Y ↦ hd.coprod (hd.antipode Y)
  let F₂ := hd.antipodeSwapCoprod
  have hΔF₁ : ∀ Y, hd.pairConv Δ F₁ Y a b = hd.coprod (hd.counitLeft Y) a b := fun Y ↦ by
    dsimp only [pairConv, Δ, F₁]
    simp_rw [← hd.coprod_mul, ← hd.coprod_smul_apply]
    have h2 : (∑ p, ∑ q, hd.coprod (hd.coprodCoeff Y p q •
        (mbWeakHopfUnit p * hd.antipode (mbWeakHopfUnit q))) a b) =
        hd.coprod (∑ p, ∑ q, hd.coprodCoeff Y p q •
          (mbWeakHopfUnit p * hd.antipode (mbWeakHopfUnit q))) a b := by
      rw [hd.coprod_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (hd.coprod_sum _ _ _ _).symm
    rw [h2, hd.antipode_right_axiom]
  have hLHS : hd.pairConv (hd.pairConv F₂ Δ) F₁ X a b = F₁ X a b := by
    change (∑ p, ∑ q, hd.coprodCoeff X p q •
      (hd.pairConv hd.antipodeSwapCoprod hd.coprod (mbWeakHopfUnit p) a b *
        hd.coprod (hd.antipode (mbWeakHopfUnit q)) a b)) = _
    simp_rw [hd.pairConv_antipodeSwap_coprod, ← hd.coprod_mul, ← hd.coprod_smul_apply]
    have hsum : (∑ p, ∑ q, hd.coprod (hd.coprodCoeff X p q •
        (hd.counitRight (mbWeakHopfUnit p) * hd.antipode (mbWeakHopfUnit q))) a b) =
        hd.coprod (∑ p, ∑ q, hd.coprodCoeff X p q •
          (hd.counitRight (mbWeakHopfUnit p) * hd.antipode (mbWeakHopfUnit q))) a b := by
      rw [hd.coprod_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (hd.coprod_sum _ _ _ _).symm
    rw [hsum]; refine congrArg (fun Z ↦ hd.coprod Z a b) ?_
    have hinner : (∑ p, ∑ q, hd.coprodCoeff X p q •
        (hd.counitRight (mbWeakHopfUnit p) * hd.antipode (mbWeakHopfUnit q))) =
        ∑ x : Fin s, mbWeakHopfSrcProj M x * hd.antipode (X * mbWeakHopfTgtProj M x) := by
      simp only [counitRight, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
      have hsw : (∑ p, ∑ q, ∑ x : Fin s,
          (hd.coprodCoeff X p q * hd.counitRightCoeff x (mbWeakHopfUnit p)) •
          (mbWeakHopfSrcProj M x * hd.antipode (mbWeakHopfUnit q))) =
          ∑ x : Fin s, ∑ q, (∑ p, hd.coprodCoeff X p q *
            hd.counitRightCoeff x (mbWeakHopfUnit p)) •
          (mbWeakHopfSrcProj M x * hd.antipode (mbWeakHopfUnit q)) := by
        simp_rw [Finset.sum_smul]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
      rw [hsw]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [hd.sum_coprodCoeff_counitRightCoeff]
      conv_rhs =>
        rw [mbWeakHopfAlg_eq_sum_unit (X * mbWeakHopfTgtProj M x), hd.antipode_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hd.antipode_smul, mul_smul_comm]
    rw [hinner]
    have hS : ∀ x : Fin s, mbWeakHopfSrcProj M x * hd.antipode (X * mbWeakHopfTgtProj M x) =
        mbWeakHopfSrcProj M x * hd.antipode X := fun x ↦ by
      rw [hd.antipode_mul, hd.antipode_tgtProj, ← mul_assoc]
      have hidem : mbWeakHopfSrcProj M x * mbWeakHopfSrcProj M x = mbWeakHopfSrcProj M x := by
        funext f; ext p₁ p₂; rw [mul_srcProj_apply]
        by_cases h : p₁.1 = x <;> simp [mbWeakHopfSrcProj, h]
      rw [hidem]
    simp_rw [hS, ← Finset.sum_mul, sum_srcProj_eq_one, one_mul]
  have hRHS : hd.pairConv F₂ (hd.pairConv Δ F₁) X a b = F₂ X a b := by
    change (∑ p, ∑ q, hd.coprodCoeff X p q •
      (hd.antipodeSwapCoprod (mbWeakHopfUnit p) a b *
        hd.pairConv Δ F₁ (mbWeakHopfUnit q) a b)) = _
    simp_rw [hΔF₁, hd.coprod_counitLeft]
    dsimp only [F₂]
    simp_rw [← Matrix.mul_assoc, hd.antipodeSwapCoprod_mul_coprod_one]
    dsimp only [antipodeSwapCoprod]
    simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul, mbWeakHopfKron_mul,
      mul_one]
    have h1 : (∑ p, ∑ q, ∑ u, ∑ v,
        (hd.coprodCoeff X p q * hd.coprodCoeff (mbWeakHopfUnit p) u v) •
        mbWeakHopfKron (hd.antipode (mbWeakHopfUnit v) * hd.counitLeft (mbWeakHopfUnit q))
          (hd.antipode (mbWeakHopfUnit u)) a b) =
        ∑ u, ∑ w, hd.coprodCoeff X u w •
          ∑ v, ∑ q, hd.coprodCoeff (mbWeakHopfUnit w) v q •
            mbWeakHopfKron (hd.antipode (mbWeakHopfUnit v) * hd.counitLeft (mbWeakHopfUnit q))
              (hd.antipode (mbWeakHopfUnit u)) a b := by
      have ha : (∑ p, ∑ q, ∑ u, ∑ v,
          (hd.coprodCoeff X p q * hd.coprodCoeff (mbWeakHopfUnit p) u v) •
          mbWeakHopfKron (hd.antipode (mbWeakHopfUnit v) * hd.counitLeft (mbWeakHopfUnit q))
            (hd.antipode (mbWeakHopfUnit u)) a b) =
          ∑ u, ∑ v, ∑ q, (∑ p, hd.coprodCoeff X p q * hd.coprodCoeff (mbWeakHopfUnit p) u v) •
          mbWeakHopfKron (hd.antipode (mbWeakHopfUnit v) * hd.counitLeft (mbWeakHopfUnit q))
            (hd.antipode (mbWeakHopfUnit u)) a b := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        have hb : ∀ q, (∑ p, ∑ u, ∑ v,
            (hd.coprodCoeff X p q * hd.coprodCoeff (mbWeakHopfUnit p) u v) •
            mbWeakHopfKron (hd.antipode (mbWeakHopfUnit v) * hd.counitLeft (mbWeakHopfUnit q))
              (hd.antipode (mbWeakHopfUnit u)) a b) =
            ∑ u, ∑ v, ∑ p,
            (hd.coprodCoeff X p q * hd.coprodCoeff (mbWeakHopfUnit p) u v) •
            mbWeakHopfKron (hd.antipode (mbWeakHopfUnit v) * hd.counitLeft (mbWeakHopfUnit q))
              (hd.antipode (mbWeakHopfUnit u)) a b := fun q ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
        simp_rw [hb]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
      rw [ha]; simp_rw [hd.coprodCoeff_coassoc X]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Finset.sum_smul, smul_smul, Finset.smul_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [h1]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ congrArg _ ?_
    have hinner : (∑ v, ∑ q, hd.coprodCoeff (mbWeakHopfUnit w) v q •
        (hd.antipode (mbWeakHopfUnit v) * hd.counitLeft (mbWeakHopfUnit q))) =
        hd.antipode (mbWeakHopfUnit w) := by
      have hexp : (∑ v, ∑ q, hd.coprodCoeff (mbWeakHopfUnit w) v q •
          (hd.antipode (mbWeakHopfUnit v) * hd.counitLeft (mbWeakHopfUnit q))) =
          ∑ y : Fin s, hd.antipode (mbWeakHopfSrcProj M y * mbWeakHopfUnit w) *
            mbWeakHopfTgtProj M y := by
        simp only [counitLeft, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul]
        have hs : ∀ v, (∑ q, ∑ y : Fin s,
            (hd.coprodCoeff (mbWeakHopfUnit w) v q *
              hd.counitLeftCoeff y (mbWeakHopfUnit q)) •
            (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfTgtProj M y)) =
            ∑ y : Fin s, (∑ q, hd.coprodCoeff (mbWeakHopfUnit w) v q *
              hd.counitLeftCoeff y (mbWeakHopfUnit q)) •
            (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfTgtProj M y) := fun v ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul ..).symm)
        simp_rw [hs, hd.sum_coprodCoeff_counitLeftCoeff]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        conv_rhs =>
          rw [mbWeakHopfAlg_eq_sum_unit (mbWeakHopfSrcProj M y * mbWeakHopfUnit w),
            hd.antipode_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hd.antipode_smul, smul_mul_assoc]
      rw [hexp]
      have hT : ∀ y : Fin s, hd.antipode (mbWeakHopfSrcProj M y * mbWeakHopfUnit w) *
          mbWeakHopfTgtProj M y = hd.antipode (mbWeakHopfUnit w) * mbWeakHopfTgtProj M y := by
        intro y
        rw [hd.antipode_mul, hd.antipode_srcProj, mul_assoc]
        have hidem : mbWeakHopfTgtProj M y * mbWeakHopfTgtProj M y = mbWeakHopfTgtProj M y := by
          funext f; ext p₁ p₂; rw [mul_tgtProj_apply]
          by_cases hp : p₁ = p₂
          · subst hp; by_cases h : p₁.2.1 = y <;> simp [mbWeakHopfTgtProj, h]
          · by_cases h : p₂.2.1 = y <;> simp [mbWeakHopfTgtProj, hp, h]
        rw [hidem]
      simp_rw [hT, ← Finset.mul_sum, sum_tgtProj_eq_one, mul_one]
    rw [← hinner]
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mbWeakHopfKron,
      Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hLHS.symm.trans ((hd.pairConv_assoc F₂ Δ F₁ X a b).trans hRHS)

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
