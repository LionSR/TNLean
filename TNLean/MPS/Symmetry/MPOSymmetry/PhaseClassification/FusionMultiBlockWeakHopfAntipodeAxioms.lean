/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockWeakHopfAntipode

/-!
# Weak-Hopf Antipode Axioms and Projection Identities for Multi-Block Data

Establishes the action of the weak-Hopf antipode `S` on block, source, and target projections and
proves the left and right weak-Hopf antipode axioms for any invertible solution `L` of
`MultiBlockCoupledPentagon F` over a fusion ring (Böhm–Nill–Szlachányi 1999;
Etingof–Nikshych–Ostrik 2005, Thm. 2.3):

* `MultiBlockWeakHopfData.antipode_blockProj`, `antipode_srcProj`, `antipode_tgtProj`:
  `S(P_{x → y}) = P_{y → x}`, `S(P_x^{src}) = P_x^{tgt}`, and `S(P_y^{tgt}) = P_y^{src}`.
* `MultiBlockWeakHopfData.sum_coprodCoeff_unit_mul`: basis-unit evaluation of `coprodCoeff`.
* `MultiBlockWeakHopfData.antipode_right_axiom` and `antipode_left_axiom`:
  `∑ c^X_{p,q} E_p * S(E_q) = ε_L(X)` and `∑ c^X_{p,q} S(E_p) * E_q = ε_R(X)`.
-/

open scoped BigOperators

noncomputable section

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero
namespace MultiBlockWeakHopfData

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
variable {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

private theorem whIdx_fst_eq {a : Fin r} {p q : MultiBlockWeakHopfIdx M a} (h : p = q) :
    p.1 = q.1 := congrArg Sigma.fst h

private theorem whIdx_snd_fst_eq {a : Fin r} {p q : MultiBlockWeakHopfIdx M a} (h : p = q) :
    p.2.1 = q.2.1 := congrArg (fun u ↦ u.2.1) h

theorem antipode_blockProj (hd : MultiBlockWeakHopfData Nf M e dual F L K) (x y : Fin s) :
    hd.antipode (mbWeakHopfBlockProj M x y) = mbWeakHopfBlockProj M y x := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  simp only [antipode, mbWeakHopfBlockProj]
  by_cases h : x₁ = y ∧ y₁ = x ∧ x₂ = y ∧ y₂ = x
  · rcases h with ⟨h1, h2, h3, h4⟩; subst h1 h2 h3 h4
    rw [mul_inv_cancel₀ (hd.hlam y₂), one_mul]
    have hsum : (∑ j₁ : Fin (M (dual a) y₂ x₂), ∑ j₂ : Fin (M (dual a) y₂ x₂),
        multiBlockPairC hd.hN hd.hMe L a y₂ x₂ i₁ j₁ *
          (if (⟨y₂, x₂, j₂⟩ : MultiBlockWeakHopfIdx M (dual a)) = ⟨y₂, x₂, j₁⟩ ∧
            y₂ = y₂ ∧ x₂ = x₂ then 1 else 0) * hd.Ci a y₂ x₂ j₂ i₂) =
        if i₁ = i₂ then 1 else 0 := by
      have h1 := congrFun (congrFun (hd.hCCi a y₂ x₂) i₁) i₂
      rw [Matrix.mul_apply, Matrix.one_apply] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_eq_single j₁ (fun _ _ hj ↦ by simp [hj]) (by simp)]; simp
    rw [hsum]; by_cases hi : i₁ = i₂ <;> simp [hi]
  · have hRHS : (if (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) = ⟨x₂, y₂, i₂⟩ ∧
        x₁ = y ∧ y₁ = x then (1 : ℂ) else 0) = 0 := by
      split_ifs with h1
      · exact (h ⟨h1.2.1, h1.2.2, (whIdx_fst_eq h1.1).symm.trans h1.2.1,
          (whIdx_snd_fst_eq h1.1).symm.trans h1.2.2⟩).elim
      · rfl
    rw [hRHS]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j₁ _ ↦
      Finset.sum_eq_zero fun j₂ _ ↦ ?_)
    have hcond : ¬ ((⟨y₂, x₂, j₂⟩ : MultiBlockWeakHopfIdx M (dual a)) = ⟨y₁, x₁, j₁⟩ ∧
        y₂ = x ∧ x₂ = y) := fun h1 ↦
      h ⟨(whIdx_snd_fst_eq h1.1).symm.trans h1.2.2, (whIdx_fst_eq h1.1).symm.trans h1.2.1,
        h1.2.2, h1.2.1⟩
    simp only [hcond, ↓reduceIte, mul_zero, zero_mul]

theorem antipode_srcProj (hd : MultiBlockWeakHopfData Nf M e dual F L K) (x : Fin s) :
    hd.antipode (mbWeakHopfSrcProj M x) = mbWeakHopfTgtProj M x := by
  have h1 : mbWeakHopfSrcProj M x = ∑ y, mbWeakHopfBlockProj M x y := by
    funext f; ext p q
    simp only [mbWeakHopfSrcProj, Finset.sum_apply, Matrix.sum_apply, mbWeakHopfBlockProj]
    by_cases h : p = q ∧ p.1 = x
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]; exact (Finset.sum_eq_zero fun _ _ ↦ by
        split_ifs with h'; · exact (h ⟨h'.1, h'.2.1⟩).elim
        · rfl).symm
  have h2 : mbWeakHopfTgtProj M x = ∑ y, mbWeakHopfBlockProj M y x := by
    funext f; ext p q
    simp only [mbWeakHopfTgtProj, Finset.sum_apply, Matrix.sum_apply, mbWeakHopfBlockProj]
    by_cases h : p = q ∧ p.2.1 = x
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [h, ↓reduceIte]; exact (Finset.sum_eq_zero fun _ _ ↦ by
        split_ifs with h'; · exact (h ⟨h'.1, h'.2.2⟩).elim
        · rfl).symm
  rw [h1, h2, hd.antipode_sum]
  exact Finset.sum_congr rfl fun y _ ↦ hd.antipode_blockProj x y

theorem antipode_tgtProj (hd : MultiBlockWeakHopfData Nf M e dual F L K) (y : Fin s) :
    hd.antipode (mbWeakHopfTgtProj M y) = mbWeakHopfSrcProj M y := by
  have h := congrArg hd.antipode (hd.antipode_srcProj y)
  rw [hd.antipode_sq] at h
  refine h.symm.trans ?_
  have hcomm : hd.pivotalElem * mbWeakHopfSrcProj M y = mbWeakHopfSrcProj M y * hd.pivotalElem := by
    funext f; ext ⟨u₁, v₁, k₁⟩ ⟨u₂, v₂, k₂⟩
    simp only [Pi.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, pivotalElem, mbWeakHopfSrcProj]
    rw [Finset.sum_eq_single u₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp),
      Finset.sum_eq_single v₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp),
      Finset.sum_eq_single k₂ (fun _ _ h ↦ by simp [h]) (by simp),
      Finset.sum_eq_single u₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp),
      Finset.sum_eq_single v₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
          (by simp),
      Finset.sum_eq_single k₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
    by_cases hu : u₁ = u₂
    · subst hu; by_cases hv : v₁ = v₂ <;> by_cases hy : u₁ = y <;> simp [hv, hy]
    · simp [hu]
  rw [hcomm, mul_assoc, hd.pivotalElem_mul_inv, mul_one]

/-- Evaluation of `coprodCoeff` summed against matrix-unit basis elements. -/
theorem sum_coprodCoeff_unit_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b : Fin r) (r₁ r₂ : MultiBlockWeakHopfIdx M a)
    (s₁ s₂ : MultiBlockWeakHopfIdx M b) :
    (∑ p, ∑ q, hd.coprodCoeff X p q * mbWeakHopfUnit p a r₁ r₂ * mbWeakHopfUnit q b s₁ s₂) =
      hd.coprod X a b (r₁, s₁) (r₂, s₂) := by
  rw [Finset.sum_eq_single (⟨a, r₁, r₂⟩ : MultiBlockWeakHopfBasisIdx M)
    (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [mbWeakHopfUnit_apply, hp]) (by simp)]
  rw [Finset.sum_eq_single (⟨b, s₁, s₂⟩ : MultiBlockWeakHopfBasisIdx M)
    (fun q _ hq ↦ by simp [mbWeakHopfUnit_apply, hq]) (by simp)]
  simp [mbWeakHopfUnit_apply, coprodCoeff]

private theorem sum_pull_pq {ι : Type*} [Fintype ι] {α : Type*} [Fintype α]
    {β γ : α → Type*} [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)]
    (f : ι → ι → (a : α) → β a → γ a → ℂ) :
    (∑ p, ∑ q, ∑ a, ∑ b : β a, ∑ c : γ a, f p q a b c) =
      ∑ a, ∑ b : β a, ∑ c : γ a, ∑ p, ∑ q, f p q a b c := by
  have h1 : ∀ p, (∑ q, ∑ a, ∑ b : β a, ∑ c : γ a, f p q a b c) =
      ∑ a, ∑ b : β a, ∑ c : γ a, ∑ q, f p q a b c := fun p ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  simp_rw [h1]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

private theorem antipode_right_axiom_lhs (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a : Fin r) (x₁ y₁ : Fin s) (i₁ : Fin (M a x₁ y₁))
    (x₂ y₂ : Fin s) (i₂ : Fin (M a x₂ y₂)) :
    (∑ p, ∑ q, hd.coprodCoeff X p q •
      (mbWeakHopfUnit p * hd.antipode (mbWeakHopfUnit q))) a ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩ =
      ∑ u : Fin s, ∑ v : Fin s, ∑ m : Fin (M a u v),
        ∑ j₁ : Fin (M (dual a) v u), ∑ j₂ : Fin (M (dual a) y₂ x₂),
        hd.lam v * (hd.lam y₂)⁻¹ * multiBlockPairC hd.hN hd.hMe L a v u m j₁ *
          hd.coprod X a (dual a) (⟨x₁, y₁, i₁⟩, ⟨y₂, x₂, j₂⟩) (⟨u, v, m⟩, ⟨v, u, j₁⟩) *
          hd.Ci a y₂ x₂ j₂ i₂ := by
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.mul_apply, Matrix.mul_apply, antipode]
  have h1 : ∀ p q, hd.coprodCoeff X p q *
      ∑ r' : MultiBlockWeakHopfIdx M a, mbWeakHopfUnit p a ⟨x₁, y₁, i₁⟩ r' *
        (hd.lam r'.2.1 * (hd.lam y₂)⁻¹ * ∑ j₁ : Fin (M (dual a) r'.2.1 r'.1),
          ∑ j₂ : Fin (M (dual a) y₂ x₂), multiBlockPairC hd.hN hd.hMe L a r'.2.1 r'.1 r'.2.2 j₁ *
            mbWeakHopfUnit q (dual a) ⟨y₂, x₂, j₂⟩ ⟨r'.2.1, r'.1, j₁⟩ * hd.Ci a y₂ x₂ j₂ i₂) =
      ∑ r' : MultiBlockWeakHopfIdx M a, ∑ j₁ : Fin (M (dual a) r'.2.1 r'.1),
        ∑ j₂ : Fin (M (dual a) y₂ x₂),
          (hd.coprodCoeff X p q * mbWeakHopfUnit p a ⟨x₁, y₁, i₁⟩ r' *
            mbWeakHopfUnit q (dual a) ⟨y₂, x₂, j₂⟩ ⟨r'.2.1, r'.1, j₁⟩) *
          (hd.lam r'.2.1 * (hd.lam y₂)⁻¹ *
            multiBlockPairC hd.hN hd.hMe L a r'.2.1 r'.1 r'.2.2 j₁ * hd.Ci a y₂ x₂ j₂ i₂) :=
    fun p q ↦ by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ h1 p q).trans ?_
  rw [sum_pull_pq]
  simp_rw [← Finset.sum_mul, hd.sum_coprodCoeff_unit_mul, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem sum_pull3_1 {α ι : Type*} [Fintype α] [Fintype ι]
    {β γ : α → Type*} [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)]
    (g : ι → (a : α) → β a → γ a → ℂ) :
    (∑ a, ∑ b : β a, ∑ c : γ a, ∑ i : ι, g i a b c) =
      ∑ i : ι, ∑ a, ∑ b : β a, ∑ c : γ a, g i a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm).trans Finset.sum_comm).trans Finset.sum_comm

private theorem antipode_right_axiom_re (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a : Fin r) (x₁ y₁ y₂ : Fin s) (i₁ : Fin (M a x₁ y₁))
    (i₂ : Fin (M a x₁ y₂)) :
    (∑ u : Fin s, ∑ v : Fin s, ∑ m : Fin (M a u v),
      ∑ j₁ : Fin (M (dual a) v u), ∑ j₂ : Fin (M (dual a) y₂ x₁),
      hd.lam v * (hd.lam y₂)⁻¹ * multiBlockPairC hd.hN hd.hMe L a v u m j₁ *
        hd.coprod X a (dual a) (⟨x₁, y₁, i₁⟩, ⟨y₂, x₁, j₂⟩) (⟨u, v, m⟩, ⟨v, u, j₁⟩) *
        hd.Ci a y₂ x₁ j₂ i₂) =
      ∑ v : Fin s, ∑ f, ∑ μ, ∑ l₁ : Fin (M f y₂ y₁), ∑ l₂ : Fin (M f v v),
        hd.lam v * (hd.lam y₂)⁻¹ * X f ⟨y₂, y₁, l₁⟩ ⟨v, v, l₂⟩ *
        (∑ j₂ : Fin (M (dual a) y₂ x₁),
          L a (dual a) y₂ y₁ ⟨x₁, i₁, j₂⟩ ⟨f, l₁, μ⟩ * hd.Ci a y₂ x₁ j₂ i₂) *
        (∑ u : Fin s, ∑ m : Fin (M a u v), ∑ j₁ : Fin (M (dual a) v u),
          K a (dual a) v v ⟨f, l₂, μ⟩ ⟨u, m, j₁⟩ * multiBlockPairC hd.hN hd.hMe L a v u m j₁) := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hstep : ∀ u (m : Fin (M a u v)) (j₁ : Fin (M (dual a) v u)),
      (∑ j₂ : Fin (M (dual a) y₂ x₁),
        hd.lam v * (hd.lam y₂)⁻¹ * multiBlockPairC hd.hN hd.hMe L a v u m j₁ *
          hd.coprod X a (dual a) (⟨x₁, y₁, i₁⟩, ⟨y₂, x₁, j₂⟩) (⟨u, v, m⟩, ⟨v, u, j₁⟩) *
          hd.Ci a y₂ x₁ j₂ i₂) =
      ∑ f, ∑ μ, ∑ l₁, ∑ l₂,
        (hd.lam v * (hd.lam y₂)⁻¹ * X f ⟨y₂, y₁, l₁⟩ ⟨v, v, l₂⟩ *
          (∑ j₂, L a (dual a) y₂ y₁ ⟨x₁, i₁, j₂⟩ ⟨f, l₁, μ⟩ * hd.Ci a y₂ x₁ j₂ i₂)) *
        (K a (dual a) v v ⟨f, l₂, μ⟩ ⟨u, m, j₁⟩ *
          multiBlockPairC hd.hN hd.hMe L a v u m j₁) := fun u m j₁ ↦ by
    have hinner : ∀ j₂ : Fin (M (dual a) y₂ x₁),
        hd.lam v * (hd.lam y₂)⁻¹ * multiBlockPairC hd.hN hd.hMe L a v u m j₁ *
          hd.coprod X a (dual a) (⟨x₁, y₁, i₁⟩, ⟨y₂, x₁, j₂⟩) (⟨u, v, m⟩, ⟨v, u, j₁⟩) *
          hd.Ci a y₂ x₁ j₂ i₂ =
        ∑ f, ∑ μ, ∑ l₁, ∑ l₂,
          (hd.lam v * (hd.lam y₂)⁻¹ * X f ⟨y₂, y₁, l₁⟩ ⟨v, v, l₂⟩ *
            (L a (dual a) y₂ y₁ ⟨x₁, i₁, j₂⟩ ⟨f, l₁, μ⟩ * hd.Ci a y₂ x₁ j₂ i₂)) *
          (K a (dual a) v v ⟨f, l₂, μ⟩ ⟨u, m, j₁⟩ *
            multiBlockPairC hd.hN hd.hMe L a v u m j₁) := fun j₂ ↦ by
      simp only [coprod, ↓reduceDIte, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ((Finset.sum_congr rfl fun j _ ↦ hinner j).trans <|
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))).trans ?_
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun j₁ _ ↦ hstep u m j₁).trans ?_
  rw [sum_pull3_1]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [sum_pull3_1]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [sum_pull3_1]; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [sum_pull3_1]; refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  simp_rw [← Finset.mul_sum]

/-- **Right weak-Hopf antipode axiom:** `∑ c^X_{p,q} E_p * S(E_q) = ε_L(X)`. -/
theorem antipode_right_axiom (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) :
    (∑ p, ∑ q, hd.coprodCoeff X p q • (mbWeakHopfUnit p * hd.antipode (mbWeakHopfUnit q))) =
      hd.counitLeft X := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  rw [hd.antipode_right_axiom_lhs]
  by_cases hx : x₁ = x₂
  · subst hx
    rw [hd.antipode_right_axiom_re]
    have hKL_c : ∀ (v : Fin s) (f : Fin r) (μ : Fin (Nf a (dual a) f)) (l₂ : Fin (M f v v)),
        (∑ u : Fin s, ∑ m : Fin (M a u v), ∑ j₁ : Fin (M (dual a) v u),
          K a (dual a) v v ⟨f, l₂, μ⟩ ⟨u, m, j₁⟩ * multiBlockPairC hd.hN hd.hMe L a v u m j₁) =
        if hf : f = e then if μ = hf ▸ ⟨0, by rw [hd.hN.apply_unit]; simp⟩ then 1 else 0
        else 0 := by
      intro v f μ l₂
      have h := congrFun (congrFun (hd.hKL a (dual a) v v) ⟨f, l₂, μ⟩)
        ⟨e, ⟨0, by rw [hd.hMe]; simp⟩, ⟨0, by rw [hd.hN.apply_unit]; simp⟩⟩
      rw [Matrix.mul_apply] at h
      simp only [Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
      dsimp only [multiBlockPairC]; rw [h]; rcases eq_or_ne f e with rfl | hf
      · simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
        have hl₂ : l₂ = ⟨0, by rw [hd.hMe]; simp⟩ := Fin.ext (by
          have := l₂.isLt; have h1 : M f v v = 1 := (by simp [hd.hMe]); omega)
        simp [hl₂]
      · simp [hf]
    have he_only : ∀ v : Fin s,
        (∑ f, ∑ μ, ∑ l₁ : Fin (M f y₂ y₁), ∑ l₂ : Fin (M f v v),
          hd.lam v * (hd.lam y₂)⁻¹ * X f ⟨y₂, y₁, l₁⟩ ⟨v, v, l₂⟩ *
          (∑ j₂, L a (dual a) y₂ y₁ ⟨x₁, i₁, j₂⟩ ⟨f, l₁, μ⟩ * hd.Ci a y₂ x₁ j₂ i₂) *
          if hf : f = e then if μ = hf ▸ ⟨0, by rw [hd.hN.apply_unit]; simp⟩ then 1 else 0
          else 0) =
        if hy : y₁ = y₂ then
          hd.lam v * (hd.lam y₁)⁻¹ *
            X e ⟨y₁, y₁, ⟨0, by rw [hd.hMe]; simp⟩⟩ ⟨v, v, ⟨0, by rw [hd.hMe]; simp⟩⟩ *
            (if i₁ = hy ▸ i₂ then 1 else 0) else 0 := fun v ↦ by
      rw [Finset.sum_eq_single e (fun _ _ hf ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hf]) (by simp)]
      simp only [↓reduceDIte]
      rw [Finset.sum_eq_single (⟨0, by rw [hd.hN.apply_unit]; simp⟩ : Fin (Nf a (dual a) e))
        (fun _ _ hμ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hμ])
        (by simp)]
      simp only [↓reduceIte, mul_one]
      by_cases hy : y₁ = y₂
      · subst hy; simp only [↓reduceDIte]
        rw [Finset.sum_eq_single (⟨0, by rw [hd.hMe]; simp⟩ : Fin (M e y₁ y₁)) (fun l _ hl ↦
              Finset.sum_eq_zero fun _ _ ↦ absurd (Fin.ext (by
                have := l.isLt; have h1 : M e y₁ y₁ = 1 := (by simp [hd.hMe]); omega)) hl)
              (by simp),
          Finset.sum_eq_single (⟨0, by rw [hd.hMe]; simp⟩ : Fin (M e v v)) (fun l _ hl ↦
              absurd (Fin.ext (by
                have := l.isLt; have h1 : M e v v = 1 := (by simp [hd.hMe]); omega)) hl) (by simp)]
        have hCC := congrFun (congrFun (hd.hCCi a y₁ x₁) i₁) i₂
        rw [Matrix.mul_apply, Matrix.one_apply] at hCC
        dsimp only [multiBlockPairC] at hCC; rw [hCC]
      · simp only [hy, ↓reduceDIte]
        refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
        have h0 : M e y₂ y₁ = 0 := by rw [hd.hMe]; simp [Ne.symm hy]
        exact absurd l₁.isLt (by omega)
    refine (Finset.sum_congr rfl fun v _ ↦ (Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦
        congrArg _ (hKL_c v f μ l₂)).trans (he_only v)).trans ?_
    simp only [counitLeft, counitLeftCoeff, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, mbWeakHopfTgtProj]
    by_cases hy : y₁ = y₂
    · subst hy; simp only [↓reduceDIte]
      conv_rhs => rw [Finset.sum_eq_single y₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · simp only [hy, ↓reduceDIte, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero fun _ _ ↦ by
        have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₁, y₂, i₂⟩ :=
          fun h ↦ hy (whIdx_snd_fst_eq h)
        simp [hne]).symm
  · rw [Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun m _ ↦
      Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by simp [coprod, hx]]
    simp only [counitLeft, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul, mbWeakHopfTgtProj]
    exact (Finset.sum_eq_zero fun _ _ ↦ by
      have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₂, y₂, i₂⟩ :=
        fun h ↦ hx (whIdx_fst_eq h)
      simp [hne]).symm

private theorem antipode_left_axiom_lhs (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a : Fin r) (x₁ y₁ : Fin s) (i₁ : Fin (M a x₁ y₁))
    (x₂ y₂ : Fin s) (i₂ : Fin (M a x₂ y₂)) :
    (∑ p, ∑ q, hd.coprodCoeff X p q •
      (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit q)) a ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩ =
      ∑ u : Fin s, ∑ v : Fin s, ∑ m : Fin (M a u v),
        ∑ j₁ : Fin (M (dual a) y₁ x₁), ∑ j₂ : Fin (M (dual a) v u),
        hd.lam y₁ * (hd.lam v)⁻¹ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
          hd.Ci a v u j₂ m *
          hd.coprod X (dual a) a (⟨v, u, j₂⟩, ⟨u, v, m⟩) (⟨y₁, x₁, j₁⟩, ⟨x₂, y₂, i₂⟩) := by
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.mul_apply, Matrix.mul_apply, antipode]
  have h1 : ∀ p q, hd.coprodCoeff X p q *
      ∑ r' : MultiBlockWeakHopfIdx M a,
        (hd.lam y₁ * (hd.lam r'.2.1)⁻¹ * ∑ j₁ : Fin (M (dual a) y₁ x₁),
          ∑ j₂ : Fin (M (dual a) r'.2.1 r'.1),
            multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
              mbWeakHopfUnit p (dual a) ⟨r'.2.1, r'.1, j₂⟩ ⟨y₁, x₁, j₁⟩ *
              hd.Ci a r'.2.1 r'.1 j₂ r'.2.2) *
          mbWeakHopfUnit q a r' ⟨x₂, y₂, i₂⟩ =
      ∑ r' : MultiBlockWeakHopfIdx M a, ∑ j₁ : Fin (M (dual a) y₁ x₁),
        ∑ j₂ : Fin (M (dual a) r'.2.1 r'.1),
          (hd.coprodCoeff X p q * mbWeakHopfUnit p (dual a) ⟨r'.2.1, r'.1, j₂⟩ ⟨y₁, x₁, j₁⟩ *
            mbWeakHopfUnit q a r' ⟨x₂, y₂, i₂⟩) *
          (hd.lam y₁ * (hd.lam r'.2.1)⁻¹ *
            multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ * hd.Ci a r'.2.1 r'.1 j₂ r'.2.2) :=
    fun p q ↦ by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ h1 p q).trans ?_
  rw [sum_pull_pq]
  simp_rw [← Finset.sum_mul, hd.sum_coprodCoeff_unit_mul, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem antipode_left_axiom_re (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a : Fin r) (x₁ x₂ y₁ : Fin s) (i₁ : Fin (M a x₁ y₁))
    (i₂ : Fin (M a x₂ y₁)) :
    (∑ u : Fin s, ∑ v : Fin s, ∑ m : Fin (M a u v),
      ∑ j₁ : Fin (M (dual a) y₁ x₁), ∑ j₂ : Fin (M (dual a) v u),
      hd.lam y₁ * (hd.lam v)⁻¹ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
        hd.Ci a v u j₂ m *
        hd.coprod X (dual a) a (⟨v, u, j₂⟩, ⟨u, v, m⟩) (⟨y₁, x₁, j₁⟩, ⟨x₂, y₁, i₂⟩)) =
      ∑ u : Fin s, ∑ f, ∑ μ, ∑ l₁ : Fin (M f u u), ∑ l₂ : Fin (M f x₂ x₁),
        hd.lam y₁ * (hd.lam u)⁻¹ * (hd.γ a)⁻¹ * X f ⟨u, u, l₁⟩ ⟨x₂, x₁, l₂⟩ *
        (∑ j₁ : Fin (M (dual a) y₁ x₁),
          multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
            K (dual a) a x₂ x₁ ⟨f, l₂, μ⟩ ⟨y₁, j₁, i₂⟩) *
        (∑ v : Fin s, ∑ m : Fin (M a u v), ∑ j₂ : Fin (M (dual a) v u),
          multiBlockPairB hd.hN hd.hMe K (dual a) u v (multiBlockDualCast hd.hN a u v m) j₂ *
            L (dual a) a u u ⟨v, j₂, m⟩ ⟨f, l₁, μ⟩) := by
  have hCi_B : ∀ u v (j₂ : Fin (M (dual a) v u)) (m : Fin (M a u v)),
      (hd.lam v)⁻¹ * hd.Ci a v u j₂ m =
        (hd.lam u)⁻¹ * (hd.γ a)⁻¹ *
          multiBlockPairB hd.hN hd.hMe K (dual a) u v (multiBlockDualCast hd.hN a u v m) j₂ := by
    intro u v j₂ m
    have hB := congrFun (congrFun (hd.pairBDual_eq_smul_Ci_transpose a u v) m) j₂
    simp only [pairBDual, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at hB
    rw [hB]; field_simp [hd.hlam u, hd.hlam v, hd.hγ a]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hstep : ∀ v (m : Fin (M a u v)),
      (∑ j₁ : Fin (M (dual a) y₁ x₁), ∑ j₂ : Fin (M (dual a) v u),
        hd.lam y₁ * (hd.lam v)⁻¹ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
          hd.Ci a v u j₂ m *
          hd.coprod X (dual a) a (⟨v, u, j₂⟩, ⟨u, v, m⟩) (⟨y₁, x₁, j₁⟩, ⟨x₂, y₁, i₂⟩)) =
      ∑ j₂ : Fin (M (dual a) v u), ∑ f, ∑ μ, ∑ l₁, ∑ l₂,
        (hd.lam y₁ * (hd.lam u)⁻¹ * (hd.γ a)⁻¹ * X f ⟨u, u, l₁⟩ ⟨x₂, x₁, l₂⟩ *
          (∑ j₁, multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
            K (dual a) a x₂ x₁ ⟨f, l₂, μ⟩ ⟨y₁, j₁, i₂⟩)) *
        (multiBlockPairB hd.hN hd.hMe K (dual a) u v (multiBlockDualCast hd.hN a u v m) j₂ *
          L (dual a) a u u ⟨v, j₂, m⟩ ⟨f, l₁, μ⟩) := fun v m ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hinner : ∀ j₁ : Fin (M (dual a) y₁ x₁),
        hd.lam y₁ * (hd.lam v)⁻¹ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
          hd.Ci a v u j₂ m *
          hd.coprod X (dual a) a (⟨v, u, j₂⟩, ⟨u, v, m⟩) (⟨y₁, x₁, j₁⟩, ⟨x₂, y₁, i₂⟩) =
        ∑ f, ∑ μ, ∑ l₁, ∑ l₂,
          (hd.lam y₁ * (hd.lam u)⁻¹ * (hd.γ a)⁻¹ * X f ⟨u, u, l₁⟩ ⟨x₂, x₁, l₂⟩ *
            (multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
              K (dual a) a x₂ x₁ ⟨f, l₂, μ⟩ ⟨y₁, j₁, i₂⟩)) *
          (multiBlockPairB hd.hN hd.hMe K (dual a) u v (multiBlockDualCast hd.hN a u v m) j₂ *
            L (dual a) a u u ⟨v, j₂, m⟩ ⟨f, l₁, μ⟩) := fun j₁ ↦ by
      have hfac : hd.lam y₁ * (hd.lam v)⁻¹ * multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
          hd.Ci a v u j₂ m =
          hd.lam y₁ * ((hd.lam v)⁻¹ * hd.Ci a v u j₂ m) *
            multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ := by ring
      rw [hfac, hCi_B u v j₂ m]
      simp only [coprod, ↓reduceDIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ((Finset.sum_congr rfl fun j _ ↦ hinner j).trans <|
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))).trans ?_
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun m _ ↦ hstep v m).trans ?_
  rw [sum_pull3_1]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [sum_pull3_1]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [sum_pull3_1]; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [sum_pull3_1]; refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  simp_rw [← Finset.mul_sum]

/-- **Left weak-Hopf antipode axiom:** `∑ c^X_{p,q} S(E_p) * E_q = ε_R(X)`. -/
theorem antipode_left_axiom (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) :
    (∑ p, ∑ q, hd.coprodCoeff X p q • (hd.antipode (mbWeakHopfUnit p) * mbWeakHopfUnit q)) =
      hd.counitRight X := by
  funext a; ext ⟨x₁, y₁, i₁⟩ ⟨x₂, y₂, i₂⟩
  rw [hd.antipode_left_axiom_lhs]
  by_cases hy : y₁ = y₂
  · subst hy
    rw [hd.antipode_left_axiom_re]
    have hKL_dual : ∀ (u : Fin s) (f : Fin r) (μ : Fin (Nf (dual a) a f)) (l₁ : Fin (M f u u)),
        (∑ v : Fin s, ∑ m : Fin (M a u v), ∑ j₂ : Fin (M (dual a) v u),
          multiBlockPairB hd.hN hd.hMe K (dual a) u v (multiBlockDualCast hd.hN a u v m) j₂ *
            L (dual a) a u u ⟨v, j₂, m⟩ ⟨f, l₁, μ⟩) =
        if hf : f = e then if μ = hf ▸ ⟨0, by rw [hd.hN.apply_unit, hd.hN.dual_dual]; simp⟩
        then 1 else 0 else 0 := by
      intro u f μ l₁
      simp_rw [multiBlockPairB_dual_eq_K hd.hN hd.hMe K a u]
      have h := congrFun (congrFun (hd.hKL (dual a) a u u)
        ⟨e, ⟨0, by rw [hd.hMe]; simp⟩, ⟨0, by rw [hd.hN.apply_unit, hd.hN.dual_dual]; simp⟩⟩)
        ⟨f, l₁, μ⟩
      rw [Matrix.mul_apply] at h
      simp only [Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
      have hsw : (∑ v : Fin s, ∑ m : Fin (M a u v), ∑ j₂ : Fin (M (dual a) v u),
          K (dual a) a u u ⟨e, ⟨0, by rw [hd.hMe]; simp⟩,
            ⟨0, by rw [hd.hN.apply_unit, hd.hN.dual_dual]; simp⟩⟩ ⟨v, j₂, m⟩ *
          L (dual a) a u u ⟨v, j₂, m⟩ ⟨f, l₁, μ⟩) = _ :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans h
      rw [hsw]; rcases eq_or_ne f e with rfl | hf
      · simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
        have hl₁ : l₁ = ⟨0, by rw [hd.hMe]; simp⟩ := Fin.ext (by
          have := l₁.isLt; have h1 : M f u u = 1 := (by simp [hd.hMe]); omega)
        simp [hl₁, eq_comm]
      · simp [hf, Ne.symm hf]
    have he_only : ∀ u : Fin s,
        (∑ f, ∑ μ, ∑ l₁ : Fin (M f u u), ∑ l₂ : Fin (M f x₂ x₁),
          hd.lam y₁ * (hd.lam u)⁻¹ * (hd.γ a)⁻¹ * X f ⟨u, u, l₁⟩ ⟨x₂, x₁, l₂⟩ *
          (∑ j₁, multiBlockPairC hd.hN hd.hMe L a y₁ x₁ i₁ j₁ *
            K (dual a) a x₂ x₁ ⟨f, l₂, μ⟩ ⟨y₁, j₁, i₂⟩) *
          if hf : f = e then if μ = hf ▸ ⟨0, by rw [hd.hN.apply_unit, hd.hN.dual_dual]; simp⟩
          then 1 else 0 else 0) =
        if hx : x₁ = x₂ then
          hd.lam x₁ * (hd.lam u)⁻¹ *
            X e ⟨u, u, ⟨0, by rw [hd.hMe]; simp⟩⟩ ⟨x₁, x₁, ⟨0, by rw [hd.hMe]; simp⟩⟩ *
            (if i₁ = hx ▸ i₂ then 1 else 0) else 0 := fun u ↦ by
      rw [Finset.sum_eq_single e (fun _ _ hf ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hf]) (by simp)]
      simp only [↓reduceDIte]
      rw [Finset.sum_eq_single
        (⟨0, by rw [hd.hN.apply_unit, hd.hN.dual_dual]; simp⟩ : Fin (Nf (dual a) a e))
        (fun _ _ hμ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hμ])
        (by simp)]
      simp only [↓reduceIte, mul_one]
      by_cases hx : x₁ = x₂
      · subst hx; simp only [↓reduceDIte]
        rw [Finset.sum_eq_single (⟨0, by rw [hd.hMe]; simp⟩ : Fin (M e u u)) (fun l _ hl ↦
              Finset.sum_eq_zero fun _ _ ↦ absurd (Fin.ext (by
                have := l.isLt; have h1 : M e u u = 1 := (by simp [hd.hMe]); omega)) hl) (by simp),
          Finset.sum_eq_single (⟨0, by rw [hd.hMe]; simp⟩ : Fin (M e x₁ x₁)) (fun l _ hl ↦
              absurd (Fin.ext (by
                have := l.isLt; have h1 : M e x₁ x₁ = 1 := (by simp [hd.hMe]); omega)) hl)
              (by simp)]
        simp_rw [← multiBlockPairB_dual_eq_K hd.hN hd.hMe K a x₁ y₁ _ i₂, hd.hZigzag a x₁ y₁ i₁ i₂]
        by_cases hi : i₁ = i₂
        · subst hi; simp only [↓reduceIte, mul_one]
          field_simp [hd.hlam u, hd.hlam y₁, hd.hγ a]
        · simp [hi]
      · simp only [hx, ↓reduceDIte]
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_
        have h0 : M e x₂ x₁ = 0 := by rw [hd.hMe]; simp [Ne.symm hx]
        exact absurd l₂.isLt (by omega)
    refine (Finset.sum_congr rfl fun u _ ↦ (Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        congrArg _ (hKL_dual u f μ l₁)).trans (he_only u)).trans ?_
    simp only [counitRight, counitRightCoeff, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, mbWeakHopfSrcProj]
    by_cases hx : x₁ = x₂
    · subst hx; simp only [↓reduceDIte]
      conv_rhs => rw [Finset.sum_eq_single x₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · simp only [hx, ↓reduceDIte, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero fun _ _ ↦ by
        have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₂, y₁, i₂⟩ :=
          fun h ↦ hx (whIdx_fst_eq h)
        simp [hne]).symm
  · rw [Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun m _ ↦
      Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by simp [coprod, hy]]
    simp only [counitRight, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul, mbWeakHopfSrcProj]
    exact (Finset.sum_eq_zero fun _ _ ↦ by
      have hne : (⟨x₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) ≠ ⟨x₂, y₂, i₂⟩ :=
        fun h ↦ hy (whIdx_snd_fst_eq h)
      simp [hne]).symm

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
