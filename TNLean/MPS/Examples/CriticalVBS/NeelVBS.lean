/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.CriticalVBS.ExchangeChain
public import TNLean.MPS.Examples.Spin.SpinOne

/-!
# A critical valence-bond solid with antiferromagnetic ground states

For `λ ∈ [0, 1]` the spin-`1` chain with the two-site term
`1 - (SᶻSᶻ)² + λ (1 + S·S - (Sᶻ ⊗ 1)² - (1 ⊗ Sᶻ)² + {S·S, SᶻSᶻ})`.

* For `0 < λ < 1` the kernel on `N ≥ 2` sites is spanned by the two antiferromagnetic
  configurations, and `min (1 - λ, 2λ)` is a spectral gap for every `N`.
* For `λ = 1` the kernel is four-dimensional. Two further vectors are alternating sums over the
  position of a `0` that separates two antiferromagnetic configurations. The Hamiltonian has the
  eigenvalue `2 (1 - cos (π / N))`, and therefore no gap that is uniform in `N`.

The indices `0, 1, 2` of the letters stand for the eigenvalues `0, 1, -1` of `Sᶻ`. The source also
treats the infinite chain, which is not considered here.

**Local fix (printed trial energy):** the source concludes that the gap closes from a trial vector
whose energy it prints incorrectly. The eigenvalue above is used instead. Documented in
`docs/paper-gaps/nachtergaele96_critical_trial_energy.tex`.

## References

* [Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*,
  arXiv:cond-mat/9410110, Example 2, lines 2795--2901](https://arxiv.org/abs/cond-mat/9410110)
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix ManyBody

noncomputable section

namespace MPSTensor

/-- `S^z_j` on two spin-one sites. -/
local notation "Z" => fun j : Fin 2 ↦ (siteOperator (spinOneOperator 2) j)
/-- `S · S` on two spin-one sites. -/
local notation "E" => (spinExchange spinOneOperator (0 : Fin 2) 1)

/-- The two-site term `1 - (SᶻSᶻ)² + λ (1 + S·S - (Sᶻ ⊗ 1)² - (1 ⊗ Sᶻ)² + {S·S, SᶻSᶻ})`
(cond-mat/9410110, lines 2799--2804). -/
def neelVBSTerm (lam : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  LinearMap.toMatrix' (1 - (Z 0 * Z 1) ^ 2 +
    (lam : ℂ) • (1 + E - Z 0 ^ 2 - Z 1 ^ 2 + (E * (Z 0 * Z 1) + Z 0 * Z 1 * E)))

/-- The two-site term exchanges `0` with `±`, and is diagonal on the other pairs. -/
theorem neelVBSTerm_mulVec (lam : ℝ) (v : NSiteSpace (Fin 3) 2) (σ : Cfg 3 2) :
    (neelVBSTerm lam *ᵥ v) σ =
      !![(1 + lam) * v ![0, 0], v ![0, 1] + lam * v ![1, 0], v ![0, 2] + lam * v ![2, 0];
        v ![1, 0] + lam * v ![0, 1], 2 * lam * v ![1, 1], 0;
        v ![2, 0] + lam * v ![0, 2], 0, 2 * lam * v ![2, 2]] (σ 0) (σ 1) := by
  rw [neelVBSTerm, LinearMap.toMatrix'_mulVec]
  have hσ : σ = ![σ 0, σ 1] := by ext k; fin_cases k <;> rfl
  rw [hσ]
  generalize σ 0 = p, σ 1 = q
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, pow_two,
    mul_apply_eq_comp, one_apply_eq_self, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    siteOperator_spinOneOperator_two_apply, spinExchange_spinOneOperator_zero_one_apply,
    smul_eq_mul]
  fin_cases p <;> fin_cases q <;> simp <;> ring_nf <;> simp

/-- The pairs `+-` and `-+`. -/
private def IsNeelPair (a : Fin 2 → Fin 3) : Prop := a = ![1, 2] ∨ a = ![2, 1]

private instance : DecidablePred IsNeelPair := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma isHermitian_neelVBSTerm (lam : ℝ) : (neelVBSTerm lam).IsHermitian := by
  ext σ τ
  rw [conjTranspose_apply, ← col_apply (neelVBSTerm lam) τ, ← mulVec_single_one,
    ← col_apply (neelVBSTerm lam) σ, ← mulVec_single_one, neelVBSTerm_mulVec,
    neelVBSTerm_mulVec, ← vecTwo_eta σ, ← vecTwo_eta τ]
  generalize σ 0 = p, σ 1 = q, τ 0 = r, τ 1 = s
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp

private lemma smul_diagonal_le_neelVBSTerm {lam γ : ℝ} (h1 : γ ≤ 1 - lam) (h2 : γ ≤ 2 * lam)
    (_h0 : 0 ≤ lam) :
    (γ : ℂ) • diagonal (fun τ ↦ if ¬ IsNeelPair τ then (1 : ℂ) else 0) ≤ neelVBSTerm lam := by
  rw [Matrix.le_iff]
  refine .of_dotProduct_mulVec_nonneg
    ((isHermitian_neelVBSTerm lam).sub (isHermitian_smul_diagonal γ _)) fun v ↦ ?_
  have key : star v ⬝ᵥ ((neelVBSTerm lam -
      (γ : ℂ) • diagonal (fun τ ↦ if ¬ IsNeelPair τ then (1 : ℂ) else 0)) *ᵥ v) =
      (((1 + lam - γ) * Complex.normSq (v ![0, 0]) + (2 * lam - γ) * Complex.normSq (v ![1, 1]) +
        (2 * lam - γ) * Complex.normSq (v ![2, 2]) : ℝ) : ℂ) +
      (star (v ![0, 1]) * (((1 - γ : ℝ) : ℂ) * v ![0, 1] + lam * v ![1, 0]) +
        star (v ![1, 0]) * (((1 - γ : ℝ) : ℂ) * v ![1, 0] + lam * v ![0, 1])) +
      (star (v ![0, 2]) * (((1 - γ : ℝ) : ℂ) * v ![0, 2] + lam * v ![2, 0]) +
        star (v ![2, 0]) * (((1 - γ : ℝ) : ℂ) * v ![2, 0] + lam * v ![0, 2])) := by
    rw [dotProduct, sum_vecTwo]
    simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal,
      neelVBSTerm_mulVec, Fin.sum_univ_three, IsNeelPair, Pi.star_apply]
    push_cast [← Complex.mul_conj]
    simp
    ring
  rw [key, quadraticForm_pair, quadraticForm_pair, ← Complex.ofReal_add, ← Complex.ofReal_add]
  refine Complex.zero_le_real.mpr ?_
  repeat' first
    | exact Complex.normSq_nonneg _
    | linarith
    | apply add_nonneg
    | apply mul_nonneg

/-- The letter at site `i` of the antiferromagnetic configuration: `+` if `i + s` is even, and `-`
otherwise. -/
def neelSpin (s i : ℕ) : Fin 3 := if Even (i + s) then 1 else 2

/-- The antiferromagnetic configuration on `N` sites: it starts with `+` for even `s`, and with `-`
for odd `s`. -/
def neelConfig (N s : ℕ) : Fin N → Fin 3 := fun i ↦ neelSpin s i

private lemma isNeelPair_iff {x y : Fin 3} :
    IsNeelPair ![x, y] ↔ x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1 := by
  simp [IsNeelPair]

private lemma isNeelPair_neelSpin (s i : ℕ) : IsNeelPair ![neelSpin s i, neelSpin s (i + 1)] := by
  rw [isNeelPair_iff]
  simp only [neelSpin, Nat.add_right_comm _ 1, Nat.even_add_one]
  split_ifs <;> simp

private lemma eq_neelSpin_succ {s i : ℕ} {x y : Fin 3} (h : IsNeelPair ![x, y])
    (hx : x = neelSpin s i) : y = neelSpin s (i + 1) := by
  have h1 := isNeelPair_neelSpin s i
  rw [isNeelPair_iff] at h h1
  rw [← hx] at h1
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact (h1.resolve_right fun h ↦ by simp at h).2.symm
  · exact (h1.resolve_left fun h ↦ by simp at h).2.symm

private lemma neelSpin_ne_zero (s i : ℕ) : neelSpin s i ≠ 0 := by
  unfold neelSpin; split_ifs <;> decide

private lemma exists_eq_neelSpin {x : Fin 3} (hx : x ≠ 0) (i : ℕ) :
    ∃ s < 2, x = neelSpin s i := by
  have h : x = 1 ∨ x = 2 := by fin_cases x <;> simp_all
  by_cases hi : Even i
  · obtain rfl | rfl := h
    · exact ⟨0, two_pos, by simp [neelSpin, hi]⟩
    · exact ⟨1, one_lt_two, by simp [neelSpin, hi, Nat.even_add_one]⟩
  · obtain rfl | rfl := h
    · exact ⟨1, one_lt_two, by simp [neelSpin, hi, Nat.even_add_one]⟩
    · exact ⟨0, two_pos, by simp [neelSpin, hi]⟩

private lemma eq_neelConfig {m : ℕ} {σ : Fin (m + 1) → Fin 3}
    (h : ∀ i : Fin m, IsNeelPair ![σ i.castSucc, σ i.succ]) (h0 : σ 0 ≠ 0) :
    σ = neelConfig (m + 1) 0 ∨ σ = neelConfig (m + 1) 1 := by
  obtain ⟨s, hs, h1⟩ := exists_eq_neelSpin h0 0
  have : σ = neelConfig (m + 1) s := by
    funext k
    induction k using Fin.induction with
    | zero => exact h1
    | succ i ih => exact eq_neelSpin_succ (h i) ih
  interval_cases s
  · exact Or.inl this
  · exact Or.inr this

private lemma neelConfig_ne (m : ℕ) : neelConfig (m + 1) 0 ≠ neelConfig (m + 1) 1 := fun h ↦ by
  simpa [neelConfig, neelSpin] using congrFun h 0

private lemma neelVBSTerm_apply_of_isNeelPair (lam : ℝ) (σ : Fin 2 → Fin 3)
    {τ : Fin 2 → Fin 3} (hτ : IsNeelPair τ) : neelVBSTerm lam σ τ = 0 := by
  rw [← col_apply (neelVBSTerm lam) τ, ← mulVec_single_one, neelVBSTerm_mulVec]
  generalize σ 0 = p, σ 1 = q
  obtain rfl | rfl := hτ <;> fin_cases p <;> fin_cases q <;> simp

/-- For `0 < λ < 1` and every chain of at least two sites, the kernel of the Hamiltonian is spanned
by the two antiferromagnetic configurations, and `min (1 - λ, 2λ)` is a spectral gap
(cond-mat/9410110, lines 2848--2850 and 2882--2883). -/
theorem neelVBS_kernel_and_gap {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (m : ℕ) :
    (∀ ψ, (Interaction.chainTranslates 2 (m + 2) (neelVBSTerm lam)).hamiltonian *ᵥ ψ = 0 ↔
      ψ ∈ Submodule.span ℂ {Pi.single (neelConfig (m + 2) 0) 1,
        Pi.single (neelConfig (m + 2) 1) 1}) ∧
    HasGapAboveKernel (Interaction.chainTranslates 2 (m + 2) (neelVBSTerm lam)).hamiltonian
      (min (1 - lam) (2 * lam)) := by
  obtain ⟨hker, hgap⟩ := kernel_and_gap_of_smul_diagonal_le (lt_min (by linarith) (by linarith))
    (smul_diagonal_le_neelVBSTerm (min_le_left (1 - lam) (2 * lam)) (min_le_right _ _) h0.le)
    (fun σ τ hτ ↦ neelVBSTerm_apply_of_isNeelPair lam σ (not_not.mp hτ)) (m + 2)
  refine ⟨fun ψ ↦ (hker ψ).trans ?_, hgap⟩
  have hn (s : ℕ) (i : Fin (m + 1)) :
      IsNeelPair ![neelConfig (m + 2) s i.castSucc, neelConfig (m + 2) s i.succ] :=
    isNeelPair_neelSpin s i
  rw [Submodule.mem_span_pair]
  constructor
  · intro h
    refine ⟨ψ (neelConfig (m + 2) 0), ψ (neelConfig (m + 2) 1), funext fun σ ↦ ?_⟩
    by_cases h0 : σ = neelConfig (m + 2) 0
    · subst h0; simp [neelConfig_ne]
    by_cases h1 : σ = neelConfig (m + 2) 1
    · subst h1; simp [(neelConfig_ne _).symm]
    have : ∃ i : Fin (m + 1), ¬ IsNeelPair (σ ∘
        chainWindow (N := m + 2) (k := 2) i.val (by omega)) := by
      by_contra! H
      simp only [comp_chainWindow_two] at H
      refine (eq_neelConfig H fun h ↦ ?_).elim h0 h1
      have := H 0
      rw [isNeelPair_iff, Fin.castSucc_zero, h] at this
      simp at this
    simp [h σ this, h0, h1]
  · rintro ⟨a, b, rfl⟩ σ ⟨i, hi⟩
    have h0 : σ ≠ neelConfig (m + 2) 0 := by
      rintro rfl; exact hi ((comp_chainWindow_two _ i).symm ▸ hn 0 i)
    have h1 : σ ≠ neelConfig (m + 2) 1 := by
      rintro rfl; exact hi ((comp_chainWindow_two _ i).symm ▸ hn 1 i)
    simp [h0, h1]

/-! ### The point `λ = 1` -/

private lemma neelVBSTerm_mulVec_single {p q : Fin 3} (h : p = 0 ∧ q ≠ 0 ∨ p ≠ 0 ∧ q = 0) :
    neelVBSTerm 1 *ᵥ Pi.single ![p, q] 1 =
      (1 : ℂ) • (Pi.single ![p, q] 1 + Pi.single ![q, p] 1) := by
  ext σ
  rw [neelVBSTerm_mulVec, ← vecTwo_eta σ]
  generalize σ 0 = r, σ 1 = s
  fin_cases p <;> fin_cases q <;> simp at h <;> fin_cases r <;> fin_cases s <;> simp

private lemma relation_neelVBSTerm {u : (Fin 2 → Fin 3) → ℂ}
    (hu : neelVBSTerm 1 *ᵥ u = 0) (p q : Fin 3) :
    (p = q → u ![p, q] = 0) ∧ (p = 0 ∨ q = 0 → u ![p, q] = -u ![q, p]) := by
  have h1 (p : Fin 3) : (neelVBSTerm 1 *ᵥ u) ![p, p] = 2 * u ![p, p] := by
    rw [neelVBSTerm_mulVec]
    fin_cases p <;> simp
    norm_num
  have h2 (p q : Fin 3) (h : p = 0 ∨ q = 0) (hpq : p ≠ q) :
      (neelVBSTerm 1 *ᵥ u) ![p, q] = u ![p, q] + u ![q, p] := by
    rw [neelVBSTerm_mulVec]
    fin_cases p <;> fin_cases q <;> simp at h hpq ⊢
  simp only [hu, Pi.zero_apply] at h1 h2
  have h3 (p : Fin 3) : u ![p, p] = 0 := (mul_eq_zero.mp (h1 p).symm).resolve_left two_ne_zero
  refine ⟨fun h ↦ h ▸ h3 p, fun h ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq; rw [h3, neg_zero]
  · exact eq_neg_of_add_eq_zero_left (h2 p q h hpq).symm

/-- The configuration with the letter `0` at site `j` between two antiferromagnetic configurations.
If the `0` is deleted, an antiferromagnetic configuration remains. -/
def neelDefectConfig (N s j : ℕ) : Fin N → Fin 3 := fun i ↦
  if i.val < j then neelSpin s i else if i.val = j then 0 else neelSpin (s + 1) i

private lemma neelDefect_comp_swap {m : ℕ} (s : ℕ) (i : Fin m) :
    neelDefectConfig (m + 1) s i ∘ Equiv.swap i.castSucc i.succ =
      neelDefectConfig (m + 1) s (i + 1) := by
  refine comp_swap_eq_of_exchange i (by simp [neelDefectConfig]) ?_ fun v hv hv' ↦ ?_
  · simp [neelDefectConfig, neelSpin, add_assoc, Nat.even_add]
  · have h1 : v.val ≠ i := fun h ↦ hv (Fin.ext h)
    have h2 : v.val ≠ i + 1 := fun h ↦ hv' (Fin.ext h)
    simp only [neelDefectConfig]
    split_ifs <;> first | rfl | omega

private lemma term_neelDefect {m : ℕ} (s : ℕ) (i : Fin m) (j : ℕ) :
    (Interaction.chainTranslates 2 (m + 1) (neelVBSTerm 1)).term i *ᵥ
      Pi.single (neelDefectConfig (m + 1) s j) 1 = if j = i ∨ j = i + 1 then
        (1 : ℂ) • (Pi.single (neelDefectConfig (m + 1) s i) 1 +
          Pi.single (neelDefectConfig (m + 1) s (i + 1)) 1) else 0 := by
  split_ifs with h
  · obtain rfl | rfl := h
    · refine (term_mulVec_single_of_exchange i _ (neelVBSTerm_mulVec_single
        (Or.inl ⟨?_, ?_⟩))).trans (by rw [neelDefect_comp_swap])
      · simp [neelDefectConfig]
      · simp [neelDefectConfig, neelSpin_ne_zero]
    · refine (term_mulVec_single_of_exchange i _ (neelVBSTerm_mulVec_single
        (Or.inr ⟨?_, ?_⟩))).trans ?_
      · simp [neelDefectConfig, neelSpin_ne_zero]
      · simp [neelDefectConfig]
      · rw [← neelDefect_comp_swap, Function.comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap,
          Equiv.coe_refl, Function.comp_id]
        exact congrArg _ (add_comm _ _)
  · push Not at h
    refine term_mulVec_single_eq_zero i _ ?_
    rw [mulVec_single_one]
    refine funext fun σ ↦ neelVBSTerm_apply_of_isNeelPair 1 σ ?_
    obtain hj | hj : i.val + 1 < j ∨ j < i.val := by omega
    · have h1 : i.val < j := by omega
      simpa [neelDefectConfig, h1, hj] using isNeelPair_neelSpin s i
    · have h1 : ¬ i.val < j := by omega
      have h2 : ¬ i.val + 1 < j := by omega
      simpa [neelDefectConfig, h1, h2, h.1.symm, h.2.symm] using isNeelPair_neelSpin (s + 1) i

private lemma posSemidef_neelVBSTerm {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (neelVBSTerm lam).PosSemidef := by
  have := smul_diagonal_le_neelVBSTerm (lam := lam) (γ := 0) (by linarith) (by linarith) h0
  rw [Complex.ofReal_zero, zero_smul] at this
  exact Matrix.nonneg_iff_posSemidef.mp this

private lemma eq_zero_of_neelVBS {m : ℕ} {ψ : (Fin (m + 1) → Fin 3) → ℂ}
    (hψ : (Interaction.chainTranslates 2 (m + 1) (neelVBSTerm 1)).hamiltonian *ᵥ ψ = 0)
    (hn : ∀ s < 2, ψ (neelConfig (m + 1) s) = 0)
    (hd : ∀ s < 2, ψ (neelDefectConfig (m + 1) s 0) = 0) :
    ψ = 0 := by
  have hrel (i : Fin m) (σ : Fin (m + 1) → Fin 3) :
      (σ i.castSucc = σ i.succ → ψ σ = 0) ∧ (σ i.castSucc = 0 ∨ σ i.succ = 0 →
        ψ σ = -ψ (σ ∘ Equiv.swap i.castSucc i.succ)) := by
    obtain ⟨u, hu, h1, h2⟩ := relation_of_hamiltonian_mulVec_eq_zero
      (posSemidef_neelVBSTerm zero_le_one le_rfl) hψ i σ
    rw [← h1, ← h2]
    exact relation_neelVBSTerm hu _ _
  have hswap (i : Fin m) (σ) (h : σ i.succ = 0) (_ : σ i.castSucc ≠ 0) := (hrel i σ).2 (Or.inr h)
  have htwo := eq_zero_of_two (fun i σ h h' ↦ (hrel i σ).1 (h.trans h'.symm)) hswap
  -- a zero on the first site
  have hfirst (σ : Fin (m + 1) → Fin 3) (h0 : σ 0 = 0) : ψ σ = 0 := by
    by_contra hσ
    have hne (k : Fin (m + 1)) (hk : 0 < k) : σ k ≠ 0 := fun h ↦ hσ (htwo k σ 0 hk h0 h)
    have hpair (i : Fin m) (hi : 0 < i.castSucc) : IsNeelPair ![σ i.castSucc, σ i.succ] := by
      have h1 := hne _ hi
      have h2 := hne _ (hi.trans i.castSucc_lt_succ)
      have h3 : σ i.castSucc ≠ σ i.succ := fun h ↦ hσ ((hrel i σ).1 h)
      rw [isNeelPair_iff]
      generalize σ i.castSucc = x, σ i.succ = y at *
      revert h1 h2 h3
      decide +revert
    obtain ⟨s, hs, h1⟩ : ∃ s < 2, ∀ k : Fin (m + 1), 0 < k → σ k = neelSpin (s + 1) k := by
      cases m with
      | zero => 
        exact ⟨0, two_pos, fun k hk ↦ absurd hk (by simp [Subsingleton.elim (α := Fin 1) k 0])⟩
      | succ m =>
        obtain ⟨s, hs, h1⟩ := exists_eq_neelSpin (hne 1 Fin.zero_lt_one) 2
        refine ⟨s, hs, fun k ↦ ?_⟩
        induction k using Fin.induction with
        | zero => exact fun h ↦ absurd h (lt_irrefl _)
        | succ i ih =>
          intro _
          rcases eq_or_ne i 0 with rfl | hi
          · change σ 1 = neelSpin (s + 1) 1
            rw [h1, neelSpin, neelSpin, show 1 + (s + 1) = 2 + s by ring]
          · have hi' : 0 < i.castSucc := Fin.pos_of_ne_zero (by simpa using hi)
            exact eq_neelSpin_succ (hpair i hi') (ih hi')
    refine hσ ?_
    rw [show σ = neelDefectConfig (m + 1) s 0 from funext fun k ↦ ?_]
    · exact hd s hs
    · rcases eq_or_ne k 0 with rfl | hk
      · simp [neelDefectConfig, h0]
      · rw [h1 k (Fin.pos_of_ne_zero hk)]; simp [neelDefectConfig, hk]
  have hzero (k : Fin (m + 1)) (σ : Fin (m + 1) → Fin 3) (h : σ k = 0) : ψ σ = 0 :=
    eq_zero_of_move (P := fun _ ↦ True) (j₀ := 0) (fun _ _ _ _ ↦ trivial) hswap
      (fun σ _ ↦ hfirst σ) k σ trivial (Fin.zero_le k) h
  funext σ
  by_contra hσ
  refine (eq_neelConfig (σ := σ) (fun i ↦ ?_) fun h ↦ hσ (hzero 0 σ h)).elim
    (fun h ↦ hσ (h ▸ hn 0 two_pos)) fun h ↦ hσ (h ▸ hn 1 one_lt_two)
  have h1 : σ i.castSucc ≠ 0 := fun h ↦ hσ (hzero _ σ h)
  have h2 : σ i.succ ≠ 0 := fun h ↦ hσ (hzero _ σ h)
  have h3 : σ i.castSucc ≠ σ i.succ := fun h ↦ hσ ((hrel i σ).1 h)
  rw [isNeelPair_iff]
  generalize σ i.castSucc = x, σ i.succ = y at *
  revert h1 h2 h3
  decide +revert

/-- For `λ = 1` and every chain of at least two sites, the two antiferromagnetic configurations and
the two alternating sums over the position of a `0` between them form a basis of the kernel
(cond-mat/9410110, lines 2832--2852). -/
theorem neelVBS_one_kernel (m : ℕ) :
    let ξ : Fin 4 → (Fin (m + 2) → Fin 3) → ℂ :=
      ![Pi.single (neelConfig (m + 2) 0) 1, Pi.single (neelConfig (m + 2) 1) 1,
        ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j • Pi.single (neelDefectConfig (m + 2) 1 j) 1,
        ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j • Pi.single (neelDefectConfig (m + 2) 0 j) 1]
    LinearIndependent ℂ ξ ∧ ∀ ψ,
      (Interaction.chainTranslates 2 (m + 2) (neelVBSTerm 1)).hamiltonian *ᵥ ψ = 0 ↔
        ψ ∈ Submodule.span ℂ (Set.range ξ) := by
  intro ξ
  have hdef (s j : ℕ) (hj : j < m + 2) : ∃ k, neelDefectConfig (m + 2) s j k = 0 :=
    ⟨⟨j, hj⟩, by simp [neelDefectConfig]⟩
  have hneel (s s' j : ℕ) (hj : j < m + 2) : neelConfig (m + 2) s ≠ neelDefectConfig (m + 2) s' j :=
    fun h ↦ by
      obtain ⟨k, hk⟩ := hdef s' j hj
      exact neelSpin_ne_zero s k ((congrFun h k).trans hk)
  have hdd (s s' j : ℕ) (hj : j < m + 2)
      (h : neelDefectConfig (m + 2) s j = neelDefectConfig (m + 2) s' 0) : j = 0 := by
    by_contra h0
    have := congrFun h 0
    simp [neelDefectConfig, Nat.pos_of_ne_zero h0, neelSpin_ne_zero] at this
  have hss : neelDefectConfig (m + 2) 1 0 ≠ neelDefectConfig (m + 2) 0 0 := fun h ↦ by
    have := congrFun h 1
    simp [neelDefectConfig, neelSpin, show ¬ Even 3 by decide] at this
  refine kernel_basis_of_representatives ![neelConfig (m + 2) 0, neelConfig (m + 2) 1,
    neelDefectConfig (m + 2) 1 0, neelDefectConfig (m + 2) 0 0] (fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) ?_ ?_ ?_
  · have hN (s : ℕ) : (Interaction.chainTranslates 2 (m + 2) (neelVBSTerm 1)).hamiltonian *ᵥ
        Pi.single (neelConfig (m + 2) s) 1 = 0 :=
      hamiltonian_mulVec_eq_zero_of_term fun i ↦ term_mulVec_single_eq_zero (m := m + 1) i _
        (by
          rw [mulVec_single_one]
          exact funext fun σ ↦ neelVBSTerm_apply_of_isNeelPair 1 σ (isNeelPair_neelSpin s i))
    have hD (s : ℕ) := hamiltonian_mulVec_alternating (m := m + 1) (neelDefectConfig (m + 2) s)
      fun i j _ ↦ term_neelDefect s i j
    exact Fin.forall_fin_succ.mpr ⟨hN 0, Fin.forall_fin_succ.mpr ⟨hN 1,
      Fin.forall_fin_two.mpr ⟨hD 1, hD 0⟩⟩⟩
  · have hN (s s' : ℕ) : (∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j •
        Pi.single (M := fun _ ↦ ℂ) (neelDefectConfig (m + 2) s j) 1) (neelConfig (m + 2) s') = 0 :=
      (sum_alternating_single_apply (m := m + 1) _ _ fun j hj _ ↦ hneel s' s j hj).trans
        (ite_eq_right (hneel s' s 0 (by omega)))
    have hD (s s' : ℕ) : (∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j •
        Pi.single (M := fun _ ↦ ℂ) (neelDefectConfig (m + 2) s j) 1)
          (neelDefectConfig (m + 2) s' 0) =
        if neelDefectConfig (m + 2) s' 0 = neelDefectConfig (m + 2) s 0 then 1 else 0 :=
      sum_alternating_single_apply (m := m + 1) _ _ fun j hj hj0 h ↦ hj0 (hdd s s' j hj h.symm)
    intro k l
    fin_cases k <;> fin_cases l
    all_goals first
      | exact (hN _ _).trans (by simp)
      | exact (hD _ _).trans (by simp [hss, hss.symm])
      | simp [ξ, neelConfig_ne, (neelConfig_ne _).symm, (hneel _ _ 0 (by omega : 0 < m + 2)).symm]
  · intro ψ hψ h
    refine eq_zero_of_neelVBS hψ (fun s hs ↦ ?_) fun s hs ↦ ?_
    · interval_cases s
      · exact h 0
      · exact h 1
    · interval_cases s
      · exact h 3
      · exact h 2

/-- At `λ = 1` the Hamiltonian on `N = m + 2` sites has the eigenvalue `2 (1 - cos (π / N))`. -/
theorem neelVBS_one_hasEigenvalue (m : ℕ) :
    Module.End.HasEigenvalue (toEuclideanLin
      (Interaction.chainTranslates 2 (m + 2) (neelVBSTerm 1)).hamiltonian)
      ((2 * (1 - Real.cos (Real.pi / (m + 2))) : ℝ) : ℂ) := by
  have := hasEigenvalue_particle (m := m + 1) m.succ_ne_zero (neelDefectConfig (m + 2) 0)
    (fun j hj h ↦ ?_) fun i j _ ↦ term_neelDefect 0 i j
  · convert this using 2
    push_cast
    ring_nf
  · by_contra h0
    have := congrFun h 0
    simp [neelDefectConfig, Nat.pos_of_ne_zero h0, neelSpin_ne_zero] at this

/-- At `λ = 1` there is no spectral gap that is uniform in the length of the chain. -/
theorem neelVBS_one_not_hasGapAboveKernel {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ m : ℕ in Filter.atTop,
    ¬ HasGapAboveKernel
      (Interaction.chainTranslates 2 (m + 2) (neelVBSTerm 1)).hamiltonian γ :=
  eventually_not_hasGapAboveKernel two_pos neelVBS_one_hasEigenvalue hγ

end MPSTensor
