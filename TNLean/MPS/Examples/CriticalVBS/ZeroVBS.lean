/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.CriticalVBS.ExchangeChain
public import TNLean.MPS.Examples.Spin.SpinOne

/-!
# A critical valence-bond solid with a product ground state

For `λ ∈ [0, 1]` the spin-`1` chain with the two-site term
`(Sᶻ ⊗ 1)² + (1 ⊗ Sᶻ)² + λ (-1 - (SᶻSᶻ)² + S·S / 2 + (S·S)² / 2)`.

* For `0 ≤ λ < 1` the kernel on `N ≥ 2` sites is spanned by the configuration `0…0`, and `1 - λ` is
  a spectral gap for every `N`.
* For `λ = 1` the kernel is four-dimensional. Three further vectors are alternating sums over the
  position of one `+`, over that of one `-`, and over those of one `+` and one `-`, with a sign
  that depends on their order. The Hamiltonian has the eigenvalue `1 - cos (π / N)`, and therefore
  no gap that is uniform in `N`.

The indices `0, 1, 2` of the letters stand for the eigenvalues `0, 1, -1` of `Sᶻ`. The source also
treats the infinite chain, which is not considered here.

**Local fix (range of a sum):** in the fourth kernel vector the source sums over the positions
`0 < x < y < N` of the two spins on the sites `1, …, N`. The pairs with `y = N` have to be included,
and are included here. Documented in `docs/paper-gaps/nachtergaele96_critical_trial_energy.tex`.

## References

* [Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*,
  arXiv:cond-mat/9410110, Example 2, lines 2902--2936](https://arxiv.org/abs/cond-mat/9410110)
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

/-- The two-site term `(Sᶻ ⊗ 1)² + (1 ⊗ Sᶻ)² + λ (-1 - (SᶻSᶻ)² + S·S / 2 + (S·S)² / 2)`
(cond-mat/9410110, lines 2902--2908). -/
def zeroVBSTerm (lam : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  LinearMap.toMatrix' (Z 0 ^ 2 + Z 1 ^ 2 +
    (lam : ℂ) • (-1 - (Z 0 * Z 1) ^ 2 + (1 / 2 : ℂ) • E + (1 / 2 : ℂ) • E ^ 2))

/-- The two-site term exchanges different letters, and is diagonal on pairs of equal ones. -/
theorem zeroVBSTerm_mulVec (lam : ℝ) (v : NSiteSpace (Fin 3) 2) (σ : Cfg 3 2) :
    (zeroVBSTerm lam *ᵥ v) σ =
      !![0, (1 - lam / 2) * v ![0, 1] + lam / 2 * v ![1, 0],
          (1 - lam / 2) * v ![0, 2] + lam / 2 * v ![2, 0];
        (1 - lam / 2) * v ![1, 0] + lam / 2 * v ![0, 1], (2 - lam) * v ![1, 1],
          (2 - 3 * lam / 2) * v ![1, 2] + lam / 2 * v ![2, 1];
        (1 - lam / 2) * v ![2, 0] + lam / 2 * v ![0, 2],
          (2 - 3 * lam / 2) * v ![2, 1] + lam / 2 * v ![1, 2],
          (2 - lam) * v ![2, 2]] (σ 0) (σ 1) := by
  rw [zeroVBSTerm, LinearMap.toMatrix'_mulVec]
  have hσ : σ = ![σ 0, σ 1] := by ext k; fin_cases k <;> rfl
  rw [hσ]
  generalize σ 0 = p, σ 1 = q
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, pow_two,
    mul_apply_eq_comp, one_apply_eq_self, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    siteOperator_spinOneOperator_two_apply, spinExchange_spinOneOperator_zero_one_apply,
    smul_eq_mul, LinearMap.neg_apply, Pi.neg_apply]
  fin_cases p <;> fin_cases q <;> simp <;> ring_nf
  simp

private lemma isHermitian_zeroVBSTerm (lam : ℝ) : (zeroVBSTerm lam).IsHermitian := by
  ext σ τ
  rw [conjTranspose_apply, ← col_apply (zeroVBSTerm lam) τ, ← mulVec_single_one,
    ← col_apply (zeroVBSTerm lam) σ, ← mulVec_single_one, zeroVBSTerm_mulVec,
    zeroVBSTerm_mulVec, ← vecTwo_eta σ, ← vecTwo_eta τ]
  generalize σ 0 = p, σ 1 = q, τ 0 = r, τ 1 = s
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp

private lemma smul_diagonal_le_zeroVBSTerm {lam γ : ℝ} (h1 : γ ≤ 1 - lam) (h0 : 0 ≤ lam)
    (h2 : lam ≤ 1) :
    (γ : ℂ) • diagonal (fun τ ↦ if ¬ τ = ![0, 0] then (1 : ℂ) else 0) ≤ zeroVBSTerm lam := by
  rw [Matrix.le_iff]
  refine .of_dotProduct_mulVec_nonneg
    ((isHermitian_zeroVBSTerm lam).sub (isHermitian_smul_diagonal γ _)) fun v ↦ ?_
  have key : star v ⬝ᵥ ((zeroVBSTerm lam -
      (γ : ℂ) • diagonal (fun τ ↦ if ¬ τ = ![0, 0] then (1 : ℂ) else 0)) *ᵥ v) =
      (((2 - lam - γ) * Complex.normSq (v ![1, 1]) +
        (2 - lam - γ) * Complex.normSq (v ![2, 2]) : ℝ) : ℂ) +
      (star (v ![0, 1]) * (((1 - lam / 2 - γ : ℝ) : ℂ) * v ![0, 1] + (lam / 2 : ℝ) * v ![1, 0]) +
        star (v ![1, 0]) * (((1 - lam / 2 - γ : ℝ) : ℂ) * v ![1, 0] + (lam / 2 : ℝ) * v ![0, 1])) +
      (star (v ![0, 2]) * (((1 - lam / 2 - γ : ℝ) : ℂ) * v ![0, 2] + (lam / 2 : ℝ) * v ![2, 0]) +
        star (v ![2, 0]) * (((1 - lam / 2 - γ : ℝ) : ℂ) * v ![2, 0] + (lam / 2 : ℝ) * v ![0, 2])) +
      (star (v ![1, 2]) *
          (((2 - 3 * lam / 2 - γ : ℝ) : ℂ) * v ![1, 2] + (lam / 2 : ℝ) * v ![2, 1]) +
        star (v ![2, 1]) *
          (((2 - 3 * lam / 2 - γ : ℝ) : ℂ) * v ![2, 1] + (lam / 2 : ℝ) * v ![1, 2])) := by
    rw [dotProduct, sum_vecTwo]
    simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal,
      zeroVBSTerm_mulVec, Fin.sum_univ_three, Pi.star_apply]
    push_cast [← Complex.mul_conj]
    simp
    ring
  rw [key, quadraticForm_pair, quadraticForm_pair, quadraticForm_pair, ← Complex.ofReal_add,
    ← Complex.ofReal_add, ← Complex.ofReal_add]
  refine Complex.zero_le_real.mpr ?_
  repeat' first
    | exact Complex.normSq_nonneg _
    | linarith
    | apply add_nonneg
    | apply mul_nonneg

private lemma zeroVBSTerm_apply_zero (lam : ℝ) (σ : Fin 2 → Fin 3) :
    zeroVBSTerm lam σ ![0, 0] = 0 := by
  rw [← col_apply (zeroVBSTerm lam) ![0, 0], ← mulVec_single_one, zeroVBSTerm_mulVec]
  generalize σ 0 = p, σ 1 = q
  fin_cases p <;> fin_cases q <;> simp

/-- For `0 ≤ λ < 1` and every chain of at least two sites, the kernel of the Hamiltonian is spanned
by the configuration `0…0`, and `1 - λ` is a spectral gap (cond-mat/9410110, lines 2923--2930). -/
theorem zeroVBS_kernel_and_gap {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (m : ℕ) :
    (∀ ψ, (Interaction.chainTranslates 2 (m + 2) (zeroVBSTerm lam)).hamiltonian *ᵥ ψ = 0 ↔
      ψ ∈ Submodule.span ℂ {Pi.single (0 : Fin (m + 2) → Fin 3) 1}) ∧
    HasGapAboveKernel (Interaction.chainTranslates 2 (m + 2) (zeroVBSTerm lam)).hamiltonian
      (1 - lam) := by
  obtain ⟨hker, hgap⟩ := kernel_and_gap_of_smul_diagonal_le (by linarith)
    (smul_diagonal_le_zeroVBSTerm (le_refl (1 - lam)) h0 h1.le)
    (fun σ τ hτ ↦ (not_not.mp hτ) ▸ zeroVBSTerm_apply_zero lam σ) (m + 2)
  refine ⟨fun ψ ↦ (hker ψ).trans ?_, hgap⟩
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨ψ 0, funext fun σ ↦ ?_⟩
    by_cases hσ : σ = 0
    · subst hσ; simp
    have : ∃ i : Fin (m + 1), ¬ (σ ∘
        chainWindow (N := m + 2) (k := 2) i.val (by omega)) = ![0, 0] := by
      by_contra! H
      simp only [comp_chainWindow_two] at H
      refine hσ (funext fun k ↦ ?_)
      cases k using Fin.cases with
      | zero => exact congrFun (H 0) 0
      | succ i => exact congrFun (H i) 1
    simp [h σ this, hσ]
  · rintro ⟨a, rfl⟩ σ ⟨i, hi⟩
    have h0 : σ ≠ 0 := by
      rintro rfl; exact hi ((comp_chainWindow_two 0 i).trans (by simp))
    simp [h0]

/-! ### The point `λ = 1` -/

private lemma zeroVBSTerm_mulVec_single {p q : Fin 3} (h : p ≠ q) :
    zeroVBSTerm 1 *ᵥ Pi.single ![p, q] 1 =
      (1 / 2 : ℂ) • (Pi.single ![p, q] 1 + Pi.single ![q, p] 1) := by
  ext σ
  rw [zeroVBSTerm_mulVec, ← vecTwo_eta σ]
  generalize σ 0 = r, σ 1 = s
  fin_cases p <;> fin_cases q <;> simp at h <;> fin_cases r <;> fin_cases s <;> simp <;> norm_num

private lemma relation_zeroVBSTerm {u : (Fin 2 → Fin 3) → ℂ}
    (hu : zeroVBSTerm 1 *ᵥ u = 0) (p q : Fin 3) :
    (p = q → p ≠ 0 → u ![p, q] = 0) ∧ (p ≠ q → u ![p, q] = -u ![q, p]) := by
  have h1 (p : Fin 3) (hp : p ≠ 0) : (zeroVBSTerm 1 *ᵥ u) ![p, p] = u ![p, p] := by
    rw [zeroVBSTerm_mulVec]
    fin_cases p <;> simp at hp ⊢ <;> norm_num
  have h2 (p q : Fin 3) (hpq : p ≠ q) :
      (zeroVBSTerm 1 *ᵥ u) ![p, q] = 1 / 2 * (u ![p, q] + u ![q, p]) := by
    rw [zeroVBSTerm_mulVec]
    fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> ring
  simp only [hu, Pi.zero_apply] at h1 h2
  refine ⟨fun h hp ↦ h ▸ (h1 p hp).symm, fun h ↦ eq_neg_of_add_eq_zero_left ?_⟩
  exact (mul_eq_zero.mp (h2 p q h).symm).resolve_left (by norm_num)

/-- The configuration with the letter `a` at site `j` and `0` elsewhere. -/
def oneSpinConfig (N : ℕ) (a : Fin 3) (j : ℕ) : Fin N → Fin 3 := fun i ↦
  if i.val = j then a else 0

private lemma oneSpin_comp_swap {m : ℕ} (a : Fin 3) (i : Fin m) :
    oneSpinConfig (m + 1) a i ∘ Equiv.swap i.castSucc i.succ = oneSpinConfig (m + 1) a (i + 1) := by
  refine comp_swap_eq_of_exchange i (by simp [oneSpinConfig]) (by simp [oneSpinConfig])
    fun v hv hv' ↦ ?_
  have h1 : v.val ≠ i := fun h ↦ hv (Fin.ext h)
  have h2 : v.val ≠ i + 1 := fun h ↦ hv' (Fin.ext h)
  simp [oneSpinConfig, h1, h2]

private lemma term_oneSpin {m : ℕ} {a : Fin 3} (ha : a ≠ 0) (i : Fin m) (j : ℕ) :
    (Interaction.chainTranslates 2 (m + 1) (zeroVBSTerm 1)).term i *ᵥ
      Pi.single (oneSpinConfig (m + 1) a j) 1 = if j = i ∨ j = i + 1 then
        (1 / 2 : ℂ) • (Pi.single (oneSpinConfig (m + 1) a i) 1 +
          Pi.single (oneSpinConfig (m + 1) a (i + 1)) 1) else 0 := by
  split_ifs with h
  · obtain rfl | rfl := h
    · refine (term_mulVec_single_of_exchange i _ (zeroVBSTerm_mulVec_single
        ?_)).trans (by rw [oneSpin_comp_swap])
      simp [oneSpinConfig, ha]
    · refine (term_mulVec_single_of_exchange i _ (zeroVBSTerm_mulVec_single
        ?_)).trans ?_
      · simp [oneSpinConfig, ha.symm]
      · rw [← oneSpin_comp_swap, Function.comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap,
          Equiv.coe_refl, Function.comp_id]
        exact congrArg _ (add_comm _ _)
  · push Not at h
    refine term_mulVec_single_eq_zero i _ ?_
    rw [show ![oneSpinConfig (m + 1) a j i.castSucc, oneSpinConfig (m + 1) a j i.succ] = ![0, 0] by
      simp [oneSpinConfig, h.1.symm, h.2.symm], mulVec_single_one]
    exact funext (zeroVBSTerm_apply_zero 1)

private lemma posSemidef_zeroVBSTerm {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (zeroVBSTerm lam).PosSemidef := by
  have := smul_diagonal_le_zeroVBSTerm (lam := lam) (γ := 0) (by linarith) h0 h1
  rw [Complex.ofReal_zero, zero_smul] at this
  exact Matrix.nonneg_iff_posSemidef.mp this

private lemma eq_zero_of_zeroVBS {m : ℕ} {ψ : (Fin (m + 2) → Fin 3) → ℂ}
    (hψ : (Interaction.chainTranslates 2 (m + 2) (zeroVBSTerm 1)).hamiltonian *ᵥ ψ = 0)
    (h0 : ψ 0 = 0) (h1 : ψ (Pi.single 0 1) = 0) (h2 : ψ (Pi.single 0 2) = 0)
    (h12 : ψ (Function.update (Pi.single 0 1) 1 2) = 0) : ψ = 0 := by
  have hrel (i : Fin (m + 1)) (σ : Fin (m + 2) → Fin 3) :
      (σ i.castSucc = σ i.succ → σ i.castSucc ≠ 0 → ψ σ = 0) ∧ (σ i.castSucc ≠ σ i.succ →
        ψ σ = -ψ (σ ∘ Equiv.swap i.castSucc i.succ)) := by
    obtain ⟨u, hu, h1, h2⟩ := relation_of_hamiltonian_mulVec_eq_zero
      (posSemidef_zeroVBSTerm zero_le_one le_rfl) hψ i σ
    rw [← h1, ← h2]
    exact relation_zeroVBSTerm hu _ _
  have hswap (a : Fin 3) (i : Fin (m + 1)) (σ) (h : σ i.succ = a) (h' : σ i.castSucc ≠ a) :=
    (hrel i σ).2 fun h1 ↦ h' (h1.trans h)
  have htwo {a : Fin 3} (ha : a ≠ 0) :=
    eq_zero_of_two (fun i σ h h' ↦ (hrel i σ).1 (h.trans h'.symm) (h ▸ ha)) (hswap a)
  have h3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  -- a `+` on the first and a `-` on the second site
  have hpair (k : Fin (m + 2)) (hk : 0 < k) (σ : Fin (m + 2) → Fin 3) (hσ0 : σ 0 = 1)
      (hσk : σ k = 2) : ψ σ = 0 := by
    refine eq_zero_of_move (P := fun σ ↦ σ 0 = 1) (j₀ := 1) (fun i σ hi hσ ↦ ?_) (hswap 2)
      (fun σ hσ hσ1 ↦ ?_) k σ hσ0 (Fin.one_le_of_ne_zero hk.ne') hσk
    · have : (0 : Fin (m + 2)) < i.castSucc := Fin.zero_lt_one.trans_le hi
      rwa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne this.ne
        (this.trans i.castSucc_lt_succ).ne]
    · by_contra h
      refine h ((congrArg ψ (funext fun k ↦ ?_)).trans h12)
      by_cases hk1 : k = 1
      · subst hk1; simp [hσ1]
      by_cases hk0 : k = 0
      · subst hk0; simp [hσ]
      rw [Function.update_of_ne hk1, Pi.single_eq_of_ne hk0]
      obtain hx | hx | hx := h3 (σ k)
      · exact hx
      · exact absurd (htwo one_ne_zero k σ 0 (Fin.pos_of_ne_zero hk0) hσ hx) h
      · exact absurd (htwo (a := 2) (by decide) k σ 1 (lt_of_le_of_ne (Fin.one_le_of_ne_zero hk0)
          (Ne.symm hk1)) hσ1 hx) h
  have hone (k : Fin (m + 2)) (σ : Fin (m + 2) → Fin 3) (h : σ k = 1) : ψ σ = 0 := by
    refine eq_zero_of_move (P := fun _ ↦ True) (j₀ := 0) (fun _ _ _ _ ↦ trivial) (hswap 1)
      (fun σ _ hσ ↦ ?_) k σ trivial (Fin.zero_le k) h
    by_contra h
    refine h ((congrArg ψ (funext fun k ↦ ?_)).trans h1)
    by_cases hk0 : k = 0
    · subst hk0; simp [hσ]
    rw [Pi.single_eq_of_ne hk0]
    obtain hx | hx | hx := h3 (σ k)
    · exact hx
    · exact absurd (htwo one_ne_zero k σ 0 (Fin.pos_of_ne_zero hk0) hσ hx) h
    · exact absurd (hpair k (Fin.pos_of_ne_zero hk0) σ hσ hx) h
  have htwo' (k : Fin (m + 2)) (σ : Fin (m + 2) → Fin 3) (h : σ k = 2) : ψ σ = 0 := by
    refine eq_zero_of_move (P := fun _ ↦ True) (j₀ := 0) (fun _ _ _ _ ↦ trivial) (hswap 2)
      (fun σ _ hσ ↦ ?_) k σ trivial (Fin.zero_le k) h
    by_contra h
    refine h ((congrArg ψ (funext fun k ↦ ?_)).trans h2)
    by_cases hk0 : k = 0
    · subst hk0; simp [hσ]
    rw [Pi.single_eq_of_ne hk0]
    obtain hx | hx | hx := h3 (σ k)
    · exact hx
    · exact absurd (hone k σ hx) h
    · exact absurd (htwo (a := 2) (by decide) k σ 0 (Fin.pos_of_ne_zero hk0) hσ hx) h
  funext σ
  by_contra h
  refine h ((congrArg ψ (funext fun k ↦ ?_)).trans h0)
  obtain hx | hx | hx := h3 (σ k)
  · exact hx
  · exact absurd (hone k σ hx) h
  · exact absurd (htwo' k σ hx) h

/-- A `+` at `x` and a `-` at `y`. -/
def spinPairConfig {N : ℕ} (x y : Fin N) : Fin N → Fin 3 := Function.update (Pi.single x 1) y 2

/-- The amplitude `(-1) ^ (x + y)` for `x < y`, its opposite for `y < x`, and zero for `x = y`. -/
def spinPairSign {N : ℕ} (x y : Fin N) : ℂ :=
  if x < y then (-1) ^ (x.val + y.val) else if y < x then (-1) ^ (x.val + y.val + 1) else 0

private lemma spinPair_comp_swap {N : ℕ} (x y a b : Fin N) :
    spinPairConfig x y ∘ Equiv.swap a b =
      spinPairConfig (Equiv.swap a b x) (Equiv.swap a b y) := by
  funext v
  simp only [spinPairConfig, Function.comp_apply, Function.update_apply, Pi.single_apply,
    Equiv.swap_apply_eq_iff]

private lemma spinPairSign_swap {m : ℕ} (i : Fin m) {x y : Fin (m + 1)}
    (h : spinPairConfig x y i.castSucc ≠ spinPairConfig x y i.succ) :
    spinPairSign (Equiv.swap i.castSucc i.succ x) (Equiv.swap i.castSucc i.succ y) =
      -spinPairSign x y := by
  have hh : x = i.castSucc ∨ x = i.succ ∨ y = i.castSucc ∨ y = i.succ := by
    by_contra! H
    refine h ?_
    simp [spinPairConfig, H.1.symm, H.2.1.symm, H.2.2.1.symm, H.2.2.2.symm]
  clear h
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hh
  simp only [spinPairSign, Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> try simp only [Fin.val_castSucc, Fin.val_succ] at *
  all_goals
    first
    | omega
    | exact neg_zero.symm
    | (simp only [*]; ring)

private lemma term_spinPair {m : ℕ} (i : Fin m) :
    (Interaction.chainTranslates 2 (m + 1) (zeroVBSTerm 1)).term i *ᵥ
      (∑ p : Fin (m + 1) × Fin (m + 1),
        spinPairSign p.1 p.2 • Pi.single (spinPairConfig p.1 p.2) 1) =
        0 := by
  set T := (Interaction.chainTranslates 2 (m + 1) (zeroVBSTerm 1)).term i
  let τ := Equiv.swap i.castSucc i.succ
  let F : Fin (m + 1) × Fin (m + 1) → (Fin (m + 1) → Fin 3) → ℂ := fun p ↦
    spinPairSign p.1 p.2 • T *ᵥ Pi.single (spinPairConfig p.1 p.2) 1
  have hF (p) : F (τ p.1, τ p.2) = -F p := by
    simp only [F]
    rw [← spinPair_comp_swap]
    by_cases h : spinPairConfig p.1 p.2 i.castSucc = spinPairConfig p.1 p.2 i.succ
    · by_cases hp : p.1 = p.2
      · simp [spinPairSign, hp]
      have hz : spinPairConfig p.1 p.2 i.castSucc = 0 := by
        have hi := i.castSucc_lt_succ.ne
        simp only [spinPairConfig, Function.update_apply, Pi.single_apply] at h ⊢
        split_ifs at h ⊢ <;> simp_all
      have hT (c : Fin (m + 1) → Fin 3) (h1 : c i.castSucc = 0) (h2 : c i.succ = 0) :
          T *ᵥ Pi.single c 1 = 0 := term_mulVec_single_eq_zero i c <| by
        rw [h1, h2, mulVec_single_one]
        exact funext (zeroVBSTerm_apply_zero 1)
      rw [hT _ hz (h ▸ hz), hT _ (by simpa using h ▸ hz) (by simpa using hz), smul_zero, smul_zero,
        neg_zero]
    · rw [spinPairSign_swap i h, neg_smul]
      congr 2
      refine (term_mulVec_single_of_exchange i _ (zeroVBSTerm_mulVec_single ?_)).trans
        (Eq.trans ?_ (term_mulVec_single_of_exchange i _
          (zeroVBSTerm_mulVec_single h)).symm)
      · simpa using Ne.symm h
      · rw [Function.comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl,
          Function.comp_id]
        exact congrArg _ (add_comm _ _)
  have h1 : ∑ p, F p = -∑ p, F p := by
    rw [← Finset.sum_neg_distrib, ← (τ.prodCongr τ).sum_comp]
    exact Finset.sum_congr rfl fun p _ ↦ hF p
  rw [mulVec_sum]
  simp only [mulVec_smul]
  exact self_eq_neg.mp h1

private lemma oneSpinConfig_zero (m : ℕ) (a : Fin 3) :
    oneSpinConfig (m + 1) a 0 = Pi.single 0 a := by
  funext k
  simp [oneSpinConfig, Pi.single_apply]

/-- For `λ = 1` and every chain of at least two sites, the configuration `0…0`, the alternating sums
over the position of one `+` and of one `-`, and the signed sum over the positions of one `+` and
one `-` form a basis of the kernel (cond-mat/9410110, lines 2909--2926). -/
theorem zeroVBS_one_kernel (m : ℕ) :
    let ξ : Fin 4 → (Fin (m + 2) → Fin 3) → ℂ :=
      ![Pi.single 0 1,
        ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j • Pi.single (oneSpinConfig (m + 2) 1 j) 1,
        ∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j • Pi.single (oneSpinConfig (m + 2) 2 j) 1,
        ∑ p : Fin (m + 2) × Fin (m + 2),
          spinPairSign p.1 p.2 • Pi.single (spinPairConfig p.1 p.2) 1]
    LinearIndependent ℂ ξ ∧ ∀ ψ,
      (Interaction.chainTranslates 2 (m + 2) (zeroVBSTerm 1)).hamiltonian *ᵥ ψ = 0 ↔
        ψ ∈ Submodule.span ℂ (Set.range ξ) := by
  intro ξ
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_lt_one.ne
  have hpair {x y : Fin (m + 2)} (h : x ≠ y) :
      spinPairConfig x y x = 1 ∧ spinPairConfig x y y = 2 := by
    simp [spinPairConfig, h]
  have hone (a : Fin 3) (ha : a ≠ 0) (σ : Fin (m + 2) → Fin 3) (hσ : σ 0 = 0 → ∀ k, σ k = 0) :
      (∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j •
        Pi.single (M := fun _ ↦ ℂ) (oneSpinConfig (m + 2) a j) 1) σ =
      if σ = Pi.single 0 a then 1 else 0 := by
    rw [← oneSpinConfig_zero (m + 1)]
    refine sum_alternating_single_apply (m := m + 1) _ _ fun j hj hj0 h ↦ ha ?_
    have h1 := congrFun h ⟨j, hj⟩
    have h2 := hσ ((congrFun h 0).trans (by simp [oneSpinConfig, hj0.symm])) ⟨j, hj⟩
    simpa [oneSpinConfig, h2] using h1.symm
  have hsum (σ : Fin (m + 2) → Fin 3) (hσ : ∀ x y : Fin (m + 2), x ≠ y → (x, y) ≠ (0, 1) →
      σ ≠ spinPairConfig x y) :
      (∑ p : Fin (m + 2) × Fin (m + 2), spinPairSign p.1 p.2 •
        Pi.single (M := fun _ ↦ ℂ) (spinPairConfig p.1 p.2) 1) σ =
      if σ = spinPairConfig 0 1 then -1 else 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (0, 1) (fun p _ hp ↦ ?_) (by simp)]
    · simp [spinPairSign]
    · by_cases h : p.1 = p.2
      · simp [spinPairSign, h]
      · simp [hσ p.1 p.2 h hp]
  refine kernel_basis_of_representatives ![0, Pi.single 0 1, Pi.single 0 2, spinPairConfig 0 1]
    ![1, 1, 1, -1] ?_ ?_ ?_ ?_
  · intro k; fin_cases k <;> simp
  · have h0 : (Interaction.chainTranslates 2 (m + 2) (zeroVBSTerm 1)).hamiltonian *ᵥ
        Pi.single 0 1 = 0 :=
      hamiltonian_mulVec_eq_zero_of_term fun i ↦ term_mulVec_single_eq_zero (m := m + 1) i _
        (by
          rw [mulVec_single_one]
          exact funext (zeroVBSTerm_apply_zero 1))
    have hD (a : Fin 3) (ha : a ≠ 0) := hamiltonian_mulVec_alternating (m := m + 1)
      (oneSpinConfig (m + 2) a) fun i j _ ↦ term_oneSpin ha i j
    exact Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨hD 1 one_ne_zero,
      Fin.forall_fin_two.mpr ⟨hD 2 (by decide), hamiltonian_mulVec_eq_zero_of_term
        fun i ↦ term_spinPair (m := m + 1) i⟩⟩⟩
  · have h2 : (2 : Fin 3) ≠ 0 := by decide
    have hs (a : Fin 3) : (Pi.single 0 a : Fin (m + 2) → Fin 3) 1 = 0 :=
      Pi.single_eq_of_ne h01.symm a
    have hp := hpair h01
    have hP (a : Fin 3) : spinPairConfig (0 : Fin (m + 2)) 1 ≠ Pi.single 0 a := fun h ↦
      h2 (hp.2.symm.trans ((congrFun h 1).trans (hs a)))
    have hP0 : spinPairConfig (0 : Fin (m + 2)) 1 ≠ 0 := fun h ↦ h2 (hp.2.symm.trans (congrFun h 1))
    have hS (a b : Fin 3) : (Pi.single 0 a : Fin (m + 2) → Fin 3) = Pi.single 0 b ↔ a = b :=
      Pi.single_inj _
    have hS0 (a : Fin 3) : (Pi.single 0 a : Fin (m + 2) → Fin 3) = 0 ↔ a = 0 :=
      Pi.single_eq_zero_iff
    have hnp (σ : Fin (m + 2) → Fin 3) (hσ : ∀ k, k ≠ 0 → σ k = 0) (x y)
        (h : x ≠ y) : σ ≠ spinPairConfig x y := fun h' ↦ by
      by_cases hx : x = 0
      · exact h2 ((hpair h).2.symm.trans ((congrFun h' y).symm.trans (hσ y (hx ▸ h.symm))))
      · exact one_ne_zero ((hpair h).1.symm.trans ((congrFun h' x).symm.trans (hσ x hx)))
    have hp0 (h : spinPairConfig (0 : Fin (m + 2)) 1 0 = 0) :
        ∀ k, spinPairConfig (0 : Fin (m + 2)) 1 k = 0 :=
      absurd (hp.1.symm.trans h) one_ne_zero
    have hq (σ : Fin (m + 2) → Fin 3) (hσ : ∀ k, k ≠ 0 → σ k = 0) (hσ' : σ ≠ spinPairConfig 0 1) :=
      (hsum σ fun x y h _ ↦ hnp σ hσ x y h).trans (ite_eq_right hσ')
    have hzero (a : Fin 3) (k : Fin (m + 2)) (hk : k ≠ 0) :
        (Pi.single 0 a : Fin (m + 2) → Fin 3) k = 0 := by
      rw [Pi.single_apply, ite_eq_right hk]
    have hs' (a : Fin 3) (h : (Pi.single 0 a : Fin (m + 2) → Fin 3) 0 = 0) (k : Fin (m + 2)) :
        (Pi.single 0 a : Fin (m + 2) → Fin 3) k = 0 := by
      by_cases hk : k = 0
      · exact hk ▸ h
      · exact hzero a k hk
    have hq12 := (hsum (spinPairConfig 0 1) fun x y h h' e ↦ h' (by
      have hx := (congrFun e x).trans (hpair h).1
      have hy := (congrFun e y).trans (hpair h).2
      have hx0 : x = 0 := by
        by_contra hx0
        by_cases hx1 : x = 1
        · rw [hx1, hp.2] at hx
          exact absurd hx (by decide)
        · simp [spinPairConfig, hx0, hx1] at hx
      have hy1 : y = 1 := by
        by_contra hy1
        simp [spinPairConfig, hy1, hx0 ▸ h.symm] at hy
      rw [hx0, hy1])).trans (ite_eq_left rfl)
    have h1 (a : Fin 3) (ha : a ≠ 0) := hone a ha 0 fun _ _ ↦ rfl
    have h2' (a b : Fin 3) (ha : a ≠ 0) := hone a ha (Pi.single 0 b) (hs' b)
    have h3 (a : Fin 3) (ha : a ≠ 0) := hone a ha (spinPairConfig 0 1) hp0
    have hS0' (a : Fin 3) : (0 : Fin (m + 2) → Fin 3) = Pi.single 0 a ↔ a = 0 :=
      eq_comm.trans (hS0 a)
    have row0 : ∀ l, ξ 0 (![0, Pi.single 0 1, Pi.single 0 2, spinPairConfig 0 1] l) =
        if 0 = l then ![(1 : ℂ), 1, 1, -1] l else 0 := by
      refine Fin.forall_fin_succ.mpr ⟨Pi.single_eq_same _ _, Fin.forall_fin_succ.mpr
        ⟨Pi.single_eq_of_ne (mt (hS0 1).mp one_ne_zero) _, Fin.forall_fin_two.mpr
          ⟨Pi.single_eq_of_ne (mt (hS0 2).mp h2) _, Pi.single_eq_of_ne hP0 _⟩⟩⟩
    have row (a : Fin 3) (ha : a ≠ 0) (n : Fin 4) (hn : n = a.castSucc) : ∀ l,
        (∑ j ∈ Finset.range (m + 2), (-1 : ℂ) ^ j •
          Pi.single (M := fun _ ↦ ℂ) (oneSpinConfig (m + 2) a j) 1)
            (![0, Pi.single 0 1, Pi.single 0 2, spinPairConfig 0 1] l) =
        if n = l then ![(1 : ℂ), 1, 1, -1] l else 0 := by
      subst hn
      refine Fin.forall_fin_succ.mpr ⟨(h1 a ha).trans ?_, Fin.forall_fin_succ.mpr
        ⟨(h2' a 1 ha).trans ?_, Fin.forall_fin_two.mpr ⟨(h2' a 2 ha).trans ?_, (h3 a ha).trans ?_⟩⟩⟩
      all_goals simp only [hS0', hS, hP, ite_false]
      all_goals fin_cases a <;> simp at ha ⊢
    refine Fin.forall_fin_succ.mpr ⟨row0, Fin.forall_fin_succ.mpr ⟨row 1 one_ne_zero _ rfl,
      Fin.forall_fin_two.mpr ⟨row 2 h2 _ rfl, ?_⟩⟩⟩
    refine Fin.forall_fin_succ.mpr ⟨(hq _ (fun _ _ ↦ rfl) hP0.symm).trans (by simp),
      Fin.forall_fin_succ.mpr ⟨(hq _ (hzero 1) (hP 1).symm).trans (by simp),
      Fin.forall_fin_two.mpr ⟨(hq _ (hzero 2) (hP 2).symm).trans (by simp), hq12.trans (by simp)⟩⟩⟩
  · intro ψ hψ h
    exact eq_zero_of_zeroVBS hψ (h 0) (h 1) (h 2) (h 3)

/-- At `λ = 1` the Hamiltonian on `N = m + 2` sites has the eigenvalue `1 - cos (π / N)`. -/
theorem zeroVBS_one_hasEigenvalue (m : ℕ) :
    Module.End.HasEigenvalue (toEuclideanLin
      (Interaction.chainTranslates 2 (m + 2) (zeroVBSTerm 1)).hamiltonian)
      ((1 - Real.cos (Real.pi / (m + 2)) : ℝ) : ℂ) := by
  have := hasEigenvalue_particle (m := m + 1) m.succ_ne_zero (oneSpinConfig (m + 2) 1)
    (fun j hj h ↦ ?_) fun i j _ ↦ term_oneSpin one_ne_zero i j
  · convert this using 2
    push_cast
    ring_nf
  · by_contra h0
    have := congrFun h 0
    simp [oneSpinConfig, Ne.symm h0] at this

/-- At `λ = 1` there is no spectral gap that is uniform in the length of the chain. -/
theorem zeroVBS_one_not_hasGapAboveKernel {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ m : ℕ in Filter.atTop,
    ¬ HasGapAboveKernel
      (Interaction.chainTranslates 2 (m + 2) (zeroVBSTerm 1)).hamiltonian γ :=
  eventually_not_hasGapAboveKernel one_pos (fun m ↦ by
    simpa only [one_mul] using zeroVBS_one_hasEigenvalue m) hγ

end MPSTensor
