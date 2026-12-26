/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.HasGapAboveKernel
public import QICLean.ManyBody.Hamiltonian.Models
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.FrustrationFree

/-!
# Nearest-neighbour chains with exchange terms

Let `H` be the Hamiltonian of an open chain with the two-site term `h`.

* If `h ≥ γ P`, where `P` projects onto the span of a set of pairs of letters, and `h` vanishes on
  the other pairs, then `H` has the spectral gap `γ`, and its kernel consists of the vectors that
  vanish on every configuration with a neighbouring pair in the set.
* If `h` maps the pair `ab` to `κ (ab + ba)`, a letter hops along the chain. The alternating sum
  over its positions is in the kernel, and on `N ≥ 2` sites `2κ (1 - cos (π / N))` is an
  eigenvalue. The corresponding vector is `∑ j, (-1)^j cos ((j + 1/2) π / N) |j⟩`.
* If `ψ` is in the kernel and changes sign when a letter is moved to the left, then its amplitudes
  are determined by those of a few configurations.

## References

* [Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*,
  arXiv:cond-mat/9410110, Example 2, lines 2795--2936](https://arxiv.org/abs/cond-mat/9410110)
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder
open Matrix ManyBody

noncomputable section

namespace MPSTensor

section General

variable {α : Type*} [Fintype α] [DecidableEq α] {h : Matrix (Fin 2 → α) (Fin 2 → α) ℂ}

/-- The two neighbouring sites `i`, `i + 1` of the open chain. -/
local notation "𝔀" => fun (N : ℕ) (i : Fin (N + 1 - 2)) ↦
  chainWindow (N := N) (k := 2) i.val (by omega)

/-- The Hamiltonian vanishes on a configuration without a pair in the set `bad`. -/
private lemma hamiltonian_apply_eq_zero {bad : (Fin 2 → α) → Prop}
    (h0 : ∀ σ τ, ¬ bad τ → h σ τ = 0) {N : ℕ} {τ : Fin N → α}
    (hτ : ∀ i, ¬ bad (τ ∘ 𝔀 N i)) (σ : Fin N → α) :
    (Interaction.chainTranslates 2 N h).hamiltonian σ τ = 0 := by
  rw [LocalInteraction.hamiltonian, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Interaction.ofPlaceAlong_term, placeAlong_apply]
  split_ifs
  · exact h0 _ _ (hτ i)
  · rfl

variable {bad : (Fin 2 → α) → Prop} [DecidablePred bad] {γ : ℝ}

private lemma smul_diagonal_le_hamiltonian
    (hle : (γ : ℂ) • diagonal (fun τ ↦ if bad τ then (1 : ℂ) else 0) ≤ h) (N : ℕ) :
    (γ : ℂ) • diagonal (fun σ : Fin N → α ↦ ∑ i, if bad (σ ∘ 𝔀 N i) then (1 : ℂ) else 0) ≤
      (Interaction.chainTranslates 2 N h).hamiltonian := by
  refine le_of_eq_of_le ?_ (Interaction.hamiltonian_chainTranslates_mono hle N)
  rw [Interaction.hamiltonian_chainTranslates_smul, LocalInteraction.hamiltonian]
  congr 1
  simp only [Interaction.ofPlaceAlong_term, placeAlong_diagonal]
  ext σ τ
  rw [Matrix.sum_apply]
  by_cases hστ : σ = τ
  · subst hστ; simp [Function.comp_def]
  · simp [hστ]

/-- Let `γ > 0` and let `P` be the projection onto the span of the pairs in the set `bad`. If
`h ≥ γ P` and `h` vanishes on the other pairs, then on every open chain the kernel of the
Hamiltonian consists of the vectors that vanish on each configuration with a neighbouring pair in
`bad`, and the nonzero eigenvalues are at least `γ`. -/
theorem kernel_and_gap_of_smul_diagonal_le (hγ : 0 < γ)
    (hle : (γ : ℂ) • diagonal (fun τ ↦ if bad τ then (1 : ℂ) else 0) ≤ h)
    (h0 : ∀ σ τ, ¬ bad τ → h σ τ = 0) (N : ℕ) :
    (∀ ψ : (Fin N → α) → ℂ, (Interaction.chainTranslates 2 N h).hamiltonian *ᵥ ψ = 0 ↔
      ∀ σ, (∃ i, bad (σ ∘ 𝔀 N i)) → ψ σ = 0) ∧
    HasGapAboveKernel (Interaction.chainTranslates 2 N h).hamiltonian γ := by
  set H := (Interaction.chainTranslates 2 N h).hamiltonian
  have hH := smul_diagonal_le_hamiltonian hle N
  have hcol {τ : Fin N → α} (hτ : ∀ i, ¬ bad (τ ∘ 𝔀 N i)) (σ) : H σ τ = 0 :=
    hamiltonian_apply_eq_zero h0 hτ σ
  have hd (σ : Fin N → α) : 0 ≤ ∑ i, if bad (σ ∘ 𝔀 N i) then (1 : ℂ) else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> simp
  have hd1 {σ : Fin N → α} (hσ : ∃ i, bad (σ ∘ 𝔀 N i)) :
      1 ≤ ∑ i, if bad (σ ∘ 𝔀 N i) then (1 : ℂ) else 0 := by
    obtain ⟨i, hi⟩ := hσ
    refine le_trans (by simp [hi]) (Finset.single_le_sum (f := fun i ↦
      if bad (σ ∘ 𝔀 N i) then (1 : ℂ) else 0) (fun i _ ↦ by split_ifs <;> simp) (Finset.mem_univ i))
  have hpos : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp <| hH.trans' <|
    Matrix.nonneg_iff_posSemidef.mpr <|
      (PosSemidef.diagonal fun σ ↦ hd σ).smul (Complex.zero_le_real.mpr hγ.le)
  -- the lower bound for vectors supported on configurations with a bad pair
  have hlow (ψ : (Fin N → α) → ℂ) (hψ : ∀ σ, (∀ i, ¬ bad (σ ∘ 𝔀 N i)) → ψ σ = 0) :
      (γ : ℂ) * (star ψ ⬝ᵥ ψ) ≤ star ψ ⬝ᵥ (H *ᵥ ψ) := by
    have := (Matrix.le_iff.mp hH).dotProduct_mulVec_nonneg ψ
    rw [sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Complex.zero_le_real.mpr hγ.le)) this
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [mulVec_diagonal]
    by_cases hσ : ∃ i, bad (σ ∘ 𝔀 N i)
    · have h2 : 0 ≤ star (ψ σ) * ψ σ := star_mul_self_nonneg _
      calc star ψ σ * ψ σ = 1 * (star (ψ σ) * ψ σ) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hd1 hσ) h2
        _ = _ := by simp only [Pi.star_apply]; ring
    · push Not at hσ
      simp [hψ σ hσ]
  have hzero (ψ : (Fin N → α) → ℂ) {σ : Fin N → α} (hσ : ∀ i, ¬ bad (σ ∘ 𝔀 N i)) :
      (H *ᵥ ψ) σ = 0 := by
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    change H σ τ * ψ τ = 0
    rw [← hpos.isHermitian.apply, hcol hσ, star_zero, zero_mul]
  refine ⟨fun ψ ↦ ⟨fun hψ σ hσ ↦ ?_, fun hψ ↦ funext fun σ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_⟩,
    fun z hz ↦ ?_⟩
  · let φ : (Fin N → α) → ℂ := fun σ ↦ if ∃ i, bad (σ ∘ 𝔀 N i) then ψ σ else 0
    have hφ : H *ᵥ φ = 0 := by
      rw [← hψ]
      refine funext fun σ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      change H σ τ * φ τ = H σ τ * ψ τ
      by_cases hτ : ∃ i, bad (τ ∘ 𝔀 N i)
      · rw [show φ τ = ψ τ from ite_eq_left hτ]
      · push Not at hτ
        rw [hcol hτ, zero_mul, zero_mul]
    have h1 := hlow φ fun σ hσ ↦ ite_eq_right (by push Not; exact hσ)
    rw [hφ, dotProduct_zero] at h1
    have h2 : φ = 0 := dotProduct_star_self_eq_zero.mp <| le_antisymm
      (le_of_mul_le_mul_left (by simpa using h1) (Complex.zero_lt_real.mpr hγ))
      (dotProduct_star_self_nonneg φ)
    exact (ite_eq_left hσ).symm.trans (congrFun h2 σ)
  · change H σ τ * ψ τ = 0
    by_cases hτ : ∃ i, bad (τ ∘ 𝔀 N i)
    · rw [hψ τ hτ, mul_zero]
    · push Not at hτ
      rw [hcol hτ, zero_mul]
  · obtain ⟨v, hv, hv0⟩ := hz.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv
    have hv' : H *ᵥ v.ofLp = z • v.ofLp := congrArg WithLp.ofLp hv
    refine or_iff_not_imp_left.mpr fun hz0 ↦ ?_
    have h1 := hlow v.ofLp fun σ hσ ↦ by
      have := (congrFun hv' σ).symm.trans (hzero v.ofLp hσ)
      exact (mul_eq_zero.mp this).resolve_left hz0
    rw [hv', dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < star v.ofLp ⬝ᵥ v.ofLp := dotProduct_star_self_pos_iff.mpr fun h ↦ hv0 (by
      ext σ; exact congrFun h σ)
    exact le_of_mul_le_mul_right h1 h2

/-! ### A letter that hops along the chain -/

omit [Fintype α] [DecidableEq α] in
/-- Replacing the letters in a window by those of a configuration that agrees with `c` elsewhere. -/
private lemma extend_window {N : ℕ} (i : Fin (N + 1 - 2)) {σ c : Fin N → α}
    (hσ : ∀ v, (∀ u, 𝔀 N i u ≠ v) → σ v = c v) :
    Function.extend (𝔀 N i) (σ ∘ 𝔀 N i) c = σ := by
  ext v
  by_cases hv : ∃ u, 𝔀 N i u = v
  · obtain ⟨u, rfl⟩ := hv
    exact (𝔀 N i).injective.extend_apply _ _ _
  · exact (Function.extend_apply' _ _ _ hv).trans (hσ v fun u hu ↦ hv ⟨u, hu⟩).symm

omit [Fintype α] [DecidableEq α] in
/-- Exchanging the two letters of a window. -/
private lemma extend_pair {N : ℕ} (i : Fin (N + 1 - 2)) (σ : Fin N → α) :
    Function.extend (𝔀 N i) ![σ (𝔀 N i 1), σ (𝔀 N i 0)] σ =
      σ ∘ Equiv.swap (𝔀 N i 0) (𝔀 N i 1) := by
  ext v
  by_cases hv : ∃ u, 𝔀 N i u = v
  · obtain ⟨u, rfl⟩ := hv
    rw [(𝔀 N i).injective.extend_apply]
    fin_cases u <;> simp
  · rw [Function.extend_apply' _ _ _ hv, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h ↦ hv ⟨0, h.symm⟩
    · exact fun h ↦ hv ⟨1, h.symm⟩

/-- The kernel of a positive Hamiltonian, window by window. -/
private lemma hamiltonian_mulVec_eq_zero_iff_window (hh : h.PosSemidef) {N : ℕ}
    (ψ : (Fin N → α) → ℂ) :
    (Interaction.chainTranslates 2 N h).hamiltonian *ᵥ ψ = 0 ↔
      ∀ i σ, h *ᵥ (fun a ↦ ψ (Function.extend (𝔀 N i) a σ)) = 0 := by
  rw [Interaction.hamiltonian_mulVec_eq_zero_iff fun i ↦ by
    rw [Interaction.ofPlaceAlong_term]; exact posSemidef_placeAlong (X := fun _ ↦ α) _ hh]
  refine forall_congr' fun i ↦ ?_
  rw [Interaction.ofPlaceAlong_term]
  constructor
  · intro H σ
    ext b
    have := congrFun H (Function.extend (𝔀 N i) b σ)
    rw [placeAlong_mulVec_apply] at this
    refine (Finset.sum_congr rfl fun a _ ↦ congrArg₂ _ (congrArg (h · a)
      (Function.extend_comp (𝔀 N i).injective b σ).symm) (congrArg ψ ?_)).trans this
    rw [← extend_window i (σ := Function.extend (𝔀 N i) a σ)
      (c := Function.extend (𝔀 N i) b σ), Function.extend_comp (𝔀 N i).injective]
    intro v hv
    have hv' : ¬ ∃ u, 𝔀 N i u = v := fun ⟨u, hu⟩ ↦ hv u hu
    exact (Function.extend_apply' _ _ _ hv').trans (Function.extend_apply' _ _ _ hv').symm
  · intro H
    ext σ
    rw [placeAlong_mulVec_apply]
    exact congrFun (H σ) _

/-- A local operator applied to a configuration. -/
private lemma placeAlong_mulVec_single {N : ℕ} (i : Fin (N + 1 - 2)) (c : Fin N → α) :
    placeAlong (X := fun _ ↦ α) (𝔀 N i) h *ᵥ Pi.single c 1 =
      ∑ a, (h *ᵥ Pi.single (c ∘ 𝔀 N i) 1) a • Pi.single (Function.extend (𝔀 N i) a c) 1 := by
  ext σ
  rw [mulVec_single_one, col_apply, placeAlong_apply, Finset.sum_apply]
  simp only [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  have key (a : Fin 2 → α) (ha : σ = Function.extend (𝔀 N i) a c) : a = σ ∘ 𝔀 N i := by
    rw [ha]; ext u; exact ((𝔀 N i).injective.extend_apply _ _ _).symm
  split_ifs with hσ
  · rw [Finset.sum_eq_single (σ ∘ 𝔀 N i) (fun a _ ha ↦ ite_eq_right fun h ↦ ha (key a h))
      fun h ↦ absurd (Finset.mem_univ _) h, ite_eq_left]
    · rfl
    · exact (extend_window i hσ).symm
  · refine (Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hσ fun v hv ↦ ?_).symm
    rw [h]
    exact Function.extend_apply' _ _ _ fun ⟨u, hu⟩ ↦ hv u hu

variable {m : ℕ}

omit [Fintype α] [DecidableEq α] in
/-- The letters of a configuration on two neighbouring sites. -/
theorem comp_chainWindow_two (σ : Fin (m + 1) → α) (i : Fin m) :
    σ ∘ chainWindow (N := m + 1) (k := 2) i.val (by omega) = ![σ i.castSucc, σ i.succ] :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

/-- In the kernel of the Hamiltonian the amplitudes satisfy the linear relations of the local
term on each pair of neighbouring sites. -/
theorem relation_of_hamiltonian_mulVec_eq_zero (hh : h.PosSemidef)
    {ψ : (Fin (m + 1) → α) → ℂ}
    (hψ : (Interaction.chainTranslates 2 (m + 1) h).hamiltonian *ᵥ ψ = 0) (i : Fin m)
    (σ : Fin (m + 1) → α) :
    ∃ u : (Fin 2 → α) → ℂ, h *ᵥ u = 0 ∧ u ![σ i.castSucc, σ i.succ] = ψ σ ∧
      u ![σ i.succ, σ i.castSucc] = ψ (σ ∘ Equiv.swap i.castSucc i.succ) := by
  refine ⟨_, (hamiltonian_mulVec_eq_zero_iff_window hh ψ).mp hψ i σ, ?_, ?_⟩
  · refine congrArg ψ ((congrArg (Function.extend (𝔀 (m + 1) i) · σ) ?_).trans
      (extend_window (N := m + 1) i fun _ _ ↦ rfl))
    ext u; fin_cases u <;> rfl
  · exact congrArg ψ (extend_pair (N := m + 1) i σ)

/-- If `h` maps the pair `ab` to `κ (ab + ba)`, the local term adds to the configuration `c` the one
with the two letters exchanged. -/
theorem term_mulVec_single_of_exchange {κ : ℂ} (i : Fin m) (c : Fin (m + 1) → α)
    (hc : h *ᵥ Pi.single ![c i.castSucc, c i.succ] 1 =
      κ • (Pi.single ![c i.castSucc, c i.succ] 1 + Pi.single ![c i.succ, c i.castSucc] 1)) :
    (Interaction.chainTranslates 2 (m + 1) h).term i *ᵥ Pi.single c 1 =
      κ • (Pi.single c 1 + Pi.single (c ∘ Equiv.swap i.castSucc i.succ) 1) := by
  have h0 := comp_chainWindow_two c i
  rw [Interaction.ofPlaceAlong_term]
  refine (placeAlong_mulVec_single (N := m + 1) i c).trans ?_
  rw [h0, hc]
  have h1 : Function.extend (𝔀 (m + 1) i) ![c i.castSucc, c i.succ] c = c := by
    rw [← h0]; exact extend_window (N := m + 1) i fun _ _ ↦ rfl
  have h2 : Function.extend (𝔀 (m + 1) i) ![c i.succ, c i.castSucc] c =
    c ∘ Equiv.swap i.castSucc i.succ := extend_pair (N := m + 1) i c
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, add_smul, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, h1, h2, smul_add]

/-- If `h` vanishes on a pair, the local term vanishes on the configurations with this pair. -/
theorem term_mulVec_single_eq_zero (i : Fin m) (c : Fin (m + 1) → α)
    (hc : h *ᵥ Pi.single ![c i.castSucc, c i.succ] 1 = 0) :
    (Interaction.chainTranslates 2 (m + 1) h).term i *ᵥ Pi.single c 1 = 0 := by
  have h0 := comp_chainWindow_two c i
  rw [Interaction.ofPlaceAlong_term]
  refine (placeAlong_mulVec_single (N := m + 1) i c).trans ?_
  simp [h0, hc]

/-- The Hamiltonian on the span of the configurations `c j` of a hopping letter. -/
private lemma hamiltonian_mulVec_particle {κ : ℂ} (c : ℕ → Fin (m + 1) → α)
    (hc : ∀ i : Fin m, ∀ j ≤ m, (Interaction.chainTranslates 2 (m + 1) h).term i *ᵥ
      Pi.single (c j) 1 = if j = i ∨ j = i + 1 then
        κ • (Pi.single (c i) 1 + Pi.single (c (i + 1)) 1) else 0) (g : ℕ → ℂ) :
    (Interaction.chainTranslates 2 (m + 1) h).hamiltonian *ᵥ
        (∑ j ∈ Finset.range (m + 1), ((-1) ^ j * g j) • Pi.single (c j) 1) =
      κ • ∑ i ∈ Finset.range m, ((-1) ^ i * (g i - g (i + 1))) •
        (Pi.single (c i) 1 + Pi.single (c (i + 1)) 1) := by
  rw [LocalInteraction.hamiltonian, sum_mulVec, Finset.smul_sum]
  suffices H : ∀ i : Fin m, (Interaction.chainTranslates 2 (m + 1) h).term i *ᵥ
      (∑ j ∈ Finset.range (m + 1), ((-1) ^ j * g j) • Pi.single (c j) 1) =
        κ • ((-1) ^ i.val * (g i - g (i + 1))) • (Pi.single (c i) 1 + Pi.single (c (i + 1)) 1) by
    have e (F : ℕ → (Fin (m + 1) → α) → ℂ) : ∑ i ∈ Finset.range m, F i = ∑ i : Fin m, F i :=
      Finset.sum_range F
    rw [e]
    exact Finset.sum_congr rfl fun i _ ↦ H i
  intro i
  have hi := i.isLt
  let R : (Fin (m + 1) → α) → ℂ := κ • (Pi.single (c i) 1 + Pi.single (c (i + 1)) 1)
  have hj (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      (Interaction.chainTranslates 2 (m + 1) h).term i *ᵥ (((-1) ^ j * g j) • Pi.single (c j) 1) =
        (if j = i then ((-1) ^ j * g j) • R else 0) +
          if j = i + 1 then ((-1) ^ j * g j) • R else 0 := by
    rw [mulVec_smul, hc i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    split_ifs <;> first | omega | simp [R]
  rw [mulVec_sum, Finset.sum_congr rfl hj, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega)),
    ite_eq_left (Finset.mem_range.mpr (by omega)), ← add_smul, smul_comm κ]
  congr 1
  ring

/-- Summation by parts on an interval. -/
private lemma sum_hop {V : Type*} [AddCommGroup V] [Module ℂ V] (g : ℕ → ℂ) (C : ℕ → V) (m : ℕ) :
    ∑ i ∈ Finset.range m, ((-1) ^ i * (g (i + 1) - g (i + 2))) • (C i + C (i + 1)) =
      ∑ j ∈ Finset.range (m + 1), ((-1) ^ j * (2 * g (j + 1) - g j - g (j + 2))) • C j +
        (g 0 - g 1) • C 0 + ((-1) ^ m * (g (m + 2) - g (m + 1))) • C m := by
  induction m with
  | zero => simp only [Finset.sum_range_succ, Finset.sum_range_zero]; module
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1)]
    module

/-- Let the local terms of a chain of `m + 1 ≥ 2` sites act on the configurations `c 0, …, c m` by
`c j ↦ κ (c i + c (i + 1))` if `j = i` or `j = i + 1`, and by zero otherwise. Then
`2κ (1 - cos (π / (m + 1)))` is an eigenvalue of the Hamiltonian. -/
theorem hasEigenvalue_particle (hm0 : m ≠ 0) {κ : ℂ} (c : ℕ → Fin (m + 1) → α)
    (hc0 : ∀ j ≤ m, c j = c 0 → j = 0)
    (hc : ∀ i : Fin m, ∀ j ≤ m, (Interaction.chainTranslates 2 (m + 1) h).term i *ᵥ
      Pi.single (c j) 1 = if j = i ∨ j = i + 1 then
        κ • (Pi.single (c i) 1 + Pi.single (c (i + 1)) 1) else 0) :
    Module.End.HasEigenvalue
      (toEuclideanLin (Interaction.chainTranslates 2 (m + 1) h).hamiltonian)
      (κ * (2 * (1 - Real.cos (Real.pi / (m + 1))) : ℝ)) := by
  set θ : ℝ := Real.pi / (m + 1) with hθ
  let g : ℕ → ℂ := fun j ↦ (Real.cos ((j - 1 / 2) * θ) : ℂ)
  have hm : (m + 1 : ℝ) * θ = Real.pi := by rw [hθ]; field_simp
  have hg (j : ℕ) : 2 * g (j + 1) - g j - g (j + 2) = (2 * (1 - Real.cos θ) : ℝ) * g (j + 1) := by
    have h1 := Real.cos_add ((j + 1 / 2) * θ) θ
    have h2 := Real.cos_sub ((j + 1 / 2) * θ) θ
    have h3 : 2 * Real.cos (((j + 1 : ℕ) - 1 / 2) * θ) - Real.cos ((j - 1 / 2) * θ) -
        Real.cos (((j + 2 : ℕ) - 1 / 2) * θ) =
          2 * (1 - Real.cos θ) * Real.cos (((j + 1 : ℕ) - 1 / 2) * θ) := by
      rw [show ((j + 2 : ℕ) - 1 / 2 : ℝ) * θ = (j + 1 / 2) * θ + θ by push_cast; ring,
        show ((j : ℝ) - 1 / 2) * θ = (j + 1 / 2) * θ - θ by ring, h1, h2,
        show ((j + 1 : ℕ) - 1 / 2 : ℝ) * θ = (j + 1 / 2) * θ by push_cast; ring]
      ring
    simpa only [g, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal h3
  have h01 : g 0 = g 1 := by
    simp only [g]
    rw [← Real.cos_neg]
    congr 2
    push_cast; ring
  have hmm : g (m + 2) = g (m + 1) := by
    simp only [g]
    congr 1
    rw [show ((m + 2 : ℕ) - 1 / 2 : ℝ) * θ = Real.pi + θ / 2 by rw [← hm]; push_cast; ring,
      show ((m + 1 : ℕ) - 1 / 2 : ℝ) * θ = Real.pi - θ / 2 by rw [← hm]; push_cast; ring,
      Real.cos_add, Real.cos_sub]
    simp
  let v : (Fin (m + 1) → α) → ℂ :=
    ∑ j ∈ Finset.range (m + 1), ((-1) ^ j * g (j + 1)) • Pi.single (c j) 1
  have hv : (Interaction.chainTranslates 2 (m + 1) h).hamiltonian *ᵥ v =
      (κ * (2 * (1 - Real.cos θ) : ℝ)) • v := by
    refine (hamiltonian_mulVec_particle c hc fun j ↦ g (j + 1)).trans ?_
    rw [sum_hop g, h01, hmm, sub_self, sub_self, zero_smul, mul_zero, zero_smul, add_zero, add_zero,
      mul_smul]
    refine congrArg (κ • ·) ((Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.smul_sum.symm)
    rw [hg, smul_smul]
    congr 1
    ring
  have hv0 : v (c 0) ≠ 0 := by
    have : v (c 0) = g 1 := by
      simp only [v, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        rw [ite_eq_right, mul_zero]
        exact fun h ↦ hj0 (hc0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h.symm)
      · simp
    rw [this]
    refine Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have := Real.pi_pos
      have : 0 < θ := by positivity
      push_cast
      linarith
    · have := Real.pi_pos
      have : θ < Real.pi := div_lt_self this (by simpa using Nat.pos_of_ne_zero hm0)
      push_cast
      linarith
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 v)
    ⟨Module.End.mem_eigenspace_iff.mpr (congrArg (WithLp.toLp 2) hv), fun h ↦ hv0 ?_⟩
  exact congrFun (congrArg WithLp.ofLp h) (c 0)

/-! ### Amplitudes fixed by the exchange relations -/

omit [Fintype α] [DecidableEq α] in
/-- If a letter `s` can be moved to the left, a vector that vanishes on the configurations with `s`
at `j₀` vanishes on those with `s` to the right of `j₀`. -/
theorem eq_zero_of_move {ψ : (Fin (m + 1) → α) → ℂ} {s : α} {P : (Fin (m + 1) → α) → Prop}
    {j₀ : Fin (m + 1)} (hP : ∀ (i : Fin m) σ, j₀ ≤ i.castSucc → P σ →
      P (σ ∘ Equiv.swap i.castSucc i.succ))
    (hswap : ∀ (i : Fin m) σ, σ i.succ = s → σ i.castSucc ≠ s →
      ψ σ = -ψ (σ ∘ Equiv.swap i.castSucc i.succ))
    (h0 : ∀ σ, P σ → σ j₀ = s → ψ σ = 0) (k : Fin (m + 1)) :
    ∀ σ, P σ → j₀ ≤ k → σ k = s → ψ σ = 0 := by
  classical
  induction k using Fin.induction with
  | zero => exact fun σ hσ hk ↦ (Fin.le_zero_iff.mp hk) ▸ h0 σ hσ
  | succ i ih =>
    intro σ hσ hk hs
    rcases hk.eq_or_lt with rfl | hk
    · exact h0 σ hσ hs
    have hk' : j₀ ≤ i.castSucc := Fin.le_castSucc_iff.mpr hk
    by_cases hi : σ i.castSucc = s
    · exact ih σ hσ hk' hi
    · rw [hswap i σ hs hi, ih _ (hP i σ hk' hσ) hk' (by simpa using hs), neg_zero]

omit [Fintype α] [DecidableEq α] in
/-- If a letter `s` can be moved to the left and does not stand on two neighbouring sites, a vector
in the kernel vanishes on the configurations in which it occurs twice. -/
theorem eq_zero_of_two {ψ : (Fin (m + 1) → α) → ℂ} {s : α}
    (hsame : ∀ (i : Fin m) σ, σ i.castSucc = s → σ i.succ = s → ψ σ = 0)
    (hswap : ∀ (i : Fin m) σ, σ i.succ = s → σ i.castSucc ≠ s →
      ψ σ = -ψ (σ ∘ Equiv.swap i.castSucc i.succ)) (k : Fin (m + 1)) :
    ∀ σ, ∀ j < k, σ j = s → σ k = s → ψ σ = 0 := by
  classical
  induction k using Fin.induction with
  | zero => exact fun _ j hj ↦ absurd hj (Fin.not_lt_zero j)
  | succ i ih =>
    intro σ j hj hjs hs
    by_cases hi : σ i.castSucc = s
    · exact hsame i σ hi hs
    have hji : j < i.castSucc := lt_of_le_of_ne (Fin.le_castSucc_iff.mpr hj) fun h ↦ hi (h ▸ hjs)
    rw [hswap i σ hs hi, ih _ j hji ?_ (by simpa using hs), neg_zero]
    rwa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hji.ne hj.ne]

/-- Let the vectors `ξ k` be in the kernel of `H`, let `ξ k` vanish at `r l` for `l ≠ k` and not
vanish at `r k`, and let every vector in the kernel that vanishes at all `r l` be zero. Then the
`ξ k` form a basis of the kernel. -/
theorem kernel_basis_of_representatives {ι n : Type*} [Finite ι] [DecidableEq ι] [Fintype n]
    {H : Matrix n n ℂ} {ξ : ι → n → ℂ} (r : ι → n) (a : ι → ℂ) (ha : ∀ k, a k ≠ 0)
    (hξ : ∀ k, H *ᵥ ξ k = 0) (hr : ∀ k l, ξ k (r l) = if k = l then a l else 0)
    (huniq : ∀ ψ, H *ᵥ ψ = 0 → (∀ l, ψ (r l) = 0) → ψ = 0) :
    LinearIndependent ℂ ξ ∧ ∀ ψ, H *ᵥ ψ = 0 ↔ ψ ∈ Submodule.span ℂ (Set.range ξ) := by
  have := Fintype.ofFinite ι
  have hsum (b : ι → ℂ) (l : ι) : (∑ k, b k • ξ k) (r l) = b l * a l := by
    simp [Finset.sum_apply, hr]
  refine ⟨Fintype.linearIndependent_iff.mpr fun b hb l ↦ ?_, fun ψ ↦ ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩⟩
  · have := hsum b l
    rw [hb, Pi.zero_apply, zero_eq_mul] at this
    exact this.resolve_right (ha l)
  · rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k ↦ ψ (r k) / a k,
      (sub_eq_zero.mp (huniq (ψ - ∑ k, (ψ (r k) / a k) • ξ k) ?_ fun l ↦ ?_)).symm⟩
    · simp [mulVec_sub, mulVec_sum, mulVec_smul, hψ, hξ]
    · rw [Pi.sub_apply, hsum fun k ↦ ψ (r k) / a k, div_mul_cancel₀ _ (ha l), sub_self]
  · exact (Submodule.span_le (p := LinearMap.ker H.mulVecLin)).mpr
      (Set.range_subset_iff.mpr hξ) hψ

/-- A vector in the kernel of each local term is in the kernel of the Hamiltonian. -/
theorem hamiltonian_mulVec_eq_zero_of_term {N : ℕ} {ψ : (Fin N → α) → ℂ}
    (H : ∀ i, (Interaction.chainTranslates 2 N h).term i *ᵥ ψ = 0) :
    (Interaction.chainTranslates 2 N h).hamiltonian *ᵥ ψ = 0 := by
  rw [LocalInteraction.hamiltonian, sum_mulVec]
  exact Finset.sum_eq_zero fun i _ ↦ H i

/-- The alternating sum over the positions of a hopping letter is in the kernel. -/
theorem hamiltonian_mulVec_alternating {κ : ℂ} (c : ℕ → Fin (m + 1) → α)
    (hc : ∀ i : Fin m, ∀ j ≤ m, (Interaction.chainTranslates 2 (m + 1) h).term i *ᵥ
      Pi.single (c j) 1 = if j = i ∨ j = i + 1 then
        κ • (Pi.single (c i) 1 + Pi.single (c (i + 1)) 1) else 0) :
    (Interaction.chainTranslates 2 (m + 1) h).hamiltonian *ᵥ
      (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j • Pi.single (c j) 1) = 0 := by
  simpa using hamiltonian_mulVec_particle c hc fun _ ↦ 1

omit [Fintype α] in
/-- The amplitude of the alternating sum at a configuration that is none of `c 1, …, c m`. -/
theorem sum_alternating_single_apply (c : ℕ → Fin (m + 1) → α) (σ : Fin (m + 1) → α)
    (hσ : ∀ j < m + 1, j ≠ 0 → σ ≠ c j) :
    (∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j • Pi.single (M := fun _ ↦ ℂ) (c j) 1) σ =
      if σ = c 0 then 1 else 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 0 (fun j hj hj0 ↦ by simp [hσ j (Finset.mem_range.mp hj) hj0])
    (by simp)]
  simp

end General

/-! ### Two sites -/

/-- A pair is given by its two letters. -/
theorem vecTwo_eta {α : Type*} (σ : Fin 2 → α) : ![σ 0, σ 1] = σ := by
  ext k; fin_cases k <;> rfl

/-- A sum over the pairs of letters. -/
theorem sum_vecTwo (f : (Fin 2 → Fin 3) → ℂ) : ∑ σ, f σ = ∑ p, ∑ q, f ![p, q] := by
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The quadratic form of the matrix `!![a, b; b, a]` in its eigenbasis. -/
theorem quadraticForm_pair (a b : ℝ) (x y : ℂ) :
    star x * (a * x + b * y) + star y * (a * y + b * x) =
      (((a - b) / 2 * Complex.normSq (x - y) + (a + b) / 2 * Complex.normSq (x + y) : ℝ) : ℂ) := by
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj]
  simp only [map_sub, map_add, Complex.star_def]
  ring

/-- A real multiple of a diagonal projection is Hermitian. -/
theorem isHermitian_smul_diagonal (γ : ℝ) (bad : (Fin 2 → Fin 3) → Prop)
    [DecidablePred bad] :
    ((γ : ℂ) • diagonal (fun τ ↦ if bad τ then (1 : ℂ) else 0)).IsHermitian := by
  rw [← diagonal_smul]
  refine isHermitian_diagonal_of_self_adjoint _ (funext fun τ ↦ ?_)
  by_cases h : bad τ <;> simp [h]

/-- Two configurations that differ by the exchange of two neighbouring letters. -/
theorem comp_swap_eq_of_exchange {m : ℕ} {c c' : Fin (m + 1) → Fin 3} (i : Fin m)
    (h1 : c i.castSucc = c' i.succ) (h2 : c i.succ = c' i.castSucc)
    (h : ∀ v, v ≠ i.castSucc → v ≠ i.succ → c v = c' v) :
    c ∘ Equiv.swap i.castSucc i.succ = c' := by
  funext v
  by_cases hv : v = i.castSucc
  · subst hv; simpa using h2
  by_cases hv' : v = i.succ
  · subst hv'; simpa using h1
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hv hv', h v hv hv']

/-! ### Closing of the gap -/

/-- If the Hamiltonians on `m + 2` sites have the eigenvalues `κ (1 - cos (π / (m + 2)))` with
`κ > 0`, no `γ > 0` bounds the nonzero eigenvalues from below on all long chains. -/
theorem eventually_not_hasGapAboveKernel {n : ℕ → Type*} [∀ m, Fintype (n m)]
    [∀ m, DecidableEq (n m)] {H : ∀ m, Matrix (n m) (n m) ℂ} {κ γ : ℝ} (hκ : 0 < κ)
    (hH : ∀ m : ℕ, Module.End.HasEigenvalue (toEuclideanLin (H m))
      ((κ * (1 - Real.cos (Real.pi / (m + 2))) : ℝ) : ℂ)) (hγ : 0 < γ) :
    ∀ᶠ m in Filter.atTop, ¬ HasGapAboveKernel (H m) γ := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ κ * (1 - Real.cos (Real.pi / (m + 2)))) Filter.atTop
      (nhds (κ * (1 - Real.cos 0))) := by
    refine ((Real.continuous_cos.tendsto 0).comp ?_).const_sub 1 |>.const_mul κ
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [Real.cos_zero, sub_self, mul_zero] at h1
  filter_upwards [h1.eventually_lt_const hγ] with m hm hgap
  have h0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have h2 : 0 < Real.pi / (m + 2 : ℝ) := by positivity
  have h3 : Real.pi / (m + 2 : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h3 h2
  rw [Real.cos_zero] at h4
  obtain h | h := hgap _ (hH m)
  · exact (mul_pos hκ (sub_pos.mpr h4)).ne' (Complex.ofReal_eq_zero.mp h)
  · exact hm.not_ge (Complex.real_le_real.mp h)

end MPSTensor
