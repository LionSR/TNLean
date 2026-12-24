/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Representation.GroupCocycleMPO.ArbitraryBoundaryCosetMPS
import QICLean.Algebra.Cohomology.LSymbol
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Physical block distinctness and exact stabilizer for group-cocycle coset MPS

**Source.** Garre-Rubio, Lootens, Molnár 2023 (arXiv:2203.12563), subsubsection "Arbitrary
boundary condition case", `Papers/2203.12563/REsubmission.tex` lines 2098–2201, and
`docs/paper-gaps/glm23_arbitrary_boundary_coset_mps_bond_dim.tex`.

**Local fix (bond dimension):** `Papers/2203.12563/REsubmission.tex` lines 2100–2200 assign each
coset block virtual bond dimension `|G/H|` with virtual labels `k • x ∈ G ⧸ H`. Whenever `|H| > 1`,
that printed bond-`|G/H|` tensor fails `V W = 1`, Eq. `(MPOsymG)`, and `O_e |ψ_x⟩ = |ψ_x⟩`. All
distinctness, gauge-equivalence, and stabilizer results in this module are proved for the corrected
bond-`|G|` tensor `cosetMPSTensor` (which agrees with the printed tensor up to bond permutation
when `H = ⊥` and equals `O_e |ψ_x^{printed}⟩` for normalized `ω`); they should not be read as
statements about the printed bond-`|G/H|` tensor when `|H| > 1`. See
`docs/paper-gaps/glm23_arbitrary_boundary_coset_mps_bond_dim.tex`.

For the group-bond coset MPS blocks `cosetMPSTensor e L x` (`x ∈ X`), this file determines when two
block labels `x, y ∈ X` yield the same or proportional periodic states, and constructs an explicit
gauge in every compatible L-symbol class on `G ⧸ H` whose blocks are pairwise non-proportional at
every positive chain length and whose identity-coset physical stabilizer is exactly `H`.

## Main definitions and results

* `sameMPV₂Pos_cosetMPSTensor_iff`, `gaugeEquiv_cosetMPSTensor_iff`,
  `sameMPV₂Pos_cosetMPSTensor_iff_gaugeEquiv`: exact periodic-state equality and gauge equivalence
  of two coset blocks `x, y ∈ X`, given by a diagonal coboundary `d : G → ℂˣ` relating
  `L (k⁻¹ • y) l (l⁻¹ * k)` to `L (k⁻¹ • x) l (l⁻¹ * k)`.
* `forall_exists_smul_mpv_cosetMPSTensor_iff`, `gaugePhaseEquiv_cosetMPSTensor_iff`: projective
  equivalence across all positive chain lengths and gauge-phase equivalence, characterized by a
  global unit `z : ℂˣ` and diagonal coboundary `d : G → ℂˣ`.
* `cosetMPSTensor_eq_of_lSymbol_const`, `sameMPV₂Pos_cosetMPSTensor_of_lSymbol_const`,
  `carriesMPV_boundaryTensor_cosetMPSTensor_self_of_lSymbol_const`: block-constant L-symbols (such
  as `L = 0` with `ω = 1`) collapse all blocks to a single state stabilized by all of `G`.
* `separatingGauge`, `separatingLSymbol`, `d₂₃_separatingLSymbol`,
  `not_exists_smul_mpv_cosetMPSTensor_separatingLSymbol`,
  `mem_subgroup_iff_carriesMPV_separatingLSymbol`,
  `mem_subgroup_iff_exists_smul_mpo_mulVec_separatingLSymbol`: explicit action-tensor gauge on
  `G ⧸ H` staying in the same compatible L-symbol class `[L]` while separating every pair of
  distinct cosets projectively at every chain length `N ≥ 1` and fixing the physical stabilizer of
  the identity-coset block to be `H`.
* `exists_distinct_cosetMPS_of_isMulCoboundary₃_comap`: subgroup specialization combining
  injectivity, `O_g`-covariance, pairwise non-proportionality at every `N ≥ 1`, exact and
  projective physical stabilizer `H`, and L-symbol `-L`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ScalarCohomology
open ScalarCohomology PermutationCochains

namespace MPOTensor.GroupCocycle

open MPOTensor.GroupFamily

section BlockEquivalence

variable {G : Type} [Group G] {n : ℕ} (e : G ≃ Fin n)
variable {X : Type*} [MulAction G X]

private def diagGL (d : G → ℂˣ) : GL (Fin n) ℂ :=
  Units.mk
    (Matrix.diagonal fun k : Fin n ↦ (d (e.symm k) : ℂ))
    (Matrix.diagonal fun k : Fin n ↦ ((d (e.symm k))⁻¹ : ℂ))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply])
    (by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply])

private theorem cosetMPSTensor_eq_smul_conj_diagGL {L : G × G → representation G X ℂˣ} {x y : X}
    {z : ℂˣ} {d : G → ℂˣ}
    (h : ∀ k l : G,
      twoCochainEquiv.symm L (k⁻¹ • y) l (l⁻¹ * k) =
        z * (d l / d k) * twoCochainEquiv.symm L (k⁻¹ • x) l (l⁻¹ * k))
    (p : Fin (n * n)) :
    cosetMPSTensor e L y p =
      ((z⁻¹ : ℂˣ) : ℂ) •
        (((diagGL e d : Matrix (Fin n) (Fin n) ℂ) * cosetMPSTensor e L x p) *
          (((diagGL e d)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
  ext k l
  change cosetMPSTensor e L y p k l =
    ((z⁻¹ : ℂˣ) : ℂ) *
      ((Matrix.diagonal (fun a : Fin n ↦ (d (e.symm a) : ℂ)) * cosetMPSTensor e L x p) *
        Matrix.diagonal (fun b : Fin n ↦ ((d (e.symm b))⁻¹ : ℂ))) k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [cosetMPSTensor_apply]
  by_cases hp : p = finProdFinEquiv (k, l)
  · simp only [hp, ↓reduceIte]
    have hkl := congrArg (fun u : ℂˣ ↦ ((u⁻¹ : ℂˣ) : ℂ)) (h (e.symm k) (e.symm l))
    simp only [mul_inv, div_eq_mul_inv, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val] at hkl ⊢
    rw [hkl]
    ring
  · simp [hp]

private theorem mpv_of_gaugePhaseEquiv {α : Type*} {β : Type*} [Fintype β] [DecidableEq β]
    {A B : MPTensor α β} (h : MPTensor.GaugePhaseEquiv A B) :
    ∀ (N : ℕ) [NeZero N], ∃ c : ℂ, c ≠ 0 ∧
      (fun s : Fin N → α ↦ MPTensor.mpv B s) = c • (fun s ↦ MPTensor.mpv A s) := by
  obtain ⟨S, ζ, hζ, hS⟩ := h
  have hword : ∀ w : List α, Kraus.evalWord B w =
      ζ ^ w.length •
        ((S : Matrix β β ℂ) * Kraus.evalWord A w *
          ((S⁻¹ : GL β ℂ) : Matrix β β ℂ)) := by
    intro w
    induction w with
    | nil => simp [Kraus.evalWord]
    | cons a w ih =>
      simp only [Kraus.evalWord, List.length_cons, pow_succ, hS a, ih,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      simp
  intro N _
  refine ⟨ζ ^ N, pow_ne_zero N hζ, funext fun s ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, MPTensor.mpv, MPTensor.coeff, hword,
    List.length_ofFn, Matrix.trace_smul, Kraus.trace_conj_eq]

private theorem prod_ratio_eq_one_of_mpv_halfSiteConfig {N : ℕ} [NeZero N]
    {L : G × G → representation G X ℂˣ} {x y : X} {c : ℂ} (b : Fin N → G)
    (h : MPTensor.mpv (cosetMPSTensor e L y) (halfSiteConfig (e ∘ b)) =
      c * MPTensor.mpv (cosetMPSTensor e L x) (halfSiteConfig (e ∘ b))) :
    c * ∏ i : Fin N,
        ((twoCochainEquiv.symm L ((b i)⁻¹ • y) (b (i + 1)) ((b (i + 1))⁻¹ * b i) /
          twoCochainEquiv.symm L ((b i)⁻¹ • x) (b (i + 1)) ((b (i + 1))⁻¹ * b i) : ℂˣ) : ℂ) =
      1 := by
  rw [mpv_cosetMPSTensor_halfSiteConfig, mpv_cosetMPSTensor_halfSiteConfig] at h
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Units.val_inv_eq_inv_val] at h
  let Lx : Fin N → ℂˣ :=
    fun i ↦ twoCochainEquiv.symm L ((b i)⁻¹ • x) (b (i + 1)) ((b (i + 1))⁻¹ * b i)
  let Ly : Fin N → ℂˣ :=
    fun i ↦ twoCochainEquiv.symm L ((b i)⁻¹ • y) (b (i + 1)) ((b (i + 1))⁻¹ * b i)
  have h1 : (∏ i : Fin N, ((Ly i : ℂ)⁻¹)) * (∏ i : Fin N, (Ly i : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (Units.ne_zero (Ly i))
  calc
    c * ∏ i : Fin N, ((Ly i / Lx i : ℂˣ) : ℂ)
        = c * ∏ i : Fin N, ((Lx i : ℂ)⁻¹ * (Ly i : ℂ)) := by
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [div_eq_mul_inv, mul_comm]
    _ = (c * ∏ i : Fin N, (Lx i : ℂ)⁻¹) * ∏ i : Fin N, (Ly i : ℂ) := by
          rw [Finset.prod_mul_distrib, mul_assoc]
    _ = (∏ i : Fin N, (Ly i : ℂ)⁻¹) * ∏ i : Fin N, (Ly i : ℂ) := by
          rw [← h]
    _ = 1 := h1

private theorem exists_coboundary_of_mpv_small {L : G × G → representation G X ℂˣ} {x y : X}
    {c₁ c₂ c₃ : ℂ}
    (h1 : ∀ b : Fin 1 → Fin n, MPTensor.mpv (cosetMPSTensor e L y) (halfSiteConfig b) =
      c₁ * MPTensor.mpv (cosetMPSTensor e L x) (halfSiteConfig b))
    (h2 : ∀ b : Fin 2 → Fin n, MPTensor.mpv (cosetMPSTensor e L y) (halfSiteConfig b) =
      c₂ * MPTensor.mpv (cosetMPSTensor e L x) (halfSiteConfig b))
    (h3 : ∀ b : Fin 3 → Fin n, MPTensor.mpv (cosetMPSTensor e L y) (halfSiteConfig b) =
      c₃ * MPTensor.mpv (cosetMPSTensor e L x) (halfSiteConfig b)) :
    ∃ (z : ℂˣ) (d : G → ℂˣ),
      c₁ * (z : ℂ) = 1 ∧
      ∀ k l : G,
        twoCochainEquiv.symm L (k⁻¹ • y) l (l⁻¹ * k) =
          z * (d l / d k) * twoCochainEquiv.symm L (k⁻¹ • x) l (l⁻¹ * k) := by
  let r : G → G → ℂˣ := fun k l ↦
    twoCochainEquiv.symm L (k⁻¹ • y) l (l⁻¹ * k) / twoCochainEquiv.symm L (k⁻¹ • x) l (l⁻¹ * k)
  let z : ℂˣ := r 1 1
  let d : G → ℂˣ := fun k ↦ (r k 1)⁻¹
  have h2eval : ∀ a b : G,
      (∏ i : Fin 2, (r (![a, b] i) (![a, b] (i + 1)) : ℂ)) =
        ((r a b * r b a : ℂˣ) : ℂ) := fun a b ↦ by
    rw [Fin.prod_univ_two, Units.val_mul]
    rfl
  have h3eval : ∀ a b c : G,
      (∏ i : Fin 3, (r (![a, b, c] i) (![a, b, c] (i + 1)) : ℂ)) =
        ((r a b * r b c * r c a : ℂˣ) : ℂ) := fun a b c ↦ by
    rw [Fin.prod_univ_three, Units.val_mul, Units.val_mul]
    rfl
  have hz1 : c₁ * (z : ℂ) = 1 := by
    have := prod_ratio_eq_one_of_mpv_halfSiteConfig e ![1] (h1 (e ∘ ![1]))
    simpa [r, z, Fin.prod_univ_one] using this
  have hz2 : c₂ * ((z * z : ℂˣ) : ℂ) = 1 := by
    have h2' : c₂ * ∏ i : Fin 2, (r (![1, 1] i) (![1, 1] (i + 1)) : ℂ) = 1 :=
      prod_ratio_eq_one_of_mpv_halfSiteConfig e ![1, 1] (h2 (e ∘ ![1, 1]))
    rwa [h2eval] at h2'
  have hz3 : c₃ * ((z * z * z : ℂˣ) : ℂ) = 1 := by
    have h3' : c₃ * ∏ i : Fin 3, (r (![1, 1, 1] i) (![1, 1, 1] (i + 1)) : ℂ) = 1 :=
      prod_ratio_eq_one_of_mpv_halfSiteConfig e ![1, 1, 1] (h3 (e ∘ ![1, 1, 1]))
    rwa [h3eval] at h3'
  have hc₂ : c₂ ≠ 0 := left_ne_zero_of_mul_eq_one hz2
  have hc₃ : c₃ ≠ 0 := left_ne_zero_of_mul_eq_one hz3
  have hpair : ∀ k : G, r 1 k * r k 1 = z * z := fun k ↦ by
    have hk : c₂ * ∏ i : Fin 2, (r (![1, k] i) (![1, k] (i + 1)) : ℂ) = 1 :=
      prod_ratio_eq_one_of_mpv_halfSiteConfig e ![1, k] (h2 (e ∘ ![1, k]))
    rw [h2eval] at hk
    exact Units.ext (mul_left_cancel₀ hc₂ (hk.trans hz2.symm))
  have htriple : ∀ k l : G, r k l * r l 1 * r 1 k = z * z * z := fun k l ↦ by
    have hkl : c₃ * ∏ i : Fin 3, (r (![k, l, 1] i) (![k, l, 1] (i + 1)) : ℂ) = 1 :=
      prod_ratio_eq_one_of_mpv_halfSiteConfig e ![k, l, 1] (h3 (e ∘ ![k, l, 1]))
    rw [h3eval] at hkl
    exact Units.ext (mul_left_cancel₀ hc₃ (hkl.trans hz3.symm))
  refine ⟨z, d, hz1, fun k l ↦ ?_⟩
  have hkl : r k l = z * (d l / d k) := by
    apply mul_right_cancel (b := r l 1 * (z * z))
    calc
      r k l * (r l 1 * (z * z))
          = (r k l * r l 1 * r 1 k) * r k 1 := by rw [← hpair k]; ac_rfl
      _ = z * z * z * r k 1 := by rw [htriple k l]
      _ = z * (d l / d k) * (r l 1 * (z * z)) := by
        simp only [d, div_eq_mul_inv, inv_inv]
        calc
          z * z * z * r k 1 = z * (1 * r k 1) * (z * z) := by ac_rfl
          _ = z * (((r l 1)⁻¹ * r l 1) * r k 1) * (z * z) := by rw [inv_mul_cancel]
          _ = _ := by ac_rfl
  exact div_eq_iff_eq_mul.mp hkl

/-- **Exact periodic-state equality of two coset blocks**: `cosetMPSTensor e L x` and
`cosetMPSTensor e L y` generate the same periodic states at all positive lengths if and only if
their L-symbol weights differ by a diagonal coboundary `k ↦ d k`. -/
theorem sameMPV₂Pos_cosetMPSTensor_iff (L : G × G → representation G X ℂˣ) (x y : X) :
    MPTensor.SameMPV₂Pos (cosetMPSTensor e L x) (cosetMPSTensor e L y) ↔
      ∃ d : G → ℂˣ, ∀ k l : G,
        twoCochainEquiv.symm L (k⁻¹ • y) l (l⁻¹ * k) =
          (d l / d k) * twoCochainEquiv.symm L (k⁻¹ • x) l (l⁻¹ * k) := by
  constructor
  · intro hsame
    obtain ⟨z, d, hz1, hd⟩ := exists_coboundary_of_mpv_small e (x := x) (y := y)
      (c₁ := 1) (c₂ := 1) (c₃ := 1)
      (fun b ↦ by rw [one_mul]; exact (hsame 1 (by omega) (halfSiteConfig b)).symm)
      (fun b ↦ by rw [one_mul]; exact (hsame 2 (by omega) (halfSiteConfig b)).symm)
      (fun b ↦ by rw [one_mul]; exact (hsame 3 (by omega) (halfSiteConfig b)).symm)
    have hz : z = 1 := Units.ext (by simpa using hz1)
    exact ⟨d, fun k l ↦ by simpa [hz] using hd k l⟩
  · rintro ⟨d, hd⟩
    have hgauge : MPTensor.GaugeEquiv (cosetMPSTensor e L x) (cosetMPSTensor e L y) :=
      ⟨diagGL e d, fun p ↦ by
        simpa using cosetMPSTensor_eq_smul_conj_diagGL e (z := 1)
          (fun k l ↦ by simpa using hd k l) p⟩
    exact fun N _ σ ↦ hgauge.sameMPV N σ

/-- **Exact gauge equivalence of two coset blocks**: `cosetMPSTensor e L x` and
`cosetMPSTensor e L y` are gauge-equivalent if and only if their L-symbol weights differ by a
diagonal coboundary `k ↦ d k`. -/
theorem gaugeEquiv_cosetMPSTensor_iff (L : G × G → representation G X ℂˣ) (x y : X) :
    MPTensor.GaugeEquiv (cosetMPSTensor e L x) (cosetMPSTensor e L y) ↔
      ∃ d : G → ℂˣ, ∀ k l : G,
        twoCochainEquiv.symm L (k⁻¹ • y) l (l⁻¹ * k) =
          (d l / d k) * twoCochainEquiv.symm L (k⁻¹ • x) l (l⁻¹ * k) := by
  constructor
  · intro hgauge
    exact (sameMPV₂Pos_cosetMPSTensor_iff e L x y).mp fun N _ σ ↦ hgauge.sameMPV N σ
  · rintro ⟨d, hd⟩
    exact ⟨diagGL e d, fun p ↦ by
      simpa using cosetMPSTensor_eq_smul_conj_diagGL e (z := 1)
        (fun k l ↦ by simpa using hd k l) p⟩

/-- Two coset blocks yield identical periodic states at all positive lengths if and only if they
are gauge-equivalent. -/
theorem sameMPV₂Pos_cosetMPSTensor_iff_gaugeEquiv (L : G × G → representation G X ℂˣ) (x y : X) :
    MPTensor.SameMPV₂Pos (cosetMPSTensor e L x) (cosetMPSTensor e L y) ↔
      MPTensor.GaugeEquiv (cosetMPSTensor e L x) (cosetMPSTensor e L y) :=
  (sameMPV₂Pos_cosetMPSTensor_iff e L x y).trans (gaugeEquiv_cosetMPSTensor_iff e L x y).symm

/-- **Projective equivalence of two coset blocks across all positive lengths**: the periodic states
of `cosetMPSTensor e L y` and `cosetMPSTensor e L x` are nonzero scalar multiples at every length
`N ≥ 1` if and only if their L-symbol weights differ by a global unit `z : ℂˣ` and a diagonal
coboundary `d : G → ℂˣ`. -/
theorem forall_exists_smul_mpv_cosetMPSTensor_iff (L : G × G → representation G X ℂˣ) (x y : X) :
    (∀ (N : ℕ) [NeZero N], ∃ c : ℂ, c ≠ 0 ∧
      (fun s : Fin N → Fin (n * n) ↦ MPTensor.mpv (cosetMPSTensor e L y) s) =
        c • (fun s ↦ MPTensor.mpv (cosetMPSTensor e L x) s)) ↔
      ∃ (z : ℂˣ) (d : G → ℂˣ), ∀ k l : G,
        twoCochainEquiv.symm L (k⁻¹ • y) l (l⁻¹ * k) =
          z * (d l / d k) * twoCochainEquiv.symm L (k⁻¹ • x) l (l⁻¹ * k) := by
  constructor
  · intro hprop
    obtain ⟨c₁, -, hc₁⟩ := hprop 1
    obtain ⟨c₂, -, hc₂⟩ := hprop 2
    obtain ⟨c₃, -, hc₃⟩ := hprop 3
    obtain ⟨z, d, -, hd⟩ := exists_coboundary_of_mpv_small e
      (fun b ↦ congrFun hc₁ (halfSiteConfig b))
      (fun b ↦ congrFun hc₂ (halfSiteConfig b))
      (fun b ↦ congrFun hc₃ (halfSiteConfig b))
    exact ⟨z, d, hd⟩
  · rintro ⟨z, d, hd⟩
    exact mpv_of_gaugePhaseEquiv
      ⟨diagGL e d, ((z⁻¹ : ℂˣ) : ℂ), Units.ne_zero _,
        cosetMPSTensor_eq_smul_conj_diagGL e hd⟩

/-- **Gauge-phase equivalence of two coset blocks**: `cosetMPSTensor e L x` and
`cosetMPSTensor e L y` are gauge-phase equivalent if and only if their L-symbol weights differ by a
global unit `z : ℂˣ` and a diagonal coboundary `d : G → ℂˣ`. -/
theorem gaugePhaseEquiv_cosetMPSTensor_iff (L : G × G → representation G X ℂˣ) (x y : X) :
    MPTensor.GaugePhaseEquiv (cosetMPSTensor e L x) (cosetMPSTensor e L y) ↔
      ∃ (z : ℂˣ) (d : G → ℂˣ), ∀ k l : G,
        twoCochainEquiv.symm L (k⁻¹ • y) l (l⁻¹ * k) =
          z * (d l / d k) * twoCochainEquiv.symm L (k⁻¹ • x) l (l⁻¹ * k) := by
  constructor
  · intro hgp
    exact (forall_exists_smul_mpv_cosetMPSTensor_iff e L x y).mp (mpv_of_gaugePhaseEquiv hgp)
  · rintro ⟨z, d, hd⟩
    exact ⟨diagGL e d, ((z⁻¹ : ℂˣ) : ℂ), Units.ne_zero _,
      cosetMPSTensor_eq_smul_conj_diagGL e hd⟩

/-- **Block-constant collapse**: if `L` does not depend on the block label (for instance `L = 0`
with `ω = 1`), then all coset tensors `cosetMPSTensor e L x` are literally equal. -/
theorem cosetMPSTensor_eq_of_lSymbol_const {L : G × G → representation G X ℂˣ}
    (hconst : ∀ x y g h, twoCochainEquiv.symm L x g h = twoCochainEquiv.symm L y g h)
    (x y : X) :
    cosetMPSTensor e L x = cosetMPSTensor e L y := by
  funext p
  ext k l
  simp only [cosetMPSTensor_apply, hconst ((e.symm k)⁻¹ • x) ((e.symm k)⁻¹ • y)]

/-- If `L` does not depend on the block label, all coset blocks generate the same periodic state at
every positive chain length. -/
theorem sameMPV₂Pos_cosetMPSTensor_of_lSymbol_const {L : G × G → representation G X ℂˣ}
    (hconst : ∀ x y g h, twoCochainEquiv.symm L x g h = twoCochainEquiv.symm L y g h)
    (x y : X) :
    MPTensor.SameMPV₂Pos (cosetMPSTensor e L x) (cosetMPSTensor e L y) := by
  rw [cosetMPSTensor_eq_of_lSymbol_const e hconst x y]
  exact MPTensor.SameMPV₂Pos.refl _

/-- If a compatible `L` is block-constant, then every `O_g` (`g ∈ G`) fixes every coset state
physically, so the physical stabilizer is all of `G` regardless of `H`. -/
theorem carriesMPV_boundaryTensor_cosetMPSTensor_self_of_lSymbol_const
    {ω : G × G × G → ℂˣ} {L : G × G → representation G X ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G X ℂˣ) L = constCochain (G := G) (X := X) ω)
    (hconst : ∀ x y g h, twoCochainEquiv.symm L x g h = twoCochainEquiv.symm L y g h)
    (g : G) (x : X) :
    CarriesMPV (boundaryTensor e ω g) (cosetMPSTensor e L x) (cosetMPSTensor e L x) := by
  simpa only [cosetMPSTensor_eq_of_lSymbol_const e hconst (g • x) x] using
    carriesMPV_boundaryTensor_cosetMPSTensor e hL g x

end BlockEquivalence

/-! ### Separating gauge realization and exact physical stabilizer `H` -/

section SeparatingGauge

variable {G : Type} [Group G] {n : ℕ} (e : G ≃ Fin n)

open Classical in
/-- Explicit action-tensor gauge on `G ⧸ H` that cancels `L^z_{1,1}` and places factor `2` on the
identity coset `1H`, staying within the same L-symbol gauge class. -/
def separatingGauge (H : Subgroup G) (L : G × G → representation G (G ⧸ H) ℂˣ) :
    G → representation G (G ⧸ H) ℂˣ :=
  oneCochainEquiv fun _ z ↦
    twoCochainEquiv.symm L z 1 1 *
      if z = ((1 : G) : G ⧸ H) then Units.mk0 (2 : ℂ) two_ne_zero else 1

/-- The compatible L-symbol obtained from `L` by applying `separatingGauge H L` with trivial
two-cochain. -/
def separatingLSymbol (H : Subgroup G) (L : G × G → representation G (G ⧸ H) ℂˣ) :
    G × G → representation G (G ⧸ H) ℂˣ :=
  L - groupCohomology.d₁₂ (representation G (G ⧸ H) ℂˣ) (separatingGauge H L)

/-- `separatingLSymbol H L` remains compatible with the same three-cocycle `ω`. -/
theorem d₂₃_separatingLSymbol {ω : G × G × G → ℂˣ} {H : Subgroup G}
    {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω) :
    groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) (separatingLSymbol H L) =
      constCochain (G := G) (X := G ⧸ H) ω :=
  d₂₃_sub_d₁₂ hL (separatingGauge H L)

/-- Value of `separatingLSymbol H L` on the right identity axis at the identity coset. -/
theorem separatingLSymbol_apply_right_one_one {ω : G × G × G → ℂˣ} {H : Subgroup G}
    {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω) (k : G) :
    twoCochainEquiv.symm (separatingLSymbol H L) ((1 : G) : G ⧸ H) k 1 =
      (Units.mk0 (2 : ℂ) two_ne_zero * ω (k, 1, 1))⁻¹ := by
  have h := twoCochainEquiv_symm_gauge_right_one L (1 : G × G → ℂˣ) (separatingGauge H L)
    ((1 : G) : G ⧸ H) k
  rw [constCochain_one, add_zero] at h
  rw [separatingLSymbol, h, apply_right_one_of_d₂₃_eq_const hL]
  apply Units.ext
  simp [separatingGauge, div_eq_mul_inv]
  ring

/-- Value of `separatingLSymbol H L` on the right identity axis away from the identity coset. -/
theorem separatingLSymbol_apply_right_one_of_ne {ω : G × G × G → ℂˣ} {H : Subgroup G}
    {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω) {a : G ⧸ H}
    (ha : a ≠ ((1 : G) : G ⧸ H)) (k : G) :
    twoCochainEquiv.symm (separatingLSymbol H L) a k 1 = (ω (k, 1, 1))⁻¹ := by
  have h := twoCochainEquiv_symm_gauge_right_one L (1 : G × G → ℂˣ) (separatingGauge H L) a k
  rw [constCochain_one, add_zero] at h
  rw [separatingLSymbol, h, apply_right_one_of_d₂₃_eq_const hL]
  apply Units.ext
  simp [separatingGauge, ha, div_eq_mul_inv]

private theorem mpv_separatingLSymbol_const_of_eq {ω : G × G × G → ℂˣ} {H : Subgroup G}
    {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω) {N : ℕ} [NeZero N]
    {x : G ⧸ H} {k : G} (hx : k⁻¹ • x = ((1 : G) : G ⧸ H)) :
    MPTensor.mpv (cosetMPSTensor e (separatingLSymbol H L) x)
        (halfSiteConfig fun _ : Fin N ↦ e k) =
      ((2 : ℂ) * (ω (k, 1, 1) : ℂ)) ^ N := by
  rw [mpv_cosetMPSTensor_halfSiteConfig]
  simp only [Equiv.symm_apply_apply, inv_mul_cancel, hx,
    separatingLSymbol_apply_right_one_one hL, inv_inv, Units.val_mul, Units.val_mk0,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem mpv_separatingLSymbol_const_of_ne {ω : G × G × G → ℂˣ} {H : Subgroup G}
    {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω) {N : ℕ} [NeZero N]
    {x : G ⧸ H} {k : G} (hx : k⁻¹ • x ≠ ((1 : G) : G ⧸ H)) :
    MPTensor.mpv (cosetMPSTensor e (separatingLSymbol H L) x)
        (halfSiteConfig fun _ : Fin N ↦ e k) =
      (ω (k, 1, 1) : ℂ) ^ N := by
  rw [mpv_cosetMPSTensor_halfSiteConfig]
  simp only [Equiv.symm_apply_apply, inv_mul_cancel,
    separatingLSymbol_apply_right_one_of_ne hL hx, inv_inv,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Pairwise projective block distinctness at every positive length**: under
`separatingLSymbol H L`, distinct cosets `x ≠ y` in `G ⧸ H` produce non-proportional periodic
states at every chain length `N ≥ 1`. -/
theorem not_exists_smul_mpv_cosetMPSTensor_separatingLSymbol {ω : G × G × G → ℂˣ}
    {H : Subgroup G} {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω)
    {x y : G ⧸ H} (hxy : x ≠ y) (N : ℕ) [NeZero N] (c : ℂ) :
    (fun s : Fin N → Fin (n * n) ↦
        MPTensor.mpv (cosetMPSTensor e (separatingLSymbol H L) y) s) ≠
      c • (fun s ↦ MPTensor.mpv (cosetMPSTensor e (separatingLSymbol H L) x) s) := by
  intro hEq
  obtain ⟨kx, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨ky, rfl⟩ := QuotientGroup.mk_surjective y
  have hkx_eq : kx⁻¹ • (kx : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    change ((kx⁻¹ * kx : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [inv_mul_cancel]
  have hky_eq : ky⁻¹ • (ky : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    change ((ky⁻¹ * ky : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [inv_mul_cancel]
  have hkx_ne : kx⁻¹ • (ky : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := by
    intro h
    apply hxy
    have hmul := congrArg (kx • ·) h
    rw [smul_smul, mul_inv_cancel, one_smul] at hmul
    exact (show (kx : G ⧸ H) = kx • ((1 : G) : G ⧸ H) by
      change _ = ((kx * 1 : G) : G ⧸ H); rw [mul_one]).trans hmul.symm
  have hky_ne : ky⁻¹ • (kx : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := by
    intro h
    apply hxy
    have hmul := congrArg (ky • ·) h
    rw [smul_smul, mul_inv_cancel, one_smul] at hmul
    exact hmul.trans (by change ((ky * 1 : G) : G ⧸ H) = _; rw [mul_one])
  have hxEval := congrFun hEq (halfSiteConfig fun _ : Fin N ↦ e kx)
  have hyEval := congrFun hEq (halfSiteConfig fun _ : Fin N ↦ e ky)
  simp only [Pi.smul_apply, smul_eq_mul,
    mpv_separatingLSymbol_const_of_eq e hL hkx_eq,
    mpv_separatingLSymbol_const_of_ne e hL hkx_ne,
    mpv_separatingLSymbol_const_of_eq e hL hky_eq,
    mpv_separatingLSymbol_const_of_ne e hL hky_ne, mul_pow] at hxEval hyEval
  have hc1 : (1 : ℂ) = c * (2 : ℂ) ^ N := by
    apply mul_right_cancel₀ (pow_ne_zero N (Units.ne_zero (ω (kx, 1, 1))))
    simpa [mul_assoc] using hxEval
  have hc2 : (2 : ℂ) ^ N = c := by
    apply mul_right_cancel₀ (pow_ne_zero N (Units.ne_zero (ω (ky, 1, 1))))
    exact hyEval
  have hpowC : ((2 ^ N * 2 ^ N : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    calc
      ((2 ^ N * 2 ^ N : ℕ) : ℂ) = (2 : ℂ) ^ N * (2 : ℂ) ^ N := by push_cast; rfl
      _ = c * (2 : ℂ) ^ N := by rw [hc2]
      _ = ((1 : ℕ) : ℂ) := by simpa using hc1.symm
  have hpowN : 2 ^ N * 2 ^ N = 1 := Nat.cast_injective hpowC
  have hge : 2 ≤ 2 ^ N := Nat.le_self_pow (NeZero.ne N) 2
  nlinarith only [hpowN, hge]

/-- **Exact physical stabilizer (projective form)**: at every positive chain length `N ≥ 1`, an
operator `O_g` fixes the identity-coset block up to a scalar if and only if `g ∈ H`. -/
theorem mem_subgroup_iff_exists_smul_mpo_mulVec_separatingLSymbol {ω : G × G × G → ℂˣ}
    {H : Subgroup G} {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω)
    (N : ℕ) [NeZero N] (g : G) :
    g ∈ H ↔ ∃ c : ℂ,
      mpo (boundaryTensor e ω g) N *ᵥ
          (fun s ↦
            MPTensor.mpv (cosetMPSTensor e (separatingLSymbol H L) ((1 : G) : G ⧸ H)) s) =
        c • (fun s ↦
          MPTensor.mpv (cosetMPSTensor e (separatingLSymbol H L) ((1 : G) : G ⧸ H)) s) := by
  have hL' := d₂₃_separatingLSymbol hL
  constructor
  · intro hg
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact carriesMPV_boundaryTensor_cosetMPSTensor_quotient_one e hL' hg N (NeZero.pos N)
  · rintro ⟨c, hc⟩
    rw [carriesMPV_boundaryTensor_cosetMPSTensor e hL' g ((1 : G) : G ⧸ H) N (NeZero.pos N)] at hc
    by_contra hg
    have hne : ((1 : G) : G ⧸ H) ≠ g • ((1 : G) : G ⧸ H) := by
      intro hfix
      apply hg
      rw [← MulAction.stabilizer_quotient H, MulAction.mem_stabilizer_iff]
      exact hfix.symm
    exact not_exists_smul_mpv_cosetMPSTensor_separatingLSymbol e hL hne N c hc

/-- **Exact physical stabilizer (`CarriesMPV` form)**: `O_g` carries the identity-coset block to
itself across all positive lengths if and only if `g ∈ H`. -/
theorem mem_subgroup_iff_carriesMPV_separatingLSymbol {ω : G × G × G → ℂˣ}
    {H : Subgroup G} {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω) (g : G) :
    g ∈ H ↔ CarriesMPV (boundaryTensor e ω g)
      (cosetMPSTensor e (separatingLSymbol H L) ((1 : G) : G ⧸ H))
      (cosetMPSTensor e (separatingLSymbol H L) ((1 : G) : G ⧸ H)) := by
  constructor
  · exact carriesMPV_boundaryTensor_cosetMPSTensor_quotient_one e (d₂₃_separatingLSymbol hL)
  · intro hcar
    exact (mem_subgroup_iff_exists_smul_mpo_mulVec_separatingLSymbol e hL 1 g).mpr
      ⟨1, by simpa using hcar 1 Nat.one_pos⟩

/-- **Complete subgroup specialization with physically distinct coset blocks and exact stabilizer
`H`**: for any three-cocycle `ω` on `G` and subgroup `H ≤ G` trivializing `ω`, there exists a
compatible L-symbol `L` on `G ⧸ H` whose group-bond coset blocks are injective, permuted by `O_g`,
pairwise non-proportional at every chain length `N ≥ 1`, have exact and projective physical
stabilizer `H` at the identity coset, and realize L-symbol `-L`. -/
theorem exists_distinct_cosetMPS_of_isMulCoboundary₃_comap {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (H : Subgroup G)
    (htriv : groupCohomology.IsMulCoboundary₃
      (ω ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype))) :
    ∃ (L : G × G → representation G (G ⧸ H) ℂˣ)
      (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
        constCochain (G := G) (X := G ⧸ H) ω),
      (∀ x, Kraus.IsInjective (cosetMPSTensor e L x)) ∧
      (∀ g x, CarriesMPV (boundaryTensor e ω g)
        (cosetMPSTensor e L x) (cosetMPSTensor e L (g • x))) ∧
      (∀ {x y : G ⧸ H}, x ≠ y → ∀ (N : ℕ) [NeZero N] (c : ℂ),
        (fun s : Fin N → Fin (n * n) ↦ MPTensor.mpv (cosetMPSTensor e L y) s) ≠
          c • (fun s ↦ MPTensor.mpv (cosetMPSTensor e L x) s)) ∧
      (∀ g, g ∈ H ↔ CarriesMPV (boundaryTensor e ω g)
        (cosetMPSTensor e L ((1 : G) : G ⧸ H))
        (cosetMPSTensor e L ((1 : G) : G ⧸ H))) ∧
      (∀ (N : ℕ) [NeZero N] (g : G), g ∈ H ↔ ∃ c : ℂ,
        mpo (boundaryTensor e ω g) N *ᵥ
            (fun s ↦ MPTensor.mpv (cosetMPSTensor e L ((1 : G) : G ⧸ H)) s) =
          c • (fun s ↦ MPTensor.mpv (cosetMPSTensor e L ((1 : G) : G ⧸ H)) s)) ∧
      (cosetBlockActionData e hL).lSymbol (boundaryFusionData e hω) = -L := by
  obtain ⟨L₀, hL₀⟩ := exists_d₂₃_eq_constCochain_quotient hω H htriv 1
    ((ScalarCohomology.isMulCocycle₂_iff _).mpr fun _ _ _ ↦ by simp)
  let L := separatingLSymbol H L₀
  have hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω :=
    d₂₃_separatingLSymbol hL₀
  exact ⟨L, hL, isInjective_cosetMPSTensor e L, carriesMPV_boundaryTensor_cosetMPSTensor e hL,
    fun hxy N _ c ↦ not_exists_smul_mpv_cosetMPSTensor_separatingLSymbol e hL₀ hxy N c,
    fun g ↦ mem_subgroup_iff_carriesMPV_separatingLSymbol e hL₀ g,
    fun N _ g ↦ mem_subgroup_iff_exists_smul_mpo_mulVec_separatingLSymbol e hL₀ N g,
    cosetBlockActionData_lSymbol e hω hL⟩

end SeparatingGauge

end MPOTensor.GroupCocycle
