/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesEdgeGapBound
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesOpenGap
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicBounds
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicExactGap
import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates

/-!
# The gap of the product vacua with boundary states, proved from TNLean

The definitions and the four statements are those of `Challenge.lean`. Between them the private
declarations identify the two Hamiltonians with those of TNLean and the gap with TNLean's predicate
`ManyBody.IsGapped`.

The library has one complex parameter for each species and one exchange phase for each pair:
`q_i = λ_i e^{iθ_{i0}}` and `η_{ij} = e^{i(θ_{ij} + θ_{j0} - θ_{i0})}`.
-/

@[expose] public section

open Matrix Filter Topology

namespace PVBS

/-- The parameters of the model with `n` species: moduli `λ i > 0` and phases `θ i j = -θ j i` for
`0 ≤ i, j ≤ n`, with `λ 0 = 1`. The label `0` is the empty state. -/
structure Parameters (n : ℕ) where
  /-- The moduli `λ i`. -/
  lam : Fin (n + 1) → ℝ
  /-- The phases `θ i j`. -/
  theta : Fin (n + 1) → Fin (n + 1) → ℝ
  lam_pos : ∀ i, 0 < lam i
  lam_zero : lam 0 = 1
  theta_antisymm : ∀ i j, theta i j = -theta j i

/-- The vectors of two sites that the interaction penalizes: `φ i i = |i,i⟩` and, for `i ≠ j`,
`φ i j = |i,j⟩ - e^{-iθ_{ji}} λ_i⁻¹ λ_j |j,i⟩`. For `i = 0` this is the vector `φ_j` of the source,
`|0,j⟩ - e^{-iθ_{j0}} λ_j |j,0⟩`. -/
noncomputable def phi {n : ℕ} (P : Parameters n) (i j : Fin (n + 1)) :
    Fin (n + 1) × Fin (n + 1) → ℂ :=
  if i = j then Pi.single (i, i) 1
  else Pi.single (i, j) 1 -
    (Complex.exp (-(P.theta j i * Complex.I)) * ((P.lam i)⁻¹ * P.lam j : ℝ)) • Pi.single (j, i) 1

/-- The orthogonal projection `|φ⟩⟨φ| / ⟨φ, φ⟩` onto the line through `φ`. -/
noncomputable def lineProjection {ι : Type*} [Fintype ι] (φ : ι → ℂ) : Matrix ι ι ℂ :=
  (star φ ⬝ᵥ φ)⁻¹ • vecMulVec φ (star φ)

/-- The interaction `h` of two neighboring sites: the sum of the projections onto the lines through
`φ i j`, over all pairs of labels `i ≤ j` except the empty pair `(0, 0)`. -/
noncomputable def interaction {n : ℕ} (P : Parameters n) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ :=
  ∑ p : Fin (n + 1) × Fin (n + 1) with p.1 ≤ p.2 ∧ p ≠ (0, 0), lineProjection (phi P p.1 p.2)

/-- The two-site operator `h` acting on the sites `x` and `y`, in this order, of a system of `N`
sites, and as the identity on the other sites. The configuration `σ` labels the product basis vector
with `σ x` at the site `x`. -/
def onBond {n N : ℕ} (h : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ)
    (x y : Fin N) : Matrix (Fin N → Fin (n + 1)) (Fin N → Fin (n + 1)) ℂ :=
  Matrix.of fun σ τ ↦
    if ∀ z, z ≠ x → z ≠ y → σ z = τ z then h (σ x, σ y) (τ x, τ y) else 0

/-- The Hamiltonian `H_[a,b] = ∑ h_{x,x+1}` of the open chain with `N` bonds and `N + 1` sites. -/
noncomputable def openChain {n : ℕ} (P : Parameters n) (N : ℕ) :
    Matrix (Fin (N + 1) → Fin (n + 1)) (Fin (N + 1) → Fin (n + 1)) ℂ :=
  ∑ x : Fin N, onBond (interaction P) x.castSucc x.succ

/-- The Hamiltonian of the ring with `N + 1` sites. The addition `x + 1` is modulo `N + 1`, so the
last bond joins the last site to the first. -/
noncomputable def ring {n : ℕ} (P : Parameters n) (N : ℕ) :
    Matrix (Fin (N + 1) → Fin (n + 1)) (Fin (N + 1) → Fin (n + 1)) ℂ :=
  ∑ x : Fin (N + 1), onBond (interaction P) x (x + 1)

/-- The real number `E` is an energy of `H`: it is an eigenvalue. -/
def IsEnergy {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (E : ℝ) : Prop :=
  ∃ ψ : ι → ℂ, ψ ≠ 0 ∧ H *ᵥ ψ = (E : ℂ) • ψ

/-- The least energy of `H`. -/
noncomputable def groundEnergy {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) : ℝ :=
  sInf {E | IsEnergy H E}

/-- The spectral gap of `H`: the least energy above the ground energy, minus the ground energy. The
degeneracy of the ground energy does not matter. If there is no energy above the ground energy this
expression has no meaning; a statement that it is positive excludes that case here, where the ground
energy is `0`. -/
noncomputable def gap {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) : ℝ :=
  sInf {E | IsEnergy H E ∧ groundEnergy H < E} - groundEnergy H

/-- The conjectured value `γ = min { (1 - λ_i)² / (1 + λ_i²) : 1 ≤ i ≤ n }` of the gap. -/
noncomputable def conjecturedGap {n : ℕ} (P : Parameters n) : ℝ :=
  ⨅ i : Fin n, (1 - P.lam i.succ) ^ 2 / (1 + P.lam i.succ ^ 2)

/-- The conjecture for `n` species on open chains: whenever `λ_i ≠ 1` for `1 ≤ i ≤ n`, the gap of
the open chain converges to `γ` as the length tends to infinity. -/
def OpenChainGapConjecture (n : ℕ) : Prop :=
  ∀ P : Parameters n, (∀ i, i ≠ 0 → P.lam i ≠ 1) →
    Tendsto (fun N ↦ gap (openChain P N)) atTop (𝓝 (conjecturedGap P))

/-! ### The gap of a positive semidefinite matrix -/

private theorem isEnergy_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {E : ℝ} :
    IsEnergy H E ↔ Module.End.HasEigenvalue (toEuclideanLin H) (E : ℂ) := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨ψ, h0, h⟩
    exact ⟨WithLp.toLp 2 ψ, ManyBody.mem_groundSpace_iff_mulVec.mpr h, by simpa using h0⟩
  · rintro ⟨ψ, h, h0⟩
    exact ⟨WithLp.ofLp ψ, by simpa using h0, ManyBody.mem_groundSpace_iff_mulVec.mp h⟩

/-- If every nonzero energy is at least `γ₀ > 0`, zero is an energy, and some nonzero energy is less
than `γ`, then the gap is at least `γ₀` and less than `γ`. -/
private theorem gap_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ₀ γ : ℝ} (hγ₀ : 0 < γ₀) (h₀ : ManyBody.IsGapped H 0 γ₀)
    (h : ¬ ManyBody.IsGapped H 0 γ) : γ₀ ≤ gap H ∧ gap H < γ := by
  have hE {E : ℝ} (h : IsEnergy H E) : E = 0 ∨ γ₀ ≤ E := by
    rcases h₀.2 _ (isEnergy_iff.mp h) with h | h
    · exact .inl (Complex.ofReal_injective h)
    · exact .inr (by simpa using Complex.real_le_real.mp h)
  have hzero : IsEnergy H 0 := isEnergy_iff.mpr (Module.End.hasEigenvalue_iff.mpr h₀.1)
  have hground : groundEnergy H = 0 := by
    refine IsLeast.csInf_eq ⟨hzero, fun E h ↦ ?_⟩
    rcases hE h with h | h
    · exact h.ge
    · exact hγ₀.le.trans h
  obtain ⟨E, hEn, hE0, hEγ⟩ : ∃ E, IsEnergy H E ∧ 0 < E ∧ E < γ := by
    by_contra! hno
    refine h ⟨h₀.1, fun μ hμ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp hμ
    have hk := isEnergy_iff.mpr hμ
    refine (hE hk).imp (congrArg _) fun h ↦ ?_
    simpa using Complex.real_le_real.mpr (hno _ hk (hγ₀.trans_le h))
  have hlow : γ₀ ∈ lowerBounds {E | IsEnergy H E ∧ 0 < E} :=
    fun E h ↦ (hE h.1).resolve_left h.2.ne'
  simp only [gap, hground, sub_zero]
  exact ⟨le_csInf ⟨E, hEn, hE0⟩ hlow, (csInf_le ⟨γ₀, hlow⟩ ⟨hEn, hE0⟩).trans_lt hEγ⟩

/-! ### The parameters of the library -/

variable {n : ℕ}

/-- The complex parameter `λ_i e^{iθ_{i0}}` of a label; it is `1` for the empty state. -/
private noncomputable def z (P : Parameters n) (i : Fin (n + 1)) : ℂ :=
  P.lam i * Complex.exp (P.theta i 0 * Complex.I)

/-- The exchange phase `e^{i(θ_{ij} + θ_{j0} - θ_{i0})}` of two labels. -/
private noncomputable def u (P : Parameters n) (i j : Fin (n + 1)) : ℂ :=
  Complex.exp ((P.theta i j + P.theta j 0 - P.theta i 0 : ℝ) * Complex.I)

private theorem theta_self (P : Parameters n) (i : Fin (n + 1)) : P.theta i i = 0 := by
  linarith [P.theta_antisymm i i]

private theorem norm_z (P : Parameters n) (i : Fin (n + 1)) : ‖z P i‖ = P.lam i := by
  rw [z, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (P.lam_pos i).le]

private theorem extParam_eq (P : Parameters n) (i : Fin (n + 1)) :
    MPSTensor.pvbsMultiExtParam (fun i ↦ z P i.succ) i = z P i := by
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  simp [MPSTensor.pvbsMultiExtParam, z, P.lam_zero, theta_self]

private theorem extPhase_eq (P : Parameters n) (i j : Fin (n + 1)) :
    MPSTensor.pvbsMultiExtPhase (fun i j ↦ u P i.succ j.succ) i j = u P i j := by
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun _ ↦ rfl) j) i
  · simp [MPSTensor.pvbsMultiExtPhase, u, theta_self, P.theta_antisymm 0 j]
  · simp [MPSTensor.pvbsMultiExtPhase, u, theta_self]

private theorem isPhase (P : Parameters n) :
    MPSTensor.IsPVBSExchangePhase fun i j : Fin n ↦ u P i.succ j.succ where
  norm_eq_one i j := Complex.norm_exp_ofReal_mul_I _
  conj_symm i j := by
    rw [u, u, ← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      P.theta_antisymm j.succ i.succ]
    congr 1; push_cast; ring
  diag_eq_one i := by simp [u, theta_self]

/-! ### The interaction -/

private theorem lineProjection_mulVec {ι : Type*} [Fintype ι] (φ w : ι → ℂ) (p : ι) :
    (lineProjection φ *ᵥ w) p = (star φ ⬝ᵥ φ)⁻¹ * (star φ ⬝ᵥ w) * φ p := by
  rw [lineProjection, smul_mulVec, vecMulVec_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- The hopping amplitude `e^{-iθ_{ji}} λ_i⁻¹ λ_j` in `φ i j`. -/
private noncomputable def amp (P : Parameters n) (i j : Fin (n + 1)) : ℂ :=
  Complex.exp (-(P.theta j i * Complex.I)) * ((P.lam i)⁻¹ * P.lam j : ℝ)

private theorem star_phi_dot (P : Parameters n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (w : Fin (n + 1) × Fin (n + 1) → ℂ) :
    star (phi P i j) ⬝ᵥ w = w (i, j) - star (amp P i j) * w (j, i) := by
  simp only [phi, hij, ↓reduceIte, star_sub, star_smul, sub_dotProduct, smul_dotProduct,
    ← amp.eq_def, ← Pi.single_star, star_one, single_dotProduct, one_mul, smul_eq_mul]

private theorem phi_apply (P : Parameters n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    phi P i j (i, j) = 1 ∧ phi P i j (j, i) = -amp P i j ∧
      ∀ p, p ≠ (i, j) → p ≠ (j, i) → phi P i j p = 0 := by
  have h1 : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
  simp only [phi, hij, ↓reduceIte, ← amp.eq_def]
  refine ⟨by simp [Pi.single_eq_of_ne h1], by simp [Pi.single_eq_of_ne h1.symm], fun p h h' ↦ ?_⟩
  simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

private theorem amp_eq (P : Parameters n) (i j : Fin (n + 1)) :
    star (amp P i j) * (P.lam i : ℂ) ^ 2 = u P j i * star (z P i) * z P j ∧
      amp P i j * star (amp P i j) = (P.lam i : ℂ)⁻¹ ^ 2 * (P.lam j : ℂ) ^ 2 := by
  have hi : (P.lam i : ℂ) ≠ 0 := by exact_mod_cast (P.lam_pos i).ne'
  have hs (x : ℝ) : star (Complex.exp (x * Complex.I)) = Complex.exp (-(x * Complex.I)) := by
    rw [← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      mul_neg]
  have hs' (x : ℝ) : star (Complex.exp (-(x * Complex.I))) = Complex.exp (x * Complex.I) := by
    rw [← hs, star_star]
  have hr (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x
  constructor
  · have he : u P j i * star (Complex.exp (P.theta i 0 * Complex.I)) *
        Complex.exp (P.theta j 0 * Complex.I) = Complex.exp (P.theta j i * Complex.I) := by
      rw [hs, u, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp only [amp, z, star_mul', hs', hr]
    rw [← he]; push_cast; field_simp
  · have he : Complex.exp (-(P.theta j i * Complex.I)) *
        Complex.exp (P.theta j i * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [amp, star_mul', hs', hr]
    push_cast
    linear_combination ((P.lam i : ℂ)⁻¹ ^ 2 * (P.lam j : ℂ) ^ 2) * he

/-- The interaction acts on the amplitudes at `(a, b)` and `(b, a)` as the library's does. -/
private theorem interaction_mulVec (P : Parameters n) (w : Fin (n + 1) × Fin (n + 1) → ℂ)
    (a b : Fin (n + 1)) :
    (interaction P *ᵥ w) (a, b) =
      MPSTensor.pvbsLocalStep (fun i ↦ z P i.succ) (fun i j ↦ u P i.succ j.succ) a b
        (w (a, b)) (w (b, a)) := by
  have hl (i : Fin (n + 1)) : (P.lam i : ℂ) ≠ 0 := by exact_mod_cast (P.lam_pos i).ne'
  have hd (i j : Fin (n + 1)) : (P.lam i : ℂ) ^ 2 + (P.lam j : ℂ) ^ 2 ≠ 0 := by
    have := P.lam_pos i; have := P.lam_pos j
    exact_mod_cast (by positivity : P.lam i ^ 2 + P.lam j ^ 2 ≠ 0)
  have hdiag (i : Fin (n + 1)) (p) (hp : p ≠ (i, i)) : phi P i i p = 0 := by simp [phi, hp]
  rw [interaction, sum_mulVec, Finset.sum_apply]
  simp only [lineProjection_mulVec]
  -- only the pair of labels `{a, b}` contributes
  have hzero (p : Fin (n + 1) × Fin (n + 1)) (h1 : (a, b) ≠ p) (h2 : (a, b) ≠ p.swap) :
      phi P p.1 p.2 (a, b) = 0 := by
    by_cases h : p.1 = p.2
    · rw [← h]; exact hdiag _ _ fun h' ↦ h1 (h'.trans (Prod.ext rfl h))
    · exact (phi_apply P h).2.2 _ h1 h2
  have hsum (p₀ : Fin (n + 1) × Fin (n + 1)) (hp₀ : p₀.1 ≤ p₀.2 ∧ p₀ ≠ (0, 0))
      (h : (a, b) = p₀ ∨ (a, b) = p₀.swap) (f : Fin (n + 1) × Fin (n + 1) → ℂ) :
      ∑ p with p.1 ≤ p.2 ∧ p ≠ (0, 0), f p * phi P p.1 p.2 (a, b) =
        f p₀ * phi P p₀.1 p₀.2 (a, b) := by
    refine Finset.sum_eq_single_of_mem p₀ (by simpa using hp₀) fun p hp hne ↦ ?_
    have hp' := (Finset.mem_filter.mp hp).2.1
    rw [hzero p ?_ ?_, mul_zero]
    · rintro rfl
      rcases h with h | h
      · exact hne h
      · obtain ⟨x, y⟩ := p₀
        simp only [Prod.swap, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hxy := le_antisymm hp' hp₀.1
        dsimp only at hxy
        exact hne (by rw [hxy])
    · intro h'
      obtain ⟨x, y⟩ := p₀; obtain ⟨x', y'⟩ := p
      simp only [Prod.swap, Prod.mk.injEq] at h h'
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := h'
        have hxy := le_antisymm hp' hp₀.1
        dsimp only at hxy
        exact hne (by rw [hxy])
      · obtain ⟨rfl, rfl⟩ := h'
        exact hne rfl
  have hnorm {i j : Fin (n + 1)} (hij : i ≠ j) :
      star (phi P i j) ⬝ᵥ phi P i j = 1 + amp P i j * star (amp P i j) := by
    rw [star_phi_dot P hij, (phi_apply P hij).1, (phi_apply P hij).2.1]; ring
  simp only [MPSTensor.pvbsLocalStep, extParam_eq, extPhase_eq, norm_z]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [hsum (a, b) ⟨hab.le, fun h ↦ hab.ne (by simp_all)⟩ (.inl rfl)
      (fun p ↦ (star (phi P p.1 p.2) ⬝ᵥ phi P p.1 p.2)⁻¹ * (star (phi P p.1 p.2) ⬝ᵥ w))]
    have h2 := (amp_eq P a b).1
    have hD : 1 + (P.lam a : ℂ)⁻¹ ^ 2 * (P.lam b : ℂ) ^ 2 =
        ((P.lam a : ℂ) ^ 2 + (P.lam b : ℂ) ^ 2) / (P.lam a : ℂ) ^ 2 := by
      field_simp [hl a]
    have hR : P.lam a ^ 2 + P.lam b ^ 2 ≠ 0 := by exact_mod_cast hd a b
    simp only [hab.ne, ↓reduceIte, hR, hnorm hab.ne, star_phi_dot P hab.ne,
      (phi_apply P hab.ne).1, (amp_eq P a b).2, hD, ← h2]
    push_cast; field_simp [hl a, hd a b]
  · by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp' := (Finset.mem_filter.mp hp).2.2
      rw [hzero p hp'.symm fun h ↦ hp' (by rw [← Prod.swap_swap p, ← h]; rfl), mul_zero]
    · rw [hsum (a, a) ⟨le_rfl, fun h ↦ ha (by simp_all)⟩ (.inl rfl)
        (fun p ↦ (star (phi P p.1 p.2) ⬝ᵥ phi P p.1 p.2)⁻¹ * (star (phi P p.1 p.2) ⬝ᵥ w))]
      simp [phi, ha]
  · rw [hsum (b, a) ⟨hab.le, fun h ↦ hab.ne (by simp_all)⟩ (.inr rfl)
      (fun p ↦ (star (phi P p.1 p.2) ⬝ᵥ phi P p.1 p.2)⁻¹ * (star (phi P p.1 p.2) ⬝ᵥ w))]
    have h2 := (amp_eq P a b).1
    have hD : 1 + (P.lam b : ℂ)⁻¹ ^ 2 * (P.lam a : ℂ) ^ 2 =
        ((P.lam a : ℂ) ^ 2 + (P.lam b : ℂ) ^ 2) / (P.lam b : ℂ) ^ 2 := by
      field_simp [hl b]; ring
    have hR : P.lam a ^ 2 + P.lam b ^ 2 ≠ 0 := by exact_mod_cast hd a b
    have h4 : amp P b a * (P.lam b : ℂ) ^ 2 = star (amp P a b) * (P.lam a : ℂ) ^ 2 := by
      have hs (x : ℝ) : star (Complex.exp (-(x * Complex.I))) = Complex.exp (x * Complex.I) := by
        rw [← starRingEnd_apply, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
          Complex.conj_ofReal, mul_neg, neg_neg]
      have hr (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x
      simp only [amp, star_mul', hs, hr, P.theta_antisymm a b]
      push_cast; field_simp [hl a, hl b]
    have h5 := (amp_eq P b a).2
    simp only [hab.ne', ↓reduceIte, hR, hnorm hab.ne, star_phi_dot P hab.ne,
      (phi_apply P hab.ne).2.1, h5, hD, ← h2, ← h4]
    have h6 : (P.lam b : ℂ) ^ 2 * (amp P b a * star (amp P b a)) = (P.lam a : ℂ) ^ 2 := by
      rw [h5]; field_simp [hl b]
    push_cast
    rw [inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    linear_combination (w (a, b)) * h6

/-- The action of a bond operator, for two different sites. -/
private theorem onBond_mulVec {N : ℕ}
    (h : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ) {x y : Fin N}
    (hxy : x ≠ y) (v : (Fin N → Fin (n + 1)) → ℂ) (σ : Fin N → Fin (n + 1)) :
    (onBond h x y *ᵥ v) σ =
      (h *ᵥ fun p ↦ v (Function.update (Function.update σ x p.1) y p.2)) (σ x, σ y) := by
  let e (p : Fin (n + 1) × Fin (n + 1)) := Function.update (Function.update σ x p.1) y p.2
  have hx (p) : e p x = p.1 := by simp [e, hxy]
  have hy (p) : e p y = p.2 := by simp [e]
  have he (p) (z) (h1 : z ≠ x) (h2 : z ≠ y) : e p z = σ z := by simp [e, h1, h2]
  symm
  refine Finset.sum_of_injOn e (fun p _ q _ h ↦ Prod.ext ?_ ?_) (fun _ _ ↦ Finset.mem_coe.mpr
    (Finset.mem_univ _)) (fun τ _ hτ ↦ ?_) fun p _ ↦ ?_
  · rw [← hx p, h, hx]
  · rw [← hy p, h, hy]
  · change (if ∀ z, z ≠ x → z ≠ y → σ z = τ z then h (σ x, σ y) (τ x, τ y) else 0) * v τ = 0
    rw [ite_eq_right, zero_mul]
    refine fun hall ↦ hτ ⟨(τ x, τ y), Finset.mem_coe.mpr (Finset.mem_univ _), funext fun z ↦ ?_⟩
    by_cases h2 : z = y
    · rw [h2, hy]
    · by_cases h1 : z = x
      · rw [h1, hx]
      · rw [he _ _ h1 h2, hall z h1 h2]
  · change h (σ x, σ y) p * v (e p) = (if ∀ z, z ≠ x → z ≠ y → σ z = e p z then
      h (σ x, σ y) (e p x, e p y) else 0) * v (e p)
    rw [ite_eq_left fun z h1 h2 ↦ (he p z h1 h2).symm, hx, hy]

private theorem onBond_interaction_mulVec (P : Parameters n) {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (v : (Fin N → Fin (n + 1)) → ℂ) (σ : Fin N → Fin (n + 1)) :
    (onBond (interaction P) x y *ᵥ v) σ =
      MPSTensor.pvbsLocalStep (fun i ↦ z P i.succ) (fun i j ↦ u P i.succ j.succ) (σ x) (σ y)
        (v σ) (v (σ ∘ Equiv.swap x y)) := by
  rw [onBond_mulVec _ hxy, interaction_mulVec]
  congr 2
  · simp
  · funext t
    by_cases h2 : t = y
    · subst h2; simp
    · by_cases h1 : t = x
      · subst h1; simp [hxy]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ### The Hamiltonians -/

open MPSTensor in
private theorem openChain_eq (P : Parameters n) {N : ℕ} (hN : 1 ≤ N) :
    openChain P N = (pvbsMultiOpenInteraction (fun i ↦ z P i.succ)
      (fun i j ↦ u P i.succ j.succ) (N + 1)).hamiltonian := by
  refine mulVec_injective (funext fun v ↦ funext fun σ ↦ ?_)
  rw [openChain, ManyBody.LocalInteraction.hamiltonian, sum_mulVec, sum_mulVec, Finset.sum_apply,
    Finset.sum_apply]
  refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun x ↦ ?_
  rw [onBond_interaction_mulVec P (Fin.castSucc_lt_succ).ne]
  exact (toEuclideanLin_pvbsMultiOpenInteraction_term_apply _ (isPhase P) (by omega) _
    (WithLp.toLp 2 v) σ).symm

open MPSTensor in
private theorem ring_eq (P : Parameters n) {N : ℕ} (hN : 1 ≤ N) :
    ring P N = (pvbsMultiRingInteraction (fun i ↦ z P i.succ)
      (fun i j ↦ u P i.succ j.succ) (N + 1)).hamiltonian := by
  refine mulVec_injective (funext fun v ↦ funext fun σ ↦ ?_)
  rw [ring, ManyBody.LocalInteraction.hamiltonian, sum_mulVec, sum_mulVec, Finset.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : cyclicForwardSite x 1 = x + 1 := by
    ext; simp [cyclicForwardSite, Fin.val_add, Nat.mod_eq_of_lt (show 1 < N + 1 by omega)]
  have hne : x ≠ x + 1 := by
    intro h
    have h1 : (1 : Fin (N + 1)) = 0 := by simpa using h.symm
    have := congrArg Fin.val h1
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  rw [onBond_interaction_mulVec P hne, ← hx]
  exact (toEuclideanLin_pvbsMultiRingInteraction_term_apply _ (isPhase P) (by omega) x
    (WithLp.toLp 2 v) σ).symm

open scoped ComplexOrder in
private theorem openChain_isHermitian (P : Parameters n) {N : ℕ} (hN : 1 ≤ N) :
    (openChain P N).IsHermitian := by
  rw [openChain_eq P hN]
  exact (ManyBody.Interaction.posSemidef_hamiltonian_chainTranslates
    (MPSTensor.posSemidef_pvbsMultiLocalMatrix _ _) _).isHermitian

open scoped ComplexOrder in
private theorem ring_isHermitian (P : Parameters n) {N : ℕ} (hN : 1 ≤ N) :
    (ring P N).IsHermitian := by
  rw [ring_eq P hN]
  exact (MPSTensor.posSemidef_pvbsMultiRingInteraction_hamiltonian _ _).isHermitian

private theorem conjecturedGap_eq (P : Parameters n) (hn : 0 < n) :
    conjecturedGap P = MPSTensor.pvbsMultiConjecturedGap (fun i ↦ z P i.succ) hn := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [conjecturedGap, MPSTensor.pvbsMultiConjecturedGap, norm_z]
  exact (Finset.inf'_univ_eq_ciInf _).symm

private theorem conjecturedGap_pos (P : Parameters n) (hn : 0 < n)
    (hP : ∀ i, i ≠ 0 → P.lam i ≠ 1) : 0 < conjecturedGap P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite
    (f := fun i : Fin n ↦ (1 - P.lam i.succ) ^ 2 / (1 + P.lam i.succ ^ 2))
  rw [conjecturedGap, ← hi]
  have := sub_ne_zero.mpr (hP _ (Fin.succ_ne_zero i)).symm
  positivity

/-- If two species have the same modulus `r`, the gap of every open chain with at least three sites
is at most `1/2 + min (r², 1) / (1 + r²)`. The other species and all phases are arbitrary. -/
theorem gap_openChain_le {n : ℕ} (P : Parameters n) (hP : ∀ i, i ≠ 0 → P.lam i ≠ 1)
    {a b : Fin (n + 1)} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) {r : ℝ}
    (har : P.lam a = r) (hbr : P.lam b = r) {N : ℕ} (hN : 2 ≤ N) :
    0 < gap (openChain P N) ∧ gap (openChain P N) ≤ 1 / 2 + min (r ^ 2) 1 / (1 + r ^ 2) := by
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr ha
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hb
  have hab' : a ≠ b := fun h ↦ hab (h ▸ rfl)
  have hr : 0 < r := har ▸ P.lam_pos _
  have hq (i : Fin n) : ‖z P i.succ‖ ≠ 1 := by
    rw [norm_z]; exact hP _ (Fin.succ_ne_zero i)
  obtain ⟨γ₀, hγ₀, hgap⟩ := MPSTensor.exists_pos_isGapped_pvbsMultiOpen hq (isPhase P)
  have ha' : ‖z P a.succ‖ = r := (norm_z P _).trans har
  have hb' : ‖z P b.succ‖ = r := (norm_z P _).trans hbr
  have hH := openChain_isHermitian P (N := N) (by omega)
  rw [openChain_eq P (by omega)] at hH ⊢
  have key {γ : ℝ} (hγ : 1 / 2 + min (r ^ 2) 1 / (1 + r ^ 2) < γ) :=
    gap_bounds hH hγ₀ (hgap (N := N + 1) (by omega)) (γ := γ) <| by
      rcases min_choice (r ^ 2) 1 with h | h <;> rw [h] at hγ
      · exact MPSTensor.not_isGapped_pvbsMultiOpen_of_norm_eq_left (isPhase P) (by omega) hab' hr
          ha' hb' hγ
      · exact MPSTensor.not_isGapped_pvbsMultiOpen_of_norm_eq_right (isPhase P) (by omega) hab' hr
          ha' hb' hγ
  exact ⟨hγ₀.trans_le (key (lt_add_one _)).1,
    le_of_forall_gt_imp_ge_of_dense fun γ h ↦ (key h).2.le⟩

/-- If there are at least two species and all moduli are equal to `r`, with `r < √5 - 2` or
`r > √5 + 2`, then the gaps of all open chains with at least three sites stay below the conjectured
value by a fixed amount. The phases are arbitrary. -/
theorem exists_gap_openChain_le_lt_conjecturedGap {n : ℕ} (hn : 2 ≤ n) (P : Parameters n) {r : ℝ}
    (hr : r < √5 - 2 ∨ √5 + 2 < r) (hP : ∀ i, i ≠ 0 → P.lam i = r) :
    ∃ c < conjecturedGap P, ∀ N, 2 ≤ N → 0 < gap (openChain P N) ∧ gap (openChain P N) ≤ c := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h1 : (1 : Fin (n + 1)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < n + 1 by omega)]
  have hr0 : 0 < r := hP 1 h1 ▸ P.lam_pos _
  have hr1 : r ≠ 1 := by rintro rfl; rcases hr with h | h <;> linarith
  have hγ : conjecturedGap P = (1 - r) ^ 2 / (1 + r ^ 2) := by
    simp [conjecturedGap, hP _ (Fin.succ_ne_zero _)]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a.succ ≠ b.succ := by simp [a, b, Fin.ext_iff]
  refine ⟨1 / 2 + min (r ^ 2) 1 / (1 + r ^ 2), ?_, fun N hN ↦
    gap_openChain_le P (fun i hi ↦ hP i hi ▸ hr1) (Fin.succ_ne_zero a) (Fin.succ_ne_zero b) hab
      (hP _ (Fin.succ_ne_zero a)) (hP _ (Fin.succ_ne_zero b)) hN⟩
  have hd : 0 < 1 + r ^ 2 := by positivity
  rw [hγ, div_add_div _ _ two_ne_zero hd.ne', div_lt_div_iff₀ (by positivity) hd]
  have key : 1 + r ^ 2 + 2 * min (r ^ 2) 1 < 2 * (1 - r) ^ 2 := by
    rcases hr with hr | hr
    · have := min_le_left (r ^ 2) 1
      nlinarith
    · have := min_le_right (r ^ 2) 1
      nlinarith
  linarith [mul_lt_mul_of_pos_right key hd]

/-- The conjecture is false on open chains for every number `n ≥ 2` of species. -/
theorem not_openChainGapConjecture {n : ℕ} (hn : 2 ≤ n) : ¬ OpenChainGapConjecture n := by
  intro h
  let P : Parameters n :=
    { lam := fun i ↦ if i = 0 then 1 else 5
      theta := fun _ _ ↦ 0
      lam_pos := fun i ↦ by split_ifs <;> norm_num
      lam_zero := ite_eq_left rfl
      theta_antisymm := fun _ _ ↦ neg_zero.symm }
  have hP (i : Fin (n + 1)) (hi : i ≠ 0) : P.lam i = 5 := ite_eq_right hi
  have h3 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨c, hc, hgap⟩ := exists_gap_openChain_le_lt_conjecturedGap hn P (.inr (by linarith)) hP
  refine hc.not_ge (le_of_tendsto (h P fun i hi ↦ by rw [hP i hi]; norm_num) ?_)
  filter_upwards [eventually_ge_atTop 2] with N hN using (hgap N hN).2

/-- On rings the gap converges to the conjectured value, for every number `n ≥ 1` of species, all
moduli `λ_i ≠ 1` and all phases. -/
theorem tendsto_gap_ring {n : ℕ} (hn : 1 ≤ n) (P : Parameters n)
    (hP : ∀ i, i ≠ 0 → P.lam i ≠ 1) :
    Tendsto (fun N ↦ gap (ring P N)) atTop (𝓝 (conjecturedGap P)) := by
  have hq (i : Fin n) : ‖z P i.succ‖ ≠ 1 := by
    rw [norm_z]; exact hP _ (Fin.succ_ne_zero i)
  have hpos := conjecturedGap_pos P hn hP
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₁, -, h⟩ := MPSTensor.pvbsMultiRing_thermodynamic_gap_exact hn hq (isPhase P) hε
  refine ⟨N₁ + 1, fun N hN ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h (N + 1) (by omega) (by omega)
  rw [← conjecturedGap_eq P hn] at h1 h2
  rw [← ring_eq P (by omega)] at h1 h2
  have hb := gap_bounds (ring_isHermitian P (by omega)) hpos h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hb.1, hb.2]

end PVBS
