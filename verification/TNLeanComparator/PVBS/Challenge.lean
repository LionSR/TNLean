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

/-!
# The gap of the product vacua with boundary states, stated using only Mathlib

The spin chains of Bachmann and Nachtergaele have at every site an empty state `0` and `n` species
of particles `1, …, n`. Each pair of neighboring sites carries an orthogonal projection `h`, which
depends on moduli `λ i > 0` and phases `θ i j`. The Hamiltonian is the sum of these projections
over the bonds of an open chain or of a ring.

Section II of arXiv:1112.4097v3 defines `H_[a,b]` on open chains (its equation (7)), computes the
one-particle dispersion relation and ends with the sentence:

> Moreover, we conjecture that the *exact* gap in the thermodynamic limit is given by
> `γ = min { (1 - λ_i)^2 / (1 + λ_i^2) : 1 ≤ i ≤ n }`.

That sentence does not say how the limit is taken. The same authors repeat the conjecture for "the
exact gap of the full system in the thermodynamic limit" in arXiv:1212.3718v3, end of Section 2.2,
where the gaps under discussion are those of finite open chains (Proposition 2.1). The two readings
that take the limit of the gaps of finite systems have different answers.

* Open chains, the Hamiltonians `H_[a,b]` of the source: the conjecture is false for every `n ≥ 2`.
  If all moduli are equal and less than `√5 - 2` or greater than `√5 + 2`, two particles of one
  species and one of another form a state at an edge with energy below `γ`, on every chain with at
  least three sites. For other moduli nothing is claimed about the value of the gap.
* Rings: the gap converges to `γ`, for all moduli different from `1` and all phases.

The gap of the infinite system, in the representation of its bulk ground state, is not treated.

References: S. Bachmann and B. Nachtergaele, *Product vacua with boundary states*, Phys. Rev. B 86,
035149 (2012), arXiv:1112.4097v3, Section II; S. Bachmann and B. Nachtergaele, *Product vacua with
boundary states and the classification of gapped phases*, Comm. Math. Phys. 329, 509 (2014),
arXiv:1212.3718v3, Section 2.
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

/-- If two species have the same modulus `r`, the gap of every open chain with at least three sites
is at most `1/2 + min (r², 1) / (1 + r²)`. The other species and all phases are arbitrary. -/
theorem gap_openChain_le {n : ℕ} (P : Parameters n) (hP : ∀ i, i ≠ 0 → P.lam i ≠ 1)
    {a b : Fin (n + 1)} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) {r : ℝ}
    (har : P.lam a = r) (hbr : P.lam b = r) {N : ℕ} (hN : 2 ≤ N) :
    0 < gap (openChain P N) ∧ gap (openChain P N) ≤ 1 / 2 + min (r ^ 2) 1 / (1 + r ^ 2) := by
  sorry

/-- If there are at least two species and all moduli are equal to `r`, with `r < √5 - 2` or
`r > √5 + 2`, then the gaps of all open chains with at least three sites stay below the conjectured
value by a fixed amount. The phases are arbitrary. -/
theorem exists_gap_openChain_le_lt_conjecturedGap {n : ℕ} (hn : 2 ≤ n) (P : Parameters n) {r : ℝ}
    (hr : r < √5 - 2 ∨ √5 + 2 < r) (hP : ∀ i, i ≠ 0 → P.lam i = r) :
    ∃ c < conjecturedGap P, ∀ N, 2 ≤ N → 0 < gap (openChain P N) ∧ gap (openChain P N) ≤ c := by
  sorry

/-- The conjecture is false on open chains for every number `n ≥ 2` of species. -/
theorem not_openChainGapConjecture {n : ℕ} (hn : 2 ≤ n) : ¬ OpenChainGapConjecture n := by
  sorry

/-- On rings the gap converges to the conjectured value, for every number `n ≥ 1` of species, all
moduli `λ_i ≠ 1` and all phases. -/
theorem tendsto_gap_ring {n : ℕ} (hn : 1 ≤ n) (P : Parameters n)
    (hP : ∀ i, i ≠ 0 → P.lam i ≠ 1) :
    Tendsto (fun N ↦ gap (ring P N)) atTop (𝓝 (conjecturedGap P)) := by
  sorry

end PVBS
