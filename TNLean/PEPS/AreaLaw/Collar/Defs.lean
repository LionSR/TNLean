/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Scales, rounds, and scale facts of the collar scan (Proposition 9.2)

This module fixes the exponents and rounded scales of the collar scan (`ScannerExponents`),
defines the elementary asymptotic scale inequalities (`ScaleFacts`), and defines one scan
round (`ScanRound`) on a measurable unit sphere `Θ`.

## Abstraction of the transported states

For a terminal leaf `j` the source integrates a function of `θ` against
`m_s(u) du dμ_{σ_{j,u}}(θ)` (`06-transport.tex`, lines 407–420). That measure on the unit
sphere `Θ` of the one-copy space is recorded as one finite measure (`ScanRound.μOld`,
`ScanRound.μNew`), indexed by the replica count `k` and the common interpolation parameter `p`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  section file `08-scanner.tex`: scales `scanner:scales` (lines 32–41), test geometry
  `scanner:test-geometry` (lines 43–48), rounds and fronts (lines 83–154), Lemma 9.1
  (lines 195–221), Proposition 9.2 (lines 349–397) and its proof (lines 399–533).
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Independently
  formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

namespace TNLean.PEPS.AreaLaw.Scan

open MeasureTheory

/-- The fixed exponents of the scan: `0 < ℓ < 1`, `0 < κ < μ < 1 - ℓ`
(`scanner:scales`, `08-scanner.tex`, line 41), together with the exponent `e` of the entropy
input, `0 < e < 1`, `κ ≤ e` (line 352), and `ν > 0` with `ε = n^{-ν}` (line 358). -/
structure ScannerExponents where
  /-- The collar-depth exponent: `L = ⌊n^{1-ℓ}⌋`. -/
  ell : ℝ
  /-- The charge-lookahead exponent: `D = ⌈n^κ⌉`. -/
  kappa : ℝ
  /-- The window exponent: `m = ⌊n^μ⌋`. -/
  mu : ℝ
  /-- The interpolation exponent: `ε = n^{-ν}`. -/
  nu : ℝ
  /-- The exponent of the entropy input `scanner:entropy-input`. -/
  e : ℝ
  ell_pos : 0 < ell
  ell_lt_one : ell < 1
  kappa_pos : 0 < kappa
  kappa_lt_mu : kappa < mu
  mu_lt_one_sub_ell : mu < 1 - ell
  nu_pos : 0 < nu
  e_pos : 0 < e
  e_lt_one : e < 1
  kappa_le_e : kappa ≤ e

namespace ScannerExponents

variable (X : ScannerExponents)

/-- Total collar depth `L = ⌊n^{1-ℓ}⌋` (`scanner:scales`, line 34). -/
noncomputable def L (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 - X.ell)⌋₊

/-- Window scale `m = ⌊n^μ⌋` (`scanner:scales`, line 35). -/
noncomputable def m (n : ℕ) : ℕ := ⌊(n : ℝ) ^ X.mu⌋₊

/-- Number of bands `K = ⌊L / (8m)⌋` (`scanner:scales`, line 36). -/
noncomputable def K (n : ℕ) : ℕ := X.L n / (8 * X.m n)

/-- Charge lookahead `D = ⌈n^κ⌉` (`scanner:scales`, line 37). -/
noncomputable def D (n : ℕ) : ℕ := ⌈(n : ℝ) ^ X.kappa⌉₊

/-- Per-band metric weight `a = W / K` for the total weight `W` (`scanner:scales`, line 38). -/
noncomputable def a (W : ℝ) (n : ℕ) : ℝ := W / X.K n

/-- Interpolation scale `ε = n^{-ν}` (line 358). -/
noncomputable def eps (n : ℕ) : ℝ := (n : ℝ) ^ (-X.nu)

/-- Number of rounds: `nm` fill rounds and `nm` charge rounds (lines 106–107). -/
noncomputable def rounds (n : ℕ) : ℕ := 2 * n * X.m n

/-- The defect density `δ_n = C_δ ε^{-1} (n^{e-μ} + a^{1/4} (log n)^{C_l})`
(`scanner:density-output`, lines 380–384), with its constants made explicit. -/
noncomputable def delta (W Cδ Cl : ℝ) (n : ℕ) : ℝ :=
  Cδ * (X.eps n)⁻¹ * ((n : ℝ) ^ (X.e - X.mu) + X.a W n ^ (1 / 4 : ℝ) * Real.log n ^ Cl)

end ScannerExponents

/-- Rounds are interleaved with a fill first (lines 106–107), so round `r` is a charge round
exactly when `r` is odd. -/
def IsChargeRound (r : ℕ) : Prop := r % 2 = 1

instance (r : ℕ) : Decidable (IsChargeRound r) := inferInstanceAs (Decidable (_ = _))

/-- The `nm` charge rounds among the `2nm` rounds. -/
noncomputable def ScannerExponents.chargeRounds (X : ScannerExponents) (n : ℕ) :
    Finset (Fin (X.rounds n)) :=
  Finset.univ.filter fun r ↦ IsChargeRound r

/-- One round of the scan at a fixed scale: the old weighted history tree, its conditional
choice trees, the split structure of the labelled terms, and the entropies of moves
(`08-scanner.tex`, lines 145–154 and 416–440; `06-transport.tex`, lines 259–287 and 321–366).
The finite measures `μOld k p h`, `μNew k p h c` stand for `m_s(u) du dμ_{σ_{j,u}}(θ)` at the
old leaf `(h, old)` and the new leaf `(h, c, new)` (`06-transport.tex`, lines 392–420). -/
structure ScanRound (ι Θ : Type) [MeasurableSpace Θ] where
  /-- Old joint histories `h`. -/
  H : Type
  [instFintypeH : Fintype H]
  /-- Conditional choices `c ∈ 𝒞_h`. -/
  Ch : H → Type
  [instFintypeCh : ∀ h, Fintype (Ch h)]
  /-- Old-history weights `w_h`. -/
  w : H → ℝ
  /-- Conditional choice weights `q_{c|h}`. -/
  q : (h : H) → Ch h → ℝ
  /-- Good old histories (Lemma 9.1(4), lines 212–213). -/
  good : H → Prop
  /-- Term `i` splits at the old leaf `(h, old)`. -/
  splitOld : ι → H → Prop
  /-- Term `i` splits at the new leaf `(h, c, new)`. -/
  splitNew : ι → (h : H) → Ch h → Prop
  /-- `η_{i,h}(θ)` at an old leaf (lines 433–437). -/
  etaOld : ι → H → Θ → ℝ
  /-- `η_{i,j}(θ)` at a new leaf (`06-transport.tex`, lines 355–360). -/
  etaNew : ι → (h : H) → Ch h → Θ → ℝ
  /-- The choice-averaged move entropy `∑_{c,g} q_{c|h} η_{h,c,g}(θ)` of
  `transport:entropy-gain` (`06-transport.tex`, lines 407–409). -/
  choiceGain : H → Θ → ℝ
  /-- The leaf measure at an old leaf, for replica count `k` and parameter `p`. -/
  μOld : ℕ → ℝ → H → Measure Θ
  /-- The leaf measure at a new leaf, for replica count `k` and parameter `p`. -/
  μNew : ℕ → ℝ → (h : H) → Ch h → Measure Θ
  /-- `log N(p)²` at replica count `k` (`transport:filtered-vector`). -/
  logNormSq : ℕ → ℝ → ℝ
  /-- The replica mean energy `⟨v(p), \bar{\widetilde H} v(p)⟩` at replica count `k`. -/
  meanEnergy : ℕ → ℝ → ℝ

attribute [instance] ScanRound.instFintypeH ScanRound.instFintypeCh

namespace ScanRound

variable {ι Θ : Type} [MeasurableSpace Θ] [Fintype ι] (S : ScanRound ι Θ)

open Classical in
/-- The entropy cost `𝒬(p)` of the old splits (`scanner:Q-definition`, lines 424–429). -/
noncomputable def chargeDefect (k : ℕ) (p : ℝ) : ℝ :=
  ∑ h, if S.good h then
    S.w h * ∑ i, if S.splitOld i h then ∫ θ, S.etaOld i h θ ∂(S.μOld k p h) else 0
  else 0

open Classical in
/-- The split weight `W_i(p) = ∑_{j ∈ 𝒥_i} π_j`, with terminal weights `(1-p) w_h` and
`p w_h q_{c|h}` (`transport:terminal-weights` and `transport:replica-energy`). -/
noncomputable def splitWeight (p : ℝ) (i : ι) : ℝ :=
  (∑ h, if S.splitOld i h then (1 - p) * S.w h else 0) +
    ∑ h, ∑ c, if S.splitNew i h c then p * S.w h * S.q h c else 0

open Classical in
/-- The leaf sum `∑_{j ∈ 𝒥_i} π_j ∫ η_{i,j}^{1/8}` of `transport:energy` for one term. -/
noncomputable def termEnergy (k : ℕ) (p : ℝ) (i : ι) : ℝ :=
  (∑ h, if S.splitOld i h then
      (1 - p) * S.w h * ∫ θ, S.etaOld i h θ ^ (1 / 8 : ℝ) ∂(S.μOld k p h) else 0) +
    ∑ h, ∑ c, if S.splitNew i h c then
      p * S.w h * S.q h c * ∫ θ, S.etaNew i h c θ ^ (1 / 8 : ℝ) ∂(S.μNew k p h c) else 0

/-- The energy sum `∑_i W_i(p) ∑_{j ∈ 𝒥_i} π_j ∫ η_{i,j}^{1/8}` of `transport:energy`
(`06-transport.tex`, lines 416–420). -/
noncomputable def energySum (k : ℕ) (p : ℝ) : ℝ :=
  ∑ i, S.splitWeight p i * S.termEnergy k p i

/-- The entropy-gain integrand `∑_h w_h ∫ ∑_c q_{c|h} η_{h,c,g}` of `transport:entropy-gain`. -/
noncomputable def choiceGainSum (k : ℕ) (p : ℝ) : ℝ :=
  ∑ h, S.w h * ∫ θ, S.choiceGain h θ ∂(S.μOld k p h)

open Classical in
/-- Total weight of the old histories that are not good. -/
noncomputable def badWeight : ℝ := ∑ h, if S.good h then 0 else S.w h

end ScanRound

/-- Elementary consequences of `scanner:scales` used throughout the proof of Proposition 9.2,
valid for all sufficiently large `n` with one constant `C₁` (lines 42, 52, 469, 480, 519–520). -/
structure ScaleFacts (X : ScannerExponents) (n : ℕ) (C₁ : ℝ) : Prop where
  two_le_n : 2 ≤ n
  one_le_K : 1 ≤ X.K n
  one_le_m : 1 ≤ X.m n
  one_le_D : 1 ≤ X.D n
  L_le_n : X.L n ≤ n
  eps_pos : 0 < X.eps n
  eps_lt_one : X.eps n < 1
  one_le_C₁ : 1 ≤ C₁
  /-- `n^e / m ≤ C₁ n^{e-μ}`, since `m ≍ n^μ` (line 480). -/
  pow_e_div_m_le : (n : ℝ) ^ X.e / X.m n ≤ C₁ * (n : ℝ) ^ (X.e - X.mu)
  /-- `D ≤ C₁ n^e`, since `κ ≤ e` (line 469). -/
  D_le : (X.D n : ℝ) ≤ C₁ * (n : ℝ) ^ X.e
  /-- `n D² / (m K) ≤ C₁ n^ℓ D²` (lines 519–520). -/
  coefficient_le :
    n * (X.D n : ℝ) ^ 2 / (X.m n * X.K n) ≤ C₁ * (n : ℝ) ^ X.ell * (X.D n : ℝ) ^ 2

end TNLean.PEPS.AreaLaw.Scan
