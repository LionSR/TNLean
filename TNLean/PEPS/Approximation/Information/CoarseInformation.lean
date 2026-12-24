/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cells.CoarseRectangleTemplates
public import TNLean.PEPS.AreaLaw.AmplificationProof
public import QICLean.ManyBody.Hamiltonian.RectangleInteraction
import TNLean.PEPS.AreaLaw.SquareAreaLawSpecialization

/-!
# Coarse information outside a sublinear collar

Proposition 3.1 of the polynomial-PEPS paper: for fixed `N₀` and `A₀` there are
`β < 1`, `C` and `u₀`, chosen before the scale, the region and the Hamiltonian, such
that `I_Ω(Λ ∩ T : E) ≤ C` whenever `u ≥ u₀`, `T` is the lattice sample of a union of
at most `N₀` rectangles with `diam_∞ T ≤ A₀ u`, and `dist_∞(E, T) > u^β`.

The proof specializes two companion results with the physical cut `A = Λ`, whose
crossing-edge endpoint set `Z_A` is empty. The sublinear collar bound (area-law
Proposition 9.6) supplies the size, cut and information hypotheses of the
amplification proposition (area-law Proposition 10.2), which is proved. This module
checks the remaining parameter conditions: the integer scales `s₀ ≍ u` and `n ≍ u`
satisfy the template inequalities, the collar width obeys `⌊n^(1-ε)⌋ ≤ s₀`, and the
collar plus the doubled amplification radius stays below `u^β` with `β = β₀`. A graph
neighborhood of the collar lies in the ambient enlargement of `T` by the same width,
so every remote set `E` avoids it.

The auxiliary theorem `coarse_mutualInformation_le_of_sublinearCollarBound` retains the
sublinear collar bound as an explicit premise. The physical collar estimate is proved in
`TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.PhysicalCollarInformation`. The theorems of
`CoarseInformationFromGap` discharge this premise for the original Hamiltonian and gap
parameters, including arbitrary common real translations of the coordinates. The reductions here
are used by
`CellConditionalInformationFromGap` for Lemma 3.2 and by `AngularInformationFromGap` for
Proposition 3.4 of the polynomial-PEPS manuscript.

## Main statements

* `coarse_mutualInformation_le_of_sublinearCollarBoundAt`: Proposition 3.1 with the named
  exponent `β₀`, constant `max(C_a, 0)` and threshold `coarseInformationThreshold`, from the
  collar bound and the amplification bound at given constants and thresholds.
* `coarse_mutualInformation_le_of_sublinearCollarBound`: Proposition 3.1 on every
  finite induced domain, for every subset of `Λ ∩ T` in the first argument, assuming
  the sublinear collar bound.
* `coarse_mutualInformation_le_square_of_sublinearCollarBound`: the same on the
  original open square grid, after a common translation of the lattice coordinates.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*,
  September 24, 2026, Proposition 3.1 (`prop:coarse`), `02-information.tex`
  lines 91–108, and its proof, lines 111–145; the companion statements
  `eq:info-repository-collar` and `eq:info-repository-amplification`, lines 28–89.
* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 9.6 (`prop:collar`) and Proposition 10.2 (`prop:amplification`).
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscripts; no upstream Lean proof text is reused.
-/

@[expose] public section

open ManyBody (Config Qudits SquareLatticeVertex)
open scoped Matrix.Norms.L2Operator

open TNLean.PEPS.AreaLaw

open ManyBody (IsGapped groundSpace SquareInteraction PlaneInteraction rectangleEmbedding
  rectangleSiteEquiv rectangleSiteEquiv_val graphNeighborhood planeDomainGraph ambientDilation
  supDist natCast_supDist)

namespace TNLean.PEPS.Approximation

/-- The whole domain has no crossing edges, so its endpoint set `Z_Λ` is empty.
Source: polynomial-PEPS proof of Proposition 3.1, `02-information.tex` lines 115–117. -/
private theorem boundaryEndpoints_univ (Λ : Finset (ℤ × ℤ)) :
    ManyBody.boundaryEndpoints Λ (Finset.univ : Finset ↥Λ) = ∅ := by
  classical
  unfold ManyBody.boundaryEndpoints
  rw [ManyBody.edgeBoundary_univ]
  simp only [Finset.biUnion_empty, Finset.image_empty]

/-- The mutual information of the empty region with any region vanishes. -/
private theorem mutualInformation_empty_left {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (Ω : EuclideanSpace ℂ (V → Fin q)) (hΩ : ‖Ω‖ = 1) (E : Finset V) :
    ManyBody.regionMutualInformation Ω ∅ E = 0 := by
  simp only [ManyBody.regionMutualInformation, Finset.empty_union,
    ManyBody.regionEntropy_empty _ Ω hΩ]
  ring

/-- The scale factor `K = (max(C_tpl, 0) + 1)(N₀ + 1)(max(A₀, 1) + 4)` of Proposition 3.1: the
template scale `n = ⌈c₁(A u + 3)⌉` with `c₁ = (max(C_tpl, 0) + 1)(N₀ + 1)` and `A = max(A₀, 1)`
satisfies `u ≤ n ≤ K u` for `u ≥ 2`. It is fixed by the template constant `C_tpl`, the box
count `N₀` and the diameter ratio `A₀`. Source: polynomial-PEPS proof of Proposition 3.1,
`02-information.tex` lines 110–146. -/
noncomputable def coarseScaleFactor (Ctpl : ℝ) (N₀ : ℕ) (A₀ : ℝ) : ℝ :=
  (max Ctpl 0 + 1) * (N₀ + 1) * (max A₀ 1 + 4)

/-- The scale threshold `u₀` of Proposition 3.1 for the collar threshold `N` and the
amplification constant and threshold `C_a, N_a` (at the input constant `max(C, 1)` and order
`M = 1`): with `K = coarseScaleFactor C_tpl N₀ A₀`, `β = β₀` and `ε = 10⁻⁵`,
`u₀ = max(max(N, N_a, N_r, 2), K^(1/ε))`, where `N_r = collarRadiusThreshold C_a K^(-β)` makes
`⌊n^(1-ε)⌋ + 2r < K^(-β) n^β` for every amplification radius `r ≤ C_a n^((1-ε)/α)`. The term
`K^(1/ε)` makes the collar width `⌊n^(1-ε)⌋` at most the template parameter `s₀`. Source:
polynomial-PEPS proof of Proposition 3.1, `02-information.tex` lines 110–146. -/
noncomputable def coarseInformationThreshold (Ctpl : ℝ) (N₀ : ℕ) (A₀ : ℝ) (N : ℕ) (Ca : ℝ)
    (Na : ℕ) : ℝ :=
  max ((max (max N Na) (max (Exponents.collarRadiusThreshold Ca
      (coarseScaleFactor Ctpl N₀ A₀ ^ (Exponents.beta : ℝ))⁻¹) 2) : ℕ) : ℝ)
    (coarseScaleFactor Ctpl N₀ A₀ ^ (Exponents.amplificationEpsilon : ℝ)⁻¹)

/-- **Proposition 3.1 with named constants.** Fix the Hamiltonian parameters `q, R, J, Δ`
and template constants `D₀, C_tpl`. Assume the sublinear collar bound with constant `C` and
threshold `N`, and the amplification bound at the input constant `max(C, 1)` and order
`M = 1` with constant `C_a` and threshold `N_a`. Fix `N₀` and `A₀`. Then with the exponent
`β = β₀ = 1 - 2·10⁻⁶` (fixed by the amplification exponents), the constant `max(C_a, 0)`
(fixed by the amplification step) and the threshold
`u₀ = coarseInformationThreshold C_tpl N₀ A₀ N C_a N_a` (fixed by the template scales, the
collar threshold and the amplification threshold and radius), for every scale `u ≥ u₀`, every
finite induced domain `Λ`, every Hamiltonian of range `R` and bound `J` with a unit ground
vector `Ω` and full-system gap `Δ`, every union `T` of at most `N₀` lattice boxes with
`diam_∞ T ≤ A₀ u`, every subset `X` of `Λ ∩ T` and every physical set `E` with
`dist_∞(E, T) > u^β`, one has `I_Ω(X : E) ≤ max(C_a, 0)`.

At the filter-locality constants `C₃, c₃` of the positive constraints,
`amplificationBound_of_locality` supplies `C_a = amplificationConstant q R J Δ (max C 1) C₃ c₃ 1`
and `N_a = max (amplificationThreshold q R J Δ (max C 1) C₃ c₃ 1)
(collarRadiusThreshold C_a 1)`; these carry the dependence on `J` and `Δ`.

This is a reduction: the collar and amplification bounds are assumed. Source:
polynomial-PEPS Proposition 3.1 (`prop:coarse`), `02-information.tex` lines 90–108
(statement) and 110–146 (proof). -/
theorem coarse_mutualInformation_le_of_sublinearCollarBoundAt {q R : ℕ}
    {J Δ D₀ Ctpl C Ca : ℝ} {N Na : ℕ}
    (hcol : SublinearCollarBoundAt q R J Δ D₀ Ctpl C N)
    (hamp : AmplificationBoundAt q R J Δ (max C 1) 1 Ca Na) (N₀ : ℕ) (A₀ : ℝ) :
    ∀ u : ℝ, coarseInformationThreshold Ctpl N₀ A₀ N Ca Na ≤ u →
      ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) (E₀ : ℝ)
        (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ T : Finset (ℤ × ℤ), IsBoxUnion N₀ T →
          (∀ x ∈ T, ∀ y ∈ T, ((supDist x y : ℤ) : ℝ) ≤ A₀ * u) →
          ∀ X ⊆ Finset.univ.filter (fun x : ↥Λ ↦ x.val ∈ T),
          ∀ E : Finset ↥Λ,
            (∀ t ∈ T, ∀ y ∈ E,
              u ^ (Exponents.beta : ℝ) < ((supDist t y.val : ℤ) : ℝ)) →
            ManyBody.regionMutualInformation Ω X E ≤ max Ca 0 := by
  classical
  unfold coarseInformationThreshold coarseScaleFactor
  set C₀ : ℝ := max C 1 with hC₀
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε : ℝ := (Exponents.amplificationEpsilon : ℝ) with hε
  set β₀ : ℝ := (Exponents.beta : ℝ) with hβ₀
  have hε0 : 0 < ε := by norm_num [hε, Exponents.amplificationEpsilon]
  have hε1 : ε ≤ 1 := by norm_num [hε, Exponents.amplificationEpsilon]
  have hβ₀0 : 0 ≤ β₀ := by norm_num [hβ₀, Exponents.beta, Exponents.boxError]
  have hβ₀1 : β₀ < 1 := by norm_num [hβ₀, Exponents.beta, Exponents.boxError]
  set A : ℝ := max A₀ 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  set c₁ : ℝ := (max Ctpl 0 + 1) * (N₀ + 1) with hc₁
  have hc₁1 : 1 ≤ c₁ := by
    have h1 : 1 ≤ max Ctpl 0 + 1 := by linarith only [le_max_right Ctpl 0]
    have h2 : (1 : ℝ) ≤ N₀ + 1 := by linarith only [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set K : ℝ := c₁ * (A + 4) with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hc₁1 (by linarith only [hA1])
  have hK0 : 0 < K := by linarith only [hK1]
  set η : ℝ := (K ^ β₀)⁻¹ with hη
  have hηpos : 0 < η := inv_pos.mpr (Real.rpow_pos_of_pos hK0 _)
  set N₃ := Exponents.collarRadiusThreshold Ca η
  have hN₃ : ∀ n : ℕ, N₃ ≤ n → ∀ r : ℕ,
      (r : ℝ) ≤ Ca * (n : ℝ) ^ (Exponents.radiusExponent : ℝ) →
      (⌊(n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ))⌋₊ : ℝ) + 2 * r <
        η * (n : ℝ) ^ (Exponents.beta : ℝ) :=
    fun _ hn r hr ↦ Exponents.collar_radius_lt_of_collarRadiusThreshold_le hηpos hn r hr
  intro u hu Λ h hh hhJ E₀ Ω hΩ hgap hspan T hT hdiam X hX E hE
  have huN : ((max (max N Na) (max N₃ 2) : ℕ) : ℝ) ≤ u := (le_max_left _ _).trans hu
  have huK : K ^ ε⁻¹ ≤ u := (le_max_right _ _).trans hu
  have hu2 : (2 : ℝ) ≤ u := le_trans (by exact_mod_cast (by omega :
    2 ≤ max (max N Na) (max N₃ 2))) huN
  have hu0 : 0 ≤ u := by linarith only [hu2]
  have hnorm : ‖Ω‖ = 1 := hΩ
  -- An empty target forces an empty first system.
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have hX0 : X = ∅ := Finset.subset_empty.mp (hX.trans (by simp only [Finset.univ_eq_attach,
      Finset.notMem_empty, Finset.filter_false, Std.le_refl]))
    subst hX0
    rw [mutualInformation_empty_left q Ω hnorm E]
    exact le_max_right _ _
  -- The integer scales `s₀ ≍ u` and `n ≍ u`.
  set s₀ : ℕ := ⌈A * u⌉₊ + 1 with hs₀
  set n : ℕ := ⌈c₁ * (A * u + 3)⌉₊ with hn
  have hAu : 0 ≤ A * u := by positivity
  have hs₀lo : A * u + 1 ≤ s₀ := by
    rw [hs₀]; push_cast; linarith only [Nat.le_ceil (A * u)]
  have hs₀hi : (s₀ : ℝ) ≤ A * u + 2 := by
    rw [hs₀]; push_cast; linarith only [Nat.ceil_lt_add_one hAu, hAu]
  have hnlo : c₁ * (A * u + 3) ≤ n := Nat.le_ceil _
  have hnhi : (n : ℝ) ≤ K * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ c₁ * (A * u + 3) by positivity)
    rw [← hn] at this
    have : c₁ * (A * u + 3) + 1 ≤ c₁ * (A * u + 4) := by linarith only [hc₁1]
    calc (n : ℝ) ≤ c₁ * (A * u + 4) := by linarith only [this, ‹(n : ℝ) < _›]
      _ ≤ c₁ * ((A + 4) * u) :=
          mul_le_mul_of_nonneg_left (by linarith only [hu2]) (by linarith only [hc₁1])
      _ = K * u := (mul_assoc _ _ _).symm
  have huA : u ≤ A * u := le_mul_of_one_le_left hu0 hA1
  have hnlo' : A * u + 3 ≤ n :=
    (le_mul_of_one_le_left (by linarith only [hAu]) hc₁1).trans hnlo
  have hnu : u ≤ n := by linarith only [huA, hnlo']
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith only [hu2, hnu])
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith only [hu2, hnu])
  have hnN : max (max N Na) (max N₃ 2) ≤ n := by exact_mod_cast huN.trans hnu
  -- The template with point set `T`.
  obtain ⟨Tt, hTt⟩ := hT.exists_template hTne (Ctpl := Ctpl) (n := n) (s₀ := s₀)
    (D := A * u)
    (fun x hx y hy ↦ (hdiam x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0))
    hs₀lo (by linarith only [hnlo']) hn0 (by
      have h1 : max Ctpl 0 * N₀ ≤ c₁ := by
        rw [hc₁]
        linarith only [le_max_right Ctpl 0, (Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
      have h2 : (0 : ℝ) ≤ max Ctpl 0 * N₀ := by positivity
      have h3 : (s₀ + 1 : ℝ) ≤ A * u + 3 := by linarith only [hs₀hi]
      calc max Ctpl 0 * N₀ * (s₀ + 1 : ℝ) ≤ c₁ * (A * u + 3) :=
            mul_le_mul h1 h3 (by positivity) (by linarith only [hc₁1])
        _ ≤ n := hnlo)
  subst hTt
  -- The collar width is at most `s₀`.
  have hpow : (n : ℝ) ^ (1 - ε) ≤ u := by
    have hKε : K ≤ u ^ ε := by
      calc K = (K ^ ε⁻¹) ^ ε := (Real.rpow_inv_rpow hK0.le hε0.ne').symm
        _ ≤ u ^ ε := Real.rpow_le_rpow (by positivity) huK hε0.le
    calc (n : ℝ) ^ (1 - ε) ≤ (K * u) ^ (1 - ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hnhi (by linarith only [hε1])
      _ = K ^ (1 - ε) * u ^ (1 - ε) := Real.mul_rpow hK0.le hu0
      _ ≤ K * u ^ (1 - ε) := by
          gcongr
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hK1 (show 1 - ε ≤ 1 by linarith only [hε0])
      _ ≤ u ^ ε * u ^ (1 - ε) := by gcongr
      _ = u := by
          rw [← Real.rpow_add (by linarith only [hu2]), add_sub_cancel, Real.rpow_one]
  have hℓ : ⌊(n : ℝ) ^ (1 - ε)⌋₊ ≤ s₀ := by
    apply Nat.floor_le_of_le
    linarith only [huA, hs₀lo, hpow]
  -- The collar bound with the cut `A = Λ`.
  have hsep : Tt.IsSeparated D₀ (ManyBody.boundaryEndpoints Λ Finset.univ) := by
    intro x _ z hz
    rw [boundaryEndpoints_univ] at hz
    simp at hz
  obtain ⟨hI, hXcut, hScut, hYcut, hcard⟩ :=
    hcol n s₀ ((le_max_left _ _).trans ((le_max_left _ _).trans hnN)) Λ h hh hhJ E₀ Ω hΩ hgap hspan
      Finset.univ Tt hsep hℓ
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle (x : ℝ) (hx : 0 ≤ x) : C * x ≤ C₀ * x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  -- Amplification.
  obtain ⟨r, hr, hout, -⟩ :=
    hamp n hn2 ((le_max_right _ _).trans ((le_max_left _ _).trans hnN)) Λ h hh hhJ E₀
        Ω hΩ hgap hspan
      Finset.univ Tt.points (hcard.trans (hle _ (by positivity)))
      (hXcut.trans (hle _ hn0')) (hYcut.trans (hle _ hn0')) (hScut.trans (hle _ hn0'))
      (hI.trans (hle _ (by positivity)))
  -- The collar plus the doubled radius stays below `u^β`.
  have hrad : (⌊(n : ℝ) ^ (1 - ε)⌋₊ : ℝ) + 2 * r < u ^ β₀ := by
    have h := hN₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hnN)) r hr
    calc (⌊(n : ℝ) ^ (1 - ε)⌋₊ : ℝ) + 2 * r < η * (n : ℝ) ^ β₀ := h
      _ ≤ η * (K * u) ^ β₀ := by
          gcongr
      _ = u ^ β₀ := by
          rw [Real.mul_rpow hK0.le hu0, ← mul_assoc, hη,
            inv_mul_cancel₀ (Real.rpow_pos_of_pos hK0 _).ne', one_mul]
  -- Every remote set avoids the graph neighborhood of the collar.
  have hdisj : Disjoint E (graphNeighborhood (planeDomainGraph Λ)
      (Finset.univ.filter fun x : ↥Λ ↦ x.val ∈ ambientDilation Tt.points
        ⌊(n : ℝ) ^ (1 - ε)⌋₊) (2 * r)) := by
    rw [Finset.disjoint_left]
    intro y hyE hyN
    obtain ⟨t, ht, hdist⟩ := exists_supDist_le_of_mem_graphNeighborhood
      Tt.nonempty (fun x hx ↦ (Finset.mem_filter.mp hx).2) hyN
    have hdist' : ((supDist t y.val : ℤ) : ℝ) ≤
        (⌊(n : ℝ) ^ (1 - ε)⌋₊ : ℝ) + 2 * r := by
      exact_mod_cast hdist
    linarith only [hE t ht y hyE, hE, hrad, hyE, ht, hdist']
  have hfinal := hout X hX E hdisj
  have hninv : 0 ≤ ((n : ℝ) ^ (1 : ℕ))⁻¹ ∧ ((n : ℝ) ^ (1 : ℕ))⁻¹ ≤ 1 := by
    rw [pow_one]
    exact ⟨inv_nonneg.mpr hn0', inv_le_one_of_one_le₀ (by linarith only [hu2, hnu])⟩
  calc ManyBody.regionMutualInformation Ω X E
      ≤ Ca * ((n : ℝ) ^ (1 : ℕ))⁻¹ := hfinal
    _ ≤ max Ca 0 * ((n : ℝ) ^ (1 : ℕ))⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hninv.1
    _ ≤ max Ca 0 := mul_le_of_le_one_right (le_max_right _ _) hninv.2

/-- The exponent `β₀` of Proposition 3.1 is less than one. -/
theorem beta_lt_one : (Exponents.beta : ℝ) < 1 := by
  norm_num [Exponents.beta, Exponents.boxError]

/-- The amplification constant of area-law Proposition 10.2 at the input constant `max C 1`
and the power `M = 1`, at the named filter-locality constants:
`amplificationConstantExplicit q R J Δ (max C 1) 1`. Source: area-law Proposition 10.2
(`prop:amplification`), `09-amplification.tex`, lines 261–296 and 453–569. -/
noncomputable def collarAmplificationConstant (q R : ℕ) (J Δ C : ℝ) : ℝ :=
  amplificationConstantExplicit q R J Δ (max C 1) 1

/-- The amplification threshold of area-law Proposition 10.2 at the input constant `max C 1`
and the power `M = 1`: the larger of `amplificationThresholdExplicit q R J Δ (max C 1) 1` and
the radius threshold of `collarAmplificationConstant q R J Δ C`. Source: area-law
Proposition 10.2 (`prop:amplification`), `09-amplification.tex`, lines 261–322 and 453–499. -/
noncomputable def collarAmplificationThreshold (q R : ℕ) (J Δ C : ℝ) : ℕ :=
  max (amplificationThresholdExplicit q R J Δ (max C 1) 1)
    (Exponents.collarRadiusThreshold (collarAmplificationConstant q R J Δ C) 1)

/-- The amplification bound of area-law Proposition 10.2 at the input constant `max C 1`
and the power `M = 1` holds with the constant `collarAmplificationConstant q R J Δ C` and the
threshold `collarAmplificationThreshold q R J Δ C`. Source: area-law Proposition 10.2
(`prop:amplification`), `09-amplification.tex`, lines 261–296. -/
theorem amplificationBoundAt_collarAmplification {q R : ℕ} {J Δ : ℝ} (hΔ : 0 < Δ) (C : ℝ) :
    AmplificationBoundAt q R J Δ (max C 1) 1 (collarAmplificationConstant q R J Δ C)
      (collarAmplificationThreshold q R J Δ C) :=
  amplificationBoundAt_explicit (J := J) q R hΔ (lt_of_lt_of_le one_pos (le_max_right _ _)) 1

/-- The constant and threshold of the sublinear collar bound of area-law Proposition 9.6,
together with the amplification constant and threshold of Proposition 10.2 at the collar
constant `max C 1` and the power `M = 1`, which are `collarAmplificationConstant` and
`collarAmplificationThreshold`. Existential corollaries of the named-constant
theorems, which take `SublinearCollarBoundAt` and `AmplificationBoundAt`, obtain both
premises from it. Source: area-law Propositions 9.6 (`08-scanner.tex`, lines 808–827) and
10.2 (`09-amplification.tex`, lines 261–296). -/
theorem exists_sublinearCollarBoundAt_amplificationBoundAt {q R : ℕ} {J Δ D₀ Ctpl : ℝ}
    (hΔ : 0 < Δ) (hcol : SublinearCollarBound q R J Δ D₀ Ctpl) :
    ∃ C : ℝ, ∃ N : ℕ, ∃ Ca : ℝ, ∃ Na : ℕ, SublinearCollarBoundAt q R J Δ D₀ Ctpl C N ∧
      AmplificationBoundAt q R J Δ (max C 1) 1 Ca Na := by
  obtain ⟨C, N, hcol⟩ := hcol
  exact ⟨C, N, _, _, hcol, amplificationBoundAt_collarAmplification hΔ C⟩

/-- **Proposition 3.1 from the sublinear collar bound.** Fix the Hamiltonian parameters
`q, R, J` and a gap `Δ > 0`, and assume the sublinear collar bound of area-law
Proposition 9.6 for some template constants `D₀, Ctpl`. Fix `N₀` and `A₀`. There are
`β < 1`, `C` and `u₀` such that for every scale `u ≥ u₀`, every finite induced domain
`Λ`, every Hamiltonian of range `R` and bound `J` with a unit ground vector `Ω` and
full-system gap `Δ`, every union `T` of at most `N₀` lattice boxes with
`diam_∞ T ≤ A₀ u`, every subset `X` of `Λ ∩ T` and every physical set `E` with
`dist_∞(E, T) > u^β`, one has `I_Ω(X : E) ≤ C`. The constants are chosen before `u`,
the domain, the Hamiltonian, `T`, `X` and `E`.

Every rectangle with arbitrary open or closed sides has a box as lattice sample
(`isBoxUnion_of_ordConnected`), and an empty `T` is allowed. A common translation of
the coordinates gives another domain, so it is covered as well. The constants are those of
`coarse_mutualInformation_le_of_sublinearCollarBoundAt`, at the collar constant and threshold
and at the amplification constant and threshold supplied by `amplificationBound`.

This is a reduction: the sublinear collar bound is assumed, while the amplification
proposition is the proved `amplificationBound`. Source: polynomial-PEPS
Proposition 3.1, `02-information.tex` lines 91–145. -/
theorem coarse_mutualInformation_le_of_sublinearCollarBound {q R : ℕ} {J Δ D₀ Ctpl : ℝ}
    (hΔ : 0 < Δ) (hcol : SublinearCollarBound q R J Δ D₀ Ctpl) (N₀ : ℕ) (A₀ : ℝ) :
    ∃ β : ℝ, β < 1 ∧ ∃ C u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) (E₀ : ℝ)
        (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ T : Finset (ℤ × ℤ), IsBoxUnion N₀ T →
          (∀ x ∈ T, ∀ y ∈ T, ((supDist x y : ℤ) : ℝ) ≤ A₀ * u) →
          ∀ X ⊆ Finset.univ.filter (fun x : ↥Λ ↦ x.val ∈ T),
          ∀ E : Finset ↥Λ,
            (∀ t ∈ T, ∀ y ∈ E, u ^ β < ((supDist t y.val : ℤ) : ℝ)) →
            ManyBody.regionMutualInformation Ω X E ≤ C := by
  obtain ⟨C, N, Ca, Na, hcol, hamp⟩ :=
    exists_sublinearCollarBoundAt_amplificationBoundAt hΔ hcol
  exact ⟨_, beta_lt_one, _, _,
    coarse_mutualInformation_le_of_sublinearCollarBoundAt hcol hamp N₀ A₀⟩

/-- Mutual information is unchanged by relabeling the sites along a bijection, once both
regions are relabeled. Source: polynomial-PEPS `01-preliminaries.tex`, lines 23–31. -/
theorem finiteProductMutualInformation_relabel {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (σ : V ≃ W) (q : ℕ) (Ω : EuclideanSpace ℂ (V → Fin q))
    (X E : Finset V) :
    ManyBody.regionMutualInformation
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (σ.arrowCongr (Equiv.refl (Fin q))) Ω)
        (X.map σ.toEmbedding) (E.map σ.toEmbedding) =
      ManyBody.regionMutualInformation Ω X E := by
  simp only [ManyBody.regionMutualInformation, ← Finset.map_union,
    finiteProductEntropy_relabel]

/-- **Proposition 3.1 on the square grid, from the sublinear collar bound.** Fix `q`,
`J : ℝ` and `Δ > 0`, and assume the sublinear collar bound at range one. Fix `N₀` and
`A₀`. There are `β < 1`, `C` and `u₀` such that for every scale `u ≥ u₀`, every open
square of side `L`, every Hamiltonian of the model with a unit ground vector `Ω` and
full-system gap `Δ`, every translation `c` of the lattice coordinates, every union `T`
of at most `N₀` lattice boxes with `diam_∞ T ≤ A₀ u`, every set `X` of sites whose
translated coordinates lie in `T`, and every set `E` of sites at sup-norm distance
greater than `u^β` from `T`, one has `I_Ω(X : E) ≤ C`.

This is a reduction: the sublinear collar bound is assumed. Source: polynomial-PEPS
Proposition 3.1, `02-information.tex` lines 91–145. -/
theorem coarse_mutualInformation_le_square_of_sublinearCollarBound {q : ℕ}
    {J Δ D₀ Ctpl : ℝ} (hΔ : 0 < Δ)
    (hcol : SublinearCollarBound q 1 J Δ D₀ Ctpl) (N₀ : ℕ) (A₀ : ℝ) :
    ∃ β : ℝ, β < 1 ∧ ∃ C u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      ∀ (L : ℕ) (h : SquareInteraction L q) (_ : h.hamiltonian.IsHermitian)
          (_ : ∀ i, ‖h.term i‖ ≤ J) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ c : ℤ × ℤ, ∀ T : Finset (ℤ × ℤ), IsBoxUnion N₀ T →
          (∀ x ∈ T, ∀ y ∈ T, ((supDist x y : ℤ) : ℝ) ≤ A₀ * u) →
          ∀ X ⊆ Finset.univ.filter
              (fun v : SquareLatticeVertex L L ↦ rectangleEmbedding v + c ∈ T),
          ∀ E : Finset (SquareLatticeVertex L L),
            (∀ t ∈ T, ∀ v ∈ E,
              u ^ β < ((supDist t (rectangleEmbedding v + c) : ℤ) : ℝ)) →
            ManyBody.regionMutualInformation Ω X E ≤ C := by
  classical
  obtain ⟨β, hβ, C, u₀, hmain⟩ :=
    coarse_mutualInformation_le_of_sublinearCollarBound hΔ hcol N₀ A₀
  refine ⟨β, hβ, C, u₀, fun u hu L h hh hhJ E₀ Ω hΩ hgap hspan c T hT hdiam X hX E hE ↦ ?_⟩
  set σ := rectangleSiteEquiv L L
  have hdist (x y : ℤ × ℤ) :
      (supDist (x + -c) y : ℤ) = (supDist x (y + c) : ℤ) := by
    simp only [natCast_supDist, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg]
    congr 2 <;> ring_nf
  have hdist' (x y : ℤ × ℤ) :
      (supDist (x + -c) (y + -c) : ℤ) = (supDist x y : ℤ) := by
    rw [hdist, neg_add_cancel_right]
  obtain ⟨hΩ', hgap', hspan'⟩ := h.isGapped_toPlaneInteraction_hermitianPart hh hΩ hgap hspan
  have h := hmain u hu (ManyBody.rectangularDomain L L)
    (ManyBody.RectangleInteraction.toPlaneInteraction h.hermitianPart)
    h.isHermitian_toPlaneInteraction_hermitianPart_term
    (h.norm_toPlaneInteraction_hermitianPart_term_le hhJ) E₀
    (ManyBody.rectangleAreaLawState Ω) hΩ' hgap' hspan'
    (T.image fun t ↦ t + -c) (hT.translate (-c))
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hdist']
      exact hdiam x hx y hy)
    (X.map σ.toEmbedding)
    (by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      have hv' := (Finset.mem_filter.mp (hX hv)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
        ⟨rectangleEmbedding v + c, hv', ?_⟩⟩
      simp [σ])
    (E.map σ.toEmbedding)
    (by
      simp only [Finset.mem_image, Finset.mem_map]
      rintro _ ⟨t, ht, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [Equiv.toEmbedding_apply, rectangleSiteEquiv_val, hdist]
      exact hE t ht v hv)
  rwa [ManyBody.rectangleAreaLawState, show ManyBody.rectangleConfigurationEquiv L L q =
    σ.arrowCongr (Equiv.refl (Fin q)) from rfl,
    finiteProductMutualInformation_relabel] at h

end TNLean.PEPS.Approximation
