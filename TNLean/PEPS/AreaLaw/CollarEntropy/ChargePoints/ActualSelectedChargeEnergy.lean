/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.ActualChargeEntropySum
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualParameterIntegral
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualRoundTransport
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualScanMeasures

/-!
# Energy at the selected actual charge point

The accepted actual charge selection and uniform finite-family transport
estimate use the same supplied prevector. Selection retains its literal
endpoint log-norm bound; the energy conclusion concerns that selected stage
and that same common interpolation parameter. One vanishing error precedes
all replica counts, selected stages, vectors and parameters.

The excess energy is divided by the source truncated gap `g / 2`.
The surviving ground-energy contribution is `e₀`, since transport bounds
the mean energy by `2 * e₀` plus its error. No zero ground energy, physical
prevector construction, selected density power or final-scale decay is assumed.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 442--533 and 839--865, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

noncomputable section

open Matrix Set Filter Topology MeasureTheory PermutationRepresentation
open TensorPower TensorPower.ReplicaTransport
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph PlaneInteraction ambientDepth
  supDist)

namespace TNLean.PEPS.AreaLaw.Scan

/-- Averaging: if the integrals of finitely many interval-integrable functions over `[α, β]`
sum to at most `|T| (β - α) c`, one of them takes a value at most `c` somewhere on `[α, β]`
(lines 480–490). Strict positivity of the integral of `Q r - c` proves the exact inequality
without continuity or attainment of a minimum. -/
theorem exists_mem_Icc_le_of_sum_integral_le {R : ℕ} (Q : Fin R → ℝ → ℝ) (T : Finset (Fin R))
    (hT : T.Nonempty) {α β c : ℝ} (hαβ : α < β)
    (hint : ∀ r ∈ T, IntervalIntegrable (Q r) volume α β)
    (h : ∑ r ∈ T, ∫ p in α..β, Q r p ≤ T.card * ((β - α) * c)) :
    ∃ r ∈ T, ∃ p ∈ Icc α β, Q r p ≤ c := by
  rw [← nsmul_eq_mul, ← Finset.sum_const] at h
  obtain ⟨r, hr, hle⟩ := Finset.exists_le_of_sum_le hT h
  refine ⟨r, hr, ?_⟩
  by_contra hno
  have hpos : ∀ p ∈ Ioo α β, 0 < Q r p - c := by
    intro p hp
    exact sub_pos.2 (lt_of_not_ge fun hle ↦ hno ⟨p, ⟨hp.1.le, hp.2.le⟩, hle⟩)
  have hposint : 0 < ∫ p in α..β, (Q r p - c) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hint r hr).sub intervalIntegrable_const) hpos hαβ
  rw [intervalIntegral.integral_sub (hint r hr) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hposint
  linarith

namespace CollarScan

/-- Averaging the actual charge defects selects one stage and one common
parameter in the prescribed interval. The interval integrability of the literal
defects is derived, rather than assumed. The positive stage count is necessary
for the finite selection; no symmetry or positive replica count is required.
Source: area-law manuscript, `08-scanner.tex`, lines 480–490. -/
theorem exists_actualCharge_point_of_sum_integral_le
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    (S : CollarScan V I) (hm : 0 < S.m) (hM : 0 < S.M) (hn : 0 < S.n)
    (n : V ⊕ Bool → ℕ) [∀ v, NeZero (n v)]
    (E : EnergyTerms (V ⊕ Bool) n I) {a : ℝ} (ha : 0 ≤ a) (k : ℕ)
    (pre : Config k (fun v ↦ Fin (n v)) → ℂ)
    {p₀ p₁ ρ B : ℝ} (h0 : 0 ≤ p₀) (h01 : p₀ < p₁) (h1 : p₁ ≤ 1)
    (hρ : 0 < ρ)
    (hbound : ρ * (∑ s : Fin (S.n * S.m),
      ∫ p in p₀..p₁, S.actualChargeEntropyDefect hm hM s.val n E (a / 2) k pre p) ≤ B) :
    ∃ s : Fin (S.n * S.m), ∃ p ∈ Icc p₀ p₁,
      S.actualChargeEntropyDefect hm hM s.val n E (a / 2) k pre p ≤
        B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)) := by
  suffices ∃ s ∈ (Finset.univ : Finset (Fin (S.n * S.m))), ∃ p ∈ Icc p₀ p₁,
      S.actualChargeEntropyDefect hm hM s.val n E (a / 2) k pre p ≤
        B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)) by
    simpa only [Finset.mem_univ, true_and] using this
  have hscale : ((S.n * S.m : ℕ) : ℝ) *
      ((p₁ - p₀) * (B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)))) = B / ρ := by
    field_simp [hρ.ne', Nat.cast_ne_zero.mpr (Nat.mul_pos hn hm).ne',
      (sub_pos.mpr h01).ne']
  have hint (s : Fin (S.n * S.m)) : IntervalIntegrable
      (S.actualChargeEntropyDefect hm hM s.val n E (a / 2) k pre) volume p₀ p₁ :=
    (S.intervalIntegrable_actualChargeEntropyDefect hm hM s.val n E
      (div_nonneg ha (by norm_num)) k pre).mono_set
        (by simpa only [Set.uIcc_of_le h01.le, Set.uIcc_of_le zero_le_one] using
          Set.Icc_subset_Icc h0 h1)
  have hsel := exists_mem_Icc_le_of_sum_integral_le
    (fun s : Fin (S.n * S.m) ↦ S.actualChargeEntropyDefect hm hM s.val n E (a / 2) k pre)
    Finset.univ ⟨⟨0, Nat.mul_pos hn hm⟩, Finset.mem_univ _⟩ h01 (fun s _ ↦ hint s)
    (c := B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)))
    (by simpa only [Finset.card_univ, Fintype.card_fin, hscale] using
      (le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using hbound))
  exact hsel

/-- The selection of one actual charge stage and one common parameter at any constants `c₀,
C_ent, e_ent, C_en, e_en` satisfying the finite-family transport bound, such as QICLean's
universal transport constants, which depend on none of `q, R, J, Δ`. Source: `08-scanner.tex`,
lines 442–490. -/
theorem actualCharges_selection_planeDomainGraph_of_finiteFamilyTransportBound
    {c₀ Cent eent Cen een : ℝ} (htransport : FiniteFamilyTransportBound c₀ Cent eent Cen een) :
    ∀ {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} {J Δ : ℝ}
      [NeZero q] [LinearOrder (AdmissibleSupport Λ R)]
      (aux : Bool → ℕ) [∀ b, NeZero (aux b)]
      (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
      (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (hT : T.Nonempty),
      S.graph = planeDomainGraph Λ →
      S.depth = (fun x ↦ ambientDepth T hT x.val) →
      (∀ i, S.anchor i ∈ i.val) → 0 < Δ → ‖Ω‖ = 1 →
      ∀ {L μ : ℕ} (hn : 2 ≤ S.n), 2 * S.r₀ ≤ S.D →
      ∀ (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m),
      8 * S.K * S.m ≤ L → ∀ (hCpos : 0 < S.C₁), 3 * (μ : ℝ) ≤ S.C₁ →
      (∀ d : ℕ, 1 ≤ d → d ≤ L →
        (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
      (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ μ) →
      (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
        ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
      ∀ {a : ℝ}, 0 < a → a * transportLogDimBound q S.r₀ ≤ c₀ →
      let hm : 0 < S.m := by omega
      let hM : 0 < S.M := chargeSlotCount_pos hCpos (Nat.le_trans (by decide) hn) hDpos
      let n := augmentedDimensions (V := ↥Λ) q aux
      let E := S.actualEnergyTerms h Ω J Δ L aux
      let ℓ := transportLogDimBound q S.r₀
      ∃ (β : ℕ → ℝ) (Cβ : ℝ), 0 ≤ Cβ ∧
        (∀ k, 0 ≤ β k) ∧ (∀ k, β k ≤ Cβ * Real.log (k + 2)) ∧
        ∀ (k : ℕ) (pre : Config k (fun v ↦ Fin (n v)) → ℂ),
          0 < k → pre ∈ symmetricSubspace k (fun v ↦ Fin (n v)) → pre ≠ 0 →
          ∀ p₀ p₁ : ℝ, 0 ≤ p₀ → p₀ < p₁ → p₁ ≤ 1 →
            let ρ := (k : ℝ) * a *
              ((1 / (2 * (S.C₁ + 1))) / ((S.n : ℝ) * S.D))
            let B := Real.log (Transport.filteredNormSq
              ((S.actualFillData hm hM 0).rootPath n (a / 2) k 0) pre) -
              Real.log (Transport.filteredNormSq
                ((S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0) pre) +
              (2 * S.n * S.m : ℕ) *
                (Cent * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent + β k)
            ∃ s : Fin (S.n * S.m), ∃ p ∈ Icc p₀ p₁,
              S.actualChargeEntropyDefect hm hM s.val n E (a / 2) k pre p ≤
                B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)) := by
  intro Λ T q R J Δ _ _ aux _ h hh hhJ Ω S hT hgraph hdepth hanchor hΔ hΩ
    L μ hn hr hDpos hD hL hCpos hC hrows hmult hclear a ha haℓ hm hM n E ℓ
  obtain ⟨β, Cβ, hCβ, hβ0, hβ, hsum⟩ :=
    actualCharges_integral_bound_planeDomainGraph_of_finiteFamilyTransportBound htransport
        aux h hh hhJ Ω S
      hT hgraph hdepth hanchor hΔ hΩ hn hr hDpos hD hL hCpos hC
      hrows hmult hclear ha haℓ
  refine ⟨β, Cβ, hCβ, hβ0, hβ, fun k pre hk hpre hne p₀ p₁ h0 h01 h1 ↦ ?_⟩
  exact S.exists_actualCharge_point_of_sum_integral_le hm hM (by omega) n E ha.le k pre
    h0 h01 h1
    (mul_pos (mul_pos (Nat.cast_pos.mpr hk) ha)
      (div_pos (one_div_pos.mpr (mul_pos zero_lt_two (add_pos hCpos zero_lt_one)))
        (mul_pos (Nat.cast_pos.mpr (show 0 < S.n by omega)) (Nat.cast_pos.mpr hDpos))))
    (hsum k pre hpre hne p₀ p₁ h0 h01.le h1)

/-- The established all-charge integral bound selects a literal actual charge
stage and a common parameter on every nondegenerate subinterval of `[0,1]`.
The constants precede the physical data, and one logarithmic error sequence
precedes every replica count, supplied nonzero symmetric vector and interval.
The initial and final filtered norms retain the original roots and vector.
Source: area-law manuscript, `08-scanner.tex`, lines 442–490.
This is the finite averaging consequence; the physical endpoint estimates of
Proposition 9.2 are not asserted here. -/
theorem actualCharges_selection_planeDomainGraph :
    ∃ c₀ Cent eent : ℝ, 0 < c₀ ∧
      ∀ {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} {J Δ : ℝ}
        [NeZero q] [LinearOrder (AdmissibleSupport Λ R)]
        (aux : Bool → ℕ) [∀ b, NeZero (aux b)]
        (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
            (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
        (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (hT : T.Nonempty),
        S.graph = planeDomainGraph Λ →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ i, S.anchor i ∈ i.val) → 0 < Δ → ‖Ω‖ = 1 →
        ∀ {L μ : ℕ} (hn : 2 ≤ S.n), 2 * S.r₀ ≤ S.D →
        ∀ (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m),
        8 * S.K * S.m ≤ L → ∀ (hCpos : 0 < S.C₁), 3 * (μ : ℝ) ≤ S.C₁ →
        (∀ d : ℕ, 1 ≤ d → d ≤ L →
          (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
        (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ μ) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        ∀ {a : ℝ}, 0 < a → a * transportLogDimBound q S.r₀ ≤ c₀ →
        let hm : 0 < S.m := by omega
        let hM : 0 < S.M := chargeSlotCount_pos hCpos (Nat.le_trans (by decide) hn) hDpos
        let n := augmentedDimensions (V := ↥Λ) q aux
        let E := S.actualEnergyTerms h Ω J Δ L aux
        let ℓ := transportLogDimBound q S.r₀
        ∃ (β : ℕ → ℝ) (Cβ : ℝ), 0 ≤ Cβ ∧
          (∀ k, 0 ≤ β k) ∧ (∀ k, β k ≤ Cβ * Real.log (k + 2)) ∧
          ∀ (k : ℕ) (pre : Config k (fun v ↦ Fin (n v)) → ℂ),
            0 < k → pre ∈ symmetricSubspace k (fun v ↦ Fin (n v)) → pre ≠ 0 →
            ∀ p₀ p₁ : ℝ, 0 ≤ p₀ → p₀ < p₁ → p₁ ≤ 1 →
              let ρ := (k : ℝ) * a *
                ((1 / (2 * (S.C₁ + 1))) / ((S.n : ℝ) * S.D))
              let B := Real.log (Transport.filteredNormSq
                ((S.actualFillData hm hM 0).rootPath n (a / 2) k 0) pre) -
                Real.log (Transport.filteredNormSq
                  ((S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0) pre) +
                (2 * S.n * S.m : ℕ) *
                  (Cent * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent + β k)
              ∃ s : Fin (S.n * S.m), ∃ p ∈ Icc p₀ p₁,
                S.actualChargeEntropyDefect hm hM s.val n E (a / 2) k pre p ≤
                  B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)) := by
  obtain ⟨c₀, Cent, eent, Cen, een, hc₀, htransport⟩ := exists_finiteFamilyTransportBound
  exact ⟨c₀, Cent, eent, hc₀,
    actualCharges_selection_planeDomainGraph_of_finiteFamilyTransportBound htransport⟩

open SpectralFilter

open Classical in
/-- Selection of one literal charge with its actual energy bound, at any constants `c₀, C_ent,
e_ent, C_en, e_en` satisfying the finite-family transport bound. The smallness threshold is the
transport constant `c₀` itself: the selection and the round transport use the same constants,
such as QICLean's universal ones, which depend on none of `q, R, J, Δ`. Source: `08-scanner.tex`,
lines 480--533. -/
theorem actualCharges_selection_energy_planeDomainGraph_of_finiteFamilyTransportBound
    {c₀ Cent eent Cen een : ℝ} (htransport : FiniteFamilyTransportBound c₀ Cent eent Cen een) :
    ∀ {Λ T : Finset (ℤ × ℤ)} {q d R : ℕ} {J Δ : ℝ}
      [NeZero q] [NeZero d] [LinearOrder (AdmissibleSupport Λ R)]
      (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
      (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (hT : T.Nonempty),
      S.graph = planeDomainGraph Λ →
      S.depth = (fun x ↦ ambientDepth T hT x.val) →
      (∀ i, S.anchor i ∈ i.val) → 0 < Δ → ‖Ω‖ = 1 →
      ∀ {L multiplicity : ℕ} (hn : 2 ≤ S.n), 2 * S.r₀ ≤ S.D →
      ∀ (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m),
      8 * S.K * S.m ≤ L → ∀ (hCpos : 0 < S.C₁),
      3 * (multiplicity : ℝ) ≤ S.C₁ →
      (∀ r : ℕ, 1 ≤ r → r ≤ L →
        (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
      (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
      (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
        ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
      ∀ {a : ℝ}, 0 < a → a * transportLogDimBound q S.r₀ ≤ c₀ →
      let hm : 0 < S.m := by omega
      let hM : 0 < S.M := chargeSlotCount_pos hCpos (Nat.le_trans (by decide) hn) hDpos
      let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
      let E := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
      let ℓ := transportLogDimBound q S.r₀
      let g := Δ / positiveNormalization 1 (Δ / 2) J
      let Hbar := fun k ↦ copyMean dims k
        (augmentOperator q (fun _ ↦ d) (∑ i, S.truncatedEnergyTerm h Ω J Δ L i))
      ∃ (β rem : ℕ → ℝ) (Cβ : ℝ), 0 ≤ Cβ ∧
        (∀ k, 0 ≤ β k) ∧ (∀ k, β k ≤ Cβ * Real.log (k + 2)) ∧
        (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
        ∀ (pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ)
          (k : ℕ), 0 < k →
          pre k ∈ symmetricSubspace k (fun v ↦ Fin (dims v)) → pre k ≠ 0 →
          ∀ e₀ : ℝ, Hbar k *ᵥ pre k = (e₀ : ℂ) • pre k →
          ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 →
            let ρ := (k : ℝ) * a *
              ((1 / (2 * (S.C₁ + 1))) / ((S.n : ℝ) * S.D))
            let B := Real.log (Transport.filteredNormSq
              ((S.actualFillData hm hM 0).rootPath dims (a / 2) k 0) (pre k)) -
              Real.log (Transport.filteredNormSq
                ((S.actualFillData hm hM (S.n * S.m)).rootPath dims (a / 2) k 0)
                  (pre k)) +
              (2 * S.n * S.m : ℕ) *
                (Cent * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent + β k)
            ∃ s : Fin (S.n * S.m), ∃ p ∈ Icc p₀ p₁,
              S.actualChargeEntropyDefect hm hM s.val dims E (a / 2) k (pre k) p ≤
                B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)) ∧
              ((S.actualChargeScanRound hm hM s.val dims E a pre).meanEnergy k p - e₀) /
                  (g / 2) ≤
                (e₀ + Cen * a ^ 2 * ℓ ^ een *
                  (S.actualChargeData hm hM s.val).energyError E (a / 2) k (pre k) p +
                  rem k) / (g / 2) := by
  classical
  intro Λ T q d R J Δ _ _ _ h hh hhJ Ω S hT hgraph hdepth hanchor hΔ hΩ
    L multiplicity hn hr hDpos hD hL hCpos hC hrows hmult hclear a ha hasmall
    hm hM dims E ℓ g Hbar
  obtain ⟨β, Cβ, hCβ, hβ0, hβ, hselected⟩ :=
    actualCharges_selection_planeDomainGraph_of_finiteFamilyTransportBound htransport
        (fun _ ↦ d) h hh hhJ
      Ω S hT hgraph hdepth hanchor hΔ hΩ hn hr hDpos hD hL hCpos hC hrows hmult hclear ha hasmall
  obtain ⟨_, rem, _, _, _, hrem0, _, hrem, hround⟩ :=
    actualRounds_transport_planeDomainGraph_of_finiteFamilyTransportBound htransport
        (fun _ ↦ d) h hh hhJ Ω
      S hT hgraph hdepth hanchor hΔ hΩ (show 0 < S.n by omega) (show S.r₀ ≤ S.D by omega) hDpos
      hD hL hCpos hrows hclear ha hasmall
  refine ⟨β, rem, Cβ, hCβ, hβ0, hβ, hrem0, hrem, ?_⟩
  intro pre k hk hsym hpre e₀ heigen p₀ p₁ hp₀ hp₀₁ hp₁ ρ B
  obtain ⟨s, p, hp, hQ⟩ := hselected k (pre k) hk hsym hpre
    p₀ p₁ hp₀.le hp₀₁ hp₁.le
  have hpInterior : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨hp₀.trans_le hp.1, hp.2.trans_lt hp₁⟩
  let j : Fin (2 * S.n * S.m) := ⟨2 * s.val + 1, by
    rw [Nat.mul_assoc]
    have := s.isLt
    omega⟩
  have hj : IsChargeRound j.val := by
    dsimp only [j, IsChargeRound]
    omega
  have hjhalf : j.val / 2 = s.val := by dsimp only [j]; omega
  have hbridge :
      (S.actualRoundData hm hM j).rootPath dims (a / 2) k p =
        (S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p ∧
      (S.actualRoundData hm hM j).energyError E (a / 2) k (pre k) p =
        (S.actualChargeData hm hM s.val).energyError E (a / 2) k (pre k) p := by
    refine S.actualRoundData_induction hm hM j
      (fun _ _ _ D ↦
        D.rootPath dims (a / 2) k p =
          (S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p ∧
        D.energyError E (a / 2) k (pre k) p =
          (S.actualChargeData hm hM s.val).energyError E (a / 2) k (pre k) p) ?_ ?_
    · intro _
      exact ⟨congrArg (fun t : ℕ ↦
        (S.actualChargeData hm hM t).rootPath dims (a / 2) k p) hjhalf,
        congrArg (fun t : ℕ ↦
          (S.actualChargeData hm hM t).energyError E (a / 2) k (pre k) p) hjhalf⟩
    · intro hnot
      exact (hnot hj).elim
  have henergy := ((hround j k (pre k) hsym hpre).1 p hpInterior).2.2 e₀ heigen
  have hmean : (S.actualChargeScanRound hm hM s.val dims E a pre).meanEnergy k p ≤
      2 * e₀ + Cen * a ^ 2 * ℓ ^ een *
        (S.actualChargeData hm hM s.val).energyError E (a / 2) k (pre k) p + rem k := by
    rw [hbridge.1, hbridge.2] at henergy
    rw [S.actualChargeScanRound_meanEnergy]
    exact henergy
  have hg : 0 < g := div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  refine ⟨s, p, hp, hQ, ?_⟩
  apply div_le_div_of_nonneg_right _ (half_pos hg).le
  linarith

open Classical in
/-- Select one literal charge and retain its actual energy bound. The input
eigenvalue equation is for the actual augmented truncated replica Hamiltonian.
For the physical application it is the equation of the already selected
Schmidt--Bell prevector of the same target-window ground vector.

The source gap normalization is explicit. This theorem does not construct
the physical gap or replace the endpoint log norms by comparator budgets.
Source: `08-scanner.tex`, lines 480--533. -/
theorem actualCharges_selection_energy_planeDomainGraph :
    ∃ c₀ Cent eent Cen een : ℝ, 0 < c₀ ∧
      ∀ {Λ T : Finset (ℤ × ℤ)} {q d R : ℕ} {J Δ : ℝ}
        [NeZero q] [NeZero d] [LinearOrder (AdmissibleSupport Λ R)]
        (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
            (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
        (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (hT : T.Nonempty),
        S.graph = planeDomainGraph Λ →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ i, S.anchor i ∈ i.val) → 0 < Δ → ‖Ω‖ = 1 →
        ∀ {L multiplicity : ℕ} (hn : 2 ≤ S.n), 2 * S.r₀ ≤ S.D →
        ∀ (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m),
        8 * S.K * S.m ≤ L → ∀ (hCpos : 0 < S.C₁),
        3 * (multiplicity : ℝ) ≤ S.C₁ →
        (∀ r : ℕ, 1 ≤ r → r ≤ L →
          (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
        (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        ∀ {a : ℝ}, 0 < a → a * transportLogDimBound q S.r₀ ≤ c₀ →
        let hm : 0 < S.m := by omega
        let hM : 0 < S.M := chargeSlotCount_pos hCpos (Nat.le_trans (by decide) hn) hDpos
        let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
        let E := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
        let ℓ := transportLogDimBound q S.r₀
        let g := Δ / positiveNormalization 1 (Δ / 2) J
        let Hbar := fun k ↦ copyMean dims k
          (augmentOperator q (fun _ ↦ d) (∑ i, S.truncatedEnergyTerm h Ω J Δ L i))
        ∃ (β rem : ℕ → ℝ) (Cβ : ℝ), 0 ≤ Cβ ∧
          (∀ k, 0 ≤ β k) ∧ (∀ k, β k ≤ Cβ * Real.log (k + 2)) ∧
          (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
          ∀ (pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ)
            (k : ℕ), 0 < k →
            pre k ∈ symmetricSubspace k (fun v ↦ Fin (dims v)) → pre k ≠ 0 →
            ∀ e₀ : ℝ, Hbar k *ᵥ pre k = (e₀ : ℂ) • pre k →
            ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 →
              let ρ := (k : ℝ) * a *
                ((1 / (2 * (S.C₁ + 1))) / ((S.n : ℝ) * S.D))
              let B := Real.log (Transport.filteredNormSq
                ((S.actualFillData hm hM 0).rootPath dims (a / 2) k 0) (pre k)) -
                Real.log (Transport.filteredNormSq
                  ((S.actualFillData hm hM (S.n * S.m)).rootPath dims (a / 2) k 0)
                    (pre k)) +
                (2 * S.n * S.m : ℕ) *
                  (Cent * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent + β k)
              ∃ s : Fin (S.n * S.m), ∃ p ∈ Icc p₀ p₁,
                S.actualChargeEntropyDefect hm hM s.val dims E (a / 2) k (pre k) p ≤
                  B / (ρ * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀)) ∧
                ((S.actualChargeScanRound hm hM s.val dims E a pre).meanEnergy k p - e₀) /
                    (g / 2) ≤
                  (e₀ + Cen * a ^ 2 * ℓ ^ een *
                    (S.actualChargeData hm hM s.val).energyError E (a / 2) k (pre k) p +
                    rem k) / (g / 2) := by
  obtain ⟨c₀, Cent, eent, Cen, een, hc₀, htransport⟩ := exists_finiteFamilyTransportBound
  exact ⟨c₀, Cent, eent, Cen, een, hc₀,
    actualCharges_selection_energy_planeDomainGraph_of_finiteFamilyTransportBound htransport⟩

end CollarScan

end TNLean.PEPS.AreaLaw.Scan
