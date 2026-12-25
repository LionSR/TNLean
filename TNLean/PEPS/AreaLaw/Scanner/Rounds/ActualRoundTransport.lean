/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Rounds.FillTransport
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.ActualEnergyTerms
public import TNLean.PEPS.AreaLaw.Collar.Defs
public import QICLean.ManyBody.Replica.BandMetric.Transport
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.SubsystemDimension
import TNLean.PEPS.AreaLaw.Scanner.Rounds.SupportCompatibility
import TNLean.PEPS.AreaLaw.Scanner.Rounds.TransportDimension

/-!
# Common transport errors for the actual finite sequence of rounds

The round index is `Fin (2 * S.n * S.m)`. Round `j` has the actual recursive history
of length `j.val / 2`, with a deterministic fill at even indices and the actual
padded charge choices at odd indices. Blank slots are retained.

One application of finite-family transport chooses nonnegative common errors before
all round indices, replica counts, supplied vectors, interpolation points and energy
eigenvalues. The same actual band count and labelled augmented truncated Hamiltonian
are used throughout. All geometric and analytic premises are derived from the
existing lemmas. Physical and auxiliary dimensions are fixed before the errors;
this is not a limit over systems whose dimensions grow with the replica count.

Only the energy conclusion assumes a replica-energy eigenvector equation. At zero
replicas the copy mean is zero, so a nonzero supplied eigenvector has eigenvalue zero.
No physical prevector, ground energy identification, comparator, literal sphere measure,
normalized scanner coefficient or complete scanner is constructed.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
Proposition 7.4, `06-transport.tex`, lines 377–434, and the interleaved actual
scanner in `08-scanner.tex`, lines 83–154, at `openai/math@adc7f124`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Set Filter Topology MeasureTheory PermutationRepresentation Entropy

noncomputable section

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph PlaneInteraction ambientDepth
  supDist)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open TensorPower TensorPower.ReplicaTransport

private theorem transportData_property_of_heq
    {V H : Type*} {K : ℕ} {C C' : H → Type}
    [fC : ∀ h, Fintype (C h)] [dC : ∀ h, DecidableEq (C h)]
    [fC' : ∀ h, Fintype (C' h)] [dC' : ∀ h, DecidableEq (C' h)]
    (hC : C = C') {D : TransportData V K H C} {D' : TransportData V K H C'}
    (hD : HEq D D')
    (P : ∀ (C : H → Type) [∀ h, Fintype (C h)] [∀ h, DecidableEq (C h)],
      TransportData V K H C → Prop)
    (hP : P C' D') : P C D := by
  cases hC
  have hf : fC' = fC := Subsingleton.elim _ _
  cases hf
  have hd : dC' = dC := Subsingleton.elim _ _
  cases hd
  exact (eq_of_heq hD).symm ▸ hP

section Family

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
variable (S : CollarScan V I)

/-- Histories count completed fill/charge pairs, as in `08-scanner.tex`, lines 145–154. -/
abbrev actualRoundHistory (j : Fin (2 * S.n * S.m)) : Type :=
  History S.K S.m S.M (j.val / 2)

/-- Even rounds fill deterministically; odd rounds keep every padded charge choice.
The distinction is round parity, independently of the physical side scheduled by a fill. -/
def actualRoundChoice (j : Fin (2 * S.n * S.m)) : S.actualRoundHistory j → Type :=
  if IsChargeRound j.val then fun _ => ChargeChoices S.K S.M else fun _ => Unit

instance (j : Fin (2 * S.n * S.m)) (h : S.actualRoundHistory j) :
    Fintype (S.actualRoundChoice j h) := by
  unfold actualRoundChoice
  split <;> infer_instance

instance (j : Fin (2 * S.n * S.m)) (h : S.actualRoundHistory j) :
    DecidableEq (S.actualRoundChoice j h) := by
  unfold actualRoundChoice
  split <;> infer_instance

/-- The actual finite family, without relabelling or reassociating its history trees. -/
def actualRoundData (hm : 0 < S.m) (hM : 0 < S.M) (j : Fin (2 * S.n * S.m)) :
    TransportData (V ⊕ Bool) S.K (S.actualRoundHistory j) (S.actualRoundChoice j) :=
  if hj : IsChargeRound j.val then
    by simpa only [actualRoundChoice, ite_eq_left hj] using S.actualChargeData hm hM (j.val / 2)
  else
    by simpa only [actualRoundChoice, ite_eq_right hj] using S.actualFillData hm hM (j.val / 2)

/-- Transport a dependent property from the original charge or fill data.
The choice-family equality is eliminated before the data equality; the finite and decidable
instances are unique. This preserves the actual trees through the constructor casts. -/
theorem actualRoundData_induction (hm : 0 < S.m) (hM : 0 < S.M)
    (j : Fin (2 * S.n * S.m))
    (P : ∀ (C : S.actualRoundHistory j → Type)
      [∀ hist, Fintype (C hist)] [∀ hist, DecidableEq (C hist)],
      TransportData (V ⊕ Bool) S.K (S.actualRoundHistory j) C → Prop)
    (hcharge : IsChargeRound j.val →
      P (fun _ => ChargeChoices S.K S.M) (S.actualChargeData hm hM (j.val / 2)))
    (hfill : ¬IsChargeRound j.val →
      P (fun _ => Unit) (S.actualFillData hm hM (j.val / 2))) :
    P (S.actualRoundChoice j) (S.actualRoundData hm hM j) := by
  by_cases hj : IsChargeRound j.val
  · refine transportData_property_of_heq (C := S.actualRoundChoice j)
      (D := S.actualRoundData hm hM j) (C' := fun _ => ChargeChoices S.K S.M)
      (D' := S.actualChargeData hm hM (j.val / 2)) ?_ ?_ P (hcharge hj)
    · simp only [actualRoundChoice, ite_eq_left hj]
    · simp only [actualRoundData, dite_eq_left hj, Eq.mpr, eqRec_heq_iff]
      rfl
  · refine transportData_property_of_heq (C := S.actualRoundChoice j)
      (D := S.actualRoundData hm hM j) (C' := fun _ => Unit)
      (D' := S.actualFillData hm hM (j.val / 2)) ?_ ?_ P (hfill hj)
    · simp only [actualRoundChoice, ite_eq_right hj]
    · simp only [actualRoundData, dite_eq_right hj, Eq.mpr, eqRec_heq_iff]
      rfl

omit [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I] in
/-- Every indexed round is within the physical horizon, including the final charge. -/
theorem actualRoundHistory_length_add_one_le (j : Fin (2 * S.n * S.m)) :
    j.val / 2 + 1 ≤ S.n * S.m := by
  have hj : j.val < 2 * (S.n * S.m) := calc
    j.val < 2 * S.n * S.m := j.isLt
    _ = 2 * (S.n * S.m) := Nat.mul_assoc 2 S.n S.m
  omega

/-- Actual positive history weights, partitions and moves establish admissibility
for both kinds of round. No transport certificate is supplied. -/
theorem actualRoundData_isAdmissible (hm : 0 < S.m) (hM : 0 < S.M)
    (j : Fin (2 * S.n * S.m)) : (S.actualRoundData hm hM j).IsAdmissible := by
  refine S.actualRoundData_induction hm hM j (fun _ _ _ D => D.IsAdmissible) ?_ ?_
  · intro _
    exact S.actualChargeData_isAdmissible hm hM (j.val / 2)
  · intro _
    exact S.actualFillData_isAdmissible hm hM (j.val / 2)

end Family

/-- Every move of an actual fill or charge round acts on a subsystem of logarithmic dimension
at most `transportLogDimBound q r₀`, when interaction supports use the graph metric of the
domain. Source: `08-scanner.tex`, lines 83–154. -/
theorem actualRoundData_logDim_move_le {Λ : Finset (ℤ × ℤ)} {q R : ℕ} [NeZero q]
    [LinearOrder (AdmissibleSupport Λ R)] (aux : Bool → ℕ) [∀ b, NeZero (aux b)]
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (hgraph : S.graph = planeDomainGraph Λ)
    (hm : 0 < S.m) (hM : 0 < S.M) (j : Fin (2 * S.n * S.m)) :
    ∀ hist c g, logDim (augmentedDimensions (V := ↥Λ) q aux)
      ((S.actualRoundData hm hM j).move hist c g).subsystem ≤ transportLogDimBound q S.r₀ := by
  have hq : 1 ≤ q := NeZero.pos q
  refine S.actualRoundData_induction hm hM j
    (fun _ _ _ D => ∀ hist c g, logDim (augmentedDimensions (V := ↥Λ) q aux)
      (D.move hist c g).subsystem ≤ transportLogDimBound q S.r₀) ?_ ?_
  · intro _
    exact S.chargeTransportData_logDim_move_le_planeDomainGraph hgraph
        (historyMeanTree S.K S.m S.M hm hM (j.val / 2))
        (fun _ => chargeChoiceTree S.K S.M hM) _ hq (fun _ => rfl)
  · intro _
    exact S.fillTransportData_logDim_move_le
        (historyMeanTree S.K S.m S.M hm hM (j.val / 2)) _ hq (fun _ => rfl)

/-- A single nonnegative error pair works for every actual fill and charge round, at the
universal transport constants, which depend on none of `q, R, J, Δ`. Source:
`08-scanner.tex`, lines 83–154. -/
theorem actualRounds_transport_planeDomainGraph :
    ∀ {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} {J Δ : ℝ}
      [NeZero q] [LinearOrder (AdmissibleSupport Λ R)]
      (aux : Bool → ℕ) [∀ b, NeZero (aux b)]
      (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
      (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (hT : T.Nonempty),
      S.graph = planeDomainGraph Λ →
      S.depth = (fun x => ambientDepth T hT x.val) →
      (∀ i, S.anchor i ∈ i.val) → 0 < Δ → ‖Ω‖ = 1 →
      ∀ {L : ℕ} (hn : 0 < S.n), S.r₀ ≤ S.D →
      ∀ (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m),
      8 * S.K * S.m ≤ L → ∀ (hC : 0 < S.C₁),
      (∀ d : ℕ, 1 ≤ d → d ≤ L →
        (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
      (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
        ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
      ∀ {a : ℝ}, 0 < a → a * transportLogDimBound q S.r₀ ≤ transportThreshold →
      let hm : 0 < S.m := by omega
      let hM : 0 < S.M := chargeSlotCount_pos hC (Nat.succ_le_iff.mpr hn) hDpos
      let n := augmentedDimensions (V := ↥Λ) q aux
      let D := S.actualRoundData hm hM
      let E := S.actualEnergyTerms h Ω J Δ L aux
      let ℓ := transportLogDimBound q S.r₀
      let Hbar := fun k => copyMean n k
        (augmentOperator q aux (∑ i, S.truncatedEnergyTerm h Ω J Δ L i))
      ∃ (β rem : ℕ → ℝ) (Cβ : ℝ), 0 ≤ Cβ ∧
        (∀ k, 0 ≤ β k) ∧ (∀ k, 0 ≤ rem k) ∧
        (∀ k, β k ≤ Cβ * Real.log (k + 2)) ∧ Tendsto rem atTop (𝓝 0) ∧
        ∀ (j : Fin (2 * S.n * S.m)) (k : ℕ) (pre : Config k (fun v => Fin (n v)) → ℂ),
          pre ∈ symmetricSubspace k (fun v => Fin (n v)) → pre ≠ 0 →
          (∀ p ∈ Ioo (0 : ℝ) 1,
            HasDerivAt
              (fun p' => -Real.log (Transport.filteredNormSq ((D j).rootPath n (a / 2) k p') pre))
              ((D j).exactDerivative n (a / 2) k pre p) p ∧
            (k : ℝ) * a * (D j).entropyGain n (a / 2) k pre p -
                transportEntropyConst * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^
                    transportEntropyExponent - β k ≤
              (D j).exactDerivative n (a / 2) k pre p ∧
            ∀ E₀ : ℝ, Hbar k *ᵥ pre = (E₀ : ℂ) • pre →
              let v := Transport.filteredVector ((D j).rootPath n (a / 2) k p) pre
              (star v ⬝ᵥ (Hbar k *ᵥ v)).re ≤
                2 * E₀ + transportEnergyConst * a ^ 2 * ℓ ^ transportEnergyExponent *
                  (D j).energyError E (a / 2) k pre p + rem k) ∧
          ∀ p₀ p₁ : ℝ, 0 ≤ p₀ → p₀ ≤ p₁ → p₁ ≤ 1 →
            ∫ p in p₀..p₁, ((k : ℝ) * a * (D j).entropyGain n (a / 2) k pre p -
                transportEntropyConst * k * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^
                    transportEntropyExponent - β k) ≤
              Real.log (Transport.filteredNormSq ((D j).rootPath n (a / 2) k p₀) pre) -
                Real.log (Transport.filteredNormSq ((D j).rootPath n (a / 2) k p₁) pre) := by
  classical
  intro Λ T q R J Δ _ _ aux _ h hh hhJ Ω S hT hgraph hdepth hanchor hΔ hΩ
    L hn hr hDpos hD hL hC hrows hclear a ha haℓ
  let hm : 0 < S.m := by omega
  let hM : 0 < S.M := chargeSlotCount_pos hC (Nat.succ_le_iff.mpr hn) hDpos
  let n := augmentedDimensions (V := ↥Λ) q aux
  let D := S.actualRoundData hm hM
  let E := S.actualEnergyTerms h Ω J Δ L aux
  let Hbar := fun k => copyMean n k
    (augmentOperator q aux (∑ i, S.truncatedEnergyTerm h Ω J Δ L i))
  have hq : 1 ≤ q := NeZero.pos q
  have hE := S.actualEnergyTerms_spec h hh hhJ Ω hgraph hanchor hΔ hΩ L aux
  have hcompat : ∀ j, (D j).SupportCompatible E := by
    intro j
    have hs := S.actualRoundHistory_length_add_one_le j
    refine S.actualRoundData_induction hm hM j
      (fun _ _ _ D => D.SupportCompatible E) ?_ ?_
    · intro _
      exact S.chargeTransportData_supportCompatible_planeDomainGraph (hT := hT)
          ⟨hgraph, hdepth, hn, hr, hDpos, hD, hL, hrows⟩
          (historyMeanTree S.K S.m S.M hm hM (j.val / 2))
          (fun _ => chargeChoiceTree S.K S.M hM) hs hclear n E (fun _ => rfl)
    · intro _
      exact S.fillTransportData_supportCompatible_planeDomainGraph (hT := hT)
          ⟨hgraph, hdepth, hn, hr, hDpos, hD, hL, hrows⟩
          (historyMeanTree S.K S.m S.M hm hM (j.val / 2)) hs hclear n E (fun _ => rfl)
  have ht : 0 ≤ a / 2 := (half_pos ha).le
  have hcomm : ∀ j k, (D j).CrossBandCommute n (a / 2) k := by
    intro j k
    refine S.actualRoundData_induction hm hM j
      (fun _ _ _ D => D.CrossBandCommute n (a / 2) k) ?_ ?_
    · intro _
      exact S.chargeTransportData_crossBandCommute
          (historyMeanTree S.K S.m S.M hm hM (j.val / 2))
          (fun _ => chargeChoiceTree S.K S.M hM) n ht k
    · intro _
      exact S.fillTransportData_crossBandCommute
          (historyMeanTree S.K S.m S.M hm hM (j.val / 2)) n ht k
  have hmove := actualRoundData_logDim_move_le (q := q) aux S hgraph hm hM
  have hsplit : ∀ j i, ((D j).splitLeaves E i).Nonempty →
      logDim n (E.support i) ≤ transportLogDimBound q S.r₀ := by
    intro j
    refine S.actualRoundData_induction hm hM j
      (fun _ _ _ D => ∀ i, (D.splitLeaves E i).Nonempty →
        logDim n (E.support i) ≤ transportLogDimBound q S.r₀) ?_ ?_
    · intro _
      exact S.chargeTransportData_logDim_support_le_planeDomainGraph hgraph
          (historyMeanTree S.K S.m S.M hm hM (j.val / 2))
          (fun _ => chargeChoiceTree S.K S.M hM)
          n hq (fun _ => rfl) hL E (fun _ => rfl)
    · intro _
      exact S.fillTransportData_logDim_support_le_planeDomainGraph hgraph
          (historyMeanTree S.K S.m S.M hm hM (j.val / 2))
          n hq (fun _ => rfl) hL E (fun _ => rfl)
  obtain ⟨β, rem, Cβ, hCβ, hβ0, hrem0, hβ, hrem, hresult⟩ := transport_finite_family_explicit n D E
    (S.actualRoundData_isAdmissible hm hM) hE.1 hE.2.1 hE.2.2 hcompat
    ha (one_le_transportLogDimBound hq S.r₀) haℓ hcomm hmove hsplit
  have henergy (k : ℕ) : E.replicaEnergy k = Hbar k :=
    S.replicaEnergy_actualEnergyTerms h Ω Δ L aux k
  refine ⟨β, rem, Cβ, hCβ, hβ0, hrem0, hβ, hrem, ?_⟩
  simpa only [henergy] using hresult

end TNLean.PEPS.AreaLaw.Scan.CollarScan
