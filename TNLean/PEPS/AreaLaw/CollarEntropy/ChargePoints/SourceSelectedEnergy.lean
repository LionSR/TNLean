/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceRoughSelection
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceRoughBudgetPower
import TNLean.PEPS.AreaLaw.Collar.Scales.ScannerRoundedAdmissibility
import TNLean.PEPS.AreaLaw.Scanner.Statuses.SubsystemDimensionScale
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Physical selected density and energy for arbitrary scanner exponents

One truncated target state and one Schmidt--Bell label sequence serve every
admissible total weight. At the same selected charge and interpolation parameter,
the density and energy estimates have common constants and a common logarithmic
power. These constants precede the finite system and the total weight.

The truncation contribution is retained explicitly as a multiple of `n⁻¹⁰⁰⁰`.
The eighth root of the density remainder contributes a separate nonnegative
energy remainder, which tends to zero with the finite system and weight fixed.
The physical norm and projected-mass conclusions remain available for the
norm-comparison clauses of Proposition 9.2.

**Local fix (output constants):** The common density coefficient is enlarged after the input
entropy coefficient is fixed. It need not vanish when the input coefficient is zero. This
distinguishes the two occurrences of the source coefficient; the version with identical
coefficients is not established here. See `docs/paper-gaps/arealaw2d_scanner_inputs.tex`.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, Proposition 9.2, `scanner:density-output` and
`scanner:energy-output`, lines 349–397 and 492–533, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open ManyBody (abs_log_card_and_selectedSchmidtEntropy_sub_le designatedSupport
  latticeTruncationRadiusConstant latticeTruncationRadiusConstant_pos)

open scoped Matrix.Norms.L2Operator

section SelectedEnergyDelta

open scoped Topology

namespace TNLean.PEPS.AreaLaw.Scan

/-- The eighth root of the density remainder contributes a separate vanishing
energy remainder. Source: Proposition 9.2, `scanner:energy-output`, lines 492–533. -/
theorem selectedEnergy_le_of_density_le_add
    {density δ ρ energy e A p ε tail rem gap : ℝ}
    (hdensity : 0 ≤ density) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hbound : density ≤ δ + ρ) (hgap : 0 < gap)
    (hA : 0 ≤ A) (htail : 0 ≤ tail) (hp : 0 ≤ p) (hpε : p ≤ ε)
    (henergy : energy ≤
      (e + A * ((1 - p) * density ^ (1 / 8 : ℝ) + (1 - p) * tail + p) + rem) / gap) :
    energy ≤ A / gap * (δ ^ (1 / 8 : ℝ) + ε + tail) + e / gap +
      (A * ρ ^ (1 / 8 : ℝ) + rem) / gap := by
  have hroot : density ^ (1 / 8 : ℝ) ≤ δ ^ (1 / 8 : ℝ) + ρ ^ (1 / 8 : ℝ) :=
    (Real.rpow_le_rpow hdensity hbound (by norm_num)).trans
      (Real.rpow_add_le_add_rpow hδ hρ (by norm_num) (by norm_num))
  have hsum : (1 - p) * density ^ (1 / 8 : ℝ) + (1 - p) * tail + p ≤
      δ ^ (1 / 8 : ℝ) + ρ ^ (1 / 8 : ℝ) + tail + ε := by
    nlinarith only [hroot, hpε,
      mul_nonneg hp (Real.rpow_nonneg hdensity (1 / 8 : ℝ)), mul_nonneg hp htail]
  refine henergy.trans ((div_le_div_of_nonneg_right
    (_root_.add_le_add (_root_.add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hsum hA)) le_rfl)
    hgap.le).trans_eq ?_)
  ring

/-- With the physical system and coefficients fixed, the density remainder
produces a vanishing energy remainder. Source: Proposition 9.2, `08-scanner.tex`,
lines 492–533 and 395–397. -/
theorem tendsto_selectedEnergy_remainder
    {ι : Type*} {l : Filter ι} {ρ rem : ι → ℝ}
    (hρ : Filter.Tendsto ρ l (𝓝 0)) (hrem : Filter.Tendsto rem l (𝓝 0))
    (A gap : ℝ) :
    Filter.Tendsto (fun k ↦ (A * |ρ k| ^ (1 / 8 : ℝ) + rem k) / gap) l (𝓝 0) := by
  have habs : Filter.Tendsto (fun k ↦ |ρ k|) l (𝓝 0) := by
    simpa only [abs_zero] using hρ.abs
  have hroot : Filter.Tendsto (fun k ↦ |ρ k| ^ (1 / 8 : ℝ)) l (𝓝 0) :=
    habs.rpow_const_nhds_zero (by norm_num)
  simpa only [mul_zero, add_zero, zero_div] using
    ((hroot.const_mul A).add hrem).div_const gap

end TNLean.PEPS.AreaLaw.Scan

end SelectedEnergyDelta

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open SpectralFilter

private lemma selectedEnergy_monotone_bounds_aux (F : ScannerExponents)
    {C Cl Cd Cld g2 W e : ℝ} {n D : ℕ} (hC : 1 ≤ C) (hCd : 0 < Cd)
    (hg2 : 0 < g2) (hW : 1 ≤ W) (hlogn : 1 ≤ Real.log (n : ℝ))
    (he : e ≤ (n : ℝ) ^ (-1000 : ℝ)) :
    let Cδ := max Cd ((C + 1) / g2)
    let Clδ := max Cld Cl
    let A := C * W ^ 2 * (n : ℝ) ^ F.ell * (D : ℝ) ^ 2 * (Real.log n) ^ Cl
    e / g2 ≤ Cδ * (n : ℝ) ^ (-1000 : ℝ) ∧
    0 ≤ A ∧
    F.delta W Cd Cld n ≤ F.delta W Cδ Clδ n ∧
    A / g2 ≤ Cδ * W ^ 2 * (n : ℝ) ^ F.ell * (D : ℝ) ^ 2 * (Real.log n) ^ Clδ ∧
    0 ≤ F.delta W Cδ Clδ n := by
  intro Cδ Clδ A
  have hinv : 1 / g2 ≤ Cδ :=
    (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ C + 1) hg2.le).trans (le_max_right _ _)
  have hecap : e / g2 ≤ Cδ * (n : ℝ) ^ (-1000 : ℝ) := calc
    e / g2 ≤ (n : ℝ) ^ (-1000 : ℝ) / g2 := div_le_div_of_nonneg_right he hg2.le
    _ = (1 / g2) * (n : ℝ) ^ (-1000 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hinv (by positivity)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hC)
    (sq_nonneg W)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _))
    (Real.rpow_nonneg (zero_le_one.trans hlogn) _)
  have hterm0 :
      0 ≤ (n : ℝ) ^ (F.e - F.mu) + (W / (F.K n : ℝ)) ^ (1 / 4 : ℝ) * (Real.log n) ^ Cld :=
    add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg
      (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hW) (Nat.cast_nonneg _)) _)
      (Real.rpow_nonneg (zero_le_one.trans hlogn) _))
  have hδmono : F.delta W Cd Cld n ≤ F.delta W Cδ Clδ n :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left Cd _)
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (_root_.add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlogn (le_max_left Cld Cl))
        (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hW) (Nat.cast_nonneg _)) _)))
      hterm0 (mul_nonneg (hCd.le.trans (le_max_left _ _))
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have hCgap : C / g2 ≤ Cδ :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hg2.le).trans
      (le_max_right _ _)
  have hAcap : A / g2 ≤ Cδ * W ^ 2 * (n : ℝ) ^ F.ell * (D : ℝ) ^ 2 * (Real.log n) ^ Clδ := calc
    A / g2 = (C / g2) * W ^ 2 * (n : ℝ) ^ F.ell * (D : ℝ) ^ 2 * (Real.log n) ^ Cl := by
      dsimp only [A]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCgap (sq_nonneg W)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (sq_nonneg _)) (Real.rpow_le_rpow_of_exponent_le hlogn (le_max_right Cld Cl))
      (Real.rpow_nonneg (zero_le_one.trans hlogn) _) (mul_nonneg (mul_nonneg (mul_nonneg
        (hCd.le.trans (le_max_left _ _)) (sq_nonneg W)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (sq_nonneg _))
  have hδ0 : 0 ≤ F.delta W Cδ Clδ n := le_trans (mul_nonneg (mul_nonneg hCd.le
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hterm0) hδmono
  exact ⟨hecap, hA, hδmono, hAcap, hδ0⟩

private lemma source_density_point_bound_aux (F : ScannerExponents) {n m K : ℕ} {Cscale : ℝ}
    (hscaleN : ScaleFacts F n Cscale) (hmScale : m = F.m n) (hKScale : K = F.K n)
    {W C₁ Ce qR Ct Clt Cent eent ℓ Brough Q R : ℝ} (hW : 1 ≤ W) (hC₁ : 0 < C₁) (hCe : 0 ≤ Ce)
    (hlq : 0 ≤ qR) (hCt : 1 ≤ Ct)
    (hrough : Brough ≤ (6 * Ce + 13 + 6 * qR) * W * (n : ℝ) ^ (1 + F.e))
    (hG : Cent * ℓ ^ eent ≤ Ct * Real.log (n : ℝ) ^ Clt) (hKpos : 0 < K)
    (hQ : Q ≤ (2 * (C₁ + 1) / (W * ((n * m : ℕ) : ℝ) * (F.eps n - F.eps n / 2))) *
      (Brough + (2 * n * m : ℕ) * (Cent * (W / (K : ℝ)) * K * (W / (K : ℝ)) ^ (1 / 4 : ℝ) *
        ℓ ^ eent) + R)) :
    let coeff := 2 * (C₁ + 1) / (W * ((n * m : ℕ) : ℝ) * (F.eps n / 2))
    Q ≤ F.delta W (4 * (C₁ + 1) * (6 * Ce + 13 + 6 * qR + 2 * Ct) * Cscale) Clt n +
      |coeff * R| := by
  intro coeff
  have hWa : (W / (K : ℝ)) * (K : ℝ) = W := div_mul_cancel₀ W (Nat.cast_ne_zero.mpr hKpos.ne')
  have hrate : Cent * (W / (K : ℝ)) * K * (W / (K : ℝ)) ^ (1 / 4 : ℝ) * ℓ ^ eent =
      (Cent * ℓ ^ eent) * W * (W / (K : ℝ)) ^ (1 / 4 : ℝ) := by
    calc _ = (Cent * ℓ ^ eent) * ((W / (K : ℝ)) * K) * (W / (K : ℝ)) ^ (1 / 4 : ℝ) := by ring
      _ = _ := by rw [hWa]
  have hscalar := F.selectedDensity_budget_le_delta hscaleN (zero_lt_one.trans_le hW) hC₁
    (by positivity : 0 ≤ 6 * Ce + 13 + 6 * qR) (zero_le_one.trans hCt) hrough hG (R := R)
  simp only [ScannerExponents.a, ← hmScale, ← hKScale] at hscalar
  rw [hrate] at hQ
  exact hQ.trans (by
    simpa only [coeff, show F.eps n - F.eps n / 2 = F.eps n / 2 by ring, _root_.mul_assoc] using
      hscalar.trans (_root_.add_le_add le_rfl (le_abs_self (coeff * R))))

open Classical in
/-- One physical truncated target state and one Schmidt--Bell label sequence
simultaneously witness the selected-charge density, energy, and norm bounds for
every admissible weight `W > 0` and every interpolation interval `[p₀, p₁] ⊂ (0, 1)`.
The truncation coefficient `Ctr` is chosen before the local dimension `q`; the
remaining constants may depend on `q`.
Source: `08-scanner.tex`, Proposition 9.2, lines 349--397 and 399--533. -/
theorem exists_sourceTarget_selected_actualCharge_density_energy
    (R : ℕ) {J Δ C_T : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC_T : 0 ≤ C_T) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ (q : ℕ) [NeZero q] (_hq : 1 ≤ q) (C₁ : ℝ) (_hC₁ : 0 < C₁)
        (multiplicity : ℕ) (_hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ),
      ∃ Ctarget ct Cent eent _Cen _een : ℝ, 0 < Ctarget ∧ 0 < ct ∧
      ∀ F : ScannerExponents, ∃ C Cl : ℝ, 1 ≤ C ∧ 0 ≤ Cl ∧ ∃ N : ℕ, 2 ≤ N ∧
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ → S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ∀ Ce η : ℝ,
          (∀ j : ℕ, j ≤ F.L S.n →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
          2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
          ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := F.L S.n; let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q; let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4); let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
          8 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧
          ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧ X ⊆ S.truncationSet L ∧
          ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
            (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
            0 ≤ e ∧ e ≤ ε ∧
            Matrix.traceDistance (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
              (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤ Real.sqrt (2 * ε / g) ∧
            ManyBody.cutLogBudget
              (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))
              (fun _ ↦ q) X ≤ Ctarget * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
            Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w ≤ δtail ∧
            let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w
            let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
            (0 < 1 - δtail ∧ 1 - δtail ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
              ∀ i ∈ E, 0 < (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
                  (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
                  Real.exp (-ManyBody.regionEntropy Ωt X + w)) ∧
            ∃ hd : 0 < E.card, letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
            let d := E.card
            let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
            let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
              compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
            let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
              (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
            let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
              let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
                replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
              (∀ k : ℕ, 0 < k →
                let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
                  globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
                ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
              (∀ᶠ k : ℕ in atTop,
                (2 * (((k + 1) ^ (d ^ 2) : ℕ) : ℝ))⁻¹ ≤
                  ‖WithLp.toLp 2
                    (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
                      (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
                      labelProj (copyPerm (Fin d) k) (ell k)) *ᵥ
                      (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                        (Fin k → Fin d) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) ∧
              Asymptotics.IsLittleO atTop
                (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent) (fun k : ℕ ↦ (k : ℝ)) ∧
              ∀ W : ℝ, 0 < W → let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
              a * ℓ ≤ ct →
              let Brough := 2 * Real.log (d : ℝ) - Real.log z + W *
                (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
              let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
              ∃ (b rem : ℕ → ℝ) (Cb cU cR Ci : ℝ),
                0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧
                (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                Tendsto (roughEndpointRemainder d cR S.K
                  (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 →
                  ∀ᶠ k : ℕ in atTop, ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
                    let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
                    let defect :=
                      ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                        k p - e) / (g / 2)
                    let cap := C * W ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                      (Real.log S.n) ^ Cl * ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                        (1 - p) * (S.n : ℝ) ^ (-P) + p)
                    let normSq := Transport.filteredNormSq
                      ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
                    Q / (S.K * S.n * S.D : ℝ) ≤
                      (2 * (S.C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
                        (Brough + (2 * S.n * S.m : ℕ) * rate +
                          roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                    defect ≤ (e + cap + rem k) / (g / 2) ∧ 0 < normSq ∧
                    -Real.log normSq / (k : ℝ) ≤ Brough + Real.bellOverlapRemainder d cU S.K k := by
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ (C_T + 1)
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  refine ⟨Ctr, hCtr, fun q _ hq C₁ hC₁ multiplicity hmultiplicity P ↦ ?_⟩
  refine ⟨targetBudgetConstant q R Ctr, ct, Cent, eent, Cen, een,
    lt_max_of_lt_left zero_lt_one, hct, fun F ↦ ?_⟩
  have hcoeff := transport_coefficients_log_bound (NeZero.pos q) hCtr.le
    (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
    (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)
  refine ⟨actualChargeEnergyCoefficient q Ctr multiplicity Cen een,
    transportLogExponent een (een + 1 / 8),
    one_le_mul_of_one_le_of_one_le (by norm_num) hcoeff.1, hcoeff.2.1,
    max (F.sourceRoughSelectionThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J)
      C₁ C_T multiplicity P) 2, le_max_right _ _, ?_⟩
  intro Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn
  exact sourceTarget_selected_actualCharge_density_energy_explicit hq R hJ hΔ hC_T hC₁
    multiplicity hmultiplicity P htransport rfl F Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph
    hanchor ((le_max_left _ _).trans hn)

open Classical in
/-- The physical scanner satisfies the source density estimate at its same
selected charge and interpolation parameter for every admissible total weight.
Source: Proposition 9.2, `scanner:entropy-input`, `scanner:density-output`, and
`scanner:selected-density` in `08-scanner.tex`, lines 349–397 and 475–490. -/
theorem exists_sourceTarget_selected_actualCharge_source_density
    (R : ℕ) {J Δ C_T : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC_T : 0 ≤ C_T) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ (q : ℕ) [NeZero q] (_hq : 1 ≤ q) (C₁ : ℝ) (_hC₁ : 0 < C₁)
        (multiplicity : ℕ) (_hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ),
      ∃ Ctarget c Cent eent _Cen _een : ℝ, 0 < Ctarget ∧ 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ F : ScannerExponents, ∃ C Cl : ℝ, 1 ≤ C ∧ 0 ≤ Cl ∧ ∀ Ce : ℝ, 0 ≤ Ce →
        ∃ Cδ Clδ : ℝ, 0 < Cδ ∧ 0 ≤ Clδ ∧ ∃ N : ℕ, 2 ≤ N ∧
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ → S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤ Ce * (S.n : ℝ) ^ (1 + F.e) →
          (∀ j : ℕ, j ≤ F.L S.n →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ F.e + S.n)) →
          2 * S.r₀ ≤ S.D ∧ 1 ≤ S.D ∧ 4 * S.D ≤ S.m ∧ ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := F.L S.n; let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q; let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4); let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ F.e + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
          8 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧
          ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧ X ⊆ S.truncationSet L ∧
          ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
            (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
            0 ≤ e ∧ e ≤ ε ∧
            Matrix.traceDistance (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
              (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤ Real.sqrt (2 * ε / g) ∧
            ManyBody.cutLogBudget
              (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))
              (fun _ ↦ q) X ≤ Ctarget * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
            Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w ≤ δtail ∧
            let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w
            let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
            (0 < 1 - δtail ∧ 1 - δtail ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
              ∀ i ∈ E, 0 < (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
                  (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
                  Real.exp (-ManyBody.regionEntropy Ωt X + w)) ∧
            ∃ hd : 0 < E.card, letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
            let d := E.card
            let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
            let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
              compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
            let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
              (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
            let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
              let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
                replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
              (∀ k : ℕ, 0 < k →
                let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
                  globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
                ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
              (∀ᶠ k : ℕ in atTop,
                (2 * (((k + 1) ^ (d ^ 2) : ℕ) : ℝ))⁻¹ ≤
                  ‖WithLp.toLp 2
                    (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
                      (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
                      labelProj (copyPerm (Fin d) k) (ell k)) *ᵥ
                      (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                        (Fin k → Fin d) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) ∧
              Asymptotics.IsLittleO atTop
                (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent) (fun k : ℕ ↦ (k : ℝ)) ∧
              ∀ W : ℝ, 1 ≤ W → let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
              a * (S.r₀ : ℝ) ^ 2 ≤ c →
              let Brough := 2 * Real.log (d : ℝ) - Real.log z + W *
                (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
              let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
              Brough ≤ (6 * Ce + 13 + 6 * Real.log q) * W * (S.n : ℝ) ^ (1 + F.e) ∧
              ∃ (b rem ρ : ℕ → ℝ) (Cb cU cR Ci : ℝ),
                0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧
                (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                (∀ k, 0 ≤ ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
                Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                Tendsto (roughEndpointRemainder d cR S.K
                  (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                let εp := F.eps S.n; let δ := F.delta W Cδ Clδ S.n
                ∀ᶠ k : ℕ in atTop, ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc (εp / 2) εp,
                  let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
                  let defect := ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                    k p - e) / (g / 2)
                  let cap := C * W ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                    (Real.log S.n) ^ Cl * ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                      (1 - p) * (S.n : ℝ) ^ (-P) + p)
                  let normSq := Transport.filteredNormSq
                    ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
                  Q / (S.K * S.n * S.D : ℝ) ≤ δ + ρ k ∧
                  Q / (S.K * S.n * S.D : ℝ) ≤
                    (2 * (S.C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (εp / 2))) *
                      (Brough + (2 * S.n * S.m : ℕ) * rate +
                        roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                  defect ≤ (e + cap + rem k) / (g / 2) ∧ 0 < normSq ∧
                  -Real.log normSq / (k : ℝ) ≤ Brough + Real.bellOverlapRemainder d cU S.K k := by
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ (C_T + 1)
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  refine ⟨Ctr, hCtr, fun q _ hq C₁ hC₁ multiplicity hmultiplicity P ↦ ?_⟩
  obtain ⟨c, hc, hsmall⟩ := exists_pos_radius_smallness_threshold hq hct
  refine ⟨targetBudgetConstant q R Ctr, min c (1 / 2), Cent, eent, Cen, een,
    lt_max_of_lt_left zero_lt_one, lt_min hc (by norm_num), min_le_right _ _, fun F ↦ ?_⟩
  have hcoeff := transport_coefficients_log_bound (NeZero.pos q) hCtr.le
    (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
    (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)
  refine ⟨actualChargeEnergyCoefficient q Ctr multiplicity Cen een,
    transportLogExponent een (een + 1 / 8),
    one_le_mul_of_one_le_of_one_le (by norm_num) hcoeff.1, hcoeff.2.1, fun Ce hCe ↦ ?_⟩
  have hsource := sourceTarget_selected_actualCharge_density_energy_explicit hq R hJ hΔ hC_T hC₁
    multiplicity hmultiplicity P htransport (rfl : Ctr = _) F
  let Nb := max (F.sourceRoughSelectionThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J)
    C₁ C_T multiplicity P) 2
  obtain ⟨Ct, Clt, hCt, hClt, hcap⟩ :=
    exists_transport_coefficients_log_bound hq hCtr.le Cent eent Cen een
  obtain ⟨Cscale, Ns, hscale⟩ := (eventually_scaleFacts F).imp fun _ hs ↦ eventually_atTop.mp hs
  obtain ⟨Ng, hNg, hgeom⟩ := F.exists_rounded_admissibility hCtr.le
  obtain ⟨Nt, haux⟩ := eventually_atTop.mp ((eventually_one_le_roundedLogRadius hCtr).and
    (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1).and
      (eventually_abs_regionEntropy_sub_le_of_truncation q hq
        (Δ / positiveNormalization 1 (Δ / 2) J) (C_T + 1)
        (div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)))))
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hCscale : 1 ≤ Cscale := (hscale Ns le_rfl).one_le_C₁
  refine ⟨4 * (C₁ + 1) * (6 * Ce + 13 + 6 * Real.log q + 2 * Ct) * Cscale, Clt,
    by positivity, hClt, max Nb (max Ns (max Ng Nt)),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix
  obtain ⟨hrD, hDpos, hDm, hbands, hKL⟩ :
      2 * S.r₀ ≤ S.D ∧ 1 ≤ S.D ∧ 4 * S.D ≤ S.m ∧ 8 ≤ S.K ∧ 8 * S.K * S.m ≤ F.L S.n := by
    simpa only [hr, hmScale, hDScale, hKScale, roundedLogRadius] using hgeom S.n (by omega)
  obtain ⟨hm, hM, hdata⟩ := hsource Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor
    ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    hr hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear Ce F.e hprefix hrD hDpos hDm
  refine ⟨hrD, hDpos, hDm, hm, hM, ?_⟩; intro L X β g ε w δtail Bsh
  obtain ⟨hK, hKLcore, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, hwdata⟩ := hdata
  refine ⟨hK, hKLcore, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, ?_⟩; intro E z
  obtain ⟨hwindow, hd, hpdata⟩ := hwdata
  refine ⟨hwindow, hd, ?_⟩
  have : NeZero E.card := NeZero.of_pos hd
  intro d ΩX ψ Sent dims energy
  have hSt : ManyBody.regionEntropy Ωt X ≤ Ce * (S.n : ℝ) ^ (1 + F.e) + (S.n : ℝ) ^ (-247 : ℝ) := by
    have hcont := (haux S.n (by omega)).2.2 Λ Ω Ωt hΩ htrgs.1 X
      ((Nat.cast_le.mpr (Finset.card_le_card hX)).trans hcard) htrace
    linarith only [le_abs_self (ManyBody.regionEntropy Ωt X - ManyBody.regionEntropy Ω X),
      hcont, htargetEntropy]
  have hlogd : |Real.log (d : ℝ) - ManyBody.regionEntropy Ωt X| ≤ w - Real.log z :=
    (abs_log_card_and_selectedSchmidtEntropy_sub_le Ωt htrgs.1 X E w hwindow.2.2.1
      (fun i hi ↦ (hwindow.2.2.2.2.2 i hi).2)).1
  have hscaleN := hscale S.n (by omega)
  have hDpower : (S.D : ℝ) ≤ 2 * (S.n : ℝ) ^ F.e := by
    have hceil : (S.D : ℝ) < (S.n : ℝ) ^ F.kappa + 1 := by
      simpa only [hDScale, ScannerExponents.D] using
        Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg S.n) F.kappa)
    have h1 : (S.n : ℝ) ^ F.kappa ≤ (S.n : ℝ) ^ F.e :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) F.kappa_le_e
    have h2 : 1 ≤ (S.n : ℝ) ^ F.e := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) F.e_pos.le
    linarith only [hceil, h1, h2]
  obtain ⟨ell, hpre, hmass, hdim, hweights⟩ := hpdata
  refine ⟨ell, hpre, hmass, hdim, ?_⟩; intro W hW a ℓ hasmall Brough rate
  have htr : a * ℓ ≤ ct := hsmall S.r₀
    (by simpa only [hr, roundedLogRadius] using (haux S.n (by omega)).1) a
    (div_nonneg (zero_le_one.trans hW) (Nat.cast_nonneg _)) (hasmall.trans (min_le_left _ _))
  have hrough : Brough ≤ (6 * Ce + 13 + 6 * Real.log q) * W * (S.n : ℝ) ^ (1 + F.e) :=
    roughBudget_le_source_power hscaleN.two_le_n hq F.e_pos.le hCe hW hscaleN.L_le_n hDpos
      hDpower hwindow.2.2.1 hwindow.2.1 hSt hlogd le_rfl
  obtain ⟨b, rem, Cb, cU, cR, Ci, hCb, hcU, hcR, hCi, hb0, hb, hrem0, hrem, hlimU, hlimR,
      hpoints⟩ := hweights W (zero_lt_one.trans_le hW) htr
  have hG : Cent * ℓ ^ eent ≤ Ct * Real.log (S.n : ℝ) ^ Clt :=
    (hcap S.n (haux S.n (by omega)).2.1 ℓ (le_add_of_nonneg_right (by positivity))
      (by dsimp only [ℓ, roundedLogRadius]; rw [hr])).1
  let coeff := 2 * (C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (F.eps S.n / 2))
  let ρ := fun k ↦ |coeff * roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb) k|
  refine ⟨hrough, b, rem, ρ, Cb, cU, cR, Ci, hCb, hcU, hcR, hCi, hb0, hb, hrem0, hrem,
    fun k ↦ abs_nonneg _, by simpa only [ρ, mul_zero, abs_zero] using (hlimR.const_mul coeff).abs,
    hlimU, hlimR, ?_⟩; intro εp δ
  filter_upwards [hpoints (εp / 2) εp (half_pos hscaleN.eps_pos)
    (half_lt_self hscaleN.eps_pos) hscaleN.eps_lt_one] with k hk
  obtain ⟨s, p, hp, hQ, hkeep⟩ := hk
  exact ⟨s, p, hp, source_density_point_bound_aux F hscaleN hmScale hKScale hW hC₁ hCe hlq hCt
    hrough hG (by omega) (by simpa only [hCeq] using hQ),
    by simpa only [show εp - εp / 2 = εp / 2 by ring] using hQ, hkeep⟩

open Classical in
/-- The selected physical charge satisfies the source density and eighth-root
energy estimates with common constants chosen before the finite system and
weight. The original target state, typical set, labels, projected mass, and raw
energy and norm bounds are retained at the same selected interpolation parameter.
The fixed truncation energy and the vanishing replica error remain separate.
The truncation coefficient is chosen before the local dimension; the remaining
constants may depend on that dimension.
Source: Proposition 9.2, `scanner:density-output` and `scanner:energy-output` in
`08-scanner.tex`, lines 349–397 and 492–533. -/
theorem exists_sourceTarget_selected_actualCharge_source_density_energy
    (R : ℕ) {J Δ C_T : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC_T : 0 ≤ C_T) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ (q : ℕ) [NeZero q] (_hq : 1 ≤ q) (C₁ : ℝ) (_hC₁ : 0 < C₁)
        (multiplicity : ℕ) (_hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁),
      ∃ Ctarget c Cent eent _Cen _een : ℝ, 0 < Ctarget ∧ 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ F : ScannerExponents, ∃ C Cl : ℝ, 1 ≤ C ∧ 0 ≤ Cl ∧ ∀ Ce : ℝ, 0 ≤ Ce →
        ∃ Cδ Clδ : ℝ, 0 < Cδ ∧ 0 ≤ Clδ ∧ ∃ N : ℕ, 2 ≤ N ∧
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ → S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤ Ce * (S.n : ℝ) ^ (1 + F.e) →
          (∀ j : ℕ, j ≤ F.L S.n →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ F.e + S.n)) →
          2 * S.r₀ ≤ S.D ∧ 1 ≤ S.D ∧ 4 * S.D ≤ S.m ∧ ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := F.L S.n; let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q; let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4); let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ F.e + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
          8 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧
          ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧ X ⊆ S.truncationSet L ∧
          ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
            (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
            0 ≤ e ∧ e ≤ ε ∧
            Matrix.traceDistance (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
              (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤ Real.sqrt (2 * ε / g) ∧
            ManyBody.cutLogBudget
              (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))
              (fun _ ↦ q) X ≤ Ctarget * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
            Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w ≤ δtail ∧
            let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w
            let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
            (0 < 1 - δtail ∧ 1 - δtail ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
              ∀ i ∈ E, 0 < (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
                  (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
                  Real.exp (-ManyBody.regionEntropy Ωt X + w)) ∧
            ∃ hd : 0 < E.card, letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
            let d := E.card
            let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
            let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
              compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
            let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
              (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
            let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
              let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
                replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
              (∀ k : ℕ, 0 < k →
                let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
                  globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
                ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
              (∀ᶠ k : ℕ in atTop,
                (2 * (((k + 1) ^ (d ^ 2) : ℕ) : ℝ))⁻¹ ≤
                  ‖WithLp.toLp 2
                    (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
                      (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
                      labelProj (copyPerm (Fin d) k) (ell k)) *ᵥ
                      (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                        (Fin k → Fin d) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) ∧
              Asymptotics.IsLittleO atTop
                (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent) (fun k : ℕ ↦ (k : ℝ)) ∧
              ∀ W : ℝ, 1 ≤ W → let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
              a * (S.r₀ : ℝ) ^ 2 ≤ c →
              let Brough := 2 * Real.log (d : ℝ) - Real.log z + W *
                (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
              let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
              Brough ≤ (6 * Ce + 13 + 6 * Real.log q) * W * (S.n : ℝ) ^ (1 + F.e) ∧
              e / (g / 2) ≤ Cδ * (S.n : ℝ) ^ (-1000 : ℝ) ∧
              ∃ (b rem ρ ρE : ℕ → ℝ) (Cb cU cR Ci : ℝ),
                0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧
                (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                (∀ k, 0 ≤ ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
                (∀ k, 0 ≤ ρE k) ∧ Tendsto ρE atTop (𝓝 0) ∧
                Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                Tendsto (roughEndpointRemainder d cR S.K
                  (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                let εp := F.eps S.n; let δ := F.delta W Cδ Clδ S.n
                ∀ᶠ k : ℕ in atTop, ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc (εp / 2) εp,
                  let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
                  let defect := ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                    k p - e) / (g / 2)
                  let cap := C * W ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                    (Real.log S.n) ^ Cl * ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                      (1 - p) * (S.n : ℝ) ^ (-100 : ℝ) + p)
                  let normSq := Transport.filteredNormSq
                    ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
                  Q / (S.K * S.n * S.D : ℝ) ≤ δ + ρ k ∧
                  Q / (S.K * S.n * S.D : ℝ) ≤
                    (2 * (S.C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (εp / 2))) *
                      (Brough + (2 * S.n * S.m : ℕ) * rate +
                        roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                  defect ≤ (e + cap + rem k) / (g / 2) ∧
                  defect ≤ Cδ * W ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                    (Real.log S.n) ^ Clδ * (δ ^ (1 / 8 : ℝ) + εp + (S.n : ℝ) ^ (-100 : ℝ)) +
                    Cδ * (S.n : ℝ) ^ (-1000 : ℝ) + ρE k ∧ 0 < normSq ∧
                  -Real.log normSq / (k : ℝ) ≤ Brough + Real.bellOverlapRemainder d cU S.K k := by
  obtain ⟨Ctr, hCtr, hdensity⟩ :=
    exists_sourceTarget_selected_actualCharge_source_density R hJ hΔ hC_T
  refine ⟨Ctr, hCtr, fun q _ hq C₁ hC₁ multiplicity hmultiplicity ↦ ?_⟩
  obtain ⟨Ctarget, c, Cent, eent, Cen, een, hCtarget, hc, hchalf, hdensity⟩ :=
    hdensity q hq C₁ hC₁ multiplicity hmultiplicity (100 : ℝ)
  refine ⟨Ctarget, c, Cent, eent, Cen, een, hCtarget, hc, hchalf, fun F ↦ ?_⟩
  obtain ⟨C, Cl, hC, hCl, hdata⟩ := hdensity F
  refine ⟨C, Cl, hC, hCl, fun Ce hCe ↦ ?_⟩
  obtain ⟨Cd, Cld, hCd, hCld, Nb, hNb, hsource⟩ := hdata Ce hCe
  have hg2 : 0 < (Δ / positiveNormalization 1 (Δ / 2) J) / 2 :=
    half_pos (div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J))
  obtain ⟨Nl, hlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  refine ⟨max Cd ((C + 1) / ((Δ / positiveNormalization 1 (Δ / 2) J) / 2)), max Cld Cl,
    hCd.trans_le (le_max_left _ _), hCld.trans (le_max_left _ _),
    max Nb Nl, hNb.trans (le_max_left _ _), ?_⟩
  intro Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix
  obtain ⟨hrD, hDpos, hDm, hm, hM, hphysical⟩ := hsource Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan
    hgraph hanchor (le_trans (le_max_left _ _) hn) hr hmScale hDScale hKScale hCeq
    hsize hdepth hrows hmult hclear htargetEntropy hprefix
  refine ⟨hrD, hDpos, hDm, hm, hM, ?_⟩; intro L X β g ε w δtail Bsh
  obtain ⟨hK, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, hwdata⟩ := hphysical
  refine ⟨hK, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, ?_⟩; intro E z
  obtain ⟨hwindow, hd, hpdata⟩ := hwdata
  refine ⟨hwindow, hd, ?_⟩
  have : NeZero E.card := NeZero.of_pos hd
  intro d ΩX ψ Sent dims energy
  obtain ⟨ell, hpre, hmass, hdim, hweights⟩ := hpdata
  refine ⟨ell, hpre, hmass, hdim, ?_⟩; intro W hW a ℓ hasmall Brough rate
  obtain ⟨hrough, b, rem, ρ, Cb, cU, cR, Ci, hCb, hcU, hcR, hCi, hb0, hb,
      hrem0, hrem, hρ0, hρ, hlimU, hlimR, hpoints⟩ := hweights W hW hasmall
  have hlogn : 1 ≤ Real.log (S.n : ℝ) := hlog S.n ((le_max_right _ _).trans hn)
  let A := C * W ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 * (Real.log S.n) ^ Cl
  obtain ⟨hecap, hA, hδmono, hAcap, hδ0⟩ := selectedEnergy_monotone_bounds_aux F (D := S.D)
    (Cld := Cld) hC hCd hg2 hW hlogn (he.trans (min_le_left _ _))
  refine ⟨hrough, hecap, b, rem, ρ, (fun k ↦ (A * |ρ k| ^ (1 / 8 : ℝ) + rem k) / (g / 2)),
    Cb, cU, cR, Ci, hCb, hcU, hcR, hCi, hb0, hb, hrem0, hrem, hρ0, hρ,
    (fun k ↦ div_nonneg (add_nonneg (mul_nonneg hA (Real.rpow_nonneg (abs_nonneg _) _))
      (hrem0 k)) hg2.le), tendsto_selectedEnergy_remainder hρ hrem A (g / 2), hlimU, hlimR, ?_⟩
  intro εp δ
  filter_upwards [hpoints] with k hk
  obtain ⟨s, p, hp, hQ, hQraw, henergy, hnorm, hupper⟩ := hk
  refine ⟨s, p, hp, hQ.trans (_root_.add_le_add hδmono le_rfl), hQraw, henergy, ?_, hnorm, hupper⟩
  have hQ0 : 0 ≤ S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k
      (replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k) p /
        (S.K * S.n * S.D : ℝ) :=
    div_nonneg (S.actualChargeEntropyDefect_nonneg hm hM s.val dims energy
      (div_nonneg (zero_le_one.trans hW) (Nat.cast_nonneg _)) k
      (fun k ↦ replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k) p)
      (by positivity)
  have hp0 : 0 ≤ p :=
    (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg S.n) (-F.nu)) zero_le_two).trans hp.1
  have hselected := selectedEnergy_le_of_density_le_add (A := A) hQ0 hδ0 (abs_nonneg (ρ k))
    (hQ.trans (_root_.add_le_add hδmono (le_abs_self (ρ k)))) hg2 hA
    (Real.rpow_nonneg (Nat.cast_nonneg S.n) (-100 : ℝ)) hp0 hp.2 henergy
  exact hselected.trans (_root_.add_le_add (_root_.add_le_add
    (mul_le_mul_of_nonneg_right hAcap (add_nonneg (add_nonneg (Real.rpow_nonneg hδ0 _)
      (Real.rpow_nonneg (Nat.cast_nonneg S.n) _)) (Real.rpow_nonneg (Nat.cast_nonneg S.n) _)))
    hecap) le_rfl)

end TNLean.PEPS.AreaLaw.Scan.CollarScan
