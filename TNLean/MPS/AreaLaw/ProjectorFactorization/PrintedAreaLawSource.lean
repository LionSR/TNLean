/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.LemmaOneConstant
public import QICLean.Analysis.Norm.MatrixL2Contraction
public import TNLean.MPS.AreaLaw.ProjectorFactorization.LiebRobinson
public import TNLean.MPS.AreaLaw.ProjectorFactorization.EntropyBound
import TNLean.MPS.AreaLaw.ProjectorFactorization.MirroredCorrelation
import QICLean.Channel.Schmidt.Decomposition
import QICLean.Analysis.Norm.MatrixOperatorSpace
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.Norm.ContractionChain
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.RootChannel
import QICLean.ManyBody.Entropy.Filter.Stationarity

/-!
# Hastings' source parameters and correlations

The velocity `v = 2 chainLRVelocity R J`, cone length `8ρ` and gap `Δ`
give `ξ = max(2v/Δ,8ρ)`. The source factorization and entropy theorems
use this same length. Even strictly positive factors are available at
the endpoint for every strictly larger prefactor.

A separate adjoint estimate allows correlations of Schmidt-diagonal
observables to decay at the full factorization rate. The estimate
under only the original assumptions of Lemma 3 is also given.

Hastings, arXiv:0705.2024v4, lines 96–144, 246–267, 627–692 and 912–943.
See `docs/paper-gaps/hastings07_lemma1_decay_length.tex` and
`docs/paper-gaps/hastings07_lemma1_positivity_rate.tex`.
-/

@[expose] public section

section PrintedAreaLawSource

open ManyBody (interval ChainInteraction)

open scoped ComplexOrder Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw

/-- The cone parameters used for both the area law and factorization.
Hastings, arXiv:0705.2024v4, eq. `lrb`, lines 96–112. -/
theorem _root_.ManyBody.ChainInteraction.norm_heisenberg_commutator_le_hastings_source
    {L q R : ℕ} {J : ℝ} (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J)
    (X Y : Finset (Fin L)) {A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A X)
    (hB : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B Y)
    (d : ℕ) (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ Nat.dist x.val y.val)
    (t : ℝ) (ht : |t| ≤ d / (2 * chainLRVelocity R J)) :
    ‖ManyBody.heisenbergEvolution h.hamiltonian t A * B -
        B * ManyBody.heisenbergEvolution h.hamiltonian t A‖ ≤
      3 * ManyBody.intervalCount X * ‖A‖ * ‖B‖ *
        Real.exp (-(d / (8 * ManyBody.rangeStep R))) := by
  exact h.norm_heisenberg_commutator_le_hastings hh hb
    (by linarith only [chainLRVelocity_nonneg R J])
    (by linarith only [rangeStep_pos R]) X Y hA hB d hd t ht

/-- The main theorem with a termwise norm bound and the source
expression `max(2v/Δ,ξ_C)`. Hastings, arXiv:0705.2024v4, lines 124–144. -/
theorem Hastings.regionEntropy_prefix_le_source {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ J) (hJ : 0 ≤ J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (i : ℕ) :
    let s := max (2 * (2 * chainLRVelocity R J) / ΔE) (8 * ManyBody.rangeStep R)
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤
      printedEntropyBound (6 * s) q := by
  rw [← lemmaOneLength_eq_sourceLength R J hΔ]
  exact regionEntropy_prefix_le_printed h hh (h.hasRangeBudget_of_norm_le hhJ hJ)
    hΔ hΩ hgap hspan i

section StrictPositiveFactorization

open Matrix
open scoped MatrixOrder

private theorem exists_posDef_supported_approximation {L q : ℕ}
    {X : Finset (Fin L)} {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : A.PosSemidef) (hA1 : ‖A‖ ≤ 1) (hAX : ManyBody.IsSupportedOn A X)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      B.PosDef ∧ ‖B‖ ≤ 1 ∧ ManyBody.IsSupportedOn B X ∧ ‖B - A‖ ≤ 2 * t := by
  let I : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := 1
  let B := (1 - t) • A + t • I
  have hI : I.PosDef := PosDef.one
  have hI1 : ‖I‖ ≤ 1 := (IsStarProjection.one _).norm_le
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hB : B.PosDef := by
    dsimp only [B]
    rw [add_comm]
    exact (hI.smul ht).add_posSemidef (hA.smul ht0)
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · calc
      ‖B‖ ≤ ‖(1 - t) • A‖ + ‖t • I‖ := norm_add_le _ _
      _ = (1 - t) * ‖A‖ + t * ‖I‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht.le]
      _ ≤ (1 - t) * 1 + t * 1 := by gcongr
      _ = 1 := by ring
  · change B ∈ ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) X
    dsimp only [B, I]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact add_mem (Subalgebra.smul_mem _ hAX _) (Subalgebra.smul_mem _ (one_mem _) _)
  · have hB : B - A = t • (I - A) := by
      dsimp only [B]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hB, norm_smul, Real.norm_of_nonneg ht.le, mul_comm 2 t]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hI1, hA1])) ht.le

/-- **Hastings' Lemma 1 with strictly positive factors.** An arbitrarily
small extra prefactor `η > 0` suffices. All three operators have the
prescribed supports. Hastings, arXiv:0705.2024v4, lines 246–267. -/
theorem exists_projectorFactorization_posDef_source {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    {η : ℝ} (hη : 0 < η) (c l : ℕ) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        OB.PosDef ∧ OL.PosDef ∧ OR.PosDef ∧ ‖OB‖ ≤ 1 ∧ ‖OL‖ ≤ 1 ∧ ‖OR‖ ≤ 1 ∧
        ManyBody.IsSupportedOn OB (interval L (c - l) (c + l)) ∧
        ManyBody.IsSupportedOn OL (interval L 0 c) ∧
        ManyBody.IsSupportedOn OR (interval L 0 c)ᶜ ∧
        ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
          (3 * lemmaOneConst R J ΔE + η) * Real.exp (-(l / (6 * lemmaOneLength R J ΔE))) := by
  obtain ⟨OB, OL, OR, hB, hL, hR, -, hB1, hBs, hLs, hRs, herr⟩ :=
    exists_projectorFactorization_posSemidef_endpoint h hh hb hΔ hΩ hgap hspan c l
  let e := Real.exp (-((l : ℝ) / (6 * lemmaOneLength R J ΔE)))
  let t := min 1 (η * e / 6)
  have ht : 0 < t := by unfold t e; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  obtain ⟨B, hBpos, hBn, hBs', hBerr⟩ := exists_posDef_supported_approximation hB hB1 hBs ht ht1
  obtain ⟨A, hApos, hAn, hAs, hAerr⟩ :=
    exists_posDef_supported_approximation (nonneg_iff_posSemidef.mp hL.nonneg) hL.norm_le hLs ht ht1
  obtain ⟨D, hDpos, hDn, hDs, hDerr⟩ :=
    exists_posDef_supported_approximation (nonneg_iff_posSemidef.mp hR.nonneg) hR.norm_le hRs ht ht1
  refine ⟨B, A, D, hBpos, hApos, hDpos, hBn, hAn, hDn, hBs', hAs, hDs, ?_⟩
  have hBA := (norm_mul_sub_mul_le A OL B OB hBn hL.norm_le).trans (add_le_add hAerr hBerr)
  have hBAn : ‖B * A‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul B A).trans
      ((mul_le_mul_of_nonneg_right hBn (norm_nonneg A)).trans (by simpa using hAn))
  have hBAD := (norm_mul_sub_mul_le D OR (B * A) (OB * OL) hBAn hR.norm_le).trans
    (add_le_add hDerr hBA)
  calc
    _ ≤ ‖B * A * D - OB * OL * OR‖ +
        ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * t + (2 * t + 2 * t) + 3 * lemmaOneConst R J ΔE * e := add_le_add hBAD herr
    _ ≤ (3 * lemmaOneConst R J ΔE + η) * e := by
      linarith only [show t ≤ η * e / 6 from min_le_right _ _]

end StrictPositiveFactorization

end TNLean.MPS.AreaLaw

end PrintedAreaLawSource

section SchmidtDiagonalChain

open ManyBody (interval)

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace TNLean.MPS.AreaLaw.Hastings

open TNLean.MPS.AreaLaw

variable {L q : ℕ}

local notation "T" => toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)

/-- A Schmidt-diagonal contraction has a mirror on the right with the
same action on the vector. The mirror commutes with every fixed
left-supported operator. Hastings, arXiv:0705.2024v4, lines 641–672. -/
theorem exists_schmidt_mirror {j : ℕ}
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    {κ : Type*} [Fintype κ] (a : κ → ℂ)
    {ψL : κ → EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 j))}
    {ψR : κ → EuclideanSpace ℂ ((v : {v // v ∉ interval L 0 j}) → Fin q)}
    (hψL : Orthonormal ℂ ψL) (hψR : Orthonormal ℂ ψR)
    (hdec : WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 j) Ω) =
      fun p ↦ ∑ α, a α * (WithLp.ofLp (ψL α) p.1 * WithLp.ofLp (ψR α) p.2))
    {O : κ → ℂ} (hO : ∀ α, ‖O α‖ ≤ 1)
    {OL : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hsL : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OL (interval L 0 j)) :
    let D := ManyBody.place (X := fun _ ↦ Fin q) (interval L 0 j) (schmidtDiagonal O ψL)
    ‖D‖ ≤ 1 ∧ ∃ D' : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      ‖D'‖ ≤ 1 ∧ Commute OL D' ∧ T D Ω = T D' Ω := by
  classical
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp
    ((WithLp.ofLp_eq_zero (x := Ω)).not.mpr (norm_ne_zero_iff.mp (by simp [hΩ])))
  have hBL1 : ‖ManyBody.place (X := fun _ ↦ Fin q) (interval L 0 j)
      (schmidtDiagonal O ψL)‖ ≤ 1 :=
    (l2_opNorm_reindex _ _ _).le.trans
      ((l2_opNorm_kronecker_one_le _).trans (l2_opNorm_schmidtDiagonal_le_one hO hψL))
  have hBR1 : ‖reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 j)).symm
      (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 j)).symm
      ((1 : Matrix _ _ ℂ) ⊗ₖ schmidtDiagonal O ψR)‖ ≤ 1 :=
    (l2_opNorm_reindex _ _ _).le.trans
      ((l2_opNorm_one_kronecker_le _).trans (l2_opNorm_schmidtDiagonal_le_one hO hψR))
  have hBRL := Entropy.commute_reindex_one_kronecker_of_isSupportedOn hsL subset_rfl σ₀
    (schmidtDiagonal O ψR)
  have hL : ∀ α β, star (WithLp.ofLp (ψL α)) ⬝ᵥ WithLp.ofLp (ψL β) =
      if α = β then 1 else 0 := fun α β ↦ by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp hψL α β
  have hR : ∀ α β, star (WithLp.ofLp (ψR α)) ⬝ᵥ WithLp.ofLp (ψR β) =
      if α = β then 1 else 0 := fun α β ↦ by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp hψR α β
  have hB : T (ManyBody.place (X := fun _ ↦ Fin q) (interval L 0 j)
      (schmidtDiagonal O ψL)) Ω = T (reindex (ManyBody.cutEquiv (fun _ ↦ Fin q)
        (interval L 0 j)).symm (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 j)).symm
      ((1 : Matrix _ _ ℂ) ⊗ₖ schmidtDiagonal O ψR)) Ω := by
    rw [ManyBody.place, Entropy.toEuclideanCLM_reindex_cutEquiv_symm,
      Entropy.toEuclideanCLM_reindex_cutEquiv_symm, hdec]
    exact congrArg (fun f ↦ WithLp.toLp 2 (f ∘ ManyBody.cutEquiv _ _))
      (Matrix.kronecker_one_mulVec_schmidt_eq_one_kronecker_mulVec a O
        (fun α ↦ WithLp.ofLp (ψL α)) (fun α ↦ WithLp.ofLp (ψR α)) hL hR)
  exact ⟨hBL1, _, hBR1, hBRL, hB⟩

/-- **Hastings' Lemma 3 on the chain, stage form** (arXiv:0705.2024v4, `law16.tex`
lines 627–692, eq. `fwdback`). Let `Ω` be a unit vector with Schmidt decomposition
`Ω = ∑ α, a α ψ_L(α) ⊗ ψ_R(α)` across the cut after `j` sites, with orthonormal families on
both sides, and let `B_L = ∑ α, O α |ψ_L(α)⟩⟨ψ_L(α)| ⊗ 1` with `|O α| ≤ 1`; the source assumes
`‖B_L‖ ≤ 1` and notes that this means `|O α| ≤ 1` (line 641). Let `A` be a
contraction supported on a region disjoint from the buffer `[j - l, j + l)`, which is
`X_{j-l+1, j+l}` in the source's one-based labels. Then
`|⟨Ω, A B_L Ω⟩ − ⟨Ω, A Ω⟩⟨Ω, B_L Ω⟩| ≤ 3 √(2ε) + ε`.

The hypothesis `hfact` is Lemma 1 (lines 246–267, eq. `prodapprox`) at the cut `j` and
buffer length `l`: positive semidefinite contractions `O_B`, `O_L`, `O_R` supported in the
buffer, on the first `j` sites and on the rest, whose product is `ε`-close to the projector
onto `Ω`. This stage only assumes positive contractions. The stronger
conclusion below uses projections and adjoint control.

The source states eq. `fwdback` as an upper bound on a complex number; its proof bounds the
absolute value, which is the form stated here. -/
theorem norm_inner_mul_sub_le_of_factorization {j l : ℕ}
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    {κ : Type*} [Fintype κ] (a : κ → ℂ)
    {ψL : κ → EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 j))}
    {ψR : κ → EuclideanSpace ℂ ((v : {v // v ∉ interval L 0 j}) → Fin q)}
    (hψL : Orthonormal ℂ ψL) (hψR : Orthonormal ℂ ψR)
    (hdec : WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 j) Ω) =
      fun p ↦ ∑ α, a α * (WithLp.ofLp (ψL α) p.1 * WithLp.ofLp (ψR α) p.2))
    {O : κ → ℂ} (hO : ∀ α, ‖O α‖ ≤ 1)
    {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} {SA : Finset (Fin L)}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A SA)
    (hSA : Disjoint SA (interval L (j - l) (j + l))) (hA1 : ‖A‖ ≤ 1) {ε : ℝ}
    (hfact : ∃ (OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (SB SL SR : Finset (Fin L)),
      OB.PosSemidef ∧ OL.PosSemidef ∧ OR.PosSemidef ∧ ‖OB‖ ≤ 1 ∧ ‖OL‖ ≤ 1 ∧ ‖OR‖ ≤ 1 ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OB SB ∧
      SB ⊆ interval L (j - l) (j + l) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OL SL ∧ SL ⊆ interval L 0 j ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OR SR ∧ Disjoint SR (interval L 0 j) ∧
      ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤ ε) :
    ‖⟪Ω, T (A * ManyBody.place (interval L 0 j) (schmidtDiagonal O ψL)) Ω⟫_ℂ -
        ⟪Ω, T A Ω⟫_ℂ *
          ⟪Ω, T (ManyBody.place (interval L 0 j) (schmidtDiagonal O ψL)) Ω⟫_ℂ‖ ≤
      3 * Real.sqrt (2 * ε) + ε := by
  obtain ⟨OB, OL, OR, SB, SL, SR, hOB, hOL, hOR, hOB1, hOL1, hOR1, hsB, hSB, hsL, hSL, hsR, hSR,
    hprod⟩ := hfact
  obtain ⟨hBL1, D', hBR1, hBRL, hB⟩ :=
    exists_schmidt_mirror hΩ a hψL hψR hdec hO (hsL.mono hSL)
  have hBA : Commute OB A :=
    ManyBody.commute_of_mem_supportedOperators_of_disjoint hsB hA
        (Finset.disjoint_of_subset_right hSB hSA).symm
  have hRB : Commute OR (ManyBody.place (X := fun _ ↦ Fin q) (interval L 0 j)
      (schmidtDiagonal O ψL)) :=
    ManyBody.commute_of_mem_supportedOperators_of_disjoint hsR
        (ManyBody.place_mem_supportedOperators _) hSR
  have hLR : Commute OL OR :=
    ManyBody.commute_of_mem_supportedOperators_of_disjoint hsL hsR
        (Finset.disjoint_of_subset_right hSL hSR).symm
  exact Matrix.norm_inner_sub_le_of_projector_factorization hΩ hOB hOL hOR hOB1 hOL1 hOR1 hprod hA1
    hBL1 hBR1 hBA hRB hBRL.symm hLR hB

end TNLean.MPS.AreaLaw.Hastings

end SchmidtDiagonalChain

section CorrelationLemma

open ManyBody (interval ChainInteraction)

open Matrix

open ManyBody (IsGapped groundSpace)
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

open Hastings

local notation "T" => toEuclideanCLM (𝕜 := ℂ)

/-- **Hastings' correlation lemma at the full rate.** A contraction
outside the buffer and a Schmidt-diagonal contraction across the cut
have connected correlation at most `(3+√2)C exp(-l/(6ξ))`. This uses
the stationary adjoint estimate on the actual Gaussian construction.
Project strengthening of Hastings, arXiv:0705.2024v4, lines 627–692. -/
theorem norm_inner_mul_sub_le_of_isGapped {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (j l : ℕ)
    {κ : Type*} [Fintype κ] (a : κ → ℂ)
    {ψL : κ → EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 j))}
    {ψR : κ → EuclideanSpace ℂ ((v : {v // v ∉ interval L 0 j}) → Fin q)}
    (hψL : Orthonormal ℂ ψL) (hψR : Orthonormal ℂ ψR)
    (hdec : WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 j) Ω) =
      fun p ↦ ∑ α, a α * (WithLp.ofLp (ψL α) p.1 * WithLp.ofLp (ψR α) p.2))
    {O : κ → ℂ} (hO : ∀ α, ‖O α‖ ≤ 1)
    {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} {SA : Finset (Fin L)}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A SA)
    (hSA : Disjoint SA (interval L (j - l) (j + l))) (hA1 : ‖A‖ ≤ 1) :
    ‖⟪Ω, T (A * ManyBody.place (interval L 0 j) (schmidtDiagonal O ψL)) Ω⟫_ℂ -
        ⟪Ω, T A Ω⟫_ℂ *
          ⟪Ω, T (ManyBody.place (interval L 0 j) (schmidtDiagonal O ψL)) Ω⟫_ℂ‖ ≤
      (3 + Real.sqrt 2) *
        (lemmaOneConst R J ΔE * Real.exp (-(l / (6 * lemmaOneLength R J ΔE)))) := by
  obtain ⟨B, X, Y, ⟨hx, hy, hxy, hB, hs, hx', hy', hp⟩, ha⟩ :=
    exists_isFactorizationAt_adjoint h hh hb hΔ hΩ hgap hspan j l
  obtain ⟨hd, D', hd', hc, hw⟩ := exists_schmidt_mirror hΩ a hψL hψR hdec hO hx'
  have hBA := ManyBody.commute_of_mem_supportedOperators_of_disjoint hs hA hSA.symm
  have hYD : Commute Y (ManyBody.place (X := fun _ ↦ Fin q) (interval L 0 j)
      (schmidtDiagonal O ψL)) :=
    ManyBody.commute_of_mem_supportedOperators_of_disjoint hy'
      (ManyBody.place_mem_supportedOperators _) disjoint_compl_left
  exact (Matrix.norm_correlation_le_of_adjoint hΩ hB hx hy hp ha hA1 hd hd'
    hBA hYD hc hxy hw).trans_eq (by ring)

end TNLean.MPS.AreaLaw

end CorrelationLemma
